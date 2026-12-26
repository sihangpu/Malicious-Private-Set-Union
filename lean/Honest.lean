import Std

/-!
Appendix D, prescribed behavior (uncorrupted and static semi-honest roles).

Each action denotes an activation observable at the boundary of one session.
The inputs V and W are arbitrary fixed valid sets, and union is the deterministic
output function. Input actions can be withheld, reordered or repeated. We model
the first registration only. Delivery without a pending signal has no effect.
A duplicate start cannot reactivate a receiver waiting for Continue.

The hybrid sender's local write and the immediate processing of its last input
form one step. The ideal functionality releases both outputs in one step and
issues input notices. These are assumptions of the Appendix D interface.
-/

namespace PSU.Honest

inductive Action where
  | inputV | inputW | deliverStart | continueR | deliverReply | poll | idle
  deriving DecidableEq, Repr

structure Hybrid where
  hasW : Bool := false
  submittedV : Bool := false
  sawStart : Bool := false
  sentReply : Bool := false
  finished : Bool := false
  submittedW : Bool := false
  hasUnion : Bool := false
  deriving Repr

/-- Registration of either input checks whether the other input is present.
The sender sets its flag without first checking for V. -/
def hybridStep (s : Hybrid) : Action → Hybrid
  | .inputV => { s with submittedV := true, hasUnion := s.submittedW }
  | .inputW => { s with hasW := true }
  | .deliverStart =>
      if s.hasW && !s.sawStart then
        { s with sawStart := true, sentReply := s.submittedV }
      else s
  | .continueR =>
      if s.sawStart && s.submittedV then { s with sentReply := true } else s
  | .deliverReply =>
      if s.sentReply && !s.finished then
        { s with finished := true, submittedW := true, hasUnion := s.submittedV }
      else s
  | .poll | .idle => s

/-- Causal invariants and equality of the two independently generated outputs'
availability bits. -/
def Valid (s : Hybrid) : Prop :=
  (s.sawStart = true → s.hasW = true) ∧
  (s.sentReply = true → s.sawStart = true ∧ s.submittedV = true) ∧
  (s.finished = true → s.sentReply = true) ∧
  s.submittedW = s.finished ∧ s.hasUnion = s.finished

theorem initial_valid : Valid {} := by simp [Valid]

theorem valid_step (s : Hybrid) (a : Action) (hs : Valid s) :
    Valid (hybridStep s a) := by
  obtain ⟨start, reply, done, sub, out⟩ := hs
  cases a with
  | inputV => exact ⟨start, fun r => ⟨(reply r).1, rfl⟩, done, sub, sub⟩
  | inputW => exact ⟨fun _ => rfl, reply, done, sub, out⟩
  | poll | idle => exact ⟨start, reply, done, sub, out⟩
  | deliverStart =>
      simp only [hybridStep]
      split
      · next h =>
          have w := (Bool.and_eq_true _ _ |>.mp h).1
          exact ⟨fun _ => w, fun v => ⟨rfl, v⟩, fun f => (reply (done f)).2, sub, out⟩
      · exact ⟨start, reply, done, sub, out⟩
  | continueR =>
      simp only [hybridStep]
      split
      · next h =>
          exact ⟨start, fun _ => (Bool.and_eq_true _ _ |>.mp h), fun _ => rfl, sub, out⟩
      · exact ⟨start, reply, done, sub, out⟩
  | deliverReply =>
      simp only [hybridStep]
      split
      · next h =>
          have sent := (Bool.and_eq_true _ _ |>.mp h).1
          exact ⟨start, reply, fun _ => sent, rfl, (reply sent).2⟩
      · exact ⟨start, reply, done, sub, out⟩

/-- First sending the reply requires an earlier submission by the receiver.
It cannot occur on the activation submitting V. -/
theorem reply_requires_input (s : Hybrid) (a : Action) (hs : Valid s)
    (before : s.sentReply = false) (after : (hybridStep s a).sentReply = true) :
    s.submittedV = true ∧ s.hasW = true ∧ (a = .deliverStart ∨ a = .continueR) := by
  cases a <;> simp [hybridStep, before] at after
  all_goals split at after <;> simp [before] at after
  · rename_i h
    exact ⟨after, h.1, Or.inl rfl⟩
  · rename_i h
    exact ⟨h.2, hs.1 h.1, Or.inr rfl⟩

/-- First reporting completion requires a previously sent reply. -/
theorem finish_requires_reply (s : Hybrid) (a : Action) (hs : Valid s)
    (before : s.finished = false) (after : (hybridStep s a).finished = true) :
    s.sentReply = true ∧ s.submittedV = true ∧ s.hasW = true ∧ a = .deliverReply := by
  cases a <;> simp [hybridStep, before] at after
  all_goals split at after <;> simp [before] at after
  rename_i sent
  obtain ⟨seen, v⟩ := hs.2.1 sent
  exact ⟨sent, v, hs.1 seen, rfl⟩

def run (xs : List Action) : Hybrid := xs.foldl hybridStep {}

theorem run_valid (xs : List Action) : Valid (run xs) := by
  suffices ∀ s, Valid s → Valid (xs.foldl hybridStep s) from this {} initial_valid
  induction xs with
  | nil => exact fun _ h => h
  | cons a _ ih => exact fun s h => ih _ (valid_step s a h)

private theorem until_action (key : Action) (p : Hybrid → Prop) (init : p {})
    (preserve : ∀ s a, a ≠ key → p s → p (hybridStep s a))
    (xs : List Action) (absent : key ∉ xs) : p (run xs) := by
  suffices ∀ s, p s → p (xs.foldl hybridStep s) from this {} init
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
      simp only [List.mem_cons, not_or] at absent
      exact fun s h => ih absent.2 _ (preserve s a (Ne.symm absent.1) h)

/-- Every finite prefix satisfies this equality, even with arbitrary flag polls. -/
theorem completion_iff_union (xs : List Action) :
    (run xs).finished = (run xs).hasUnion :=
  (run_valid xs).2.2.2.2.symm

/-- Construction 1, any prefix before the first receiver input. -/
theorem delayed_receiver (xs : List Action) (h : .inputV ∉ xs) :
    (run xs).finished = false ∧ (run xs).hasUnion = false := by
  have v := until_action .inputV (fun s => s.submittedV = false) rfl (by
    intro s a ne prev
    cases a <;> simp [hybridStep, prev] at ne ⊢
    all_goals split <;> first | rfl | exact prev) xs h
  have hs := run_valid xs
  have f : (run xs).finished = false := by
    cases e : (run xs).finished with
    | false => rfl
    | true =>
        have yes := (hs.2.1 (hs.2.2.1 e)).2
        simp [v] at yes
  exact ⟨f, (completion_iff_union xs).symm.trans f⟩

/-- Construction 2, any prefix before delivery of the reply signal. -/
theorem delayed_reply (xs : List Action) (h : .deliverReply ∉ xs) :
    (run xs).finished = false ∧ (run xs).hasUnion = false := by
  have f := until_action .deliverReply (fun s => s.finished = false) rfl (by
    intro s a ne prev
    cases a <;> simp [hybridStep, prev] at ne ⊢
    all_goals split <;> first | rfl | exact prev) xs h
  exact ⟨f, (completion_iff_union xs).symm.trans f⟩

/-- Example checks rule out a vacuous model that never completes. -/
theorem receiver_first_completes :
    (run [.inputV, .inputW, .deliverStart, .deliverReply]).hasUnion = true := by rfl

theorem start_first_waits :
    (run [.inputW, .deliverStart, .continueR, .inputV, .deliverStart,
          .deliverReply, .poll]).finished = false := by rfl

theorem start_first_completes :
    (run [.inputW, .deliverStart, .inputV, .continueR, .deliverReply]).hasUnion = true := by rfl

/-! The ideal machine records valid inputs and sends the corresponding notices.
For a corrupted party the simulator forwards its prescribed input at registration.
Its control logic uses only the notice bits and the scheduling action. -/

structure Notices where
  w : Bool := false
  v : Bool := false

structure Simulator where
  sawStart : Bool := false
  sentReply : Bool := false
  sentOK : Bool := false

structure Ideal where
  notices : Notices := {}
  sim : Simulator := {}
  released : Bool := false

def register (n : Notices) : Action → Notices
  | .inputW => { n with w := true }
  | .inputV => { n with v := true }
  | _ => n

/-- The extra Boolean is a one-time Response issued by the simulator. -/
def simulate (n : Notices) (s : Simulator) : Action → Simulator × Bool
  | .deliverStart =>
      if n.w && !s.sawStart then
        ({ s with sawStart := true, sentReply := n.v }, false)
      else (s, false)
  | .continueR =>
      if s.sawStart && n.v then ({ s with sentReply := true }, false) else (s, false)
  | .deliverReply =>
      if s.sentReply && !s.sentOK then ({ s with sentOK := true }, true) else (s, false)
  | _ => (s, false)

def idealStep (i : Ideal) (a : Action) : Ideal :=
  let n := register i.notices a
  let (sim, response) := simulate n i.sim a
  { notices := n, sim := sim, released := i.released || (response && n.v && n.w) }

/-- Relate states at activation boundaries, after all immediate outputs. -/
def corresponding (s : Hybrid) : Ideal :=
  { notices := ⟨s.hasW, s.submittedV⟩
    sim := ⟨s.sawStart, s.sentReply, s.finished⟩
    released := s.finished }

theorem step_eq (s : Hybrid) (a : Action) (hs : Valid s) :
    idealStep (corresponding s) a = corresponding (hybridStep s a) := by
  cases a with
  | inputV | inputW | poll | idle => simp [idealStep, corresponding, register, simulate, hybridStep]
  | deliverStart =>
      by_cases h : s.hasW && !s.sawStart <;>
        simp only [idealStep, corresponding, register, simulate, hybridStep, h,
          if_true, if_false, Bool.false_eq_true, Bool.false_and, Bool.or_false]
  | continueR =>
      by_cases h : s.sawStart && s.submittedV <;>
        simp only [idealStep, corresponding, register, simulate, hybridStep, h,
          if_true, if_false, Bool.false_eq_true, Bool.false_and, Bool.or_false]
  | deliverReply =>
      by_cases h : s.sentReply && !s.finished
      · have sent : s.sentReply = true := (Bool.and_eq_true _ _ |>.mp h).1
        obtain ⟨seen, v⟩ := hs.2.1 sent
        have w := hs.1 seen
        simp only [idealStep, corresponding, register, simulate, hybridStep, h, if_true,
          v, w, Bool.and_true, Bool.or_true]
      · simp only [idealStep, corresponding, register, simulate, hybridStep, h, if_false, Bool.false_eq_true,
          Bool.false_and, Bool.or_false]

/-! The scheduler sees the public message status. The environment also sees the
result delivered to the receiver and the flag on a poll. A corrupted role exposes
its prescribed input, submissions and local state. With both roles corrupted
these same definitions cover prescribed behavior, not arbitrary deviations. -/

inductive Corruption where
  | neither | sender | receiver | both
  deriving DecidableEq, Repr

def Corruption.seesS : Corruption → Bool
  | .sender | .both => true
  | _ => false

def Corruption.seesR : Corruption → Bool
  | .receiver | .both => true
  | _ => false

structure SenderView (α : Type) where
  stored : Option α
  submitted : Option α
  flag : Bool

structure ReceiverView (α β : Type) where
  submitted : Option α
  startReceived : Bool
  replySent : Bool
  result : Option β

structure View (α β : Type) where
  startSent : Bool
  startReceived : Bool
  replySent : Bool
  replyReceived : Bool
  flagRead : Option Bool
  result : Option β
  sender : Option (SenderView α)
  receiver : Option (ReceiverView α β)

variable {α β : Type}

def whenPresent {γ : Type} (present : Bool) (x : γ) : Option γ :=
  if present then some x else none

def hybridView (c : Corruption) (V W : α) (union : α → α → β)
    (s : Hybrid) (a : Action) : View α β :=
  let z := whenPresent s.hasUnion (union V W)
  { startSent := s.hasW
    startReceived := s.sawStart
    replySent := s.sentReply
    replyReceived := s.finished
    flagRead := whenPresent (a == .poll) s.finished
    result := z
    sender := whenPresent c.seesS
      ⟨whenPresent s.hasW W, whenPresent s.submittedW W, s.finished⟩
    receiver := whenPresent c.seesR
      ⟨whenPresent s.submittedV V, s.sawStart, s.sentReply, z⟩ }

/-- A simulated corrupted sender needs only its own input and the simulator's state. -/
def senderLocal (n : Notices) (s : Simulator) (W : α) : SenderView α :=
  ⟨whenPresent n.w W, whenPresent s.sentOK W, s.sentOK⟩

/-- A simulated corrupted receiver additionally sees its delivered ideal output. -/
def receiverLocal (n : Notices) (s : Simulator) (V : α) (z : Option β) : ReceiverView α β :=
  ⟨whenPresent n.v V, s.sawStart, s.sentReply, z⟩

def idealView (c : Corruption) (V W : α) (union : α → α → β)
    (i : Ideal) (a : Action) : View α β :=
  let z := whenPresent i.released (union V W)
  { startSent := i.notices.w
    startReceived := i.sim.sawStart
    replySent := i.sim.sentReply
    replyReceived := i.sim.sentOK
    flagRead := whenPresent (a == .poll) i.released
    result := z
    sender := whenPresent c.seesS (senderLocal i.notices i.sim W)
    receiver := whenPresent c.seesR (receiverLocal i.notices i.sim V z) }

theorem view_eq (c : Corruption) (V W : α) (union : α → α → β)
    (s : Hybrid) (a : Action) (hs : Valid s) :
    idealView c V W union (corresponding s) a = hybridView c V W union s a := by
  simp only [idealView, hybridView, senderLocal, receiverLocal, corresponding,
    hs.2.2.2.1, hs.2.2.2.2]

/-- At each step a selector may depend on the entire observable history.
A randomized schedule is treated pointwise for each fixed random tape. -/
def interact {S O : Type} (step : S → Action → S) (observe : S → Action → O)
    (s : S) (history : List O) : List (List O → Action) → List O
  | [] => history
  | choose :: rest =>
      let a := choose history
      let next := step s a
      interact step observe next (history ++ [observe next a]) rest

private theorem eq_from (c : Corruption) (V W : α) (union : α → α → β)
    (s : Hybrid) (hs : Valid s) (past : List (View α β))
    (schedule : List (List (View α β) → Action)) :
    interact idealStep (idealView c V W union) (corresponding s) past schedule =
    interact hybridStep (hybridView c V W union) s past schedule := by
  induction schedule generalizing s past with
  | nil => rfl
  | cons choose rest ih =>
      have good := valid_step s (choose past) hs
      simp only [interact, step_eq s (choose past) hs, view_eq c V W union _ _ good]
      exact ih _ good _

/-- Perfect equality of all observed prefixes for every finite adaptive schedule. -/
theorem trace_eq (c : Corruption) (V W : α) (union : α → α → β)
    (schedule : List (List (View α β) → Action)) :
    interact idealStep (idealView c V W union) {} [] schedule =
    interact hybridStep (hybridView c V W union) {} [] schedule :=
  eq_from c V W union {} initial_valid [] schedule

theorem fixed_trace_eq (c : Corruption) (V W : α) (union : α → α → β)
    (xs : List Action) :
    interact idealStep (idealView c V W union) {} [] (xs.map fun a _ => a) =
    interact hybridStep (hybridView c V W union) {} [] (xs.map fun a _ => a) :=
  trace_eq c V W union _

end PSU.Honest
