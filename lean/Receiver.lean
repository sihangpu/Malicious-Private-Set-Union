import Mask

/-!
Theorem D.1, static malicious receiver. Fix a valid honest sender input W.
Only the two ideal functionalities and the hybrid PSU call take W. The simulator
sees its arrival notice, the corrupted receiver's submissions and the schedule.
A reply event denotes delivery of an arbitrary receiver signal. A forged, early
or duplicate reply never causes a second submission. Reading a snapshot after
every activation subsumes polling at any chosen point.
-/

namespace PSU.Receiver

variable {ell : Nat}
abbrev Words (ell : Nat) := List (BitVec ell)
abbrev Payload (ell : Nat) := BitVec ell → Prop

def unionOf (V W : Words ell) : Payload ell := fun w => w ∈ V ∨ w ∈ W

def valid (n : Nat) (V : Words ell) : Prop := V.length = n ∧ V.Nodup

instance (n : Nat) (V : Words ell) : Decidable (valid n V) := by
  unfold valid
  infer_instance

/-- An extensional set. The order of the list and any serialization are hidden. -/
def recover (V D : Words ell) (U : Payload ell) : Payload ell :=
  fun w => w ∈ V ∨ (U w ∧ w ∉ D)

theorem recovery (V W D : Words ell)
    (safe : D = V ∨ ∀ w, w ∈ W → w ∉ D) :
    recover V D (unionOf D W) = unionOf V W := by
  funext w
  apply propext
  change (w ∈ V ∨ ((w ∈ D ∨ w ∈ W) ∧ w ∉ D)) ↔ (w ∈ V ∨ w ∈ W)
  constructor
  · intro h
    rcases h with hv | ⟨hd | hw, hnot⟩
    · exact .inl hv
    · exact False.elim (hnot hd)
    · exact .inr hw
  · intro h
    rcases h with hv | hw
    · exact .inl hv
    · by_cases hv : w ∈ V
      · exact .inl hv
      · refine .inr ⟨.inr hw, ?_⟩
        rcases safe with h | h
        · exact h.symm ▸ hv
        · exact h w hw

inductive Event (ell : Nat) where
  | senderInput
  | deliverStart
  | submit (V : Words ell)
  | deliverReply
  | read
  | idle

/-- Common control data observable at the corrupt interface. 'ready' is
the sender's start signal emission. It reveals no element of W. -/
structure Control (ell : Nat) where
  ready : Bool := false
  startReceived : Bool := false
  first : Option (Words ell) := none

def update (c : Control ell) : Event ell → Control ell
  | .senderInput => {c with ready := true}
  | .deliverStart => {c with startReceived := c.ready}
  | .submit V => {c with first := c.first.or (some V)}
  | _ => c

def accept (c : Control ell) : Event ell → Bool
  | .deliverReply => c.ready
  | _ => false

inductive Answer (ell : Nat) where
  | pending
  | invalid
  | output (value : Payload ell)

structure View (ell : Nat) where
  control : Control ell
  finished : Bool
  answer : Answer ell

/-- Hybrid machine. The honest sender submits W and sets its flag in the
activation accepting the first reply. PSU answers as soon as both inputs exist. -/
structure Real (ell : Nat) where
  c : Control ell := {}
  sentW : Bool := false

def realStep (s : Real ell) (e : Event ell) : Real ell :=
  ⟨update s.c e, s.sentW || accept s.c e⟩

def realView (n : Nat) (W : Words ell) (s : Real ell) : View ell :=
  ⟨s.c, s.sentW,
    if s.sentW then
      match s.c.first with
      | none => .pending
      | some V => if valid n V then .output (unionOf V W) else .invalid
    else .pending⟩

/-- Simulator stores the first forwarded set. This register is private.
It never replaces a dummy with a late input. -/
structure Ideal (ell : Nat) where
  c : Control ell := {}
  sent : Option (Words ell) := none

def choose (n : Nat) (r : BitVec ell) : Option (Words ell) → Words ell
  | none => dummy n r
  | some V => if valid n V then V else dummy n r

def idealStep (n : Nat) (r : BitVec ell) (s : Ideal ell) (e : Event ell) : Ideal ell :=
  ⟨update s.c e, s.sent.or (if accept s.c e then some (choose n r s.c.first) else none)⟩

/-- The immediate Response is issued with the first forwarded input.
Enhanced PSU checks both registrations and size before releasing the union.
A failed size check is unreachable for the forwarded set (proved below). -/
def enhanced (n : Nat) (W : Words ell) (ready : Bool) (D : Words ell) :
    Option (Payload ell) :=
  if ready = true ∧ valid n D then some (unionOf D W) else none

/-- This computation has no access to W, only to the private ideal answer U.
In the direct case D = V the set expression also returns U. -/
def simulateAnswer (n : Nat) (first : Option (Words ell)) (D : Words ell)
    (U : Payload ell) : Answer ell :=
  match first with
  | none => .pending
  | some V => if valid n V then .output (recover V D U) else .invalid

def idealView (n : Nat) (W : Words ell) (s : Ideal ell) : View ell :=
  match s.sent with
  | none => ⟨s.c, false, .pending⟩
  | some D =>
    match enhanced n W s.c.ready D with
    | none => ⟨s.c, false, .pending⟩
    | some U => ⟨s.c, true, simulateAnswer n s.c.first D U⟩

def project (s : Ideal ell) : Real ell := ⟨s.c, s.sent.isSome⟩

def Inv (n : Nat) (r : BitVec ell) (s : Ideal ell) : Prop :=
  ∀ D, s.sent = some D → s.c.ready = true ∧ valid n D ∧
    (D = dummy n r ∨ s.c.first = some D)

theorem project_step (n : Nat) (r : BitVec ell) (s : Ideal ell) (e : Event ell) :
    project (idealStep n r s e) = realStep (project s) e := by
  cases s with
  | mk c sent =>
    cases sent <;> cases h : accept c e <;> simp [realStep, idealStep, project, h]

private theorem ready_stays (c : Control ell) (e : Event ell) (h : c.ready = true) :
    (update c e).ready = true := by
  cases e <;> simp [update, h]

private theorem first_stays (c : Control ell) (e : Event ell) (D : Words ell)
    (h : c.first = some D) : (update c e).first = some D := by
  cases e <;> simp [update, h, Option.or]

private theorem choice (n : Nat) (hn : n ≤ 2 ^ ell) (r : BitVec ell)
    (first : Option (Words ell)) :
    valid n (choose n r first) ∧
    (choose n r first = dummy n r ∨ first = some (choose n r first)) := by
  have good : valid n (dummy n r) := ⟨length_dummy _ _, nodup_dummy hn r⟩
  cases first with
  | none => exact ⟨good, .inl rfl⟩
  | some V =>
    by_cases h : valid n V
    · simp [choose, h]
    · simp [choose, h, good]

theorem inv_step (n : Nat) (hn : n ≤ 2 ^ ell) (r : BitVec ell)
    (s : Ideal ell) (e : Event ell) (h : Inv n r s) : Inv n r (idealStep n r s e) := by
  intro D hd
  change (s.sent.or (if accept s.c e then some (choose n r s.c.first) else none)) = some D at hd
  have keep : s.c.ready = true ∧ valid n D ∧ (D = dummy n r ∨ s.c.first = some D) := by
    cases hs : s.sent with
    | some prev =>
      simp [hs, Option.or] at hd
      exact h D (hd ▸ hs)
    | none =>
      cases ha : accept s.c e with
      | false => simp [hs, ha, Option.or] at hd
      | true =>
        simp [hs, ha, Option.or] at hd
        have ready : s.c.ready = true := by cases e <;> simp_all [accept]
        rw [← hd]
        exact ⟨ready, choice n hn r _⟩
  exact ⟨ready_stays s.c e keep.1, keep.2.1, keep.2.2.imp_right (first_stays s.c e D)⟩

theorem views_agree (n : Nat) (W : Words ell) (r : BitVec ell) (good : clean n W r)
    (s : Ideal ell) (h : Inv n r s) :
    realView n W (project s) = idealView n W s := by
  cases hs : s.sent with
  | none => simp [realView, idealView, project, hs]
  | some D =>
    obtain ⟨ready, size, origin⟩ := h D hs
    cases hv : s.c.first with
    | none => simp [realView, idealView, project, hs, hv, enhanced, ready, size, simulateAnswer]
    | some V =>
      have safe : D = V ∨ ∀ w, w ∈ W → w ∉ D := by
        rcases origin with hd | hd
        · exact .inr (hd.symm ▸ good)
        · exact .inl (Option.some.inj (hd.symm.trans hv))
      simp [realView, idealView, project, hs, hv, enhanced, ready, size, simulateAnswer,
        recovery V W D safe]

/-- At each step the controller chooses an action from its full public history.
Fixing the controller's random tape gives such a deterministic strategy. The
history is stored newest first and includes actions and post-action snapshots. -/
abbrev History (ell : Nat) := List (Event ell × View ell)
abbrev Policy (ell : Nat) := History ell → Event ell

def execute {State : Type} (step : State → Event ell → State) (view : State → View ell)
    : List (Policy ell) → State → History ell → History ell
  | [], _, hist => hist
  | act :: rest, s, hist =>
    let e := act hist
    let next := step s e
    execute step view rest next ((e, view next) :: hist)

def realTrace (n : Nat) (W : Words ell) (p : List (Policy ell)) : History ell :=
  execute realStep (realView n W) p {} []

def idealTrace (n : Nat) (W : Words ell) (p : List (Policy ell)) (r : BitVec ell) :
    History ell :=
  execute (idealStep n r) (idealView n W) p {} []

/-- Uniform in the behavior of the corrupted receiver, including choosing its
first set after observing Finished. No upper bound on the schedule length. -/
theorem trace_eq (n : Nat) (hn : n ≤ 2 ^ ell) (W : Words ell)
    (p : List (Policy ell)) (r : BitVec ell) (good : clean n W r) :
    realTrace n W p = idealTrace n W p r := by
  suffices sim : ∀ (ps : List (Policy ell)) (s : Ideal ell) (hist : History ell),
      Inv n r s →
      execute realStep (realView n W) ps (project s) hist =
        execute (idealStep n r) (idealView n W) ps s hist by
    exact sim p {} [] (by intro D h; cases h)
  intro ps
  induction ps with
  | nil => intros; rfl
  | cons act rest ih =>
    intro s hist h
    have h' := inv_step n hn r s (act hist) h
    simp only [execute, ← project_step n r, views_agree n W r good _ h']
    exact ih _ _ h'

end PSU.Receiver
