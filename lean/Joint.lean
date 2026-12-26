import Bound
import Many
import Honest
import Sender

/-!
Interleaving the Appendix D session machines. A command addresses one static
session. Its next action and any fresh input may depend on the *entire* joint
history. We define a session's snapshot by folding just its own prefix, which
is equivalent by definition here to remembering its local transition history.
No future input or unobserved mask is supplied to the controller.

We first run the hybrid controller, recording the first W it actually chooses
for each session. These real-path inputs are independent of the simulator's
private tape. If that tape misses all those W's, induction on the interaction
shows that the ideal controller makes exactly the same choices at every step.
-/

namespace PSU.Joint

open Receiver (Words Payload valid unionOf)

variable {ell n N m : Nat}

abbrev Sized (ell k : Nat) := {v : Words ell // valid k v}

/-- Invalid inputs are possible only through corrupted-party submissions. -/
inductive Command (ell n N : Nat) where
  | inputV (v : Sized ell n)
  | inputW (w : Sized ell N)
  | submit (a : Words ell)
  | start | resume | reply | poll | idle

/-- A fixed corruption pattern per session. With both parties malicious,
a local computation on the same commands is run in both executions. -/
inductive Role (ell n N : Nat) where
  | prescribed (c : Honest.Corruption)
  | sender
  | receiver
  | both (localRun : List (Command ell n N) → List Bool)

inductive Snapshot (ell : Nat) where
  | prescribed (v : Honest.View (Words ell) (Payload ell))
  | sender (v : Sender.View (Payload ell))
  | receiver (v : Receiver.View ell)
  | both (v : List Bool)

abbrev Inputs (ell n N : Nat) := List (Command ell n N)

def firstV (xs : Inputs ell n N) : Words ell :=
  let values := xs.filterMap fun e => match e with
    | .inputV v => some v
    | _ => none
  match values with
  | [] => []
  | v :: _ => v.val

def offered : Command ell n N → Option (Sized ell N)
  | .inputW w => some w
  | _ => none

def firstW (xs : Inputs ell n N) : Words ell :=
  match xs.filterMap offered with
  | [] => []
  | w :: _ => w.val

theorem size_first (xs : Inputs ell n N) : (firstW xs).length ≤ N := by
  unfold firstW
  cases xs.filterMap offered with
  | nil => exact Nat.zero_le _
  | cons w _ => exact Nat.le_of_eq w.property.1

theorem first_mono (xs ys : Inputs ell n N) (w : BitVec ell)
    (h : w ∈ firstW xs) : w ∈ firstW (xs ++ ys) := by
  unfold firstW at *
  rw [List.filterMap_append]
  cases he : xs.filterMap offered <;> simp_all [he]

def prescribedAction : Command ell n N → Honest.Action
  | .inputV _ => .inputV
  | .inputW _ => .inputW
  | .start => .deliverStart
  | .resume => .continueR
  | .reply => .deliverReply
  | .poll => .poll
  | _ => .idle

def senderAction : Command ell n N → Sender.Event (Words ell) (Words ell)
  | .inputV v => .input v.val
  | .submit w => .submit w
  | .start => .start
  | .resume => .resume
  | .reply => .deliver
  | _ => .idle

def receiverAction : Command ell n N → Receiver.Event ell
  | .inputW _ => .senderInput
  | .submit v => .submit v
  | .start => .deliverStart
  | .reply => .deliverReply
  | .poll => .read
  | _ => .idle

def wellSized (k : Nat) (v : Words ell) : Bool := decide (valid k v)

def real (role : Role ell n N) (xs : Inputs ell n N) : Snapshot ell :=
  match role with
  | .prescribed c =>
    let acts := xs.map prescribedAction
    .prescribed (Honest.hybridView c (firstV xs) (firstW xs) unionOf
      (Honest.run acts) (acts.getLast?.getD .idle))
  | .sender =>
    .sender (Sender.realView (wellSized N) unionOf
      ((xs.map senderAction).foldl Sender.realStep Sender.initial))
  | .receiver =>
    .receiver (Receiver.realView n (firstW xs)
      ((xs.map receiverAction).foldl Receiver.realStep {}))
  | .both run => .both (run xs)

def ideal (role : Role ell n N) (r : BitVec ell) (xs : Inputs ell n N) : Snapshot ell :=
  match role with
  | .prescribed c =>
    let acts := xs.map prescribedAction
    .prescribed (Honest.idealView c (firstV xs) (firstW xs) unionOf
      (acts.foldl Honest.idealStep {}) (acts.getLast?.getD .idle))
  | .sender =>
    .sender (Sender.idealView (wellSized N) unionOf
      ((xs.map senderAction).foldl Sender.idealStep Sender.idealInitial))
  | .receiver =>
    .receiver (Receiver.idealView n (firstW xs)
      ((xs.map receiverAction).foldl (Receiver.idealStep n r) {}))
  | .both run => .both (run xs)

private theorem honest_fold (as : List Honest.Action) (s : Honest.Hybrid)
    (h : Honest.Valid s) :
    as.foldl Honest.idealStep (Honest.corresponding s) =
      Honest.corresponding (as.foldl Honest.hybridStep s) := by
  induction as generalizing s with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldl_cons, List.foldl_cons, Honest.step_eq _ _ h]
    exact ih _ (Honest.valid_step _ _ h)

private theorem sender_fold (as : List (Sender.Event (Words ell) (Words ell)))
    (s : Sender.Real (Words ell) (Words ell)) :
    as.foldl Sender.idealStep (Sender.related s) =
      Sender.related (as.foldl Sender.realStep s) := by
  induction as generalizing s with
  | nil => rfl
  | cons a rest ih => rw [List.foldl_cons, List.foldl_cons, Sender.step_eq, ih]

private theorem receiver_fold (hn : n ≤ 2 ^ ell) (r : BitVec ell)
    (as : List (Receiver.Event ell)) (s : Receiver.Ideal ell) (h : Receiver.Inv n r s) :
    Receiver.Inv n r (as.foldl (Receiver.idealStep n r) s) ∧
    Receiver.project (as.foldl (Receiver.idealStep n r) s) =
      as.foldl Receiver.realStep (Receiver.project s) := by
  induction as generalizing s with
  | nil => exact ⟨h, rfl⟩
  | cons a rest ih =>
    rw [List.foldl_cons, List.foldl_cons, ← Receiver.project_step n r]
    exact ih _ (Receiver.inv_step n hn r _ _ h)

/-- Only a session with an actively corrupted receiver needs a mask. -/
def exposed (role : Role ell n N) (xs : Inputs ell n N) : Words ell :=
  match role with
  | .receiver => firstW xs
  | _ => []

theorem snapshot_eq (hn : n ≤ 2 ^ ell) (role : Role ell n N) (r : BitVec ell)
    (xs : Inputs ell n N) (h : clean n (exposed role xs) r) :
    real role xs = ideal role r xs := by
  cases role with
  | both _ => rfl
  | prescribed c =>
    let acts := xs.map prescribedAction
    have eq : acts.foldl Honest.idealStep {} = Honest.corresponding (Honest.run acts) :=
      honest_fold acts {} Honest.initial_valid
    unfold real ideal
    dsimp only
    rw [eq, Honest.view_eq _ _ _ _ _ _ (Honest.run_valid acts)]
  | sender =>
    have eq : (xs.map senderAction).foldl Sender.idealStep Sender.idealInitial =
        Sender.related ((xs.map senderAction).foldl Sender.realStep Sender.initial) :=
      sender_fold _ Sender.initial
    simp only [real, ideal, eq, Sender.view_eq]
  | receiver =>
    obtain ⟨inv, eq⟩ := receiver_fold hn r (xs.map receiverAction) {} (by intro D hd; cases hd)
    have v := Receiver.views_agree n (firstW xs) r h _ inv
    rw [eq] at v
    exact congrArg Snapshot.receiver v

abbrev Packet (ell n N m : Nat) := Fin m × Command ell n N
abbrev Log (ell n N m : Nat) := List (Packet ell n N m)
abbrev History (ell n N m : Nat) := List (Packet ell n N m × Snapshot ell)
abbrev Rule (ell n N m : Nat) := History ell n N m → Packet ell n N m
abbrev World (ell n N m : Nat) := Fin m → Inputs ell n N → Snapshot ell

def localLog (xs : Log ell n N m) (i : Fin m) : Inputs ell n N :=
  xs.filterMap (fun p => if p.1 = i then some p.2 else none)

def run (world : World ell n N m) :
    List (Rule ell n N m) → Log ell n N m → History ell n N m →
    Log ell n N m × History ell n N m
  | [], xs, hist => (xs, hist)
  | rule :: rest, xs, hist =>
    let p := rule hist
    let ys := xs ++ [p]
    let out := world p.1 (localLog ys p.1)
    run world rest ys ((p, out) :: hist)

theorem extends_log (world : World ell n N m) (rules : List (Rule ell n N m))
    (xs : Log ell n N m) (hist : History ell n N m) :
    ∃ ys, (run world rules xs hist).1 = xs ++ ys := by
  induction rules generalizing xs hist with
  | nil => exact ⟨[], (List.append_nil _).symm⟩
  | cons rule rest ih =>
    simp only [run]
    obtain ⟨ys, eq⟩ := ih (xs ++ [rule hist])
      ((rule hist, world (rule hist).1 (localLog (xs ++ [rule hist]) (rule hist).1)) :: hist)
    exact ⟨[rule hist] ++ ys, eq.trans (List.append_assoc _ _ _)⟩

abbrev Roles (ell n N m : Nat) := Fin m → Role ell n N

def realWorld (roles : Roles ell n N m) : World ell n N m := fun i => real (roles i)

def idealWorld (roles : Roles ell n N m) (r : Fin m → BitVec ell) : World ell n N m :=
  fun i => ideal (roles i) (r i)

def targets (roles : Roles ell n N m) (xs : Log ell n N m) (i : Fin m) :=
  exposed (roles i) (localLog xs i)

theorem targets_le (roles : Roles ell n N m) (xs : Log ell n N m) (i : Fin m) :
    (targets roles xs i).length ≤ N := by
  unfold targets exposed
  cases roles i <;> first | exact size_first _ | exact Nat.zero_le _

private theorem target_mono (roles : Roles ell n N m) (xs ys : Log ell n N m)
    (i : Fin m) (w : BitVec ell) (h : w ∈ targets roles xs i) :
    w ∈ targets roles (xs ++ ys) i := by
  unfold targets exposed localLog at *
  rw [List.filterMap_append]
  cases he : roles i <;> rw [he] at h <;> first | exact first_mono _ _ w h | exact h

theorem run_eq (hn : n ≤ 2^ell) (roles : Roles ell n N m) (r : Fin m → BitVec ell)
    (rules : List (Rule ell n N m)) (xs : Log ell n N m) (hist : History ell n N m)
    (good : ∀ i, clean n (targets roles (run (realWorld roles) rules xs hist).1 i) (r i)) :
    run (realWorld roles) rules xs hist = run (idealWorld roles r) rules xs hist := by
  induction rules generalizing xs hist with
  | nil => rfl
  | cons rule rest ih =>
    let p := rule hist
    let ys := xs ++ [p]
    let hist' := (p, realWorld roles p.1 (localLog ys p.1)) :: hist
    have good' : ∀ i, clean n
        (targets roles (run (realWorld roles) rest ys hist').1 i) (r i) := good
    have pre : clean n (targets roles ys p.1) (r p.1) := by
      intro w hw
      apply good' p.1 w
      obtain ⟨zs, e⟩ := extends_log (realWorld roles) rest ys hist'
      rw [e]
      exact target_mono roles ys zs p.1 w hw
    have same : realWorld roles p.1 (localLog ys p.1) =
        idealWorld roles r p.1 (localLog ys p.1) :=
      snapshot_eq hn _ _ _ pre
    change run (realWorld roles) rest ys hist' =
      run (idealWorld roles r) rest ys ((p, idealWorld roles r p.1 (localLog ys p.1)) :: hist)
    rw [← same]
    exact ih ys hist' good'

/-- Perfect trace equality for all prescribed roles and malicious senders. -/
theorem perfect (hn : n ≤ 2^ell) (roles : Roles ell n N m)
    (passive : ∀ i, roles i ≠ .receiver)
    (rules : List (Rule ell n N m)) (r : Fin m → BitVec ell) :
    run (realWorld roles) rules [] [] = run (idealWorld roles r) rules [] [] := by
  apply run_eq hn
  intro i
  have no := passive i
  unfold targets exposed
  cases he : roles i <;> first | exact False.elim (no he) | simp [clean]

/-- Joint statistical distance at most m n N / 2^ell. The result ranges over
adaptive controller choices, including the values of the honest inputs. -/
theorem statistical (hn : n ≤ 2^ell) (roles : Roles ell n N m)
    (rules : List (Rule ell n N m)) :
    Within (tapes ell m) (fun _ => run (realWorld roles) rules [] [])
      (fun r => run (idealWorld roles r) rules [] []) (m * (n * N)) (2^ell) := by
  let ws := targets roles (run (realWorld roles) rules [] []).1
  let bad := fun r : Fin m → BitVec ell => decide (¬ ∀ i, clean n (ws i) (r i))
  refine coupled _ _ _ _ _ ?_ (Nat.pow_pos (by decide)) bad ?_ ?_
  · have h := length_tapes ell m
    have pos : 0 < (2^ell)^m := Nat.pow_pos (Nat.pow_pos (by decide))
    intro he
    rw [he, List.length_nil] at h
    omega
  · intro r hr
    apply run_eq hn
    simpa [bad] using hr
  · apply many_bad n N ws (targets_le _ _)
    intro r good
    simp [bad, good]

end PSU.Joint
