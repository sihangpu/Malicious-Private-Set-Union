import Std

/-!
# Appendix D, static malicious sender

One session, with observations after each activation. V ranges over valid honest
inputs. W includes malformed sender submissions. The size test and set union
are parameters, so the proof applies to any implementation shared by the two
functionalities. A missing input, a size error, and an answer are distinct.

The sender controls all submissions and the delivery of the start signal. It can
also delay or omit Continue and the delivery of the reply signal. Its own local
actions and random tape can be fixed in a scheduling strategy. The receiver's
output is included in the joint view of the environment and corrupt sender.
The simulator keeps the ideal sender's Finished flag private, as it controls
that party. Only the ideal functionality has access to the honest input.

This is a trace theorem for the stated activation and notice conventions.
It does not implement a UC machine, its execution costs or its composition law.
-/

namespace PSU.Sender

variable {V W Z : Type}

inductive Event (V W : Type) where
  | input (v : V)
  | submit (w : W)
  | start       -- delivery from the corrupted sender
  | resume      -- Continue
  | deliver     -- attempted delivery of the receiver's reply
  | idle

inductive Signal where
  | absent
  | stored      -- start arrived before the honest input
  | queued      -- receiver sent the reply
  | received    -- sender received the reply

inductive Result (Z : Type) where
  | pending
  | invalid
  | answer (z : Z)

structure View (Z : Type) where
  sent : Bool
  delivered : Bool
  result : Result Z

def observe (p : Signal) (z : Result Z) : View Z :=
  match p with
  | .absent | .stored => ⟨false, false, z⟩
  | .queued => ⟨true, false, z⟩
  | .received => ⟨true, true, z⟩

def first {A : Type} (previous : Option A) (a : A) : Option A :=
  match previous with
  | none => some a
  | some _ => previous

/-! ## Hybrid protocol -/

structure Real (V W : Type) where
  receiver : Option V
  sender : Option W
  phase : Signal

def initial : Real V W := ⟨none, none, .absent⟩

def realStep (s : Real V W) : Event V W → Real V W
  | .input v => { s with receiver := first s.receiver v }
  | .submit w => { s with sender := first s.sender w }
  | .start =>
    match s.phase with
    | .absent => { s with phase := if s.receiver.isSome then .queued else .stored }
    | _ => s
  | .resume =>
    match s.phase with
    | .stored => if s.receiver.isSome then { s with phase := .queued } else s
    | _ => s
  | .deliver =>
    match s.phase with
    | .queued => { s with phase := .received }
    | _ => s
  | .idle => s

def realView (valid : W → Bool) (union : V → W → Z) (s : Real V W) : View Z :=
  observe s.phase <|
    match s.receiver, s.sender with
    | some v, some w => if valid w then .answer (union v w) else .invalid
    | _, _ => .pending

/-! ## Simulator

The simulator has no parameter of type V. Its only information about the
receiver's input is a single notice on the first registration.
-/

inductive Notice (W : Type) where
  | registered
  | submit (w : W)
  | start
  | resume
  | deliver
  | idle

def notify (registered : Bool) : Event V W → Notice W
  | .input _ => if registered then .idle else .registered
  | .submit w => .submit w
  | .start => .start
  | .resume => .resume
  | .deliver => .deliver
  | .idle => .idle

structure Sim (W : Type) where
  registered : Bool
  forwarded : Option W
  phase : Signal

/-- The second component is a fresh submission to the ideal functionality. -/
def simulate (s : Sim W) : Notice W → Sim W × Option W
  | .registered => ({ s with registered := true }, none)
  | .submit w =>
    match s.forwarded with
    | none => ({ s with forwarded := some w }, some w)
    | some _ => (s, none)
  | .start =>
    let p := match s.phase, s.registered with
      | .absent, true => Signal.queued
      | .absent, false => Signal.stored
      | p, _ => p
    ({ s with phase := p }, none)
  | .resume =>
    match s.registered, s.phase with
    | true, .stored => ({ s with phase := .queued }, none)
    | _, _ => (s, none)
  | .deliver =>
    match s.phase with
    | .queued => ({ s with phase := .received }, none)
    | _ => (s, none)
  | .idle => (s, none)

/-- Whether Response has been issued. Valid inputs trigger it immediately. -/
def response (valid : W → Bool) (s : Sim W) : Bool :=
  match s.forwarded with
  | some w => s.registered && valid w
  | none => false

/-! ## Ideal execution -/

structure Ideal (V W : Type) where
  receiver : Option V
  sender : Option W
  sim : Sim W

def idealInitial : Ideal V W := ⟨none, none, ⟨false, none, .absent⟩⟩

def idealStep (s : Ideal V W) (e : Event V W) : Ideal V W :=
  let (sim, send) := simulate s.sim (notify s.receiver.isSome e)
  let receiver := match e with
    | .input v => first s.receiver v
    | _ => s.receiver
  let sender := match send with
    | some w => first s.sender w
    | none => s.sender
  ⟨receiver, sender, sim⟩

def idealView (valid : W → Bool) (union : V → W → Z) (s : Ideal V W) : View Z :=
  observe s.sim.phase <|
    match s.receiver, s.sender with
    | some v, some w =>
      if valid w then
        if response valid s.sim then .answer (union v w) else .pending
      else .invalid
    | _, _ => .pending

/-! Erasing every receiver payload preserves the simulator's state at each
fixed schedule prefix. The honest output can of course depend on that payload. -/

def eraseEvent : Event V W → Event Unit W
  | .input _ => .input ()
  | .submit w => .submit w
  | .start => .start
  | .resume => .resume
  | .deliver => .deliver
  | .idle => .idle

def eraseState (s : Ideal V W) : Ideal Unit W :=
  ⟨s.receiver.map (fun _ => ()), s.sender, s.sim⟩

theorem erase_step (s : Ideal V W) (e : Event V W) :
    idealStep (eraseState s) (eraseEvent e) = eraseState (idealStep s e) := by
  cases s with
  | mk v w sim => cases e <;> cases v <;> rfl

theorem erase_run (s : Ideal V W) (events : List (Event V W)) :
    (events.map eraseEvent).foldl idealStep (eraseState s) =
      eraseState (events.foldl idealStep s) := by
  induction events generalizing s with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, List.foldl_cons, erase_step, ih]

theorem simulator_independent (events : List (Event V W)) :
    ((events.map eraseEvent).foldl idealStep idealInitial).sim =
      (events.foldl idealStep idealInitial).sim :=
  congrArg Ideal.sim (erase_run idealInitial events)

/-! ## State correspondence and transcript equality -/

/-- A relation on proof states, never called by the simulator. -/
def related (s : Real V W) : Ideal V W :=
  ⟨s.receiver, s.sender, ⟨s.receiver.isSome, s.sender, s.phase⟩⟩

theorem step_eq (s : Real V W) (e : Event V W) :
    idealStep (related s) e = related (realStep s e) := by
  cases s with
  | mk v w p =>
    cases e with
    | input _ => cases v <;> rfl
    | submit _ => cases w <;> rfl
    | start => cases p <;> cases v <;> rfl
    | resume => cases p <;> cases v <;> rfl
    | deliver => cases p <;> rfl
    | idle => rfl

theorem view_eq (valid : W → Bool) (union : V → W → Z) (s : Real V W) :
    idealView valid union (related s) = realView valid union s := by
  cases s with
  | mk v w p =>
    cases v <;> cases w <;>
      simp (config := { contextual := true }) [realView, idealView, related, response]

variable {S E O : Type}

def transcript (step : S → E → S) (view : S → O) : S → List E → List O
  | _, [] => []
  | s, e :: es =>
    let t := step s e
    view t :: transcript step view t es

theorem transcript_from (valid : W → Bool) (union : V → W → Z)
    (s : Real V W) (events : List (Event V W)) :
    transcript idealStep (idealView valid union) (related s) events =
      transcript realStep (realView valid union) s events := by
  induction events generalizing s with
  | nil => rfl
  | cons e es ih => simp only [transcript, step_eq, view_eq, ih]

theorem transcript_eq (valid : W → Bool) (union : V → W → Z)
    (events : List (Event V W)) :
    transcript idealStep (idealView valid union) idealInitial events =
      transcript realStep (realView valid union) initial events :=
  transcript_from valid union initial events

/-- A strategy can use every earlier observation, newest first. Fixing random
coins gives such a deterministic strategy. Results are in chronological order. -/
def play (step : S → E → S) (view : S → O) (choose : List O → E) :
    Nat → S → List O → List O
  | 0, _, _ => []
  | k + 1, s, history =>
    let t := step s (choose history)
    let o := view t
    o :: play step view choose k t (o :: history)

theorem adaptive_from (valid : W → Bool) (union : V → W → Z)
    (choose : List (View Z) → Event V W) (k : Nat)
    (s : Real V W) (history : List (View Z)) :
    play idealStep (idealView valid union) choose k (related s) history =
      play realStep (realView valid union) choose k s history := by
  induction k generalizing s history with
  | zero => rfl
  | succ k ih => simp only [play, step_eq, view_eq, ih]

theorem adaptive_eq (valid : W → Bool) (union : V → W → Z)
    (choose : List (View Z) → Event V W) (k : Nat) :
    play idealStep (idealView valid union) choose k idealInitial [] =
      play realStep (realView valid union) choose k initial [] :=
  adaptive_from valid union choose k initial []

end PSU.Sender
