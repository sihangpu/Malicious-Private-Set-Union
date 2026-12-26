import AppendixD

/-! Concrete boundary checks. The universal results are in the imported modules. -/
namespace PSU.Sanity

open Joint Receiver

-- Public sizes n = N = 1. Each honest input contains one three-bit word.
abbrev Cmd := Command 3 1 1

def v : Sized 3 1 := ⟨[2], by decide⟩
def w : Sized 3 1 := ⟨[5], by decide⟩

def reports : Snapshot 3 → Option Bool
  | .prescribed s => s.flagRead
  | .receiver s => some s.finished
  | _ => none

def prescribedOutput : Snapshot 3 → Option (Payload 3)
  | .prescribed s => s.result
  | _ => none

def passive : Role 3 1 1 := .prescribed .neither

-- Receiver input withheld. Neither the poll nor Continue can complete the session.
example : reports (real passive [.inputW w, .start, .resume, .reply, .poll]) =
    some false := by rfl

-- After an early start, the input alone cannot wake the receiver a second time.
example : reports (real passive [.inputW w, .start, .inputV v, .reply, .poll]) =
    some false := by rfl

-- The next Continue and delivery allow completion, with both outputs available.
def completed : List Cmd := [.inputW w, .start, .inputV v, .resume, .reply, .poll]
example : reports (real passive completed) = some true := by rfl
example : prescribedOutput (real passive completed) = some (unionOf v.val w.val) := by rfl
example : prescribedOutput (ideal passive 0 completed) = some (unionOf v.val w.val) := by rfl

-- Receiver-first order needs no Continue. A queued reply does not suffice.
example : reports (ideal passive 0 [.inputV v, .inputW w, .start, .poll]) =
    some false := by rfl
example : reports (ideal passive 0 [.inputV v, .inputW w, .start, .reply, .poll]) =
    some true := by rfl

def receiverAnswer : Snapshot 3 → Answer 3
  | .receiver s => s.answer
  | _ => .pending

def senderAnswer : Snapshot 3 → Sender.Result (Payload 3)
  | .sender s => s.result
  | _ => .pending

-- No start signal is needed when a malicious sender submits directly.
example : senderAnswer (ideal (.sender : Role 3 1 1) 0 [.submit [5], .inputV v]) =
    .answer (unionOf v.val [5]) := by rfl
example : senderAnswer (real (.sender : Role 3 1 1) [.submit [], .submit [5], .inputV v]) =
    .invalid := by rfl

-- An actively corrupted receiver may send a reply before its submission.
def late : List Cmd := [.inputW w, .start, .reply, .poll]
example : reports (ideal .receiver 0 late) = some true := by rfl
example : receiverAnswer (ideal .receiver 0 late) = .pending := by rfl
example : receiverAnswer (ideal .receiver 0 (late ++ [.submit [], .submit [2]])) =
    .invalid := by rfl

-- A valid late input requires reconstruction from the private masked answer.
example : receiverAnswer (ideal .receiver 0 (late ++ [.submit [2]])) =
    .output (unionOf [2] [5]) := by
  have good : clean 1 ([5] : Words 3) 0 := by decide
  have eq := recovery ([2] : Words 3) [5] (dummy 1 0) (.inr good)
  exact congrArg Answer.output eq

end PSU.Sanity
