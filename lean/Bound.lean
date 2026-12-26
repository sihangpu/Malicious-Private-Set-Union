import Receiver

/-!
Statistical distance over a uniform finite sample space. We use both directed
inequalities, quantified over all Boolean tests, and clear the denominators.
No rounding, floating point or unproved probability lemmas are involved.
-/
namespace PSU

variable {α β : Type}

def hits (coins : List α) (test : β → Bool) (x : α → β) : Nat :=
  (coins.filter (fun r => test (x r))).length

/-- For every event the two probabilities differ by at most num / den.
This also applies to a distribution given as a list with repeated samples. -/
def Within (coins : List α) (x y : α → β) (num den : Nat) : Prop :=
  coins ≠ [] ∧ 0 < den ∧ ∀ test : β → Bool,
    den * hits coins test x ≤ den * hits coins test y + num * coins.length ∧
    den * hits coins test y ≤ den * hits coins test x + num * coins.length

private theorem cover (coins : List α) (p q bad : α → Bool)
    (h : ∀ a, bad a = false → p a = q a) :
    (coins.filter p).length ≤ (coins.filter q).length + (coins.filter bad).length := by
  induction coins with
  | nil => simp
  | cons a rest ih =>
    have eq := h a
    cases hp : p a <;> cases hq : q a <;> cases hb : bad a <;>
      simp [hp, hq, hb] at eq ⊢ <;> omega

/-- A coupling lemma. The bad event may overestimate the set of mismatches. -/
theorem coupled (coins : List α) (x y : α → β) (num den : Nat)
    (nonempty : coins ≠ []) (pos : 0 < den) (bad : α → Bool)
    (same : ∀ a, bad a = false → x a = y a)
    (bound : den * (coins.filter bad).length ≤ num * coins.length) :
    Within coins x y num den := by
  refine ⟨nonempty, pos, ?_⟩
  intro test
  have oneWay (a b : α → β) (h : ∀ r, bad r = false → a r = b r) :
      den * hits coins test a ≤ den * hits coins test b + num * coins.length := by
    have le : hits coins test a ≤ hits coins test b + (coins.filter bad).length :=
      cover coins _ _ bad (fun r hr => congrArg test (h r hr))
    have step := Nat.mul_le_mul_left den le
    rw [Nat.mul_add] at step
    exact Nat.le_trans step (Nat.add_le_add_left bound _)
  exact ⟨oneWay x y same, oneWay y x fun r hr => (same r hr).symm⟩

theorem Within.weaken {coins : List α} {x y : α → β} {a b c d : Nat}
    (h : Within coins x y a b) (hd : 0 < d) (le : d * a ≤ b * c) :
    Within coins x y c d := by
  obtain ⟨hne, hb, tests⟩ := h
  have mono {u v : Nat} (ineq : b * u ≤ b * v + a * coins.length) :
      d * u ≤ d * v + c * coins.length := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [Nat.mul_add b, Nat.mul_left_comm b d u, Nat.mul_left_comm b d v,
      ← Nat.mul_assoc b c]
    have step := Nat.mul_le_mul_left d ineq
    rw [Nat.mul_add, ← Nat.mul_assoc d a] at step
    exact Nat.le_trans step (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)
  exact ⟨hne, hd, fun test => ⟨mono (tests test).1, mono (tests test).2⟩⟩

namespace Receiver

variable {ell : Nat}

/-- The stated nN / 2^ell per-session bound, for every test of the full
adaptive transcript. The real execution ignores the auxiliary uniform seed. -/
theorem statistical (n N : Nat) (hn : n ≤ 2 ^ ell)
    (W : Words ell) (hw : valid N W) (p : List (Policy ell)) :
    Within (allSeeds ell) (fun _ => realTrace n W p) (idealTrace n W p)
      (n * N) (2 ^ ell) := by
  have pos : 0 < 2 ^ ell := Nat.pow_pos (by decide)
  refine coupled _ _ _ _ _ ?_ pos (fun r => decide (¬ clean n W r)) ?_ ?_
  · intro h
    have z := length_allSeeds ell
    rw [h, List.length_nil] at z
    omega
  · intro r hr
    exact trace_eq n hn W p r (by simpa using hr)
  · have le := bad_bound n W (allSeeds ell) (nodup_allSeeds ell)
    rw [hw.1] at le
    rw [length_allSeeds, Nat.mul_comm (n * N)]
    exact Nat.mul_le_mul_left _ le

/-- An integer formulation of ell ≥ log₂(nN) + λ. Take k = ceil(log₂(nN)),
or use any certified upper bound k on the logarithm. -/
theorem security_parameter (n N k lam : Nat) (hn : n ≤ 2 ^ ell)
    (W : Words ell) (hw : valid N W) (p : List (Policy ell))
    (hk : n * N ≤ 2 ^ k) (hbits : k + lam ≤ ell) :
    Within (allSeeds ell) (fun _ => realTrace n W p) (idealTrace n W p)
      1 (2 ^ lam) := by
  apply (statistical n N hn W hw p).weaken (Nat.pow_pos (by decide))
  rw [Nat.mul_one, Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ hk)
    (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hbits)

end Receiver
end PSU
