import Mask

/-!
Product sample space and union bound for independent per-session masks.
The session inputs can be arbitrary but are fixed before the masks are drawn.
The event tested by `bad` may depend on the entire tape.
-/

namespace PSU

private def pushSeed {ell m : Nat} (x : BitVec ell) (r : Fin m → BitVec ell) :
    Fin (m + 1) → BitVec ell :=
  Fin.cases (motive := fun _ => BitVec ell) x r

/-- All assignments of independent, uniform masks to m sessions. -/
def tapes (ell : Nat) : (m : Nat) → List (Fin m → BitVec ell)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 => (allSeeds ell).flatMap fun x => (tapes ell m).map (pushSeed x)

private theorem length_rows {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → γ) :
    (xs.flatMap fun x => ys.map (f x)).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem length_tapes (ell m : Nat) : (tapes ell m).length = (2^ell)^m := by
  induction m with
  | zero => simp [tapes]
  | succ m ih =>
    rw [tapes, length_rows, length_allSeeds, ih, Nat.pow_succ, Nat.mul_comm]

/-- Every tape occurs in the enumeration. -/
theorem mem_tapes {ell m : Nat} (r : Fin m → BitVec ell) : r ∈ tapes ell m := by
  induction m with
  | zero =>
    rw [tapes, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    rw [tapes]
    apply List.mem_flatMap.mpr
    refine ⟨r 0, mem_allSeeds _, List.mem_map.mpr ⟨fun i => r i.succ, ih _, ?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp [pushSeed]

/-- No tape is counted twice. -/
theorem nodup_tapes (ell m : Nat) : (tapes ell m).Nodup := by
  induction m with
  | zero => simp [tapes]
  | succ m ih =>
    rw [tapes]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      apply List.pairwise_map.mpr
      apply ih.imp
      intro a b hne heq
      apply hne
      funext i
      simpa [pushSeed] using congrFun heq i.succ
    · apply (nodup_allSeeds ell).imp
      intro x y hne a ha b hb
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hb
      intro heq
      apply hne
      simpa [pushSeed] using congrFun heq 0

/-- Group the product rows by their first entry. On exceptional rows,
charge the entire row. On all other rows, use the given tail bound. -/
private theorem count_rows {α β γ : Type} (xs : List α) (ys : List β)
    (f : α → β → γ) (exceptional : α → Bool) (bad : γ → Bool) (q b : Nat)
    (good : ∀ x, exceptional x = false → q * (ys.filter (bad ∘ f x)).length ≤ b) :
    q * ((xs.flatMap fun x => ys.map (f x)).filter bad).length ≤
      xs.length * b + (xs.filter exceptional).length * (q * ys.length) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, List.filter_map,
      List.length_map, Nat.mul_add, List.length_cons, Nat.succ_mul, List.filter_cons]
    cases hx : exceptional x with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      have := good x hx
      omega
    | true =>
      simp only [if_true, List.length_cons, Nat.succ_mul]
      have := Nat.mul_le_mul_left q (List.length_filter_le (bad ∘ f x) ys)
      omega

/-- The probability of any event that requires a collision in at least
one session is at most m n N / 2^ell. Express the bound by cross-multiplication. -/
theorem many_bad {ell m : Nat} (n N : Nat) (W : Fin m → List (BitVec ell))
    (h : ∀ i, (W i).length ≤ N) (bad : (Fin m → BitVec ell) → Bool)
    (safe : ∀ r, (∀ i, clean n (W i) (r i)) → bad r = false) :
    2^ell * ((tapes ell m).filter bad).length ≤ m * (n * N) * (tapes ell m).length := by
  induction m with
  | zero =>
    have e := safe (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    simp [tapes, e]
  | succ m ih =>
    let exceptional := fun x => decide (¬ clean n (W 0) x)
    have first : ((allSeeds ell).filter exceptional).length ≤ n * N :=
      Nat.le_trans (bad_bound n (W 0) _ (nodup_allSeeds ell))
        (Nat.mul_le_mul_left n (h 0))
    have tail : ∀ x, exceptional x = false →
        2^ell * ((tapes ell m).filter (bad ∘ pushSeed x)).length ≤
          m * (n * N) * (tapes ell m).length := by
      intro x hx
      have clear : clean n (W 0) x := by simpa [exceptional] using hx
      apply ih (fun i => W i.succ) (fun i => h i.succ)
      intro r hr
      apply safe
      intro i
      cases i using Fin.cases with
      | zero => simpa [pushSeed] using clear
      | succ j => simpa [pushSeed] using hr j
    rw [tapes]
    refine Nat.le_trans (count_rows (allSeeds ell) (tapes ell m)
      pushSeed exceptional bad (2^ell) _ tail) ?_
    rw [length_rows, length_allSeeds]
    refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ first) _) ?_
    rw [Nat.succ_mul, Nat.add_mul]
    apply Nat.le_of_eq
    congr 1 <;> ac_rfl

end PSU
