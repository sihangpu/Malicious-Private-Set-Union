import Std

/-!
Appendix D, malicious receiver. All counts concern ordinary finite lists
of bit strings. In particular no distribution or independence axiom is used.
-/

namespace PSU

variable {ell : Nat}

/-- The list representing the dummy set, in increasing order of the offset. -/
def dummy (n : Nat) (r : BitVec ell) : List (BitVec ell) :=
  (List.range n).map fun j => r ^^^ BitVec.ofNat ell j

@[simp] theorem length_dummy (n : Nat) (r : BitVec ell) :
    (dummy n r).length = n := by
  simp [dummy]

private theorem cancel_offset (r a : BitVec ell) : (r ^^^ a) ^^^ a = r := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem cancel_seed (r a : BitVec ell) : r ^^^ (r ^^^ a) = a := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem undo_encoding (j : Nat) (h : j < 2 ^ ell) :
    (BitVec.ofNat ell j).toNat = j := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- At the public size bound, no two offsets in the dummy set coincide. -/
theorem nodup_dummy {n : Nat} (hn : n ≤ 2 ^ ell) (r : BitVec ell) :
    (dummy n r).Nodup := by
  unfold dummy List.Nodup
  rw [List.pairwise_map]
  apply (List.nodup_range (n := n)).imp_of_mem
  intro i j hi hj hij heq
  have eq := congrArg (fun x => (r ^^^ x).toNat) heq
  change (r ^^^ (r ^^^ BitVec.ofNat ell i)).toNat =
    (r ^^^ (r ^^^ BitVec.ofNat ell j)).toNat at eq
  rw [cancel_seed, cancel_seed, undo_encoding i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hn),
    undo_encoding j (Nat.lt_of_lt_of_le (List.mem_range.mp hj) hn)] at eq
  exact hij eq

/-- All seeds in the sample space for a uniform `ell`-bit mask. -/
def allSeeds (ell : Nat) : List (BitVec ell) :=
  dummy (2 ^ ell) (0 : BitVec ell)

@[simp] theorem length_allSeeds (ell : Nat) : (allSeeds ell).length = 2 ^ ell :=
  length_dummy _ _

theorem nodup_allSeeds (ell : Nat) : (allSeeds ell).Nodup :=
  nodup_dummy (Nat.le_refl _) _

theorem mem_allSeeds (r : BitVec ell) : r ∈ allSeeds ell := by
  apply List.mem_map.mpr
  refine ⟨r.toNat, List.mem_range.mpr r.isLt, ?_⟩
  simp

/-- Fixing the word instead of the seed gives the same XOR relation. -/
theorem mem_dummy_iff (n : Nat) (w r : BitVec ell) :
    w ∈ dummy n r ↔ r ∈ dummy n w := by
  unfold dummy
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨j, hj, cancel_offset _ _⟩
  · intro h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨j, hj, cancel_offset _ _⟩

private theorem length_le_subset {α : Type} [DecidableEq α] {a b : List α}
    (nd : a.Nodup) (sub : ∀ x ∈ a, x ∈ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp nd
    have mem : x ∈ b := sub x (by simp)
    have h : xs.length ≤ (b.erase x).length := by
      apply ih hxs
      intro y hy
      have ne : y ≠ x := fun e => hx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub y (by simp [hy]))
    have ln := List.length_erase_of_mem mem
    have pos : 0 < b.length := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

/-- Each fixed word occurs for exactly n distinct seeds. -/
theorem word_count {n : Nat} (hn : n ≤ 2 ^ ell) (w : BitVec ell) :
    ((allSeeds ell).filter (fun r => decide (w ∈ dummy n r))).length = n := by
  apply Nat.le_antisymm
  · refine Nat.le_trans ?_ (Nat.le_of_eq (length_dummy n w))
    apply length_le_subset ((nodup_allSeeds ell).filter _)
    intro r hr
    exact (mem_dummy_iff n w r).mp (of_decide_eq_true (List.mem_filter.mp hr).2)
  · refine Nat.le_trans (Nat.le_of_eq (length_dummy n w).symm) ?_
    apply length_le_subset (nodup_dummy hn w)
    intro r hr
    exact List.mem_filter.mpr ⟨mem_allSeeds r, decide_eq_true ((mem_dummy_iff n w r).mpr hr)⟩

/-- The mask avoids every element of the already fixed sender input. -/
def clean (n : Nat) (W : List (BitVec ell)) (r : BitVec ell) : Prop :=
  ∀ w, w ∈ W → w ∉ dummy n r

instance cleanDecidable (n : Nat) (W : List (BitVec ell)) (r : BitVec ell) :
    Decidable (clean n W r) := by
  unfold clean
  infer_instance

private theorem length_cover (n : Nat) (W : List (BitVec ell)) :
    (W.flatMap (dummy n)).length = n * W.length := by
  induction W with
  | nil => simp
  | cons w ws ih =>
    simp [ih, Nat.mul_succ, Nat.add_comm]

/-- A union bound in counting form. Duplicate occurrences of a bad seed in
the cover only increase its length. The seed list itself has no duplicates. -/
theorem bad_bound (n : Nat) (W seeds : List (BitVec ell)) (hs : seeds.Nodup) :
    (seeds.filter (fun r => decide (¬ clean n W r))).length ≤ n * W.length := by
  refine Nat.le_trans ?_ (Nat.le_of_eq (length_cover n W))
  apply length_le_subset (hs.filter _)
  intro r hr
  have bad : ¬ clean n W r := of_decide_eq_true (List.mem_filter.mp hr).2
  apply Decidable.byContradiction
  intro absent
  apply bad
  intro w hw h
  exact absent (List.mem_flatMap.mpr ⟨w, hw, (mem_dummy_iff n w r).mp h⟩)

end PSU
