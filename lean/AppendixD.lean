import Joint

/-!
Top-level result for the Appendix D finite activation model. Both the
controller's private coins and its full history may enter the final test.
The simulator uses fresh independent uniform masks. The model assumes the
input notices, authenticated signals, immediate PSU processing and atomic
visibility of outputs described in Appendix D. It is not a UC ITM semantics.
-/

namespace PSU

variable {α β γ : Type}

/-- Independent draws, retaining multiplicity in either input list. -/
def independent (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map (Prod.mk x)

theorem Within.append {xs ys : List α} {x y : α → β} {a b : Nat}
    (hx : Within xs x y a b) (hy : Within ys x y a b) :
    Within (xs ++ ys) x y a b := by
  refine ⟨by simp [hx.1], hx.2.1, ?_⟩
  intro t
  have left := hx.2.2 t
  have right := hy.2.2 t
  simp only [hits, List.filter_append, List.length_append, Nat.mul_add] at *
  omega

theorem Within.map {xs : List α} {f : α → γ} {x y : γ → β} {a b : Nat}
    (h : Within xs (fun r => x (f r)) (fun r => y (f r)) a b) :
    Within (xs.map f) x y a b := by
  refine ⟨by simp [h.1], h.2.1, ?_⟩
  intro t
  simpa only [hits, List.filter_map, List.length_map, Function.comp_def] using h.2.2 t

/-- Average a pointwise bound over any nonempty finite list of controller
coins, independent of the simulator's coins. Rows may have repeated values. -/
theorem Within.mix {xs : List α} {ys : List β} {x y : α × β → γ} {a b : Nat}
    (hne : xs ≠ []) (h : ∀ c, Within ys (fun r => x (c, r)) (fun r => y (c, r)) a b) :
    Within (independent xs ys) x y a b := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons c cs ih =>
    have row : Within (ys.map (Prod.mk c)) x y a b := Within.map (h c)
    by_cases empty : cs = []
    · simpa [independent, empty] using row
    · exact row.append (ih empty)

namespace Joint

variable {ell n N m : Nat}

/-- The forward theorem at the interface modeled in this project. A role is
fixed per session. A rule chooses a session, an action and any input after
seeing all earlier observations. Histories include all polls and outputs.

1. With no actively corrupted receiver, the transcripts are equal pointwise.
2. With any static role assignment, the statistical distance is at most
   m * n * N / 2^ell, including arbitrary interleaving and adaptive inputs.
For one session the second bound reduces to n * N / 2^ell. -/
theorem appendixD (hn : n ≤ 2 ^ ell) (roles : Roles ell n N m)
    (coins : List α) (hne : coins ≠ []) (rules : α → List (Rule ell n N m)) :
    ((∀ i, roles i ≠ .receiver) → ∀ c r,
      run (realWorld roles) (rules c) [] [] = run (idealWorld roles r) (rules c) [] []) ∧
    Within (independent coins (tapes ell m))
      (fun p => (p.1, run (realWorld roles) (rules p.1) [] []))
      (fun p => (p.1, run (idealWorld roles p.2) (rules p.1) [] []))
      (m * (n * N)) (2 ^ ell) := by
  refine ⟨fun no c r => perfect hn roles no (rules c) r, Within.mix hne ?_⟩
  intro c
  have h := statistical hn roles (rules c)
  exact ⟨h.1, h.2.1, fun test => h.2.2 (fun t => test (c, t))⟩

/-- Single-session security level for the same adaptive, randomized model.
The integer hypothesis is equivalent to the paper's logarithmic threshold
for positive n and N. -/
theorem one_session (hn : n ≤ 2 ^ ell) (roles : Roles ell n N 1)
    (coins : List α) (hne : coins ≠ []) (rules : α → List (Rule ell n N 1))
    (lam : Nat) (budget : n * N * 2 ^ lam ≤ 2 ^ ell) :
    Within (independent coins (tapes ell 1))
      (fun p => (p.1, run (realWorld roles) (rules p.1) [] []))
      (fun p => (p.1, run (idealWorld roles p.2) (rules p.1) [] []))
      1 (2 ^ lam) := by
  apply (appendixD hn roles coins hne rules).2.weaken (Nat.pow_pos (by decide))
  rw [Nat.one_mul, Nat.mul_one, Nat.mul_comm]
  exact budget

end Joint
end PSU
