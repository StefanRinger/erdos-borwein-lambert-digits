import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.VectorBounds

/-! # Box probabilities on the finite dither grid

A scalar box contains at most `q` residues, and a `T`-dimensional box at most `q^T`.
When `M=q s₀`, the Fourier atom bound therefore gives exactly the probability bound
`(11/8)s₀^{-T}` from the discrete repair of Proposition.
-/

open Finset

namespace LambertDigits.Averages

variable {M T : ℕ} [NeZero M]

/-- The box code of a product-grid point.
-/
def gridBoxCode (q : ℕ) (x : Fin T → ZMod M) : Fin T → ℕ := fun j => (x j).val / q

/-- Each one-dimensional grid box contains at most `q` residues.
-/
theorem card_gridBox_fiber_le {q : ℕ} (hq : 0 < q) (c : ℕ) :
    ((univ : Finset (ZMod M)).filter fun x => x.val / q = c).card ≤ q := by
  have hmap : ∀ x ∈ ((univ : Finset (ZMod M)).filter fun x => x.val / q = c),
      x.val ∈ Ico (c * q) ((c + 1) * q) := by
    intro x hx
    have h := (Nat.div_eq_iff hq).mp (mem_filter.mp hx).2
    apply mem_Ico.mpr
    constructor
    · exact h.1
    · rw [Nat.add_mul, Nat.one_mul]
      omega
  calc ((univ : Finset (ZMod M)).filter fun x => x.val / q = c).card
      ≤ (Ico (c * q) ((c + 1) * q)).card :=
        card_le_card_of_injOn _ hmap (ZMod.val_injective M).injOn
    _ = q := by rw [Nat.card_Ico, Nat.add_mul]; omega

/-- A product box is the product of its coordinate fibers.
-/
theorem gridBox_fiber_eq_piFinset (q : ℕ) (c : Fin T → ℕ) :
    ((univ : Finset (Fin T → ZMod M)).filter fun x => gridBoxCode q x = c) =
      Fintype.piFinset (fun j => (univ : Finset (ZMod M)).filter fun x => x.val / q = c j) := by
  ext x
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro h j
    exact congrFun h j
  · intro h
    exact funext h

/-- Each product box contains at most `q^T` grid points.
-/
theorem card_gridBoxCode_fiber_le {q : ℕ} (hq : 0 < q) (c : Fin T → ℕ) :
    ((univ : Finset (Fin T → ZMod M)).filter fun x => gridBoxCode q x = c).card ≤ q ^ T := by
  rw [gridBox_fiber_eq_piFinset, Fintype.card_piFinset]
  calc ∏ j : Fin T, ((univ : Finset (ZMod M)).filter fun x => x.val / q = c j).card
      ≤ ∏ _j : Fin T, q := prod_le_prod' fun j _ => card_gridBox_fiber_le hq (c j)
    _ = q ^ T := by simp only [prod_const, card_univ, Fintype.card_fin]

namespace Sample

variable {ι α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
variable (S : LambertDigits.Averages.Sample ι)

/-- Mapping a finite observable sums its law over the corresponding fiber.
-/
theorem law_map_eq_sum_fiber (X : ι → α) (f : α → β) (b : β) :
    S.law (fun i => f (X i)) b = ∑ a ∈ (univ : Finset α) with f a = b, S.law X a := by
  have hmap : ∀ i ∈ S.s.filter (fun i => f (X i) = b),
      X i ∈ (univ : Finset α).filter (fun a => f a = b) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  change (∑ i ∈ S.s.filter (fun i => f (X i) = b), S.w i) = _
  rw [← sum_fiberwise_of_maps_to hmap S.w]
  refine sum_congr rfl fun a ha => ?_
  unfold law
  congr 1
  ext i
  simp only [mem_filter]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · intro h
    exact ⟨⟨h.1, h.2 ▸ (mem_filter.mp ha).2⟩, h.2⟩

/-- An atom bound times the number of grid points bounds a box probability.
-/
theorem gridBox_law_le_of_atom_bound (X : ι → Fin T → ZMod M) {q : ℕ} (hq : 0 < q)
    {A : ℝ} (hA : 0 ≤ A) (hpoint : ∀ x, S.law X x ≤ A) (c : Fin T → ℕ) :
    S.law (fun i => gridBoxCode q (X i)) c ≤ (q : ℝ) ^ T * A := by
  rw [S.law_map_eq_sum_fiber]
  calc ∑ a ∈ (univ : Finset (Fin T → ZMod M)) with gridBoxCode q a = c, S.law X a
      ≤ ∑ _a ∈ (univ : Finset (Fin T → ZMod M)) with gridBoxCode q _a = c, A :=
        sum_le_sum fun a _ => hpoint a
    _ = (((univ : Finset (Fin T → ZMod M)).filter fun a => gridBoxCode q a = c).card : ℝ) * A :=
        by rw [sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) ^ T * A := by
        apply mul_le_mul_of_nonneg_right _ hA
        exact_mod_cast card_gridBoxCode_fiber_le (M := M) hq c

/-- **Finite Fourier box bound for Proposition.** Compact frequency support and
coefficient bound `3/(8(2F)^T)` give each true box probability at most
`(11/8)s₀^{-T}`. The arithmetic phase estimates are explicit hypotheses.
-/
theorem gridBox_law_le_eleven_eighths_of_fourier (X : ι → Fin T → ZMod M)
    {q s₀ F : ℕ} (hq : 0 < q) (hs₀ : 0 < s₀) (hM : q * s₀ = M) (hF : 0 < F)
    (hzero : ∀ a, a ∉ gridFrequencyBox F T → S.gridVectorCharMean X a = 0)
    (hsmall : ∀ a ∈ gridFrequencyBox F T, a ≠ 0 →
      ‖S.gridVectorCharMean X a‖ ≤ 3 / (8 * ((2 * F : ℕ) : ℝ) ^ T))
    (c : Fin T → ℕ) :
    S.law (fun i => gridBoxCode q (X i)) c ≤ (11 / 8 : ℝ) / (s₀ : ℝ) ^ T := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs0 : (s₀ : ℝ) ≠ 0 := by exact_mod_cast hs₀.ne'
  calc S.law (fun i => gridBoxCode q (X i)) c
      ≤ (q : ℝ) ^ T * ((11 / 8 : ℝ) / (M : ℝ) ^ T) :=
        S.gridBox_law_le_of_atom_bound X hq (by positivity)
          (S.law_le_eleven_eighths_of_gridFourier X hF hzero hsmall) c
    _ = (11 / 8 : ℝ) / (s₀ : ℝ) ^ T := by
        rw [← hM, Nat.cast_mul, mul_pow]
        field_simp

end Sample

end LambertDigits.Averages
