import LambertDigits.Normality.Divergence.GeometricTail

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.Resonant
open scoped Classical BigOperators Topology

namespace LambertDigits.Normality.Divergence

/-- Paper: transfer:geometric-tails (Lemma A.8), fractional subadditivity
    for an actual summable nonnegative infinite tail. -/
theorem natTail_rpow_le {f : ℕ → ℝ} {η : ℝ}
    (h0 : ∀ j, 0 ≤ f j) (hη : 0 < η) (hη1 : η ≤ 1)
    (hfp : Summable (fun j => (f j) ^ η)) (L : ℕ) :
    (natTail f L) ^ η ≤ natTail (fun j => (f j) ^ η) L := by
  have hf := summable_of_summable_fractional f h0 hη hη1 hfp
  have hfrac : Summable (fun j => (if L ≤ j then f j else 0) ^ η) := by
    simpa only [apply_ite (fun x : ℝ => x ^ η), Real.zero_rpow hη.ne'] using
      summable_natTail_terms hfp L
  have hh := tsum_rpow_le_of_summable
    (fun j => if L ≤ j then f j else 0)
    (fun j => by split_ifs; exact h0 j; exact le_rfl) hη hη1
    (summable_natTail_terms hf L) hfrac
  simpa only [natTail, apply_ite (fun x : ℝ => x ^ η),
    Real.zero_rpow hη.ne'] using hh

/-- Paper: transfer:geometric-tails (Lemma A.8), finite-source Fubini
    with the fractional power taken before averaging. -/
theorem weighted_natTail_rpow_le {Ω : Type*} (s : Finset Ω)
    (w : Ω → ℝ) (hw : ∀ ω ∈ s, 0 ≤ w ω) (f : Ω → ℕ → ℝ)
    {η : ℝ} (h0 : ∀ ω ∈ s, ∀ j, 0 ≤ f ω j)
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hfp : ∀ ω ∈ s, Summable (fun j => (f ω j) ^ η)) (L : ℕ) :
    (∑ ω ∈ s, w ω * (natTail (f ω) L) ^ η) ≤
      natTail (fun j => ∑ ω ∈ s, w ω * (f ω j) ^ η) L := by
  calc
    _ ≤ ∑ ω ∈ s, w ω * natTail (fun j => (f ω j) ^ η) L :=
      sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left
        (natTail_rpow_le (h0 ω hω) hη hη1 (hfp ω hω) L) (hw ω hω))
    _ = ∑ ω ∈ s, ∑' j : ℕ, w ω * (if L ≤ j then (f ω j) ^ η else 0) := by
      apply sum_congr rfl
      intro ω _
      exact (tsum_mul_left).symm
    _ = ∑' j : ℕ, ∑ ω ∈ s, w ω * (if L ≤ j then (f ω j) ^ η else 0) := by
      apply (Summable.tsum_finsetSum _).symm
      intro ω hω
      exact (summable_natTail_terms (hfp ω hω) L).mul_left (w ω)
    _ = _ := by
      apply tsum_congr
      intro j
      by_cases hj : L ≤ j <;> simp [hj]

/-- Paper: transfer:geometric-tails (Lemma A.8), a linear fractional
    coefficient bound supplies actual summability at every shift. -/
theorem summable_fractional_shifted_linear {β η C : ℝ}
    (hβ : 1 < β) (hη : 0 < η) {u : ℕ → ℤ}
    (hbound : ∀ n : ℕ, 0 < n → |(u n : ℝ)| ^ η ≤ C * (n : ℝ))
    (m : ℕ) :
    Summable (fun j : ℕ => (|(u (m + j + 1) : ℝ)| / β ^ (j + 1)) ^ η) := by
  have hβ0 : 0 < β := by linarith
  have hγ : 1 < β ^ η := Real.one_lt_rpow hβ hη
  have hγ0 : 0 < β ^ η := Real.rpow_pos_of_pos hβ0 _
  have hr : ‖(β ^ η)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγ0)]
    exact inv_lt_one_of_one_lt₀ hγ
  have hs := ((summable_nat_add_iff (m + 1)).mpr
    ((hasSum_coe_mul_geometric_of_norm_lt_one hr).summable.mul_left C)).mul_right
      ((β ^ η) ^ m)
  refine hs.of_norm_bounded (fun j => ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (by positivity)) _),
    div_nat_pow_rpow (abs_nonneg _) hβ0.le]
  calc
    _ ≤ (C * (m + j + 1 : ℕ)) / (β ^ η) ^ (j + 1) :=
      div_le_div_of_nonneg_right (hbound _ (by omega)) (pow_nonneg hγ0.le _)
    _ = _ := by
      rw [show j + (m + 1) = m + j + 1 by omega, inv_pow,
        show m + j + 1 = m + (j + 1) by omega, pow_add (β ^ η) m (j + 1)]
      field_simp [hγ0.ne']

/-- Auxiliary lemma for Paper: transfer:geometric-tails (Lemma A.8),
    cancellation of the exact outer geometric scale. -/
theorem amplified_near_geometric_le {β A : ℝ} (hβ : 1 < β) (hA : 0 ≤ A)
    {k ell : ℕ} (hk : k ≤ ell) (H : ℕ) :
    β ^ k * (A * β⁻¹ * ((β⁻¹) ^ (ell + H) / (1 - β⁻¹))) ≤
      A * (β⁻¹) ^ (H + 1) / (1 - β⁻¹) := by
  have hβ0 : 0 < β := by linarith
  have hr1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hgeom : β ^ k * (β⁻¹) ^ (ell + H + 1) ≤ (β⁻¹) ^ (H + 1) := by
    calc
      _ ≤ β ^ ell * (β⁻¹) ^ (ell + H + 1) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hβ.le hk) (by positivity)
      _ = _ := by
        rw [show ell + H + 1 = ell + (H + 1) by omega, pow_add, ← mul_assoc,
          inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hβ0.ne'), one_mul]
  calc
    _ = A * (β ^ k * (β⁻¹) ^ (ell + H + 1)) / (1 - β⁻¹) := by
      rw [pow_succ]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgeom hA) (by linarith)

/-- Paper: transfer:geometric-tails (Lemma A.8), the only far-field
    error is a fixed summable linear-geometric tail. -/
theorem amplified_near_far_linear_tail_le {G : ℕ → ℝ} {β A C : ℝ}
    (hβ : 1 < β) (hA : 0 ≤ A) (hC : 0 ≤ C) (hG : Summable G)
    {K ell k : ℕ} (hk : k ≤ ell) (hK : 2 * ell ≤ K) (H : ℕ)
    (hnear : ∀ j : ℕ, j < K → G j ≤ A * (β⁻¹) ^ (j + 1))
    (hfar : ∀ j : ℕ, K ≤ j →
      G j ≤ C * ((j : ℝ) + 1) * (β⁻¹) ^ (j + 1)) :
    β ^ k * natTail G (ell + H) ≤
      A * (β⁻¹) ^ (H + 1) / (1 - β⁻¹) +
      (C * β⁻¹) * natTail
        (fun j : ℕ => ((j : ℝ) + 1) * (Real.sqrt (β⁻¹)) ^ j) K := by
  have hβ0 : 0 < β := by linarith
  have hr0 : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hr1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hrnorm : ‖β⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have htail := natTail_near_far_le hG
    ((summable_linear_geometric hrnorm).mul_left (C * β⁻¹)) hrnorm hr0.le
    (mul_nonneg hA hr0.le) (fun j => by positivity)
    (fun j hj => by simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hnear j hj)
    (fun j hj => by simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hfar j hj)
    (L := ell + H)
  rw [natTail_mul_left] at htail
  calc
    _ ≤ β ^ k * ((A * β⁻¹) * ((β⁻¹) ^ (ell + H) / (1 - β⁻¹)) +
        (C * β⁻¹) * natTail (fun j : ℕ => ((j : ℝ) + 1) * (β⁻¹) ^ j) K) :=
      mul_le_mul_of_nonneg_left htail (pow_nonneg hβ0.le _)
    _ = β ^ k * ((A * β⁻¹) * ((β⁻¹) ^ (ell + H) / (1 - β⁻¹))) +
        (C * β⁻¹) * (β ^ k * natTail
          (fun j : ℕ => ((j : ℝ) + 1) * (β⁻¹) ^ j) K) := by ring
    _ ≤ _ := add_le_add (amplified_near_geometric_le hβ hA hk H)
      (mul_le_mul_of_nonneg_left (by
        simpa only [inv_inv] using amplified_linear_tail_le hr0 hr1
          ((Nat.mul_le_mul_left 2 hk).trans hK)) (by positivity))

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.natTail_rpow_le
#print axioms LambertDigits.Normality.Divergence.natTail_rpow_le
#check LambertDigits.Normality.Divergence.weighted_natTail_rpow_le
#print axioms LambertDigits.Normality.Divergence.weighted_natTail_rpow_le
#check LambertDigits.Normality.Divergence.summable_fractional_shifted_linear
#print axioms LambertDigits.Normality.Divergence.summable_fractional_shifted_linear
#check LambertDigits.Normality.Divergence.amplified_near_geometric_le
#print axioms LambertDigits.Normality.Divergence.amplified_near_geometric_le
#check LambertDigits.Normality.Divergence.amplified_near_far_linear_tail_le
#print axioms LambertDigits.Normality.Divergence.amplified_near_far_linear_tail_le
