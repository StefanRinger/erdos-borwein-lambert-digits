import LambertDigits.Normality.Divergence.FractionalTail

noncomputable section
open Finset Filter LambertDigits.Digits.Foundation.Resonant
open scoped Classical BigOperators Topology

namespace LambertDigits.Normality.Divergence

/-- Paper: transfer:geometric-tails (Lemma A.8), the literal absolute
    forward tail retaining its outer scale and word buffer. -/
def scaledForwardTail (u : ℕ → ℤ) (β : ℝ) (m r H : ℕ) : ℝ :=
  β ^ r * natTail
    (fun j : ℕ => |(u (m + j + 1) : ℝ)| / β ^ (j + 1)) (r + H)

/-- Paper: transfer:geometric-tails (Lemma A.8), the fixed far-field
    kernel for the linear fractional growth bound. -/
def fractionalForwardError (β η C : ℝ) (K : ℕ) : ℝ :=
  (2 * C * (β ^ η)⁻¹) * natTail
    (fun j : ℕ => ((j : ℝ) + 1) * (Real.sqrt ((β ^ η)⁻¹)) ^ j) K

/-- Paper: transfer:geometric-tails (Lemma A.8), nonnegativity of the
    exact absolute forward tail. -/
theorem scaledForwardTail_nonneg (u : ℕ → ℤ) {β : ℝ}
    (hβ : 0 ≤ β) (m r H : ℕ) :
    0 ≤ scaledForwardTail u β m r H := by
  exact mul_nonneg (pow_nonneg hβ _) (natTail_nonneg
    (fun j => div_nonneg (abs_nonneg _) (pow_nonneg hβ _)) _)

/-- Paper: transfer:geometric-tails (Lemma A.8), the explicit far-field
    error tends to zero independently of the source distribution. -/
theorem fractionalForwardError_tendsto_zero {β η : ℝ}
    (hβ : 1 < β) (hη : 0 < η) (C : ℝ) :
    Tendsto (fractionalForwardError β η C) atTop (𝓝 0) := by
  have hβ0 : 0 < β := by linarith
  have hγ : 1 < β ^ η := Real.one_lt_rpow hβ hη
  have hr0 : 0 < (β ^ η)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hβ0 _)
  have hr1 : (β ^ η)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
  have hqnorm : ‖Real.sqrt ((β ^ η)⁻¹)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_lt_sqrt hr0.le hr1
  change Tendsto (fun K => (2 * C * (β ^ η)⁻¹) * natTail
    (fun j : ℕ => ((j : ℝ) + 1) * (Real.sqrt ((β ^ η)⁻¹)) ^ j) K)
    atTop (𝓝 0)
  simpa only [mul_zero] using
    (natTail_tendsto_zero (summable_linear_geometric hqnorm)).const_mul
      (2 * C * (β ^ η)⁻¹)

/-- Paper: transfer:geometric-tails (Lemma A.8), actual weighted
    fractional tail with a source moment and a vanishing far-field error. -/
theorem weighted_scaledForwardTail_moment_le {Ω : Type*}
    (s : Finset Ω) (w : Ω → ℝ)
    (hw : ∀ ω ∈ s, 0 ≤ w ω) (hwsum : (∑ ω ∈ s, w ω) ≤ 1)
    {β η C A : ℝ} (hβ : 1 < β) (hη : 0 < η) (hη1 : η ≤ 1)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (u : ℕ → ℤ)
    (hbound : ∀ n : ℕ, 0 < n → |(u n : ℝ)| ^ η ≤ C * (n : ℝ))
    (m : Ω → ℕ) {K r : ℕ} (hm : ∀ ω ∈ s, m ω ≤ K)
    (hmoment : ∀ j : ℕ, j < K →
      (∑ ω ∈ s, w ω * |(u (m ω + j + 1) : ℝ)| ^ η) ≤ A)
    (hrK : 2 * r ≤ K) (H : ℕ) :
    (∑ ω ∈ s, w ω * (scaledForwardTail u β (m ω) r H) ^ η) ≤
      A * ((β ^ η)⁻¹) ^ (H + 1) / (1 - (β ^ η)⁻¹) +
        fractionalForwardError β η C K := by
  have hβ0 : 0 < β := by linarith
  have hγ : 1 < β ^ η := Real.one_lt_rpow hβ hη
  have hγ0 : 0 < β ^ η := Real.rpow_pos_of_pos hβ0 _
  let F : Ω → ℕ → ℝ := fun ω j => |(u (m ω + j + 1) : ℝ)| / β ^ (j + 1)
  let G : ℕ → ℝ := fun j => ∑ ω ∈ s, w ω * (F ω j) ^ η
  have hF0 (ω : Ω) (j : ℕ) : 0 ≤ F ω j := by
    exact div_nonneg (abs_nonneg _) (pow_nonneg hβ0.le _)
  have hFp (ω : Ω) : Summable (fun j => (F ω j) ^ η) :=
    summable_fractional_shifted_linear hβ hη hbound (m ω)
  have hG : Summable G := by
    apply summable_sum
    intro ω _
    exact (hFp ω).mul_left (w ω)
  have hGform (j : ℕ) : G j =
      (∑ ω ∈ s, w ω * |(u (m ω + j + 1) : ℝ)| ^ η) *
        ((β ^ η)⁻¹) ^ (j + 1) := by
    unfold G
    rw [sum_mul]
    apply sum_congr rfl
    intro ω _
    dsimp [F]
    rw [div_nat_pow_rpow (abs_nonneg _) hβ0.le,
      div_eq_mul_inv, inv_pow]
    ring
  have hnear (j : ℕ) (hj : j < K) :
      G j ≤ A * ((β ^ η)⁻¹) ^ (j + 1) := by
    rw [hGform]
    exact mul_le_mul_of_nonneg_right (hmoment j hj) (by positivity)
  have hfar (j : ℕ) (hj : K ≤ j) :
      G j ≤ (2 * C) * ((j : ℝ) + 1) * ((β ^ η)⁻¹) ^ (j + 1) := by
    have hMj : (∑ ω ∈ s, w ω * |(u (m ω + j + 1) : ℝ)| ^ η) ≤
        2 * C * ((j : ℝ) + 1) := by
      calc
        _ ≤ ∑ ω ∈ s, w ω * (2 * C * ((j : ℝ) + 1)) := by
          apply sum_le_sum
          intro ω hω
          apply mul_le_mul_of_nonneg_left _ (hw ω hω)
          calc
            _ ≤ C * (m ω + j + 1 : ℕ) := hbound _ (by omega)
            _ ≤ C * (2 * ((j : ℝ) + 1)) := by
              apply mul_le_mul_of_nonneg_left _ hC
              have hmj : (m ω : ℝ) ≤ j := by exact_mod_cast (hm ω hω).trans hj
              push_cast
              linarith
            _ = _ := by ring
        _ = (∑ ω ∈ s, w ω) * (2 * C * ((j : ℝ) + 1)) := (sum_mul _ _ _).symm
        _ ≤ 1 * (2 * C * ((j : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hwsum (by positivity)
        _ = _ := one_mul _
    rw [hGform]
    exact mul_le_mul_of_nonneg_right hMj (by positivity)
  have habs := weighted_natTail_rpow_le s w hw F (fun ω _ => hF0 ω)
    hη hη1 (fun ω _ => hFp ω) (r + H)
  have hstart : (∑ ω ∈ s, w ω * (scaledForwardTail u β (m ω) r H) ^ η) ≤
      (β ^ η) ^ r * natTail G (r + H) := by
    calc
      _ = (β ^ η) ^ r * ∑ ω ∈ s, w ω * (natTail (F ω) (r + H)) ^ η := by
        rw [mul_sum]
        apply sum_congr rfl
        intro ω _
        unfold scaledForwardTail
        rw [Real.mul_rpow (pow_nonneg hβ0.le _)
          (natTail_nonneg (hF0 ω) (r + H))]
        rw [← Real.rpow_natCast_mul hβ0.le r η, mul_comm (r : ℝ) η,
          Real.rpow_mul_natCast hβ0.le η r]
        dsimp [F]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left habs (pow_nonneg hγ0.le _)
  exact hstart.trans (amplified_near_far_linear_tail_le hγ hA
    (mul_nonneg (by norm_num) hC) hG (le_refl r) hrK H hnear hfar)

/-- Auxiliary lemma for Paper: lem:tail (Lemma F.5): absolute value
    of the actual signed summable tail. -/
theorem abs_natTail_le {f : ℕ → ℝ} (hf : Summable f) (L : ℕ) :
    |natTail f L| ≤ natTail (fun j => |f j|) L := by
  have h := norm_tsum_le_tsum_norm (summable_natTail_terms hf L).norm
  simpa only [natTail, Real.norm_eq_abs, apply_ite abs, abs_zero] using h

/-- Paper: lem:tail (Lemma F.5), the good-tail event implies the
    strict signed remainder bound at the retained word length. -/
theorem signedForwardTail_lt_wordScale {β η C : ℝ}
    (hβ : 1 < β) (hη : 0 < η) (hη1 : η ≤ 1) (u : ℕ → ℤ)
    (hbound : ∀ n : ℕ, 0 < n → |(u n : ℝ)| ^ η ≤ C * (n : ℝ))
    (m ell H : ℕ)
    (hgood : scaledForwardTail u β m (ell + H) 0 < β ^ H) :
    |natTail (fun j : ℕ => (u (m + j + 1) : ℝ) / β ^ (j + 1))
      (ell + H)| < (β ^ ell)⁻¹ := by
  have hβ0 : 0 < β := by linarith
  let F : ℕ → ℝ := fun j => |(u (m + j + 1) : ℝ)| / β ^ (j + 1)
  have hF0 : ∀ j, 0 ≤ F j :=
    fun j => div_nonneg (abs_nonneg _) (pow_nonneg hβ0.le _)
  have hFp : Summable (fun j => (F j) ^ η) :=
    summable_fractional_shifted_linear hβ hη hbound m
  have hF := summable_of_summable_fractional F hF0 hη hη1 hFp
  have hs : Summable (fun j : ℕ => (u (m + j + 1) : ℝ) / β ^ (j + 1)) := by
    apply summable_norm_iff.mp
    simpa only [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hβ0 _)] using hF
  have habs : |natTail (fun j : ℕ => (u (m + j + 1) : ℝ) / β ^ (j + 1))
      (ell + H)| ≤ natTail F (ell + H) := by
    simpa only [abs_div, abs_of_pos (pow_pos hβ0 _)] using abs_natTail_le hs (ell + H)
  apply habs.trans_lt
  apply (mul_lt_mul_iff_right₀ (pow_pos hβ0 (ell + H))).mp
  calc
    β ^ (ell + H) * natTail F (ell + H) < β ^ H := by
      simpa only [scaledForwardTail, Nat.add_zero] using hgood
    _ = β ^ (ell + H) * (β ^ ell)⁻¹ := by
      rw [pow_add]
      field_simp

end LambertDigits.Normality.Divergence

#check LambertDigits.Normality.Divergence.scaledForwardTail
#print axioms LambertDigits.Normality.Divergence.scaledForwardTail
#check LambertDigits.Normality.Divergence.fractionalForwardError
#print axioms LambertDigits.Normality.Divergence.fractionalForwardError
#check LambertDigits.Normality.Divergence.scaledForwardTail_nonneg
#print axioms LambertDigits.Normality.Divergence.scaledForwardTail_nonneg
#check LambertDigits.Normality.Divergence.fractionalForwardError_tendsto_zero
#print axioms LambertDigits.Normality.Divergence.fractionalForwardError_tendsto_zero
#check LambertDigits.Normality.Divergence.weighted_scaledForwardTail_moment_le
#print axioms LambertDigits.Normality.Divergence.weighted_scaledForwardTail_moment_le

#check LambertDigits.Normality.Divergence.abs_natTail_le
#print axioms LambertDigits.Normality.Divergence.abs_natTail_le
#check LambertDigits.Normality.Divergence.signedForwardTail_lt_wordScale
#print axioms LambertDigits.Normality.Divergence.signedForwardTail_lt_wordScale
