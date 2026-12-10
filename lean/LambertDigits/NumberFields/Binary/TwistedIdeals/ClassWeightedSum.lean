import LambertDigits.NumberFields.Binary.TwistedIdeals.ClassNormFibers

/-! # Exact weighted class counting from the genuine cone fibres -/
noncomputable section
open Set Finset NumberField NumberField.mixedEmbedding Module
open NumberField.mixedEmbedding.fundamentalCone
open scoped Classical nonZeroDivisors
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]
variable (J : (Ideal (𝓞 K))⁰)

/-- The actual weighted ideal count in the inverse class of J. -/
def inverseClassWeightedSum (q : ℕ) (χ : ZMod q → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (inverseClassNormCount K J n : ℝ) * χ (n : ZMod q)

/-- At the matching norm cutoff, every true cone point has quotient norm in 1,...,N. -/
theorem idealQuotientNorm_mem_Icc (N : ℕ) {R : ℝ} (hR : 0 < R)
    (hcut : R ^ finrank ℚ K = (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) * N)
    (x : Fin (finrank ℚ K) → ℤ) (hx : x ∈ idealConePoints K J R) :
    idealQuotientNorm K J x ∈ Finset.Icc 1 N := by
  have he := (mem_idealConePoints_iff K J hR x).mp hx
  have hp := norm_pos_of_mem he.1
  rw [mixed_norm_integer] at hp
  have hn : 0 < idealIntegerNorm K J x := by exact_mod_cast hp
  have hb : (0 : ℝ) < Ideal.absNorm (J : Ideal (𝓞 K)) :=
    by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J
  have hq : 0 < idealQuotientNorm K J x := by
    rw [idealIntegerNorm_eq_mul_quotient] at hn
    exact Nat.pos_of_mul_pos_left hn
  have hu : idealQuotientNorm K J x ≤ N := by
    have hbnd : (idealIntegerNorm K J x : ℝ) ≤ R ^ finrank ℚ K := he.2
    rw [idealIntegerNorm_eq_mul_quotient, Nat.cast_mul, hcut] at hbnd
    exact_mod_cast (mul_le_mul_iff_of_pos_left hb).mp hbnd
  exact Finset.mem_Icc.mpr ⟨hq, hu⟩

/-- Each actual quotient-norm fibre has exactly torsionOrder times the ideal count. -/
theorem idealConePoints_filter_card (N : ℕ) {R : ℝ} (hR : 0 < R)
    (hcut : R ^ finrank ℚ K = (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) * N)
    (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    ((idealConePoints K J R).filter (fun x => idealQuotientNorm K J x = n)).card =
      inverseClassNormCount K J n * NumberField.Units.torsionOrder K := by
  have hbn : (Ideal.absNorm (J : Ideal (𝓞 K)) * n : ℝ) ≤ R ^ finrank ℚ K := by
    rw [hcut]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (by positivity)
  have he := conePointNorm_card K J R hR n hbn
  have htypes : Nat.card {x : Fin (finrank ℚ K) → ℤ // x ∈ idealConePoints K J R ∧ idealQuotientNorm K J x = n} =
      Nat.card ↥((idealConePoints K J R).filter (fun x => idealQuotientNorm K J x = n)) :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp only [Finset.mem_filter]))
  rw [htypes, Nat.card_eq_finsetCard] at he
  exact he

/-- The true cone sum is torsionOrder times the true weighted ideal-class sum. -/
theorem idealConeSum_eq_torsion_classSum (q : ℕ) (χ : ZMod q → ℝ) (N : ℕ)
    {R : ℝ} (hR : 0 < R)
    (hcut : R ^ finrank ℚ K = (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) * N) :
    idealConeSum K J q χ R = (NumberField.Units.torsionOrder K : ℝ) * inverseClassWeightedSum K J q χ N := by
  change (∑ x ∈ idealConePoints K J R, χ ((idealQuotientNorm K J x : ℕ) : ZMod q)) = _
  rw [← Finset.sum_fiberwise_of_maps_to' (idealQuotientNorm_mem_Icc K J N hR hcut)
    (fun n => χ (n : ZMod q))]
  simp only [Finset.sum_const, nsmul_eq_mul]
  unfold inverseClassWeightedSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [idealConePoints_filter_card K J N hR hcut n hn, Nat.cast_mul]
  ring

end LambertDigits.NumberFields.Binary.TwistedIdeals
