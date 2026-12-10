import LambertDigits.NumberFields.Binary.TwistedIdeals.IdealSectorEstimate

/-! # Exact arithmetic interpretation of the actual sector lattice sums -/
noncomputable section
open Set Finset NumberField NumberField.mixedEmbedding Module MeasureTheory
open NumberField.mixedEmbedding.fundamentalCone
open scoped Classical NNReal Pointwise nonZeroDivisors
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]

/-- The positive mixed norm of a genuine algebraic integer is its integer norm magnitude. -/
theorem mixed_norm_integer (x : 𝓞 K) :
    mixedEmbedding.norm (mixedEmbedding K (x : K)) = ((Algebra.norm ℤ x).natAbs : ℝ) := by
  rw [norm_eq_norm, ← Algebra.coe_norm_int x]
  simp [Nat.cast_natAbs]

/-- The actual integer norm has the constant sign of its real sector. -/
theorem integer_norm_natAbs_eq_sector (s : ConeSigns K) (x : 𝓞 K)
    (hx : mixedEmbedding K (x : K) ∈ coneSignRegion K s) :
    ((Algebra.norm ℤ x).natAbs : ℤ) = coneNormSign K s * Algebra.norm ℤ x := by
  have he := signedMixedNorm_sector K s hx
  rw [signedMixedNorm_integer, mixed_norm_integer] at he
  have hs : (coneNormSign K s : ℝ) * (coneNormSign K s : ℝ) = 1 := by
    exact_mod_cast coneNormSign_sq K s
  have hcast : ((Algebra.norm ℤ x).natAbs : ℝ) =
      (coneNormSign K s : ℝ) * (Algebra.norm ℤ x : ℝ) := by
    rw [he, ← mul_assoc, hs, one_mul]
  apply Int.cast_injective (α := ℝ)
  simpa only [Int.cast_natCast, Int.cast_mul] using hcast

/-- Positive dilations preserve each literal real sign orthant. -/
theorem coneSignRegion_smul_iff (s : ConeSigns K) {R : ℝ} (hR : 0 < R) (x : mixedSpace K) :
    R • x ∈ coneSignRegion K s ↔ x ∈ coneSignRegion K s := by
  change (∀ w, if s w then R * x.1 w < 0 else 0 < R * x.1 w) ↔ _
  unfold coneSignRegion
  simp only [Set.mem_setOf_eq]
  apply forall_congr'
  intro w
  cases s w
  · simpa only [Bool.false_eq_true, ↓reduceIte, mul_zero] using
      (mul_lt_mul_iff_of_pos_left hR : R * 0 < R * x.1 w ↔ 0 < x.1 w)
  · simpa only [↓reduceIte, mul_zero] using
      (mul_lt_mul_iff_of_pos_left hR : R * x.1 w < R * 0 ↔ x.1 w < 0)

/-- The literal dilation of normLeOne is exactly the expected norm cutoff. -/
theorem mem_smul_normLeOne_iff {R : ℝ} (hR : 0 < R) (x : mixedSpace K) :
    x ∈ R • normLeOne K ↔ x ∈ fundamentalCone K ∧ mixedEmbedding.norm x ≤ R ^ finrank ℚ K := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨smul_mem_of_mem hy.1 hR.ne', ?_⟩
    rw [mixedEmbedding.norm_smul, abs_of_pos hR]
    exact mul_le_of_le_one_right (pow_nonneg hR.le _) hy.2
  · intro hx
    refine ⟨R⁻¹ • x, ⟨smul_mem_of_mem hx.1 (inv_ne_zero hR.ne'), ?_⟩, ?_⟩
    · change mixedEmbedding.norm (R⁻¹ • x) ≤ 1
      rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr hR), inv_pow]
      exact (inv_mul_le_iff₀ (pow_pos hR _)).mpr (by simpa using hx.2)
    · exact smul_inv_smul₀ hR.ne' x

/-- The exact sector cutoff under positive dilation. -/
theorem mem_smul_coneSector_iff (s : ConeSigns K) {R : ℝ} (hR : 0 < R) (x : mixedSpace K) :
    x ∈ R • coneSector K s ↔
      x ∈ fundamentalCone K ∧ x ∈ coneSignRegion K s ∧ mixedEmbedding.norm x ≤ R ^ finrank ℚ K := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have he := (mem_smul_normLeOne_iff K hR (R • y)).mp ⟨y, hy.1, rfl⟩
    exact ⟨he.1, (coneSignRegion_smul_iff K s hR y).mpr hy.2, he.2⟩
  · intro hx
    obtain ⟨y, hy, he⟩ := (mem_smul_normLeOne_iff K hR x).mpr ⟨hx.1, hx.2.2⟩
    change R • y = x at he
    refine ⟨y, ⟨hy, ?_⟩, he⟩
    exact (coneSignRegion_smul_iff K s hR y).mp (by rw [he]; exact hx.2.1)

/-- A linear coordinate equivalence commutes with the literal dilation preimage. -/
theorem mem_smul_linear_preimage_iff {d : ℕ} (e : (Fin d → ℝ) ≃L[ℝ] mixedSpace K)
    (D : Set (mixedSpace K)) (R : ℝ) (x : Fin d → ℝ) :
    x ∈ R • (e ⁻¹' D) ↔ e x ∈ R • D := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e y, hy, (e.map_smul R y).symm⟩
  · rintro ⟨y, hy, he⟩
    refine ⟨e.symm y, by simpa using hy, ?_⟩
    apply e.injective
    simpa using he

variable (J : (Ideal (𝓞 K))⁰)

/-- Membership of the actual finite integer-point set has its literal arithmetic meaning. -/
theorem mem_idealSectorPoints_iff (s : ConeSigns K) {R : ℝ} (hR : 0 < R)
    (x : Fin (finrank ℚ K) → ℤ) :
    x ∈ integerPoints (R • idealSectorRegion K J s) ((idealSectorRegion_bounded K J s).smul₀ R) ↔
      mixedEmbedding K (idealIntegerMap K J x : K) ∈ fundamentalCone K ∧
      mixedEmbedding K (idealIntegerMap K J x : K) ∈ coneSignRegion K s ∧
      ((Algebra.norm ℤ (idealIntegerMap K J x)).natAbs : ℝ) ≤ R ^ finrank ℚ K := by
  rw [mem_integerPoints]
  change (fun i => (x i : ℝ)) ∈ R • ((idealRealCoordinates K J) ⁻¹' coneSector K s) ↔ _
  rw [mem_smul_linear_preimage_iff, idealRealCoordinates_intCast,
    mem_smul_coneSector_iff K s hR, mixed_norm_integer]

/-- On the actual sector, the periodic weight is exactly the desired absolute-norm weight. -/
theorem idealSectorWeight_eq_norm_weight (s : ConeSigns K) (q : ℕ) (χ : ZMod q → ℝ)
    (x : Fin (finrank ℚ K) → ℤ)
    (hx : mixedEmbedding K (idealIntegerMap K J x : K) ∈ coneSignRegion K s) :
    idealSectorWeight K J s q χ x =
      χ (((Algebra.norm ℤ (idealIntegerMap K J x)).natAbs / Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ZMod q) := by
  let b := Ideal.absNorm (J : Ideal (𝓞 K))
  have hb : (b : ℤ) ≠ 0 := by exact_mod_cast Ideal.absNorm_ne_zero_of_nonZeroDivisors J
  have he := integer_norm_natAbs_eq_sector K s (idealIntegerMap K J x) hx
  obtain ⟨t, ht⟩ := idealIntegerMap_norm_dvd K J x
  have hquot : (((Algebra.norm ℤ (idealIntegerMap K J x)).natAbs / b : ℕ) : ℤ) =
      coneNormSign K s * (Algebra.norm ℤ (idealIntegerMap K J x) / (b : ℤ)) := by
    rw [Int.natCast_ediv, he, ht]
    change (coneNormSign K s * ((b : ℤ) * t)) / b = coneNormSign K s * ((b : ℤ) * t / b)
    rw [mul_left_comm, Int.mul_ediv_cancel_left _ hb, Int.mul_ediv_cancel_left _ hb]
  unfold idealSectorWeight
  apply congr_arg χ
  have hh := congr_arg (fun z : ℤ => (z : ZMod q)) hquot.symm
  simpa only [Int.cast_mul, Int.cast_natCast, b] using hh

end LambertDigits.NumberFields.Binary.TwistedIdeals
