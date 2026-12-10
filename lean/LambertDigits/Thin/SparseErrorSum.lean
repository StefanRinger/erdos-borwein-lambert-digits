import LambertDigits.Thin.SparseError

/-!
# Exact endpoint error and a vanishing total bound
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin

/-- The paper's final exponent calculation: S(2X)/T ≤ C_S R^(-17/10). -/
theorem sparse_endpoint_count_le (S : Set ℕ) (C_S : ℝ)
    (hcount : ∀ t : ℝ, 1 ≤ t → (supportCount S t : ℝ) ≤ C_S * t ^ ((1 : ℝ) / 10))
    {b M P : ℕ} (hb : 1 ≤ b) (hM : 1 ≤ M) (hP : 1 ≤ P) :
    (supportCount S (2 * (sparseUpperPosition b M P : ℝ)) : ℝ) /
      sparseSampleLength b M P ≤ C_S * (sparseScale b M P : ℝ) ^ (-(17 : ℝ) / 10) := by
  let R := sparseScale b M P
  let X := sparseUpperPosition b M P
  let T := sparseSampleLength b M P
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) (sparseScale_ge hb hM hP).1
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hX : (1 : ℝ) ≤ 2 * (X : ℝ) := by
    have hx : (2 : ℝ) ≤ X := by exact_mod_cast (sparseUpperPosition_ge hb hM hP).1
    linarith
  have hRX : 2 * (X : ℝ) = (R : ℝ) ^ 3 := by
    exact_mod_cast twice_sparseUpperPosition b M P
  have hT : (T : ℝ) = (R : ℝ) ^ 2 := by simp only [T, R, sparseSampleLength, Nat.cast_pow]
  have heq : ((R : ℝ) ^ 3) ^ ((1 : ℝ) / 10) / (R : ℝ) ^ 2 =
      (R : ℝ) ^ (-(17 : ℝ) / 10) := by
    rw [← Real.rpow_natCast (R : ℝ) 3, ← Real.rpow_mul hR0.le,
      ← Real.rpow_natCast (R : ℝ) 2, ← Real.rpow_sub hR0]
    congr 1
    norm_num
  have hh := div_le_div_of_nonneg_right (hcount _ hX) (Nat.cast_nonneg T : (0 : ℝ) ≤ T)
  change (supportCount S (2 * (X : ℝ)) : ℝ) / T ≤ _
  calc
    _ ≤ (C_S * (2 * (X : ℝ)) ^ ((1 : ℝ) / 10)) / T := hh
    _ = C_S * (R : ℝ) ^ (-(17 : ℝ) / 10) := by
      rw [hRX, hT, mul_div_assoc, heq]
    _ = _ := rfl

/-- The fully concrete upper bound after summation in the paper. -/
def sparseErrorMajorant (B q : ℕ) (c : ℕ → ℤ) (C_S : ℝ) (K : ℕ) : ℝ :=
  let b := residualMinimum c K
  let z := sparseSmallPrimeCutoff b
  let L := residualWindowLength B q c K
  let R := residualScale c K
  2 * dyadicConstant * C_S * ((L : ℝ) * (b : ℝ) ^ (-(9 : ℝ) / 10) *
      (Real.logb 2 (4 * (b : ℝ))) ^ 2) +
    2 * dyadicConstant * C_S * ((b.divisors.card : ℝ) * (b : ℝ) ^ ((1 : ℝ) / 10) *
      (z : ℝ) ^ (-(9 : ℝ) / 10) * (Real.logb 2 (4 * (b : ℝ) * z)) ^ 2) +
    C_S * ((2 * (L : ℝ) + 2) * (R : ℝ) ^ (-(17 : ℝ) / 10))

theorem sparseErrorMajorant_tendsto_zero {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    {c : ℕ → ℤ} (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    (hS : HasSparseSupport {a : ℕ | c a ≠ 0}) (C_S : ℝ) :
    Tendsto (sparseErrorMajorant B q c C_S) atTop (𝓝 0) := by
  have h₁ := (sparse_main_error_tendsto_zero hB q hinf hS).const_mul (2 * dyadicConstant * C_S)
  have h₂ := (sparse_quotient_error_tendsto_zero hinf).const_mul (2 * dyadicConstant * C_S)
  have h₃ := (sparse_endpoint_error_tendsto_zero hB q hinf).const_mul C_S
  change Tendsto (fun K : ℕ => sparseErrorMajorant B q c C_S K) atTop (𝓝 0)
  simpa only [sparseErrorMajorant, mul_zero, add_zero] using (h₁.add h₂).add h₃

theorem eventually_sparseErrorMajorant_lt_one {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    {c : ℕ → ℤ} (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    (hS : HasSparseSupport {a : ℕ | c a ≠ 0}) (C_S : ℝ) :
    ∀ᶠ K : ℕ in atTop, sparseErrorMajorant B q c C_S K < 1 :=
  (sparseErrorMajorant_tendsto_zero hB q hinf hS C_S).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))

end LambertDigits.Thin
