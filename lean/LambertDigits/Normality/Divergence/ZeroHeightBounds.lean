import LambertDigits.Normality.Divergence.ZeroResidueCoefficients
import LambertDigits.Normality.Divergence.Growth

/-! # Actual residue data for the divergence class -/

noncomputable section
open Filter Finset LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
namespace MStarDataDiv

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem one_le_growthConstant {a : ℕ} (d : MStarDataDiv a) : 1 ≤ d.growthConstant := by
  exact Finset.one_le_prod₀ (fun p hp => d.one_le_C p hp)

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
def restExponent {a : ℕ} (d : MStarDataDiv a) (m : ℕ) : ℕ :=
  (∑ p ∈ d.S₀, m.factorization p) +
    ∑ p ∈ (m.factorization.support \ d.S₀).filter
      (fun p => 2 ≤ m.factorization p), m.factorization p

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
def cappedRestExponent {a : ℕ} (d : MStarDataDiv a) (w b : ℕ) : ℕ :=
  (∑ p ∈ d.S₀, cappedValuation p (supportExponent w p) b) +
    ∑ p ∈ (w.primesLE \ d.S₀).filter
      (fun p => 2 ≤ cappedValuation p (supportExponent w p) b),
        cappedValuation p (supportExponent w p) b

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem localProduct_growth {a : ℕ} (d : MStarDataDiv a) (v : ℕ → ℕ)
    (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime ∧ p ∉ d.S₀) :
    |(((∏ p ∈ d.S₀, d.H p (v p)) * ∏ p ∈ F, (d.G p (v p) : ℤ) : ℤ) : ℝ)| ≤
      d.growthConstant * d.K ^ ((∑ p ∈ d.S₀, v p) + ∑ p ∈ F, v p) := by
  have hK : 0 ≤ d.K := (by norm_num : (0 : ℝ) ≤ 2).trans d.two_le_K
  have hH : (∏ p ∈ d.S₀, |(d.H p (v p) : ℝ)|) ≤
      d.growthConstant * d.K ^ (∑ p ∈ d.S₀, v p) := by
    calc
      _ ≤ ∏ p ∈ d.S₀, d.C p * d.K ^ v p := by
        apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro p hp
        exact d.H_growth p hp _
      _ = _ := by simp only [growthConstant, prod_mul_distrib, prod_pow_eq_pow_sum]
  have hG : (∏ p ∈ F, (d.G p (v p) : ℝ)) ≤ d.K ^ (∑ p ∈ F, v p) := by
    calc
      _ ≤ ∏ p ∈ F, d.K ^ v p := by
        apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        intro p hp
        exact d.G_growth p (hF p hp).1 (hF p hp).2 _
      _ = _ := prod_pow_eq_pow_sum _ _ _
  have heq :
      |(((∏ p ∈ d.S₀, d.H p (v p)) * ∏ p ∈ F, (d.G p (v p) : ℤ) : ℤ) : ℝ)| =
        (∏ p ∈ d.S₀, |(d.H p (v p) : ℝ)|) * ∏ p ∈ F, (d.G p (v p) : ℝ) := by
    simp [abs_mul, Finset.abs_prod]
  rw [heq]
  calc
    _ ≤ (d.growthConstant * d.K ^ (∑ p ∈ d.S₀, v p)) * d.K ^ (∑ p ∈ F, v p) :=
      mul_le_mul hH hG (prod_nonneg (fun _ _ => Nat.cast_nonneg _))
        (mul_nonneg d.growthConstant_pos.le (pow_nonneg hK _))
    _ = _ := by rw [mul_assoc, ← pow_add]

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem coefficientUnit_growth {a : ℕ} (d : MStarDataDiv a) (m : ℕ) :
    |(d.coefficientUnit m : ℝ)| ≤ d.growthConstant * d.K ^ d.restExponent m := by
  apply localProduct_growth d (m.factorization) _
  intro p hp
  have hp' := mem_sdiff.mp (mem_filter.mp hp).1
  refine ⟨?_, hp'.2⟩
  apply Nat.prime_of_mem_primeFactors
  simpa only [Nat.support_factorization] using hp'.1

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem residueUnit_growth {a : ℕ} (d : MStarDataDiv a) (w b : ℕ) :
    |(d.residueUnit w b : ℝ)| ≤ d.growthConstant * d.K ^ d.cappedRestExponent w b := by
  apply localProduct_growth d (fun p => cappedValuation p (supportExponent w p) b) _
  intro p hp
  have hp' := mem_sdiff.mp (mem_filter.mp hp).1
  exact ⟨Nat.prime_of_mem_primesLE hp'.1, hp'.2⟩

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem residueHeight_abs_bound {a c : ℕ} (d : MStarDataDiv a) (hc : 2 ≤ c)
    (w b : ℕ) : |(d.residueUnit w b : ℝ)| ≤ (c : ℝ) ^ d.residueHeight c w b := by
  have hcr : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have hc0 : (0 : ℝ) < c := by linarith
  have hlogc : 0 < Real.log (c : ℝ) := Real.log_pos hcr
  by_cases hu : d.residueUnit w b = 0
  · simp only [hu, Int.cast_zero, abs_zero]
    positivity
  have huReal : (d.residueUnit w b : ℝ) ≠ 0 := by exact_mod_cast hu
  have habs : 0 < |(d.residueUnit w b : ℝ)| := abs_pos.mpr huReal
  have hceil : Real.log |(d.residueUnit w b : ℝ)| / Real.log (c : ℝ) ≤
      (d.residueHeight c w b : ℝ) := by
    simp only [residueHeight, ne_eq, hu, not_false_eq_true, if_true]
    exact Nat.le_ceil _
  have hlog := (div_le_iff₀ hlogc).mp hceil
  calc
    _ = Real.exp (Real.log |(d.residueUnit w b : ℝ)|) := (Real.exp_log habs).symm
    _ ≤ Real.exp ((d.residueHeight c w b : ℝ) * Real.log (c : ℝ)) :=
      Real.exp_le_exp.mpr hlog
    _ = _ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hc0]
      congr 1
      ring

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem residueHeight_le_log_bound {a c : ℕ} (d : MStarDataDiv a) (hc : 2 ≤ c)
    (w b : ℕ) :
    (d.residueHeight c w b : ℝ) ≤
      1 + Real.log d.growthConstant / Real.log (c : ℝ) +
        (Real.log d.K / Real.log (c : ℝ)) * d.cappedRestExponent w b := by
  have hcr : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have hlogc : 0 < Real.log (c : ℝ) := Real.log_pos hcr
  have hC : 0 ≤ Real.log d.growthConstant := Real.log_nonneg d.one_le_growthConstant
  have hK1 : 1 ≤ d.K := (by norm_num : (1 : ℝ) ≤ 2).trans d.two_le_K
  have hK : 0 ≤ Real.log d.K := Real.log_nonneg hK1
  have hmajorant : 0 ≤ Real.log d.growthConstant / Real.log (c : ℝ) +
      (Real.log d.K / Real.log (c : ℝ)) * d.cappedRestExponent w b := by positivity
  by_cases hu : d.residueUnit w b = 0
  · simp only [residueHeight, hu, ne_eq, not_true_eq_false, if_false, Nat.cast_zero]
    linarith
  have huReal : (d.residueUnit w b : ℝ) ≠ 0 := by exact_mod_cast hu
  have habs : 0 < |(d.residueUnit w b : ℝ)| := abs_pos.mpr huReal
  have hpow : (0 : ℝ) < d.K ^ d.cappedRestExponent w b :=
    pow_pos (lt_of_lt_of_le zero_lt_one hK1) _
  have hlog := Real.log_le_log habs (d.residueUnit_growth w b)
  rw [Real.log_mul d.growthConstant_pos.ne' hpow.ne', Real.log_pow] at hlog
  have hquot : Real.log |(d.residueUnit w b : ℝ)| / Real.log (c : ℝ) ≤
      Real.log d.growthConstant / Real.log (c : ℝ) +
        (Real.log d.K / Real.log (c : ℝ)) * d.cappedRestExponent w b := by
    calc
      _ ≤ (Real.log d.growthConstant + (d.cappedRestExponent w b : ℝ) * Real.log d.K) /
          Real.log (c : ℝ) := div_le_div_of_nonneg_right hlog hlogc.le
      _ = _ := by ring
  have hceil := Nat.ceil_mono hquot
  have hceilReal : (⌈Real.log |(d.residueUnit w b : ℝ)| / Real.log (c : ℝ)⌉₊ : ℝ) ≤
      (⌈Real.log d.growthConstant / Real.log (c : ℝ) +
        (Real.log d.K / Real.log (c : ℝ)) * d.cappedRestExponent w b⌉₊ : ℝ) :=
    Nat.cast_le.mpr hceil
  simp only [residueHeight, ne_eq, hu, not_false_eq_true, if_true]
  exact hceilReal.trans ((Nat.ceil_lt_add_one hmajorant).le.trans_eq (by ring))

#check @one_le_growthConstant
#print axioms one_le_growthConstant
#check @restExponent
#print axioms restExponent
#check @cappedRestExponent
#print axioms cappedRestExponent
#check @localProduct_growth
#print axioms localProduct_growth
#check @coefficientUnit_growth
#print axioms coefficientUnit_growth
#check @residueUnit_growth
#print axioms residueUnit_growth
#check @residueHeight_abs_bound
#print axioms residueHeight_abs_bound
#check @residueHeight_le_log_bound
#print axioms residueHeight_le_log_bound

end MStarDataDiv
end LambertDigits.Normality.Divergence
