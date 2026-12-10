import LambertDigits.Thin.SparseScales
import LambertDigits.Thin.SparseModulusSize
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The logarithmic scales in the final paragraph of Lemma

All constants are chosen before K. The functions appearing here then use
only the actual parameters of the paper.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

def residualPrimeProduct (c : ℕ → ℤ) (K : ℕ) : ℕ :=
  smallPrimeProduct (sparseSmallPrimeCutoff (residualMinimum c K))

def residualScale (c : ℕ → ℤ) (K : ℕ) : ℕ :=
  sparseScale (residualMinimum c K) (supportLcm c K) (residualPrimeProduct c K)

def residualUpperPosition (c : ℕ → ℤ) (K : ℕ) : ℕ :=
  sparseUpperPosition (residualMinimum c K) (supportLcm c K) (residualPrimeProduct c K)

def residualWindowLength (B q : ℕ) (c : ℕ → ℤ) (K : ℕ) : ℕ :=
  sparseWindowLength B q (reciprocalCoeffMass c) (residualMinimum c K) (residualUpperPosition c K)

theorem sparseSmallPrimeCutoff_log_le {b : ℕ} (hb : 2 ≤ b) :
    Real.log (sparseSmallPrimeCutoff b : ℝ) ≤ (6 / 5 : ℝ) * Real.log (b : ℝ) := by
  obtain ⟨hz, hlo, hhi⟩ := sparseSmallPrimeCutoff_bounds (show 1 ≤ b by omega)
  have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hzR : (0 : ℝ) < sparseSmallPrimeCutoff b := by exact_mod_cast hz
  have hlog := Real.log_le_log hzR hhi
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hbR _).ne', Real.log_rpow hbR] at hlog
  have hlog2 : Real.log (2 : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by norm_num) (Nat.cast_le.mpr hb)
  linarith

theorem smallPrimeProduct_cutoff_log_le {b : ℕ} (hb : 2 ≤ b) :
    Real.log (smallPrimeProduct (sparseSmallPrimeCutoff b) : ℝ) ≤
      3 * (b : ℝ) ^ ((1 : ℝ) / 5) * Real.log (b : ℝ) := by
  obtain ⟨hz, hlo, hhi⟩ := sparseSmallPrimeCutoff_bounds (show 1 ≤ b by omega)
  have hlog := sparseSmallPrimeCutoff_log_le hb
  have hlogz : 0 ≤ Real.log (sparseSmallPrimeCutoff b : ℝ) :=
    Real.log_natCast_nonneg _
  have hprod := mul_le_mul hhi hlog hlogz (by positivity)
  have hpre := smallPrimeProduct_log_le hz
  have hnn : 0 ≤ (b : ℝ) ^ ((1 : ℝ) / 5) * Real.log (b : ℝ) :=
    mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  nlinarith

theorem exists_residualScale_log_bound {c : ℕ → ℤ}
    (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    (hS : HasSparseSupport {a : ℕ | c a ≠ 0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 1 ≤ K →
      Real.log (residualScale c K : ℝ) ≤
        C * (residualMinimum c K : ℝ) ^ ((1 : ℝ) / 5) *
          Real.log (residualMinimum c K : ℝ) := by
  obtain ⟨C, hC, hM⟩ := supportLcm_log_bound_of_sparse c hS
  refine ⟨C + 7, by linarith, ?_⟩
  intro K hK
  let b := residualMinimum c K
  let M := supportLcm c K
  let P := residualPrimeProduct c K
  have hbK : K < b := residualMinimum_gt hinf K
  have hb : 2 ≤ b := by omega
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast supportLcm_pos c K
  have hP0 : (0 : ℝ) < P := by exact_mod_cast smallPrimeProduct_pos _
  have hlogM := hM K b hK hbK.le
  have hlogP := smallPrimeProduct_cutoff_log_le hb
  have hpow : (b : ℝ) ^ ((1 : ℝ) / 10) ≤ (b : ℝ) ^ ((1 : ℝ) / 5) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ b by omega)) (by norm_num)
  have hlogb : 0 ≤ Real.log (b : ℝ) := Real.log_natCast_nonneg _
  have hone : (1 : ℝ) ≤ (b : ℝ) ^ ((1 : ℝ) / 5) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ b by omega)) (by norm_num)
  have htermM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) hlogb
  have htermB := mul_le_mul_of_nonneg_right hone hlogb
  have hlog8 : Real.log (8 : ℝ) ≤ 3 * Real.log (b : ℝ) := by
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (Nat.cast_le.mpr hb)
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have heq : Real.log (residualScale c K : ℝ) =
      Real.log 8 + Real.log (b : ℝ) + Real.log (M : ℝ) + Real.log (P : ℝ) := by
    dsimp [residualScale, sparseScale, b, M, P]
    push_cast
    rw [Real.log_mul (by positivity) hP0.ne', Real.log_mul (by positivity) hM0.ne',
      Real.log_mul (by norm_num) hb0.ne']
  rw [heq]
  change _ ≤ (C + 7) * (b : ℝ) ^ ((1 : ℝ) / 5) * Real.log (b : ℝ)
  change Real.log (M : ℝ) ≤ _ at hlogM
  change Real.log (P : ℝ) ≤ _ at hlogP
  nlinarith

theorem exists_residualWindowLength_bound {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    {c : ℕ → ℤ} (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    (hS : HasSparseSupport {a : ℕ | c a ≠ 0}) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 1 ≤ K →
      (residualWindowLength B q c K : ℝ) ≤
        C * (residualMinimum c K : ℝ) ^ ((1 : ℝ) / 5) *
          Real.log (residualMinimum c K : ℝ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_sparseWindowLength_le_log_scale hB q (reciprocalCoeffMass_nonneg c)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_residualScale_log_bound hinf hS
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  intro K hK
  have hlength := h₁ (residualMinimum c K) (supportLcm c K) (residualPrimeProduct c K)
    (residualMinimum_pos hinf K) (supportLcm_pos c K) (smallPrimeProduct_pos _)
  have hlog := mul_le_mul_of_nonneg_left (h₂ K hK) hC₁.le
  change (residualWindowLength B q c K : ℝ) ≤ C₁ * Real.log (residualScale c K : ℝ) at hlength
  change (residualWindowLength B q c K : ℝ) ≤ _
  exact hlength.trans (by simpa only [mul_assoc] using hlog)

/-- Every fixed power of the logarithm is dominated by a positive power. -/
theorem polylog_decay_tendsto_zero {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ (-α) * Real.log x ^ k) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hα).tendsto_div_nhds_zero
  simp only [Real.rpow_natCast] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_neg hx.le]
  ring

theorem residualWindowLength_div_minimum_tendsto_zero {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    {c : ℕ → ℤ} (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    (hS : HasSparseSupport {a : ℕ | c a ≠ 0}) :
    Tendsto (fun K : ℕ => (residualWindowLength B q c K : ℝ) / residualMinimum c K)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_residualWindowLength_bound hB q hinf hS
  have hb : Tendsto (fun K : ℕ => (residualMinimum c K : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (residualMinimum_tendsto hinf)
  have hdecay := ((polylog_decay_tendsto_zero (by norm_num : (0 : ℝ) < 4 / 5) 1).comp hb).const_mul C
  simp only [mul_zero, pow_one] at hdecay
  apply squeeze_zero' (Eventually.of_forall (fun K => by positivity)) _ hdecay
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
  have hb0 : (0 : ℝ) < residualMinimum c K := by exact_mod_cast residualMinimum_pos hinf K
  have hdiv := div_le_div_of_nonneg_right (hbound K hK) hb0.le
  have heq : (residualMinimum c K : ℝ) ^ ((1 : ℝ) / 5) /
      (residualMinimum c K : ℝ) = (residualMinimum c K : ℝ) ^ (-(4 : ℝ) / 5) := by
    simpa only [Real.rpow_one, show (1 : ℝ) / 5 - 1 = -(4 : ℝ) / 5 by norm_num]
      using (Real.rpow_sub hb0 ((1 : ℝ) / 5) 1).symm
  calc
    _ ≤ C * (residualMinimum c K : ℝ) ^ ((1 : ℝ) / 5) *
        Real.log (residualMinimum c K : ℝ) / residualMinimum c K := hdiv
    _ = C * ((residualMinimum c K : ℝ) ^ ((1 : ℝ) / 5) /
        residualMinimum c K) * Real.log (residualMinimum c K : ℝ) := by ring
    _ = _ := by rw [heq]; dsimp; ring

theorem eventually_residualWindowLength_lt_minimum {B : ℕ} (hB : 2 ≤ B) (q : ℕ)
    {c : ℕ → ℤ} (hinf : Set.Infinite {a : ℕ | c a ≠ 0})
    (hS : HasSparseSupport {a : ℕ | c a ≠ 0}) :
    ∀ᶠ K : ℕ in atTop, residualWindowLength B q c K < residualMinimum c K := by
  have h := (residualWindowLength_div_minimum_tendsto_zero hB q hinf hS).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h] with K hK
  have hb0 : (0 : ℝ) < residualMinimum c K := by exact_mod_cast residualMinimum_pos hinf K
  exact_mod_cast (div_lt_one hb0).mp hK

end LambertDigits.Thin
