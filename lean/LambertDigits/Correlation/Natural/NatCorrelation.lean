import LambertDigits.Correlation.Natural.Sums
import LambertDigits.Correlation.Logarithmic.BridgeTT

/-!
# The natural correlation contract from Theorem AS

The prime-value prescription is completed with the already established
multiplicative extension above `2 Z`. Normalization, endpoints and zero
extension are identified exactly. This module uses only the original
half-threshold; there is no transition to smaller outer scales.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.Correlation.Natural

/-- Ordinary prefix correlation, normalized by the real scale `Z`. -/
def natCorrelation (g₁ g₂ : ℕ → ℂ) (h : ℕ) (Z : ℝ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, g₁ (n + h) * g₂ n) / (Z : ℂ)

/-- `(H_nat)` with exactly the data, half-threshold and shift range
of `LambertDigits.Correlation.Logarithmic.hStar`, but ordinary rather than logarithmic averaging.
-/
def HNat : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε →
    ∃ Z₀ : ℝ, Real.exp (Real.exp 1) ≤ Z₀ ∧
      ∀ Z : ℝ, Z₀ ≤ Z →
        ∀ (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ),
          LambertDigits.Correlation.Logarithmic.purePrimeValuePair A Z g₁ g₂ ϑ →
          LambertDigits.Collision.distanceOfIntegers
            ((1 / 2 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ)) ϑ →
          ∀ h : ℕ, 1 ≤ h → h ≤ ⌈2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ)⌉₊ →
            ‖natCorrelation g₁ g₂ h Z‖ ≤ ε / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ)

/-- The interface normalization `1/Z` is exactly the norm of the natural
complex correlation; no logarithmic normalization is inserted. -/
theorem norm_nat_correlation_eq (g₁ g₂ : ℕ → ℂ) (h : ℕ) {Z : ℝ} (hZ : 0 ≤ Z) :
    ‖natCorrelation g₁ g₂ h Z‖ =
      (1 / Z) * ‖LambertDigits.Correlation.Interface.progressionCorrelationSum g₁ g₂ (h : ℤ) 0 0 1 0 ⌊Z⌋₊‖ := by
  rw [prog_sum_w1_prefix_eq]
  simp only [natCorrelation, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hZ]
  ring

/-- The existing extension of the first factor suffices for the full prime-value
prescription of the correlation interface. The second factor is unchanged. -/
theorem full_active_extend_multiplicative
    {A Z : ℝ} {g₁ g₂ : ℕ → ℂ} {ϑ : ℝ}
    (hg : LambertDigits.Correlation.Logarithmic.purePrimeValuePair A Z g₁ g₂ ϑ) :
    LambertDigits.Correlation.Interface.FullyActive A Z (LambertDigits.Correlation.Logarithmic.extendMultiplicative g₁ (2 * Z) ϑ) ϑ := by
  intro p hp hplo _
  by_cases hp2Z : (p : ℝ) ≤ 2 * Z
  · rw [LambertDigits.Correlation.Logarithmic.extend_multiplicative_eq_of_le hg.1 ϑ hp2Z]
    exact (hg.2.2 p hp hplo hp2Z).1
  · exact LambertDigits.Correlation.Logarithmic.extend_multiplicative_prime_gt g₁ hp (lt_of_not_ge hp2Z)

/-- The extension does not alter natural correlation once the shifted
arguments are at most `2 Z`. -/
theorem nat_correlation_extend_eq
    {g₁ g₂ : ℕ → ℂ} (hg₁ : LambertDigits.Collision.OneBoundedMultiplicative g₁)
    {h : ℕ} {Z ϑ : ℝ} (hZh : (⌊Z⌋₊ : ℝ) + (h : ℝ) ≤ 2 * Z) :
    natCorrelation (LambertDigits.Correlation.Logarithmic.extendMultiplicative g₁ (2 * Z) ϑ) g₂ h Z =
      natCorrelation g₁ g₂ h Z := by
  unfold natCorrelation
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hn_le : (n : ℝ) ≤ (⌊Z⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hnh2Z : ((n + h : ℕ) : ℝ) ≤ 2 * Z := by push_cast; linarith
  rw [LambertDigits.Correlation.Logarithmic.extend_multiplicative_eq_of_le hg₁ ϑ hnh2Z]

/-- The exponential rate dominates the fixed power `λ²`. -/
theorem tendsto_lambda_sq_mul_exp_neg_sqrt {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Z : ℝ => (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) *
      Real.exp (-(a * Real.sqrt (LambertDigits.Collision.lambda Z)))) atTop (𝓝 0) := by
  have hbase : Tendsto (fun t : ℝ => t ^ (4 : ℝ) * Real.exp (-a * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 a ha
  have hcomp := hbase.comp (Real.tendsto_sqrt_atTop.comp LambertDigits.PrimeInputs.lambda_tendsto)
  refine hcomp.congr' ?_
  filter_upwards [LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 0] with Z hl
  dsimp [Function.comp]
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsq : Real.sqrt (LambertDigits.Collision.lambda Z) ^ (4 : ℕ) =
      (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) := by
    calc
      Real.sqrt (LambertDigits.Collision.lambda Z) ^ (4 : ℕ) =
          (Real.sqrt (LambertDigits.Collision.lambda Z) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ = _ := by rw [Real.sq_sqrt hl]
  rw [hsq]
  congr 2
  ring

/-- A second elementary rate controls the shift relative to `Z`. -/
theorem tendsto_lambda_sq_div_log :
    Tendsto (fun Z : ℝ => (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) / Real.log Z)
      atTop (𝓝 0) := by
  have hbase : Tendsto (fun l : ℝ => l ^ (2 : ℝ) * Real.exp (-(1 : ℝ) * l))
      atTop (𝓝 0) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 zero_lt_one
  have hcomp := hbase.comp LambertDigits.PrimeInputs.lambda_tendsto
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with Z hZ
  have hlog1 : 1 < Real.log Z := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hZ
  have hlogpos : 0 < Real.log Z := by linarith
  dsimp [Function.comp]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    neg_one_mul, Real.exp_neg, LambertDigits.Collision.lambda, Real.exp_log hlogpos, div_eq_mul_inv]

/-- The entire required natural shift range eventually lies below
both `Z` and the AS range. -/
theorem eventually_nat_shift_bounds {a : ℝ} (ha : 0 < a) :
    ∀ᶠ Z : ℝ in atTop,
      1 ≤ Z ∧ 1 ≤ LambertDigits.Collision.lambda Z ∧
      2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1 ≤ Z ∧
      2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1 ≤
        Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda Z)) := by
  have hsmall := tendsto_lambda_sq_mul_exp_neg_sqrt ha
  have hshift : Tendsto (fun Z : ℝ =>
      (2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1) *
        Real.exp (-(a * Real.sqrt (LambertDigits.Collision.lambda Z)))) atTop (𝓝 0) := by
    have he : Tendsto (fun Z : ℝ => Real.exp (-(a * Real.sqrt (LambertDigits.Collision.lambda Z))))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp
          ((Real.tendsto_sqrt_atTop.comp LambertDigits.PrimeInputs.lambda_tendsto).const_mul_atTop ha))
    have hs := (hsmall.const_mul (2 : ℝ)).add he
    rw [mul_zero, add_zero] at hs
    exact hs.congr (fun Z => by ring)
  filter_upwards [eventually_ge_atTop (Real.exp 2),
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 1,
    tendsto_lambda_sq_div_log.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hshift.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with Z hZ hl hlog hsh
  have he2 : (2 : ℝ) < Real.exp 2 := by
    have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
    linarith
  have hZpos : 0 < Z := (Real.exp_pos 2).trans_le hZ
  have hZ1 : 1 < Z := by linarith
  have hlogpos : 0 < Real.log Z := Real.log_pos hZ1
  have hpol : (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) ≤ Real.log Z / 4 := by
    have := (div_le_iff₀ hlogpos).mp hlog
    linarith
  have hlogZ : Real.log Z ≤ Z := (Real.log_le_sub_one_of_pos hZpos).trans (by linarith)
  refine ⟨hZ1.le, hl, by linarith, ?_⟩
  have hexp := Real.exp_pos (a * Real.sqrt (LambertDigits.Collision.lambda Z))
  rw [Real.exp_neg] at hsh
  have := mul_le_mul_of_nonneg_right hsh hexp.le
  rw [mul_assoc, inv_mul_cancel₀ hexp.ne', mul_one, one_mul] at this
  exact this

/-- Quantitative natural correlation from the unchanged interface.
Constants are chosen before `A` and are uniform in functions and shifts. -/
theorem nat_correlation_exponential_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
      ∀ A : ℝ, 1 ≤ A → ∃ Z₀ : ℝ, Real.exp (Real.exp 1) ≤ Z₀ ∧
        ∀ Z : ℝ, Z₀ ≤ Z →
          ∀ (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ),
            LambertDigits.Correlation.Logarithmic.purePrimeValuePair A Z g₁ g₂ ϑ →
            LambertDigits.Collision.distanceOfIntegers
              ((1 / 2 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ)) ϑ →
            ∀ h : ℕ, 1 ≤ h → h ≤ ⌈2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ)⌉₊ →
              ‖natCorrelation g₁ g₂ h Z‖ ≤
                C * Real.exp (-(a * Real.sqrt (LambertDigits.Collision.lambda Z))) := by
  obtain ⟨a, C, ha, hC, hAS⟩ := hAS
  refine ⟨a, C, ha, hC, ?_⟩
  intro A hA
  obtain ⟨X₀, hAS⟩ := hAS A hA
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (eventually_nat_shift_bounds ha)
  refine ⟨max (Real.exp (Real.exp 1)) (max X₀ X₁), le_max_left _ _, ?_⟩
  intro Z hZ g₁ g₂ ϑ hg hgap h hh1 hh2
  have hZX₀ : X₀ ≤ Z := (le_max_left X₀ X₁).trans ((le_max_right _ _).trans hZ)
  have hZX₁ : X₁ ≤ Z := (le_max_right X₀ X₁).trans ((le_max_right _ _).trans hZ)
  obtain ⟨hZ1, hl1, hpolyZ, hpolyexp⟩ := hX₁ Z hZX₁
  have hh_real : (h : ℝ) ≤ 2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1 := by
    have hc : (h : ℝ) ≤ (⌈2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ)⌉₊ : ℝ) := by exact_mod_cast hh2
    have hceil := Nat.ceil_lt_add_one
      (by positivity : (0 : ℝ) ≤ 2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ))
    linarith
  let g₁' := LambertDigits.Correlation.Logarithmic.extendMultiplicative g₁ (2 * Z) ϑ
  have hg₁' : LambertDigits.Correlation.Interface.UnitBoundedMultiplicative g₁' :=
    LambertDigits.Correlation.Logarithmic.extend_multiplicative_one_bounded_multiplicative hg.1 (2 * Z) ϑ
  have hprime : LambertDigits.Correlation.Interface.FullyActive A Z g₁' ϑ := full_active_extend_multiplicative hg
  have hgap' : LambertDigits.Correlation.Interface.DistanceAtLeast
      ((1 / 2 : ℝ) * LambertDigits.Correlation.Interface.lam Z ^ (-(1 / 4 : ℝ))) ϑ := by
    simpa only [LambertDigits.Correlation.Interface.DistanceAtLeast, LambertDigits.Collision.distanceOfIntegers,
      LambertDigits.Correlation.Interface.lam, LambertDigits.Collision.lambda, neg_div] using hgap
  have hexp1 : (1 : ℝ) ≤ Real.exp (a * Real.sqrt (LambertDigits.Correlation.Interface.lam Z)) :=
    Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _))
  have hh_bound : |((h : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (LambertDigits.Correlation.Interface.lam Z)) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg h)]
    exact hh_real.trans hpolyexp
  have h0_bound : |((0 : ℤ) : ℝ)| ≤ Real.exp (a * Real.sqrt (LambertDigits.Correlation.Interface.lam Z)) := by
    simp only [Int.cast_zero, abs_zero]
    exact (by norm_num : (0 : ℝ) ≤ 1).trans hexp1
  have hne : (h : ℤ) ≠ 0 := by omega
  have hsqrt : Real.sqrt Z ≤ Z := Real.sqrt_le_self_iff.mpr (Or.inr hZ1)
  have hb := (hAS Z hZX₀ g₁' g₂ ϑ hg₁' hg.2.1 hprime hgap'
    0 (h : ℤ) 0 1 le_rfl (by simpa using hexp1) hne hh_bound h0_bound
    Z hsqrt le_rfl).1
  have hZh : (⌊Z⌋₊ : ℝ) + (h : ℝ) ≤ 2 * Z := by
    have hfl := Nat.floor_le (show 0 ≤ Z by linarith)
    linarith
  rw [← nat_correlation_extend_eq (ϑ := ϑ) hg.1 hZh]
  rw [norm_nat_correlation_eq _ _ _ (show 0 ≤ Z by linarith)]
  simpa only [Nat.cast_one, lam_eq_lambda] using hb

/-- `(H_nat)` follows from the full Correlation theorem without an additional assumption.
-/
theorem h_nat_from_theorem_as (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound) : HNat := by
  obtain ⟨a, C, ha, _hC, hnat⟩ := nat_correlation_exponential_from_theorem_as hAS
  intro A hA ε hε
  obtain ⟨X₀, hX₀, hnat⟩ := hnat A hA
  have hsmall : Tendsto (fun Z : ℝ => C * ((LambertDigits.Collision.lambda Z) ^ (2 : ℕ) *
      Real.exp (-(a * Real.sqrt (LambertDigits.Collision.lambda Z))))) atTop (𝓝 0) := by
    simpa using (tendsto_lambda_sq_mul_exp_neg_sqrt ha).const_mul C
  have hev : ∀ᶠ Z : ℝ in atTop,
      1 ≤ LambertDigits.Collision.lambda Z ∧
      C * ((LambertDigits.Collision.lambda Z) ^ (2 : ℕ) *
        Real.exp (-(a * Real.sqrt (LambertDigits.Collision.lambda Z)))) ≤ ε := by
    filter_upwards [LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 1,
      hsmall.eventually (ge_mem_nhds hε)] with Z hl hs
    exact ⟨hl, hs⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hev
  refine ⟨max X₀ X₁, hX₀.trans (le_max_left _ _), ?_⟩
  intro Z hZ g₁ g₂ ϑ hg hgap h hh1 hh2
  obtain ⟨hl, hs⟩ := hX₁ Z ((le_max_right _ _).trans hZ)
  have hb := hnat Z ((le_max_left _ _).trans hZ) g₁ g₂ ϑ hg hgap h hh1 hh2
  apply hb.trans
  rw [le_div_iff₀ (by positivity : 0 < (LambertDigits.Collision.lambda Z) ^ (2 : ℕ))]
  nlinarith only [hs]

#print axioms nat_correlation_exponential_from_theorem_as
#print axioms h_nat_from_theorem_as

end LambertDigits.Correlation.Natural
