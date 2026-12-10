import LambertDigits.Foundations.Canonical.Resonance_Geometry.Limits
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Global

/-! # A growth witness giving the literal tail exponent

constructs a sufficiently small positive exponent while proving the actual
absolute-tail bound.  This wrapper retains its growth inequality.  Enlarging
the freely chosen common growth majorant to exp(log(2)/eta) then makes the
paper's identity eta = log(2)/log(K_*) exact.  The coefficients do not change.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Resonance.Geometry
open LambertDigits.Resonance.ZeroBlocks

/-- The common growth majorant associated to a valid fractional exponent. -/
def enlargedGrowthBase (η : ℝ) : ℝ := Real.exp (Real.log 2 / η)

theorem enlargedGrowthBase_pos (η : ℝ) : 0 < enlargedGrowthBase η :=
  Real.exp_pos _

theorem enlargedGrowthBase_log (η : ℝ) :
    Real.log (enlargedGrowthBase η) = Real.log 2 / η := by
  exact Real.log_exp _

theorem exponent_eq_log_two_div_log_growth {η : ℝ} (hη : 0 < η) :
    η = Real.log 2 / Real.log (enlargedGrowthBase η) := by
  rw [enlargedGrowthBase_log]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  field_simp [hη.ne', hlog]

/-- The new growth base is at least two, as required by MStarData. -/
theorem two_le_enlargedGrowthBase {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    2 ≤ enlargedGrowthBase η := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hdiv : Real.log 2 ≤ Real.log 2 / η := by
    apply (le_div_iff₀ hη).mpr
    nlinarith
  calc
    (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    _ ≤ enlargedGrowthBase η := Real.exp_le_exp.mpr hdiv

/-- A valid fractional majorant is below the newly chosen K_*. -/
theorem le_enlargedGrowthBase {K η : ℝ} (hK : 0 < K) (hη : 0 < η)
    (hpow : K ^ η ≤ 2) : K ≤ enlargedGrowthBase η := by
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hK η) hpow
  rw [Real.log_rpow hK] at hlog
  have hdiv : Real.log K ≤ Real.log 2 / η := by
    apply (le_div_iff₀ hη).mpr
    linarith
  calc
    K = Real.exp (Real.log K) := (Real.exp_log hK).symm
    _ ≤ enlargedGrowthBase η := Real.exp_le_exp.mpr hdiv

/-- Raising the enlarged growth base to eta gives exactly two. -/
theorem enlargedGrowthBase_rpow {η : ℝ} (hη : 0 < η) :
    enlargedGrowthBase η ^ η = 2 := by
  rw [Real.rpow_def_of_pos (enlargedGrowthBase_pos η), enlargedGrowthBase_log]
  have hmul : (Real.log 2 / η) * η = Real.log 2 := by field_simp [hη.ne']
  rw [hmul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- Changing only the common growth bound leaves all actual local factors,
active primes, signed exceptional factors and coefficients unchanged. -/
def enlargeGrowthData {a : ℕ} (d : MStarData a) (K : ℝ) (hK : d.K ≤ K) : MStarData a :=
  { d with
    K := K
    two_le_K := d.two_le_K.trans hK
    G_growth := by
      intro p hp hS v
      exact (d.G_growth p hp hS v).trans
        (pow_le_pow_left₀ (by linarith [d.two_le_K]) hK v)
    H_growth := by
      intro p hp v
      apply (d.H_growth p hp v).trans
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [d.two_le_K]) hK v)
        (le_trans (by norm_num) (d.one_le_C p hp)) }

@[simp] theorem enlargeGrowthData_coeff {a : ℕ} (d : MStarData a) (K : ℝ)
    (hK : d.K ≤ K) : (enlargeGrowthData d K hK).coeff = d.coeff := rfl

/-- The original height budget is stronger than the budget belonging to any
larger common growth witness.  Thus the same literal paper witness may be
used simultaneously in the fractional tail and residue-height estimates. -/
theorem heightBudget_le_enlargeGrowthData {a c : ℕ} (d : MStarData a)
    (hc : 2 ≤ c) (K : ℝ) (hK : d.K ≤ K) :
    heightBudget d c ≤ heightBudget (enlargeGrowthData d K hK) c := by
  have hKpos : 0 < d.K := by linarith [d.two_le_K]
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hlogc : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hcR
  have hsum : 0 ≤ ∑ p ∈ d.S₀, 1 / ((p : ℝ) - 1) := by
    apply sum_nonneg
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (d.S₀_prime p hp).two_le
    exact div_nonneg (by norm_num) (by linarith)
  change Real.log d.C₀ / Real.log (c : ℝ) +
      (Real.log d.K / Real.log (c : ℝ)) *
        (3 + ∑ p ∈ d.S₀, 1 / ((p : ℝ) - 1)) ≤
    Real.log d.C₀ / Real.log (c : ℝ) +
      (Real.log K / Real.log (c : ℝ)) *
        (3 + ∑ p ∈ d.S₀, 1 / ((p : ℝ) - 1))
  have hbound := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Real.log_le_log hKpos hK) hlogc)
    (by linarith : 0 ≤ 3 + ∑ p ∈ d.S₀, 1 / ((p : ℝ) - 1))
  linarith

/-- The existing actual-tail proof, with the already proved fractional-growth
inequality retained in its conclusion instead of being forgotten. -/
theorem exists_absoluteTail_growth_exponent {a : ℕ} (d : MStarData a) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ (d.majorantBase : ℝ) ^ η ≤ 3 / 2 ∧
      ∀ B : ℕ, 2 ≤ B → ∀ δ : ℝ, 0 < δ → ∀ J : ℕ → ℕ,
        (∀ᶠ N : ℕ in atTop,
          LambertDigits.Digits.Foundation.Resonant.logarithmicTailCutoff ((B : ℝ) ^ η) N ≤ J N) →
        Tendsto (fun N : ℕ => dyadicFrequency
          (fun n => δ ≤ absoluteFarTail B d.coeff n (J N)) N) atTop (𝓝 0) := by
  have hA : (1 : ℝ) ≤ d.majorantBase := by
    exact_mod_cast (show 1 ≤ d.majorantBase by have := d.two_le_majorantBase; omega)
  obtain ⟨η, hη, hη1, hsmall, hsmallG⟩ :=
    LambertDigits.Digits.Foundation.Resonant.exists_small_fractional_exponent hA hA
  refine ⟨η, hη, hη1, hsmall, ?_⟩
  intro B hB δ hδ J hJ
  have hthreshold : 0 < δ / (2 * d.C₀) := div_pos hδ (mul_pos (by norm_num) d.C₀_pos)
  have hlimit := LambertDigits.Digits.Foundation.Resonant.profile_farTail_exception_tendsto_zero_of_larger_cutoff
    d.majorantProfile d.majorantProfile_zero hη hη1
    (C := 1) (A := (d.majorantBase : ℝ)) (by norm_num) (Nat.cast_nonneg _)
    (by simpa only [d.majorantProfile_one] using hsmallG) hsmall
    (by intro v hv; simp only [MStarData.majorantProfile, Nat.cast_pow, one_mul, le_refl])
    hB hthreshold J hJ
  apply squeeze_zero' (Eventually.of_forall (fun N => dyadicFrequency_nonneg _ N)) _ hlimit
  exact Eventually.of_forall (fun N => by
    unfold dyadicFrequency
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hnI, hnTail⟩ := mem_filter.mp hn
    apply mem_filter.mpr
    refine ⟨hnI, ?_⟩
    have hm := absoluteFarTail_le_profile d (g := d.coeff) (fun _ _ => rfl) hB n (J N)
    apply (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) d.C₀_pos)).mpr
    nlinarith only [hδ, hnTail, hm])

/-- The paper's literal two N-scales, together with a freely enlarged growth
majorant K_* giving exactly eta=log(2)/log(K_*). No tail estimate is assumed. -/
theorem exists_literal_x1_growth_exponent {a : ℕ} (d : MStarData a) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ (d.majorantBase : ℝ) ^ η ≤ 3 / 2 ∧
      d.K ≤ enlargedGrowthBase η ∧
      η = Real.log 2 / Real.log (enlargedGrowthBase η) ∧
      ∀ B : ℕ, 2 ≤ B → ∀ L : ℕ,
        Tendsto (fun N : ℕ => dyadicFrequency
          (firstException (resonanceSmallCutoff N) (Parameter.window B η N)
            B d.coeff (1 / (4 * (B : ℝ) ^ L))) N) atTop (𝓝 0) := by
  obtain ⟨η, hη, hη1, hsmall, htail⟩ := exists_absoluteTail_growth_exponent d
  have hKpos : 0 < d.K := by linarith [d.two_le_K]
  have hmajor : d.K ^ η ≤ 2 := by
    calc
      d.K ^ η ≤ (d.majorantBase : ℝ) ^ η :=
        Real.rpow_le_rpow hKpos.le (Nat.le_ceil d.K) hη.le
      _ ≤ 3 / 2 := hsmall
      _ ≤ 2 := by norm_num
  refine ⟨η, hη, hη1, hsmall, le_enlargedGrowthBase hKpos hη hmajor,
    exponent_eq_log_two_div_log_growth hη, ?_⟩
  intro B hB L
  have hBp : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  exact dyadicFrequency_or_tendsto_zero
    (irregular_dyadicFrequency_tendsto_zero resonanceSmallCutoff_pos_eventually
      (Parameter.window_le_nat_eventually hB hη)
      (Parameter.window_div_smallCutoff_tendsto_zero hB hη))
    (htail B hB (1 / (4 * (B : ℝ) ^ L)) (by positivity) (Parameter.window B η)
      (Parameter.tailCutoff_le_window_eventually hB hη))

#print axioms enlargeGrowthData_coeff
#print axioms heightBudget_le_enlargeGrowthData
#print axioms exists_absoluteTail_growth_exponent
#print axioms exists_literal_x1_growth_exponent

end LambertDigits.Resonance.Geometry
