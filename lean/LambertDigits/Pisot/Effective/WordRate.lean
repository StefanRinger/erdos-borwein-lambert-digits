import LambertDigits.Pisot.Effective.ParryConstants
import LambertDigits.Pisot.Effective.RateComparison
import LambertDigits.PisotRateEffective

/-! # Relative word rates with the Parry constants computed from the polynomial code -/

noncomputable section
open Real LambertDigits.Pisot.Geometry LambertDigits.Normality.Divergence
  LambertDigits.Rates LambertDigits.Rates.Pisot LambertDigits.Rates.Effective
namespace LambertDigits.Pisot.Rates.Effective

variable {a : ℕ} {β : ℝ}

/-- Decode the program at the dense coefficient code of the minimal polynomial. -/
def parryValues (β : ℝ) : ℚ × ℚ × ℚ :=
  parryProgramConstants (parryProgram L M V) (minimalPolynomialCode β)

/-- The coefficient for both word estimates, including real-scale rounding. -/
def computedWordConstant (hβ : IsPisot β) (t : pisotRateFiniteData a hβ) : ℝ :=
  coefficientFrom (parryValues β) β (traceEntropyCoefficient hβ t) + 2

/-- The required active mass, with the reserves for both transfers. -/
def computedMassThreshold (d : MStarDataDiv a) (hβ : IsPisot β)
    (t : pisotRateFiniteData a hβ) : ℝ :=
  pisotPrefixMassThreshold (pisotRealMassThreshold
    (massFrom (parryValues β) d hβ (traceRateGrid β) (traceEntropyCoefficient hβ t)
      (traceEntropyMass d hβ t)))

def computedScaleThreshold (d : MStarDataDiv a) (hβ : IsPisot β)
    (t : pisotRateFiniteData a hβ) (crossing : ℝ → ℝ) : ℝ :=
  relativeScaleThreshold crossing (computedMassThreshold d hβ t)

private theorem transfers_mono {x y : ℝ} (h : x ≤ y) :
    pisotPrefixMassThreshold (pisotRealMassThreshold x) ≤
      pisotPrefixMassThreshold (pisotRealMassThreshold y) :=
  add_le_add (max_le_max le_rfl (max_le_max (max_le_max h le_rfl) le_rfl)) le_rfl

private theorem rate_nonneg {m x : ℝ}
    (h : pisotPrefixMassThreshold (pisotRealMassThreshold m) ≤ x) :
    0 ≤ pisotWordRate (log x) := by
  have h₁ : exp (exp 1) ≤ pisotRealMassThreshold m :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h₂ : pisotRealMassThreshold m ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_add_of_nonneg_right zero_le_one).trans h))
  have hl := log_le_log (exp_pos _) (h₁.trans h₂)
  rw [log_exp] at hl
  exact pisotWordRate_nonneg ((one_le_exp_iff.mpr zero_le_one).trans hl)

/-- The rational program may enlarge the required mass. Raising the input of
the supplied crossing function preserves its specification without assuming
that the function is monotone. -/
theorem computed_word_rate_relative
    (hβ : IsPisot β) (d : MStarDataDiv a) {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n = d.coeff n) (t : pisotRateFiniteData a hβ)
    {crossing : ℝ → ℝ} (hcrossing : IsMassCrossing d.P₀ crossing) :
    let C := computedWordConstant hβ t
    let Y₀ := computedScaleThreshold d hβ t crossing
    0 < C ∧ 3 ≤ Y₀ ∧ ∀ M : ℕ, |betaSeries β g| < β^M →
      (∀ Y : ℝ, Y₀ ≤ Y → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |wordFrequency (fun n => greedyDigit β (|betaSeries β g|/β^M) (n+M)) r Y w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (log (activeMass d.P₀ Y))) ∧
      (∀ N : ℕ, Y₀^2 ≤ (N : ℝ) → ∀ r : ℕ, 0 < r → ∀ w : Fin r → ℕ,
        |prefixWordFrequency (fun n => greedyDigit β (|betaSeries β g|/β^M) (n+M)) r N w -
          (parryMeasure β).real (greedyCylinder β r w)| ≤
          C * pisotWordRate (log (activeMass d.P₀ N - 1)) + 5/sqrt N) := by
  obtain ⟨hc, hm⟩ := coefficient_mass_le d hβ (traceRateGrid β) (traceEntropyCoefficient hβ t)
    (traceEntropyMass d hβ t) (parryValues β) (computed_valid hβ) (computed_bounds hβ)
  have hC : pisotEffectiveWordConstant hβ t ≤ computedWordConstant hβ t :=
    add_le_add hc le_rfl
  let T := computedMassThreshold d hβ t
  let f := fun x => crossing (max x (T + 1))
  have hf : IsMassCrossing d.P₀ f := fun x => (le_max_left _ _).trans (hcrossing _)
  have he : pisotEffectiveScaleThreshold d hβ t f = computedScaleThreshold d hβ t crossing := by
    exact congrArg (fun x => max 3 (crossing x))
      (max_eq_right (add_le_add (transfers_mono hm) (le_refl 1)))
  have hw := effective_pisot_word_rate_relative hβ d hg t hf
  dsimp only at hw
  rw [he] at hw
  have hmass {Y : ℝ} (hY : computedScaleThreshold d hβ t crossing ≤ Y) :
      T ≤ activeMass d.P₀ Y - 1 :=
    le_sub_iff_add_le.mpr (mass_ge_of_relativeScaleThreshold hcrossing T Y hY)
  refine ⟨hw.1.trans_le hC, hw.2.1, fun M hM => ?_⟩
  obtain ⟨hy, hn⟩ := hw.2.2 M hM
  constructor
  · intro Y hY r hr w
    have hpos := rate_nonneg ((hmass hY).trans (sub_le_self _ zero_le_one))
    exact (hy Y hY r hr w).trans (mul_le_mul_of_nonneg_right hC hpos)
  · intro N hN r hr w
    have hY : computedScaleThreshold d hβ t crossing ≤ (N : ℝ) :=
      (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 3).trans hw.2.1) (by decide : (2 : ℕ) ≠ 0)).trans hN
    exact (hn N hN r hr w).trans
      (add_le_add (mul_le_mul_of_nonneg_right hC (rate_nonneg (hmass hY))) le_rfl)

end LambertDigits.Pisot.Rates.Effective
#print axioms LambertDigits.Pisot.Rates.Effective.computed_word_rate_relative
