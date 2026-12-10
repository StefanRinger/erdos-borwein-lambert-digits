import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The actual compact radial, unit and angular parameters of the fundamental cone -/
noncomputable section
open Set NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone NumberField.Units dirichletUnitTheorem
open scoped Classical
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]

/-- One radial coordinate, the remaining unit coordinates, and all complex angles. -/
abbrev ConeParameter := InfinitePlace K ⊕ {w : InfinitePlace K // IsComplex w}

/-- The finite real sign choices in the canonical embedding. -/
abbrev ConeSigns := {w : InfinitePlace K // IsReal w} → Bool

/-- The parameter dimension is exactly the degree of the field. -/
theorem coneParameter_card : Fintype.card (ConeParameter K) = Module.finrank ℚ K := by
  rw [Fintype.card_sum, card_eq_nrRealPlaces_add_nrComplexPlaces]
  change nrRealPlaces K + nrComplexPlaces K + nrComplexPlaces K = _
  rw [← card_add_two_mul_card_eq_rank]
  omega

/-- The unit logarithm coordinates have zero distinguished radial entry. -/
def coneUnitParameters (u : ConeParameter K → ℝ) : realSpace K :=
  fun w => if w = w₀ then 0 else u (.inl w)

/-- The literal common radius of all Archimedean absolute values. -/
def coneRadius (u : ConeParameter K → ℝ) : ℝ := u (.inl w₀)

/-- The compact cube map with its actual signs and complex angles. -/
def coneCubeMap (s : ConeSigns K) (u : ConeParameter K → ℝ) : mixedSpace K :=
  (fun w => (if s w then (-1 : ℝ) else 1) * coneRadius K u *
      expMapBasis (coneUnitParameters K u) w.1,
   fun w => ((coneRadius K u * expMapBasis (coneUnitParameters K u) w.1 : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * u (.inr w) - Real.pi : ℝ) : ℂ) * Complex.I))

/-- The exponential unit-basis map is smooth on its whole real parameter space. -/
theorem contDiff_expMapBasis : ContDiff ℝ 1 (expMapBasis : realSpace K → realSpace K) := by
  apply contDiff_pi.mpr
  intro w
  change ContDiff ℝ 1 fun x : realSpace K =>
    Real.exp ((w.mult : ℝ)⁻¹ * ((completeBasis K).equivFunL.symm x) w)
  fun_prop

/-- Each actual cone cube map is globally smooth. -/
theorem contDiff_coneCubeMap (s : ConeSigns K) : ContDiff ℝ 1 (coneCubeMap K s) := by
  have hu : ContDiff ℝ 1 (coneUnitParameters K) := by
    apply contDiff_pi.mpr
    intro w
    dsimp [coneUnitParameters]
    split_ifs <;> fun_prop
  have hb := (contDiff_expMapBasis K).comp hu
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro w
    dsimp [coneCubeMap, coneRadius]
    exact ((contDiff_const.mul (contDiff_apply ℝ ℝ (.inl w₀))).mul
      ((contDiff_apply ℝ ℝ w.1).comp hb))
  · apply contDiff_pi.mpr
    intro w
    change ContDiff ℝ 1 fun u : ConeParameter K → ℝ =>
      ((u (.inl w₀) * expMapBasis (coneUnitParameters K u) w.1 : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * u (.inr w) - Real.pi : ℝ) : ℂ) * Complex.I)
    have he : ContDiff ℝ 1 fun u : ConeParameter K → ℝ =>
      expMapBasis (coneUnitParameters K u) w.1 := (contDiff_apply ℝ ℝ w.1).comp hb
    apply ContDiff.mul
    · exact Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ (.inl w₀)).mul he)
    · apply ContDiff.cexp
      exact (Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.mul (contDiff_apply ℝ ℝ (Sum.inr w : ConeParameter K))).sub contDiff_const)).mul contDiff_const

/-- The norms of the actual cone map are precisely radius times unit magnitudes. -/
theorem coneCubeMap_normAtAllPlaces (s : ConeSigns K) (u : ConeParameter K → ℝ)
    (hr : 0 ≤ coneRadius K u) :
    normAtAllPlaces (coneCubeMap K s u) =
      coneRadius K u • expMapBasis (coneUnitParameters K u) := by
  funext w
  obtain hw | hw := w.isReal_or_isComplex
  · rw [normAtAllPlaces_apply, normAtPlace_apply_of_isReal hw]
    dsimp [coneCubeMap]
    rw [abs_mul, abs_mul, abs_of_nonneg hr,
      abs_of_nonneg (expMapBasis_nonneg _ _)]
    cases s ⟨w, hw⟩ <;> simp
  · rw [normAtAllPlaces_apply, normAtPlace_apply_of_isComplex hw]
    dsimp [coneCubeMap]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr (expMapBasis_nonneg _ _))]

/-- Strict radial and unit coordinates land inside the genuine norm-one cone. -/
theorem coneCubeMap_mem_interior (s : ConeSigns K) (u : ConeParameter K → ℝ)
    (hu : ∀ i, 0 < u i ∧ u i < 1) : coneCubeMap K s u ∈ interior (normLeOne K) := by
  let r := coneRadius K u
  have hr : 0 < r := (hu (.inl w₀)).1
  have hr1 : r < 1 := (hu (.inl w₀)).2
  let v : realSpace K := fun w => if w = w₀ then Real.log r else u (.inl w)
  apply subset_interior_normLeOne K
  refine ⟨v, ?_, ?_⟩
  · rw [interior_paramSet, Set.mem_univ_pi]
    intro w
    dsimp [v]
    split_ifs with h
    · exact Real.log_neg hr hr1
    · exact hu (.inl w)
  · rw [coneCubeMap_normAtAllPlaces K s u hr.le, expMapBasis_apply'']
    dsimp [v]
    simp only [ite_true, Real.exp_log hr]
    congr 2
    funext w
    dsimp [coneUnitParameters]
    split_ifs <;> rfl

end LambertDigits.NumberFields.Binary.TwistedIdeals
