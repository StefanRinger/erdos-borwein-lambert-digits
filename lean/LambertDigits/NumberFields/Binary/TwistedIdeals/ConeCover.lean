import LambertDigits.NumberFields.Binary.TwistedIdeals.ConeParameters

/-! # The real compact cone parametrization covers its actual closure -/
noncomputable section
open Set NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone NumberField.Units dirichletUnitTheorem
open scoped Classical Pointwise
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]

/-- The normalized principal argument belongs to the closed angle interval. -/
theorem normalized_arg_mem (z : ℂ) :
    (Complex.arg z + Real.pi) / (2 * Real.pi) ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := Real.pi_pos
  constructor
  · apply div_nonneg
    · linarith [Complex.neg_pi_lt_arg z]
    · positivity
  · apply (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr
    linarith [Complex.arg_le_pi z]

/-- The angle normalization used in the actual cube map is exact. -/
theorem normalized_arg_cancel (z : ℂ) :
    2 * Real.pi * ((Complex.arg z + Real.pi) / (2 * Real.pi)) - Real.pi = Complex.arg z := by
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Every point of the actual cone closure is the image of a compact cube parameter. -/
theorem closure_normLeOne_cube_cover {x : mixedSpace K} (hx : x ∈ closure (normLeOne K)) :
    ∃ s : ConeSigns K, ∃ u : ConeParameter K → ℝ,
      u ∈ Set.Icc 0 1 ∧ coneCubeMap K s u = x := by
  have hm := closure_normLeOne_subset K hx
  change normAtAllPlaces x ∈ compactSet K at hm
  obtain ⟨r, hr, _, ⟨v, hv, rfl⟩, hmag⟩ := hm
  have hv0 : v w₀ = 0 := by simpa using hv w₀ (Set.mem_univ _)
  have hvbounds : ∀ w, w ≠ w₀ → v w ∈ Set.Icc (0 : ℝ) 1 := by
    intro w hw
    simpa [hw] using hv w (Set.mem_univ _)
  let s : ConeSigns K := fun w => decide (x.1 w < 0)
  let u : ConeParameter K → ℝ := Sum.elim
    (fun w => if w = w₀ then r else v w)
    (fun w => (Complex.arg (x.2 w) + Real.pi) / (2 * Real.pi))
  have hu : u ∈ Set.Icc 0 1 := by
    constructor
    · intro i
      cases i with
      | inl w =>
        dsimp [u]
        split_ifs with hw
        · exact hr.1
        · exact (hvbounds w hw).1
      | inr w => exact (normalized_arg_mem (x.2 w)).1
    · intro i
      cases i with
      | inl w =>
        dsimp [u]
        split_ifs with hw
        · exact hr.2
        · exact (hvbounds w hw).2
      | inr w => exact (normalized_arg_mem (x.2 w)).2
  have hur : coneRadius K u = r := by simp [coneRadius, u]
  have huv : coneUnitParameters K u = v := by
    funext w
    dsimp [coneUnitParameters, u]
    split_ifs with hw
    · simpa [hw] using hv0.symm
    · rfl
  have hnorm (w : InfinitePlace K) : r * expMapBasis v w = normAtPlace w x := by
    exact congr_fun hmag w
  refine ⟨s, u, hu, ?_⟩
  apply Prod.ext
  · funext w
    change (if s w then (-1 : ℝ) else 1) * coneRadius K u *
      expMapBasis (coneUnitParameters K u) w.1 = x.1 w
    rw [hur, huv]
    have he := hnorm w.1
    rw [normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs] at he
    dsimp [s]
    by_cases hw : x.1 w < 0
    · simp [hw]
      rw [he, abs_of_neg hw, neg_neg]
    · simp [hw]
      rw [he, abs_of_nonneg (le_of_not_gt hw)]
  · funext w
    change ((coneRadius K u * expMapBasis (coneUnitParameters K u) w.1 : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * u (.inr w) - Real.pi : ℝ) : ℂ) * Complex.I) = x.2 w
    rw [hur, huv]
    have he := hnorm w.1
    rw [normAtPlace_apply_of_isComplex w.2] at he
    dsimp [u]
    rw [normalized_arg_cancel, he]
    exact Complex.norm_mul_exp_arg_mul_I _

end LambertDigits.NumberFields.Binary.TwistedIdeals
