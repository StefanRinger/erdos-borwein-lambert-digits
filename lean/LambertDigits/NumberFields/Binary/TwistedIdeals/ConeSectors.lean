import LambertDigits.NumberFields.Binary.TwistedIdeals.ConeBoundary

/-! # The real sign sectors needed for periodic absolute-norm weights -/
noncomputable section
open Set NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open NumberField.mixedEmbedding.fundamentalCone
open scoped Classical NNReal
namespace LambertDigits.NumberFields.Binary.TwistedIdeals
variable (K : Type*) [Field K] [NumberField K]

/-- The strict real orthant associated to one actual sign choice. -/
def coneSignRegion (s : ConeSigns K) : Set (mixedSpace K) :=
  {x | ∀ w, if s w then x.1 w < 0 else 0 < x.1 w}

/-- Its closed orthant, including zero coordinates. -/
def closedConeSignRegion (s : ConeSigns K) : Set (mixedSpace K) :=
  {x | ∀ w, if s w then x.1 w ≤ 0 else 0 ≤ x.1 w}

/-- A genuine real sign sector of the norm-one fundamental cone. -/
def coneSector (s : ConeSigns K) : Set (mixedSpace K) := normLeOne K ∩ coneSignRegion K s

theorem isOpen_coneSignRegion (s : ConeSigns K) : IsOpen (coneSignRegion K s) := by
  rw [show coneSignRegion K s = ⋂ w, {x : mixedSpace K | if s w then x.1 w < 0 else 0 < x.1 w} by
    ext x; simp [coneSignRegion]]
  apply isOpen_iInter_of_finite
  intro w
  cases s w
  · exact isOpen_lt continuous_const (by fun_prop)
  · exact isOpen_lt (by fun_prop) continuous_const

theorem isClosed_closedConeSignRegion (s : ConeSigns K) : IsClosed (closedConeSignRegion K s) := by
  rw [show closedConeSignRegion K s = ⋂ w, {x : mixedSpace K | if s w then x.1 w ≤ 0 else 0 ≤ x.1 w} by
    ext x; simp [closedConeSignRegion]]
  apply isClosed_iInter
  intro w
  cases s w
  · exact isClosed_le continuous_const (by fun_prop)
  · exact isClosed_le (by fun_prop) continuous_const

theorem measurableSet_coneSector (s : ConeSigns K) : MeasurableSet (coneSector K s) :=
  (measurableSet_normLeOne K).inter (isOpen_coneSignRegion K s).measurableSet

/-- All points in a sector closure satisfy its weak signs. -/
theorem closure_coneSector_signs (s : ConeSigns K) :
    closure (coneSector K s) ⊆ closedConeSignRegion K s := by
  apply (isClosed_closedConeSignRegion K s).closure_subset_iff.mpr
  intro x hx w
  have hw := hx.2 w
  cases hsw : s w <;> simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hw ⊢ <;> exact hw.le

/-- The cube map with fixed signs sends strict parameters into the sector interior. -/
theorem coneCubeMap_mem_sector_interior (s : ConeSigns K) (u : ConeParameter K → ℝ)
    (hu : ∀ i, 0 < u i ∧ u i < 1) : coneCubeMap K s u ∈ interior (coneSector K s) := by
  rw [coneSector, interior_inter, (isOpen_coneSignRegion K s).interior_eq]
  refine ⟨coneCubeMap_mem_interior K s u hu, ?_⟩
  intro w
  have hp : 0 < coneRadius K u * expMapBasis (coneUnitParameters K u) w.1 :=
    mul_pos (hu (.inl NumberField.Units.dirichletUnitTheorem.w₀)).1 (expMapBasis_pos _ _)
  dsimp [coneCubeMap]
  cases s w <;> dsimp <;> nlinarith

/-- Changing only the signs of a compact cone parametrization produces every
point in the closure of the prescribed actual sector. -/
theorem closure_coneSector_cube_cover (s : ConeSigns K) {x : mixedSpace K}
    (hx : x ∈ closure (coneSector K s)) :
    ∃ u : ConeParameter K → ℝ, u ∈ Set.Icc 0 1 ∧ coneCubeMap K s u = x := by
  have hxcone : x ∈ closure (normLeOne K) := closure_mono (inter_subset_left) hx
  obtain ⟨s', u, hu, hux⟩ := closure_normLeOne_cube_cover K hxcone
  have hsign := closure_coneSector_signs K s hx
  have hr : 0 ≤ coneRadius K u := hu.1 _
  have hmag := coneCubeMap_normAtAllPlaces K s' u hr
  rw [hux] at hmag
  refine ⟨u, hu, ?_⟩
  apply Prod.ext
  · funext w
    have he := congr_fun hmag w.1
    rw [normAtAllPlaces_apply, normAtPlace_apply_of_isReal w.2] at he
    change |x.1 w| = coneRadius K u * expMapBasis (coneUnitParameters K u) w.1 at he
    change (if s w then (-1 : ℝ) else 1) * coneRadius K u *
      expMapBasis (coneUnitParameters K u) w.1 = x.1 w
    have hs := hsign w
    cases hsw : s w
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      rw [one_mul, ← he, abs_of_nonneg hs]
    · simp only [hsw, ↓reduceIte] at hs ⊢
      rw [neg_one_mul, neg_mul, ← he, abs_of_nonpos hs, neg_neg]
  · simpa only [coneCubeMap] using congr_arg Prod.snd hux

/-- Every actual sector has the required codimension-one Lipschitz boundary. -/
theorem coneSector_has_lipschitz_boundary (s : ConeSigns K) :
    ∃ N : ℕ, ∃ L : ℝ≥0,
    ∃ f : Fin N → (Fin (Module.finrank ℚ K - 1) → ℝ) → mixedSpace K,
      (∀ j, LipschitzOnWith L (f j) (unitBox (Module.finrank ℚ K - 1))) ∧
      ∀ y ∈ frontier (coneSector K s), ∃ j x,
        x ∈ unitBox (Module.finrank ℚ K - 1) ∧ f j x = y := by
  let k := Module.finrank ℚ K - 1
  have hd : Module.finrank ℚ K = k + 1 := by
    have hp := Module.finrank_pos (R := ℚ) (M := K)
    dsimp [k]
    omega
  let e : Fin (k + 1) ≃ ConeParameter K :=
    Fintype.equivOfCardEq (by simpa [coneParameter_card K] using hd.symm)
  let f : Fin 1 → (Fin (k + 1) → ℝ) → mixedSpace K :=
    fun _ x => coneCubeMap K s (fun i => x (e.symm i))
  apply exists_lipschitz_boundary_charts_of_cube (coneSector K s) f
  · intro j
    exact (contDiff_coneCubeMap K s).comp (by fun_prop)
  · intro y hy
    obtain ⟨u, hu, huy⟩ := closure_coneSector_cube_cover K s hy.1
    refine ⟨0, fun i => u (e i), ⟨fun i => hu.1 _, fun i => hu.2 _⟩, ?_⟩
    simpa [f] using huy
  · intro j x hx
    exact coneCubeMap_mem_sector_interior K s _ (fun i => hx _)

end LambertDigits.NumberFields.Binary.TwistedIdeals
