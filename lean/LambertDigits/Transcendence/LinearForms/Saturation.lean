import LambertDigits.Transcendence.LinearForms.SaturationLattice
import LambertDigits.Transcendence.LinearForms.Assumptions

/-!
# Finite saturation in a fixed real number field

The maximal choice is made under a fixed conjugate
majorant; neither a Diophantine bound nor Baker is assumed.
-/

noncomputable section

namespace LambertDigits.Transcendence.LinearForms

structure SaturationCandidate (K : Subfield ℝ) (X Y H : ℝ) (w : K × K) : Prop where
  left_integral : IsIntegral ℤ w.1
  right_integral : IsIntegral ℤ w.2
  left_gt : 1 < (w.1 : ℝ)
  right_gt : 1 < (w.2 : ℝ)
  left_bound : ∀ σ : K →+* ℂ, ‖σ w.1‖ ≤ H
  right_bound : ∀ σ : K →+* ℂ, ‖σ w.2‖ ≤ H
  coefficients : ∃ (A D : ℕ) (E : ℤ), 1 ≤ A ∧ 1 ≤ D ∧ E ≤ 0 ∧
    X = (A : ℝ) * Real.log (w.1 : ℝ) + (E : ℝ) * Real.log (w.2 : ℝ) ∧
    Y = (D : ℝ) * Real.log (w.2 : ℝ)

theorem square_root_embedding_bound {K : Type*} [Field K] {w u : K} {H : ℝ}
    (hH : 1 ≤ H) (hsq : w ^ 2 = u)
    (hu : ∀ σ : K →+* ℂ, ‖σ u‖ ≤ H) :
    ∀ σ : K →+* ℂ, ‖σ w‖ ≤ H := by
  intro σ
  have hsq' : ‖σ w‖ ^ 2 = ‖σ u‖ := by rw [← norm_pow, ← map_pow, hsq]
  have hh := hu σ
  nlinarith [norm_nonneg (σ w)]

theorem square_root_product_embedding_bound {K : Type*} [Field K] {w u v : K} {H : ℝ}
    (hH : 1 ≤ H) (hsq : w ^ 2 = u * v)
    (hu : ∀ σ : K →+* ℂ, ‖σ u‖ ≤ H)
    (hv : ∀ σ : K →+* ℂ, ‖σ v‖ ≤ H) :
    ∀ σ : K →+* ℂ, ‖σ w‖ ≤ H := by
  intro σ
  have hsq' : ‖σ w‖ ^ 2 = ‖σ u‖ * ‖σ v‖ := by
    rw [← norm_pow, ← map_pow, hsq, map_mul, norm_mul]
  have hh := mul_le_mul (hu σ) (hv σ) (norm_nonneg (σ v)) (by linarith : 0 ≤ H)
  nlinarith [norm_nonneg (σ w)]

theorem SaturationCandidate.sqrt_left {K : Subfield ℝ} {X Y H : ℝ} {w : K × K}
    (h : SaturationCandidate K X Y H w) (hH : 1 ≤ H)
    (hr : Real.sqrt (w.1 : ℝ) ∈ K) :
    SaturationCandidate K X Y H (⟨Real.sqrt (w.1 : ℝ), hr⟩, w.2) := by
  let u : K := ⟨Real.sqrt (w.1 : ℝ), hr⟩
  have hu2 : u ^ 2 = w.1 := by
    apply Subtype.ext
    exact Real.sq_sqrt (by linarith [h.left_gt])
  refine ⟨IsIntegral.of_pow (by norm_num : 0 < (2 : ℕ)) (hu2.symm ▸ h.left_integral),
    h.right_integral, ?_, h.right_gt,
    square_root_embedding_bound hH hu2 h.left_bound, h.right_bound, ?_⟩
  · exact (Real.lt_sqrt (by norm_num)).mpr (by simpa using h.left_gt)
  · obtain ⟨A, D, E, hA, hD, hE, hX, hY⟩ := h.coefficients
    refine ⟨2 * A, D, E, by omega, hD, hE, ?_, hY⟩
    change X = (2 * A : ℕ) * Real.log (Real.sqrt (w.1 : ℝ)) +
      (E : ℝ) * Real.log (w.2 : ℝ)
    rw [Real.log_sqrt (by linarith [h.left_gt])]
    push_cast
    linarith

theorem SaturationCandidate.sqrt_right {K : Subfield ℝ} {X Y H : ℝ} {w : K × K}
    (h : SaturationCandidate K X Y H w) (hH : 1 ≤ H)
    (hr : Real.sqrt (w.2 : ℝ) ∈ K) :
    SaturationCandidate K X Y H (w.1, ⟨Real.sqrt (w.2 : ℝ), hr⟩) := by
  let v : K := ⟨Real.sqrt (w.2 : ℝ), hr⟩
  have hv2 : v ^ 2 = w.2 := by
    apply Subtype.ext
    exact Real.sq_sqrt (by linarith [h.right_gt])
  refine ⟨h.left_integral,
    IsIntegral.of_pow (by norm_num : 0 < (2 : ℕ)) (hv2.symm ▸ h.right_integral),
    h.left_gt, ?_, h.left_bound, square_root_embedding_bound hH hv2 h.right_bound, ?_⟩
  · exact (Real.lt_sqrt (by norm_num)).mpr (by simpa using h.right_gt)
  · obtain ⟨A, D, E, hA, hD, hE, hX, hY⟩ := h.coefficients
    refine ⟨A, 2 * D, 2 * E, hA, by omega, by omega, ?_, ?_⟩
    · change X = (A : ℝ) * Real.log (w.1 : ℝ) +
        ((2 * E : ℤ) : ℝ) * Real.log (Real.sqrt (w.2 : ℝ))
      rw [Real.log_sqrt (by linarith [h.right_gt])]
      push_cast
      linarith
    · change Y = ((2 * D : ℕ) : ℝ) * Real.log (Real.sqrt (w.2 : ℝ))
      rw [Real.log_sqrt (by linarith [h.right_gt])]
      push_cast
      linarith

theorem SaturationCandidate.sqrt_product {K : Subfield ℝ} {X Y H : ℝ} {w : K × K}
    (h : SaturationCandidate K X Y H w) (hH : 1 ≤ H)
    (hr : Real.sqrt ((w.1 : ℝ) * (w.2 : ℝ)) ∈ K) :
    SaturationCandidate K X Y H (⟨Real.sqrt ((w.1 : ℝ) * (w.2 : ℝ)), hr⟩, w.2) := by
  let u : K := ⟨Real.sqrt ((w.1 : ℝ) * (w.2 : ℝ)), hr⟩
  have hp : 0 < (w.1 : ℝ) * (w.2 : ℝ) := mul_pos (by linarith [h.left_gt])
    (by linarith [h.right_gt])
  have hu2 : u ^ 2 = w.1 * w.2 := by
    apply Subtype.ext
    exact Real.sq_sqrt hp.le
  refine ⟨IsIntegral.of_pow (by norm_num : 0 < (2 : ℕ))
      (hu2.symm ▸ h.left_integral.mul h.right_integral),
    h.right_integral, ?_, h.right_gt,
    square_root_product_embedding_bound hH hu2 h.left_bound h.right_bound, h.right_bound, ?_⟩
  · apply (Real.lt_sqrt (by norm_num)).mpr
    nlinarith [h.left_gt, h.right_gt]
  · obtain ⟨A, D, E, hA, hD, hE, hX, hY⟩ := h.coefficients
    refine ⟨2 * A, D, E - (A : ℤ), by omega, hD, by omega, ?_, hY⟩
    change X = ((2 * A : ℕ) : ℝ) * Real.log (Real.sqrt ((w.1 : ℝ) * (w.2 : ℝ))) +
      ((E - (A : ℤ) : ℤ) : ℝ) * Real.log (w.2 : ℝ)
    rw [Real.log_sqrt hp.le, Real.log_mul (by linarith [h.left_gt])
      (by linarith [h.right_gt])]
    push_cast
    nlinarith

/-- Maximal choice in the finite candidate set. -/
theorem exists_saturated_candidate (K : Subfield ℝ) [NumberField K]
    {X Y H : ℝ} (hH : 1 ≤ H) (hX : X ≠ 0) (hirr : Irrational (Y / X))
    (hne : ∃ w : K × K, SaturationCandidate K X Y H w) :
    ∃ w : K × K, SaturationCandidate K X Y H w ∧
      Real.sqrt (w.1 : ℝ) ∉ K ∧ Real.sqrt (w.2 : ℝ) ∉ K ∧
      Real.sqrt ((w.1 : ℝ) * (w.2 : ℝ)) ∉ K := by
  classical
  let S : Set (K × K) := {w | SaturationCandidate K X Y H w}
  have hfinite : S.Finite := by
    apply ((NumberField.Embeddings.finite_of_norm_le K ℂ H).prod
      (NumberField.Embeddings.finite_of_norm_le K ℂ H)).subset
    intro w hw
    exact ⟨⟨hw.left_integral, hw.left_bound⟩, ⟨hw.right_integral, hw.right_bound⟩⟩
  let f : K × K → Submodule ℤ ℝ :=
    fun w => integerPairSpan (Real.log (w.1 : ℝ)) (Real.log (w.2 : ℝ))
  obtain ⟨w, hw, hmax⟩ := hfinite.exists_maximalFor f S hne
  have hw' : SaturationCandidate K X Y H w := hw
  have hind : ∀ m n : ℤ,
      (m : ℝ) * Real.log (w.1 : ℝ) + (n : ℝ) * Real.log (w.2 : ℝ) = 0 →
        m = 0 ∧ n = 0 := by
    obtain ⟨A, D, E, _hA, _hD, _hE, hx, hy⟩ := hw'.coefficients
    intro m n hh
    exact triangular_int_relation_eq_zero hirr hX (Real.log_pos hw'.right_gt).ne' hx hy hh
  refine ⟨w, hw', ?_, ?_, ?_⟩
  · intro hr
    let w' : K × K := (⟨Real.sqrt (w.1 : ℝ), hr⟩, w.2)
    have hw'new : w' ∈ S := hw'.sqrt_left hH hr
    have hstrict : f w < f w' := by
      dsimp [f, w']
      rw [Real.log_sqrt (by linarith [hw'.left_gt])]
      simpa using integerPairSpan_half_add_strict hind 0
    exact (not_le_of_gt hstrict) (hmax hw'new hstrict.le)
  · intro hr
    let w' : K × K := (w.1, ⟨Real.sqrt (w.2 : ℝ), hr⟩)
    have hw'new : w' ∈ S := hw'.sqrt_right hH hr
    have hstrict : f w < f w' := by
      dsimp [f, w']
      rw [Real.log_sqrt (by linarith [hw'.right_gt])]
      exact integerPairSpan_half_right_strict hind
    exact (not_le_of_gt hstrict) (hmax hw'new hstrict.le)
  · intro hr
    let w' : K × K := (⟨Real.sqrt ((w.1 : ℝ) * (w.2 : ℝ)), hr⟩, w.2)
    have hw'new : w' ∈ S := hw'.sqrt_product hH hr
    have hstrict : f w < f w' := by
      dsimp [f, w']
      rw [Real.log_sqrt (mul_nonneg (by linarith [hw'.left_gt])
        (by linarith [hw'.right_gt])),
        Real.log_mul (by linarith [hw'.left_gt]) (by linarith [hw'.right_gt])]
      simpa using integerPairSpan_half_add_strict hind 1
    exact (not_le_of_gt hstrict) (hmax hw'new hstrict.le)

/-- The entire saturation step inside a given number field. -/
theorem saturated_pair_in_numberField (K : Subfield ℝ) [NumberField K]
    (u₀ v₀ : K) (hui : IsIntegral ℤ u₀) (hvi : IsIntegral ℤ v₀)
    (hu : 1 < (u₀ : ℝ)) (hv : 1 < (v₀ : ℝ))
    (hirr : Irrational (Real.log (v₀ : ℝ) / Real.log (u₀ : ℝ))) :
    ∃ (b : BakerPair) (A D : ℕ) (E : ℤ),
      1 ≤ A ∧ 1 ≤ D ∧ E ≤ 0 ∧
      Real.log (u₀ : ℝ) = (A : ℝ) * Real.log (b.u : ℝ) +
        (E : ℝ) * Real.log (b.v : ℝ) ∧
      Real.log (v₀ : ℝ) = (D : ℝ) * Real.log (b.v : ℝ) := by
  let H : ℝ := max 1 (max (NumberField.house u₀) (NumberField.house v₀))
  have hH : 1 ≤ H := le_max_left _ _
  have hbase : SaturationCandidate K (Real.log (u₀ : ℝ)) (Real.log (v₀ : ℝ)) H (u₀, v₀) := by
    refine ⟨hui, hvi, hu, hv, ?_, ?_, 1, 1, 0, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro σ
      exact (NumberField.norm_embedding_le_house u₀ σ).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · intro σ
      exact (NumberField.norm_embedding_le_house v₀ σ).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · simp
    · simp
  obtain ⟨w, hw, hru, hrv, hruv⟩ := exists_saturated_candidate K hH (Real.log_pos hu).ne'
    hirr ⟨(u₀, v₀), hbase⟩
  let b : BakerPair := {
    K := K
    numberField := inferInstance
    u := w.1
    v := w.2
    u_integral := hw.left_integral.algebraMap
    v_integral := hw.right_integral.algebraMap
    u_gt_one := hw.left_gt
    v_gt_one := hw.right_gt
    degree := Module.finrank ℚ K
    degree_pos := Module.finrank_pos
    degree_eq := rfl
    root_independent := sqrt_pair_linearIndependent K w.1.property w.2.property
      (by linarith [hw.left_gt]) (by linarith [hw.right_gt]) hru hrv hruv }
  obtain ⟨A, D, E, hA, hD, hE, hX, hY⟩ := hw.coefficients
  exact ⟨b, A, D, E, hA, hD, hE, hX, hY⟩

/-- Complete saturation reduction for the original input data. -/
theorem saturation_reduction : saturationReduction := by
  intro β a hβi hβ ha hirr
  let F : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {β}
  letI : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hβi.tower_top
  letI : NumberField F := {}
  let K : Subfield ℝ := F.toSubfield
  letI : NumberField K := inferInstanceAs (NumberField F)
  have hβK : β ∈ K := IntermediateField.subset_adjoin ℚ {β} (by simp)
  let u₀ : K := ⟨(a : ℝ), natCast_mem K a⟩
  let v₀ : K := ⟨β, hβK⟩
  have hui : IsIntegral ℤ u₀ :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℝ)).mp
      (isIntegral_natCast a)
  have hvi : IsIntegral ℤ v₀ :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := K) (B := ℝ)).mp hβi
  apply saturated_pair_in_numberField K u₀ v₀ hui hvi
  · change (1 : ℝ) < (a : ℝ)
    exact_mod_cast (show 1 < a by omega)
  · exact hβ
  · exact hirr

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.square_root_embedding_bound
#print axioms LambertDigits.Transcendence.LinearForms.square_root_product_embedding_bound
#print axioms LambertDigits.Transcendence.LinearForms.SaturationCandidate.sqrt_left
#print axioms LambertDigits.Transcendence.LinearForms.SaturationCandidate.sqrt_right
#print axioms LambertDigits.Transcendence.LinearForms.SaturationCandidate.sqrt_product
#print axioms LambertDigits.Transcendence.LinearForms.exists_saturated_candidate
#print axioms LambertDigits.Transcendence.LinearForms.saturated_pair_in_numberField
#print axioms LambertDigits.Transcendence.LinearForms.saturation_reduction
