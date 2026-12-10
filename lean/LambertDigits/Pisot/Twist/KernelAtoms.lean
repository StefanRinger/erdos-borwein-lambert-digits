import LambertDigits.Pisot.Twist.KernelConvolution
import LambertDigits.Pisot.Transfer.AdditiveAffineAtoms

/-! # Signed pivot weights in the actual colored revelation fiber

The matrix coefficients carry a separate factor at every pivot. The
normalized reference measures, revelation-record factorization, and
fiber bijections are the existing constructions from Theorem.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Twist

theorem weighted_poisson_fiber_retained_sum
    {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {q : ℕ} {μ ν β : ℝ} (v : Fin q → ℝ) (weights : D → ℕ → ℝ)
    (e : I → Option ℕ) (js : D → List ℕ)
    (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length))
    (M : D → I → Fin q → ℝ)
    (hM : ∀ d d' (i : Fin (js d').length),
      M d (κ.symm ⟨d', i⟩).val =
        if d' = d then (weights d' ((js d').get i) *
          betaPivotWeight β ((js d').get i)) • v else 0)
    (z : poissonFiberValue μ ν e) (d : D) :
    (∑ i : hiddenCoordinate e, (z.val i.val : ℝ) • M d i.val) =
      weightedBetaListsSum β μ ν (weights d) (js d)
        (poissonFiberRowsEquiv μ ν e js κ z d) • v := by
  calc
    _ = ∑ a : Σ d', Fin (js d').length,
        (z.val (κ.symm a).val : ℝ) • M d (κ.symm a).val :=
      Fintype.sum_equiv κ _ _ (fun i => by simp)
    _ = ∑ d', ∑ i : Fin (js d').length,
        (z.val (κ.symm ⟨d', i⟩).val : ℝ) • M d (κ.symm ⟨d', i⟩).val :=
      Fintype.sum_sigma _
    _ = ∑ i : Fin (js d).length,
        (z.val (κ.symm ⟨d, i⟩).val : ℝ) •
          ((weights d ((js d).get i) * betaPivotWeight β ((js d).get i)) • v) := by
      rw [Finset.sum_eq_single d]
      · apply sum_congr rfl
        intro i _
        rw [hM, if_pos rfl]
      · intro d' _ hne
        apply sum_eq_zero
        intro i _
        rw [hM, if_neg hne, smul_zero]
      · intro hnot
        exact (hnot (mem_univ d)).elim
    _ = _ := by
      rw [weighted_beta_lists_sum_eq_sum_fin]
      simp_rw [poisson_fiber_rows_coordinate, smul_smul]
      rw [Finset.sum_smul]
      apply sum_congr rfl
      intro i _
      congr 1
      ring

theorem weighted_poisson_fiber_affine_torus_row
    {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {q : ℕ} {μ ν β : ℝ} (v : Fin q → ℝ) (weights : D → ℕ → ℝ)
    (V : D → Fin q → ℝ) (M : D → I → Fin q → ℝ)
    (e : I → Option ℕ) (js : D → List ℕ)
    (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length))
    (hM : ∀ d d' (i : Fin (js d').length),
      M d (κ.symm ⟨d', i⟩).val =
        if d' = d then (weights d' ((js d').get i) *
          betaPivotWeight β ((js d').get i)) • v else 0)
    (z : poissonFiberValue μ ν e) (d : D) :
    affineTorusPoint V M z.val d = torusRecordTranslation V M e d +
      weightedBetaListsSum β μ ν (weights d) (js d)
        (poissonFiberRowsEquiv μ ν e js κ z d) • v := by
  unfold affineTorusPoint torusRecordTranslation
  rw [poisson_fiber_vector_decomposition e z (V d) (M d),
    weighted_poisson_fiber_retained_sum v weights e js κ M hM z d]

theorem weighted_poisson_fiber_candidates_torus_row
    {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {q : ℕ} {μ ν β : ℝ} (v : Fin q → ℝ) (weights : D → ℕ → ℝ)
    (V : D → Fin q → ℝ) (M : D → I → Fin q → ℝ)
    (P : Finset (D × ℕ)) (offset : D × ℕ → I)
    (hoffset : Set.InjOn offset (↑P : Set (D × ℕ)))
    (hM : ∀ d d' j, (d', j) ∈ P →
      M d (offset (d', j)) =
        if d' = d then (weights d' j * betaPivotWeight β j) • v else 0)
    (e : I → Option ℕ) (hnone : ∀ i, e i = none → i ∈ P.image offset)
    (js : D → List ℕ)
    (hlist : ∀ d j, j ∈ js d ↔ (d, j) ∈ P ∧ e (offset (d, j)) = none)
    (hnodup : ∀ d, (js d).Nodup) (z : poissonFiberValue μ ν e) (d : D) :
    affineTorusPoint V M z.val d = torusRecordTranslation V M e d +
      (∑ i, weights d ((js d).get i) * betaPivotWeight β ((js d).get i) *
        (z.val (offset (d, (js d).get i)) : ℝ)) • v := by
  let κ := poissonPivotIndexEquiv P offset hoffset e hnone js hlist hnodup
  have hcoef : ∀ d d' (i : Fin (js d').length),
      M d (κ.symm ⟨d', i⟩).val =
        if d' = d then (weights d' ((js d').get i) *
          betaPivotWeight β ((js d').get i)) • v else 0 := by
    intro d d' i
    change M d (offset (d', (js d').get i)) = _
    exact hM d d' ((js d').get i) ((hlist d' _).mp (List.get_mem _ _)).1
  rw [weighted_poisson_fiber_affine_torus_row v weights V M e js κ hcoef z d]
  congr 2
  exact weighted_poisson_fiber_row_eq_model_sum (β := β) weights P offset hoffset
    e hnone js hlist hnodup z d

/-- Full joint atom bound on the actual colored reference measure. The
weight at each retained pivot can have its own sign and magnitude. -/
theorem weighted_poisson_color_affine_cube_atom {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 < β)
    (v : Fin q → ℝ) (hv0 : v ≠ 0) (hv : realMatrixMap A v = β • v)
    (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1 / 4) :
    ∃ C_T gap : ℝ, 0 < C_T ∧ 0 < gap ∧
      ∀ (I B D : Type) [Fintype I] [DecidableEq I] [Fintype B] [Fintype D] [DecidableEq D],
      ∀ μ : B → ℝ, ∀ hμ : ∀ b, 0 ≤ μ b,
      ∀ b₀ : B, ∀ ν : ℝ, 1 ≤ μ b₀ → 2 ≤ ν →
      ∀ value : B → ℝ, ∀ weights : D → ℕ → ℝ,
      ∀ K : ℝ, 0 ≤ K →
      ∀ P : Finset (D × ℕ), ∀ offset : D × ℕ → I,
      Set.InjOn offset (↑P : Set (D × ℕ)) →
      ∀ V : D → Fin q → ℝ, ∀ M : D → I → Fin q → ℝ,
      (∀ d d' j, (d', j) ∈ P →
        M d (offset (d', j)) =
          if d' = d then (weights d' j * betaPivotWeight β j) • v else 0) →
      (∀ d j, (d, j) ∈ P → 1 ≤ |value b₀ * weights d j|) →
      (∀ d j, (d, j) ∈ P → |value b₀ * weights d j| ≤ K) →
      ∀ k margin H0 ell : ℕ, 1 ≤ ell →
      (∀ d j t, (d, j) ∈ P → (d, t) ∈ P → j < t → j + k < t) →
      (∀ d j, (d, j) ∈ P → H0 ≤ j ∧ j + margin ≤ ell) →
      (C_T * betaPivotWeight β margin +
        (β / (β - 1)) * ((2 * ν * sqrt (μ b₀)) * K) * betaPivotWeight β k < 1) →
      ((β / (β - 1)) * ((2 * ν * sqrt (μ b₀)) * K) * betaPivotWeight β H0 < gap) →
      ∀ θ : Fin q → ℝ, ∀ words : D → Fin ell → Fin q → Fin J,
      ∀ r : auxiliaryColorCoordinate I B b₀ → ℕ, ∀ e : I → Option ℕ,
      weightedEventMass (colorProductReference μ hμ).mass
        {z | colorAffineCubeWords A J hJ θ ell V M value z = words ∧
          colorCoarseRecord (μ b₀) ν b₀ (P.image offset) z = (r, e)} ≤
      weightedEventMass (colorProductReference μ hμ).mass
        {z | colorCoarseRecord (μ b₀) ν b₀ (P.image offset) z = (r, e)} *
          (2 : ℝ) ^ (-poissonRecordGain (μ b₀) e) := by
  obtain ⟨CT, gap, hCT, hgap, hrow⟩ :=
    weighted_poisson_central_row_atom_on_list A β hβ v hv0 hv J hJ hgrid
  refine ⟨CT, gap, hCT, hgap, ?_⟩
  intro I B D _ _ _ _ _ μ hμ b₀ ν hμ1 hν value weights K hK P offset hoffset
    V M hM hlow hhigh k margin H0 ell hell hsep hpos hnum hsize θ words r e
  apply color_coarse_record_atom μ hμ b₀ ν (P.image offset)
    (colorAffineCubeWords A J hJ θ ell V M value) words r e
  let X : PUnit → (I → ℕ) → (D → Fin ell → Fin q → Fin J) := fun _ a =>
    colorAffineCubeWords A J hJ θ ell V M value ((colorFieldSplit b₀).symm (a, r))
  by_cases he : poissonCoarseRecordAdmissible (μ b₀) ν (P.image offset) e
  · let js := retainedRowsList P offset e
    have hlist : ∀ d j, j ∈ js d ↔ (d, j) ∈ P ∧ e (offset (d, j)) = none :=
      mem_retained_rows_list P offset e
    have hnodup : ∀ d, (js d).Nodup := retained_rows_list_nodup P offset e
    have hnone : ∀ i, e i = none → i ∈ P.image offset :=
      fun i hi => poisson_coarse_record_none_mem (P.image offset) e he i hi
    let κ := poissonPivotIndexEquiv P offset hoffset e hnone js hlist hnodup
    let Va := colorOutsideTranslation V M value b₀ r
    let Ma : D → I → Fin q → ℝ := fun d i => value b₀ • M d i
    let wa : D → ℕ → ℝ := fun d j => value b₀ * weights d j
    have hMa : ∀ d d' j, (d', j) ∈ P →
        Ma d (offset (d', j)) =
          if d' = d then (wa d' j * betaPivotWeight β j) • v else 0 := by
      intro d d' j hj
      dsimp only [Ma, wa]
      rw [hM d d' j hj]
      split_ifs <;> simp [smul_smul, mul_assoc]
    have hcoef : ∀ d d' (i : Fin (js d').length),
        Ma d (κ.symm ⟨d', i⟩).val =
          if d' = d then (wa d' ((js d').get i) *
            betaPivotWeight β ((js d').get i)) • v else 0 := by
      intro d d' i
      change Ma d (offset (d', (js d').get i)) = _
      exact hMa d d' ((js d').get i) ((hlist d' _).mp (List.get_mem _ _)).1
    let E : ∀ d, centralListsValues (μ b₀) ν (js d) → Prop := fun d z =>
      cubeItinerary A J hJ θ
        (torusQuotient (torusRecordTranslation Va Ma e d +
          weightedBetaListsSum β (μ b₀) ν (wa d) (js d) z • v)) ell 0 = words d
    apply poisson_coarse_record_atom_of_row_caps (by linarith : 0 < μ b₀)
      hν (P.image offset) X PUnit.unit words e js κ E
    · intro d
      have h := hrow (μ b₀) ν hμ1 hν K hK (wa d) (js d) k margin H0 ell hell
        (retained_rows_list_distance P offset e k hsep d)
        (fun j hj => (hpos d j ((hlist d j).mp hj).1).1)
        (fun j hj => (hpos d j ((hlist d j).mp hj).1).2)
        (fun j hj => hlow d j ((hlist d j).mp hj).1)
        (fun j hj => hhigh d j ((hlist d j).mp hj).1)
        hnum hsize θ (torusRecordTranslation Va Ma e d) 0 (words d)
      apply le_trans ?_ h
      apply Finset.sum_le_sum
      intro z _
      dsimp only [E]
      simp only [zero_add]
      split_ifs <;> exact le_rfl
    · intro z hz d
      change cubeItinerary A J hJ θ
        (torusQuotient (torusRecordTranslation Va Ma e d +
          weightedBetaListsSum β (μ b₀) ν (wa d) (js d)
            (poissonFiberRowsEquiv (μ b₀) ν e js
              (poissonPivotIndexEquiv P offset hoffset e hnone js hlist hnodup) z d) • v))
        ell 0 = words d
      have hzword := congrFun hz d
      change cubeItinerary A J hJ θ
        (torusQuotient (colorAffinePoint V M value
          ((colorFieldSplit b₀).symm (z.val, r)) d)) ell 0 = words d at hzword
      rw [color_affine_point_split] at hzword
      change cubeItinerary A J hJ θ (torusQuotient (affineTorusPoint Va Ma z.val d))
        ell 0 = words d at hzword
      rw [weighted_poisson_fiber_affine_torus_row v wa Va Ma e js κ hcoef z d] at hzword
      exact hzword
  · exact poisson_coarse_record_atom_inadmissible (hμ b₀) (P.image offset)
      X PUnit.unit words e _ he

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.weighted_poisson_fiber_candidates_torus_row
#print axioms LambertDigits.Pisot.Twist.weighted_poisson_color_affine_cube_atom
