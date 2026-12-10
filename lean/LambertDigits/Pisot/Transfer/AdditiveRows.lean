import LambertDigits.Pisot.Transfer.ColorRevelation

/-!
# Deterministic affine rows on the actual record fiber

The scalar revelation decomposition from the entropy frame is applied coordinatewise to
the torus lift. Retained candidates generate exactly one eigenline sum per
row; the other colors form a fixed external shift.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

theorem poisson_fiber_vector_decomposition {I : Type} [Fintype I] [DecidableEq I]
    {q : ℕ} {μ ν : ℝ} (e : I → Option ℕ) (z : poissonFiberValue μ ν e)
    (V : Fin q → ℝ) (M : I → Fin q → ℝ) :
    V + ∑ i, (z.val i : ℝ) • M i =
      (V + ∑ i, ((e i).getD 0 : ℝ) • M i) +
        ∑ i : hiddenCoordinate e, (z.val i.val : ℝ) • M i.val := by
  funext k
  have h := poisson_fiber_linear_decomposition e z (V k) (fun i => M i k)
  simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h

theorem poisson_fiber_retained_vector_sum
    {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {q : ℕ} {μ ν β c : ℝ} (v : Fin q → ℝ)
    (e : I → Option ℕ) (js : D → List ℕ)
    (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length))
    (M : D → I → Fin q → ℝ)
    (hM : ∀ d d' (i : Fin (js d').length),
      M d (κ.symm ⟨d', i⟩).val =
        if d' = d then (c * betaPivotWeight β ((js d').get i)) • v else 0)
    (z : poissonFiberValue μ ν e) (d : D) :
    (∑ i : hiddenCoordinate e, (z.val i.val : ℝ) • M d i.val) =
      (c * betaListsSum β μ ν (js d) (poissonFiberRowsEquiv μ ν e js κ z d)) • v := by
  calc
    _ = ∑ a : Σ d', Fin (js d').length,
        (z.val (κ.symm a).val : ℝ) • M d (κ.symm a).val :=
      Fintype.sum_equiv κ _ _ (fun i => by simp)
    _ = ∑ d', ∑ i : Fin (js d').length,
        (z.val (κ.symm ⟨d', i⟩).val : ℝ) • M d (κ.symm ⟨d', i⟩).val :=
      Fintype.sum_sigma _
    _ = ∑ i : Fin (js d).length,
        (z.val (κ.symm ⟨d, i⟩).val : ℝ) •
          ((c * betaPivotWeight β ((js d).get i)) • v) := by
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
      rw [beta_lists_sum_eq_sum_fin]
      simp_rw [poisson_fiber_rows_coordinate, smul_smul]
      rw [Finset.mul_sum, Finset.sum_smul]
      apply sum_congr rfl
      intro i _
      congr 1
      ring

def affineTorusPoint {I D : Type} [Fintype I] {q : ℕ}
    (V : D → Fin q → ℝ) (M : D → I → Fin q → ℝ) (z : I → ℕ) (d : D) : Fin q → ℝ :=
  V d + ∑ i, (z i : ℝ) • M d i

def torusRecordTranslation {I D : Type} [Fintype I] {q : ℕ}
    (V : D → Fin q → ℝ) (M : D → I → Fin q → ℝ)
    (e : I → Option ℕ) (d : D) : Fin q → ℝ :=
  V d + ∑ i, ((e i).getD 0 : ℝ) • M d i

theorem poisson_fiber_affine_torus_row
    {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {q : ℕ} {μ ν β c : ℝ} (v : Fin q → ℝ)
    (V : D → Fin q → ℝ) (M : D → I → Fin q → ℝ)
    (e : I → Option ℕ) (js : D → List ℕ)
    (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length))
    (hM : ∀ d d' (i : Fin (js d').length),
      M d (κ.symm ⟨d', i⟩).val =
        if d' = d then (c * betaPivotWeight β ((js d').get i)) • v else 0)
    (z : poissonFiberValue μ ν e) (d : D) :
    affineTorusPoint V M z.val d = torusRecordTranslation V M e d +
      (c * betaListsSum β μ ν (js d) (poissonFiberRowsEquiv μ ν e js κ z d)) • v := by
  unfold affineTorusPoint torusRecordTranslation
  rw [poisson_fiber_vector_decomposition e z (V d) (M d),
    poisson_fiber_retained_vector_sum v e js κ M hM z d]

/-- The sparse coefficients are checked on the original candidates,
then transported through the already constructed genuine index map. -/
theorem poisson_fiber_candidates_torus_row
    {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {q : ℕ} {μ ν β c : ℝ} (v : Fin q → ℝ)
    (V : D → Fin q → ℝ) (M : D → I → Fin q → ℝ)
    (P : Finset (D × ℕ)) (offset : D × ℕ → I)
    (hoffset : Set.InjOn offset (↑P : Set (D × ℕ)))
    (hM : ∀ d d' j, (d', j) ∈ P →
      M d (offset (d', j)) = if d' = d then (c * betaPivotWeight β j) • v else 0)
    (e : I → Option ℕ) (hnone : ∀ i, e i = none → i ∈ P.image offset)
    (js : D → List ℕ)
    (hlist : ∀ d j, j ∈ js d ↔ (d, j) ∈ P ∧ e (offset (d, j)) = none)
    (hnodup : ∀ d, (js d).Nodup) (z : poissonFiberValue μ ν e) (d : D) :
    affineTorusPoint V M z.val d = torusRecordTranslation V M e d +
      (c * (∑ i, betaPivotWeight β ((js d).get i) *
        (z.val (offset (d, (js d).get i)) : ℝ))) • v := by
  let κ := poissonPivotIndexEquiv P offset hoffset e hnone js hlist hnodup
  have hcoef : ∀ d d' (i : Fin (js d').length),
      M d (κ.symm ⟨d', i⟩).val =
        if d' = d then (c * betaPivotWeight β ((js d').get i)) • v else 0 := by
    intro d d' i
    change M d (offset (d', (js d').get i)) = _
    exact hM d d' ((js d').get i) ((hlist d' _).mp (List.get_mem _ _)).1
  rw [poisson_fiber_affine_torus_row v V M e js κ hcoef z d]
  congr 2
  exact congrArg (fun t : ℝ => c * t)
    (beta_poisson_fiber_row_eq_model_sum (β := β) P offset hoffset e hnone js hlist hnodup z d)

def colorAffinePoint {I B D : Type} [Fintype I] [Fintype B] {q : ℕ}
    (V : D → Fin q → ℝ) (M : D → I → Fin q → ℝ) (value : B → ℝ)
    (z : I × B → ℕ) (d : D) : Fin q → ℝ :=
  V d + ∑ ib : I × B, (value ib.2 * (z ib : ℝ)) • M d ib.1

def colorOutsideTranslation {I B D : Type} [Fintype I] [Fintype B] {q : ℕ}
    (V : D → Fin q → ℝ) (M : D → I → Fin q → ℝ) (value : B → ℝ) (b₀ : B)
    (r : auxiliaryColorCoordinate I B b₀ → ℕ) (d : D) : Fin q → ℝ :=
  V d + ∑ ib : auxiliaryColorCoordinate I B b₀,
    (value ib.2.val * (r ib : ℝ)) • M d ib.1

/-- A fixed outer field contains every other color. Its contribution is
fixed before conditioning on the active central counters. -/
theorem color_affine_point_split {I B D : Type} [Fintype I] [Fintype B] {q : ℕ}
    (V : D → Fin q → ℝ) (M : D → I → Fin q → ℝ) (value : B → ℝ) (b₀ : B)
    (a : I → ℕ) (r : auxiliaryColorCoordinate I B b₀ → ℕ) (d : D) :
    colorAffinePoint V M value ((colorFieldSplit b₀).symm (a, r)) d =
      affineTorusPoint (colorOutsideTranslation V M value b₀ r)
        (fun d i => value b₀ • M d i) a d := by
  have ha (i : I) : (colorFieldSplit b₀).symm (a, r) (i, b₀) = a i := by
    simp [colorFieldSplit]
  have hr (i : I) (b : {b : B // b ≠ b₀}) :
      (colorFieldSplit b₀).symm (a, r) (i, b.val) = r (i, b) := by
    simp [colorFieldSplit, b.property]
  unfold colorAffinePoint affineTorusPoint colorOutsideTranslation
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_eq_add_sum_subtype_ne
    (fun b => (value b * (((colorFieldSplit b₀).symm (a, r)) (_, b) : ℝ)) • M d _) b₀]
  simp_rw [ha, hr, smul_smul]
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type]
  simp_rw [mul_comm (value b₀)]
  abel

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.poisson_fiber_candidates_torus_row
#print axioms LambertDigits.Pisot.Transfer.color_affine_point_split
