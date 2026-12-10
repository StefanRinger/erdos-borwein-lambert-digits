import LambertDigits.Pisot.Transfer.AdditiveRows
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ExampleArithmeticAssembly

/-!
# The full affine colored cube-atom bound

All retained lists, fiber coordinates, fixed external color shifts, and
record translations have been constructed. The theorem requires only the
actual candidate geometry of the linear read matrix.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

def colorAffineCubeWords {I B D : Type} [Fintype I] [Fintype B] {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J) (θ : Fin q → ℝ) (ell : ℕ)
    (V : D → Fin q → ℝ) (M : D → I → Fin q → ℝ) (value : B → ℝ)
    (z : I × B → ℕ) : D → Fin ell → Fin q → Fin J :=
  fun d => cubeItinerary A J hJ θ (torusQuotient (colorAffinePoint V M value z d)) ell 0

theorem poisson_color_affine_cube_atom {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 < β)
    (v : Fin q → ℝ) (hv0 : v ≠ 0) (hv : realMatrixMap A v = β • v)
    (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1 / 4) :
    ∃ C_T gap : ℝ, 0 < C_T ∧ 0 < gap ∧
      ∀ (I B D : Type) [Fintype I] [DecidableEq I] [Fintype B] [Fintype D] [DecidableEq D],
      ∀ μ : B → ℝ, ∀ hμ : ∀ b, 0 ≤ μ b,
      ∀ b₀ : B, ∀ ν : ℝ, 1 ≤ μ b₀ → 2 ≤ ν →
      ∀ value : B → ℝ, value b₀ ≠ 0 →
      ∀ P : Finset (D × ℕ), ∀ offset : D × ℕ → I,
      Set.InjOn offset (↑P : Set (D × ℕ)) →
      ∀ V : D → Fin q → ℝ, ∀ M : D → I → Fin q → ℝ,
      (∀ d d' j, (d', j) ∈ P →
        M d (offset (d', j)) = if d' = d then betaPivotWeight β j • v else 0) →
      ∀ k margin H0 ell : ℕ, 1 ≤ ell →
      (∀ d j t, (d, j) ∈ P → (d, t) ∈ P → j < t → j + k < t) →
      (∀ d j, (d, j) ∈ P → H0 ≤ j ∧ j + margin ≤ ell) →
      ((C_T / |value b₀|) * betaPivotWeight β margin +
        (β / (β - 1)) * (2 * ν * sqrt (μ b₀)) * betaPivotWeight β k < 1) →
      ((β / (β - 1)) * (2 * ν * sqrt (μ b₀)) * betaPivotWeight β H0 < gap / |value b₀|) →
      ∀ θ : Fin q → ℝ, ∀ words : D → Fin ell → Fin q → Fin J,
      ∀ r : auxiliaryColorCoordinate I B b₀ → ℕ, ∀ e : I → Option ℕ,
      weightedEventMass (colorProductReference μ hμ).mass
        {z | colorAffineCubeWords A J hJ θ ell V M value z = words ∧
          colorCoarseRecord (μ b₀) ν b₀ (P.image offset) z = (r, e)} ≤
      weightedEventMass (colorProductReference μ hμ).mass
        {z | colorCoarseRecord (μ b₀) ν b₀ (P.image offset) z = (r, e)} *
          (2 : ℝ) ^ (-poissonRecordGain (μ b₀) e) := by
  obtain ⟨CT, gap, hCT, hgap, hactive⟩ := poisson_cube_array_record A β hβ v hv0 hv J hJ hgrid
  refine ⟨CT, gap, hCT, hgap, ?_⟩
  intro I B D _ _ _ _ _ μ hμ b₀ ν hμ1 hν value hc P offset hoffset V M hM
    k margin H0 ell hell hsep hpos hnum hsize θ words r e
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
    let Va := colorOutsideTranslation V M value b₀ r
    let Ma : D → I → Fin q → ℝ := fun d i => value b₀ • M d i
    have hMa : ∀ d d' j, (d', j) ∈ P →
        Ma d (offset (d', j)) =
          if d' = d then (value b₀ * betaPivotWeight β j) • v else 0 := by
      intro d d' j hj
      dsimp only [Ma]
      rw [hM d d' j hj]
      split_ifs <;> simp [smul_smul]
    apply hactive I D PUnit (D → Fin ell → Fin q → Fin J)
      (μ b₀) ν hμ1 hν (value b₀) hc P offset hoffset X PUnit.unit words e he
      js hlist hnodup k margin H0 ell hell
      (retained_rows_list_distance P offset e k hsep)
      (fun d j hj => (hpos d j ((hlist d j).mp hj).1).1)
      (fun d j hj => (hpos d j ((hlist d j).mp hj).1).2)
      hnum hsize θ (torusRecordTranslation Va Ma e) (fun _ => 0) words
    intro z hz d
    have hzword := congrFun hz d
    change cubeItinerary A J hJ θ
      (torusQuotient (colorAffinePoint V M value ((colorFieldSplit b₀).symm (z.val, r)) d))
      ell 0 = words d at hzword
    rw [color_affine_point_split] at hzword
    change cubeItinerary A J hJ θ (torusQuotient (affineTorusPoint Va Ma z.val d))
      ell 0 = words d at hzword
    rw [poisson_fiber_candidates_torus_row v Va Ma P offset hoffset hMa e hnone
      js hlist hnodup z d] at hzword
    simpa only [zero_add] using hzword
  · exact poisson_coarse_record_atom_inadmissible (hμ b₀) (P.image offset)
      X PUnit.unit words e _ he

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.poisson_color_affine_cube_atom
