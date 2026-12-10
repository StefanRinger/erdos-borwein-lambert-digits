import LambertDigits.Pisot.Twist.KernelTower
import LambertDigits.Pisot.Transfer.AdditiveReferenceRows

/-!
# The actual Poisson fiber and the weighted finite convolution

The new list of signed summands is identified with the existing central
product law. The tower bound therefore concerns the same counts as
those used in the arithmetic revelation.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Digits.Foundation.Pivot
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Twist

def weightedBetaListsSum (β μ ν : ℝ) (w : ℕ → ℝ) :
    (js : List ℕ) → centralListsValues μ ν js → ℝ
  | [], _ => 0
  | j :: js, z => w j * betaPivotWeight β j * (z.1 : ℕ) +
      weightedBetaListsSum β μ ν w js z.2

theorem weighted_beta_lists_sum_congr (β μ ν : ℝ) (w v : ℕ → ℝ)
    (js : List ℕ) (h : ∀ j ∈ js, w j = v j) (z : centralListsValues μ ν js) :
    weightedBetaListsSum β μ ν w js z =
      weightedBetaListsSum β μ ν v js z := by
  induction js with
  | nil => rfl
  | cons j js ih =>
      change w j * betaPivotWeight β j * (z.1 : ℕ) +
        weightedBetaListsSum β μ ν w js z.2 =
        v j * betaPivotWeight β j * (z.1 : ℕ) +
          weightedBetaListsSum β μ ν v js z.2
      rw [h j (by simp), ih (fun t ht => h t (by simp [ht])) z.2]

def nonzeroWeightExtension (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  if w j = 0 then 1 else w j

theorem nonzeroWeightExtension_ne_zero (w : ℕ → ℝ) (j : ℕ) :
    nonzeroWeightExtension w j ≠ 0 := by
  unfold nonzeroWeightExtension
  split_ifs with h <;> simp_all

theorem nonzeroWeightExtension_eq {w : ℕ → ℝ} {j : ℕ} (hj : 1 ≤ |w j|) :
    nonzeroWeightExtension w j = w j := by
  have hw : w j ≠ 0 := by
    intro h
    rw [h, abs_zero] at hj
    linarith
  exact if_neg hw

theorem weightedPoissonSummand_expectation {μ ν β : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (hβ : 1 < β)
    (w : ℕ → ℝ) (hw : ∀ j, w j ≠ 0) (j : ℕ) (g : ℝ → ℝ) :
    (∑ x ∈ (weightedPoissonSummand hμ hν hβ w hw j).support,
      (weightedPoissonSummand hμ hν hβ w hw j).mass x * g x) =
      ∑ n : centralValue μ ν, poissonCentralWeight μ ν n *
        g (w j * betaPivotWeight β j * (n : ℕ)) := by
  rw [weightedPoissonSummand, signedPoissonSummand_expectation,
    ← Finset.sum_coe_sort]

theorem weighted_lists_expectation_eq_convolution {μ ν β : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (hβ : 1 < β)
    (w : ℕ → ℝ) (hw : ∀ j, w j ≠ 0) (js : List ℕ) (g : ℝ → ℝ) :
    (∑ z : centralListsValues μ ν js, centralListsMass μ ν js z *
      g (weightedBetaListsSum β μ ν w js z)) =
      finiteSumEventMass (weightedPoissonList hμ hν hβ w hw js) g := by
  induction js generalizing g with
  | nil => simp [centralListsValues, centralListsMass,
      weightedBetaListsSum, weightedPoissonList, finiteSumEventMass]
  | cons j js ih =>
      change (∑ z : centralValue μ ν × centralListsValues μ ν js,
        (poissonCentralWeight μ ν z.1 * centralListsMass μ ν js z.2) *
          g (w j * betaPivotWeight β j * (z.1 : ℕ) +
            weightedBetaListsSum β μ ν w js z.2)) = _
      rw [Fintype.sum_prod_type]
      simp_rw [mul_assoc]
      change _ = ∑ x ∈ (weightedPoissonSummand hμ hν hβ w hw j).support,
        (weightedPoissonSummand hμ hν hβ w hw j).mass x *
          finiteSumEventMass (weightedPoissonList hμ hν hβ w hw js) (fun y => g (x + y))
      calc
        _ = ∑ n : centralValue μ ν, poissonCentralWeight μ ν n *
            finiteSumEventMass (weightedPoissonList hμ hν hβ w hw js)
              (fun y => g (w j * betaPivotWeight β j * (n : ℕ) + y)) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [← Finset.mul_sum]
          congr 1
          simpa only [mul_assoc] using
            ih (fun y => g (w j * betaPivotWeight β j * (n : ℕ) + y))
        _ = _ := (weightedPoissonSummand_expectation hμ hν hβ w hw j
          (fun x => finiteSumEventMass (weightedPoissonList hμ hν hβ w hw js)
            (fun y => g (x + y)))).symm

theorem weighted_beta_lists_sum_eq_sum_fin (β μ ν : ℝ) (w : ℕ → ℝ)
    (js : List ℕ) (z : centralListsValues μ ν js) :
    weightedBetaListsSum β μ ν w js z =
      ∑ i, w (js.get i) * betaPivotWeight β (js.get i) *
        (centralListsEquivFin μ ν js z i : ℕ) := by
  induction js with
  | nil => simp [weightedBetaListsSum]
  | cons j js ih =>
      change w j * betaPivotWeight β j * (z.1 : ℕ) +
        weightedBetaListsSum β μ ν w js z.2 = _
      rw [ih z.2]
      exact (Fin.sum_univ_succ (fun i : Fin (js.length + 1) =>
        w ((j :: js).get i) * betaPivotWeight β ((j :: js).get i) *
          (centralListsEquivFin μ ν (j :: js) z i : ℕ))).symm

theorem weighted_poisson_fiber_row_eq_model_sum
    {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
    {β μ ν : ℝ} (weights : D → ℕ → ℝ)
    (P : Finset (D × ℕ)) (offset : D × ℕ → I)
    (hoffset : Set.InjOn offset (↑P : Set (D × ℕ)))
    (e : I → Option ℕ) (hnone : ∀ i, e i = none → i ∈ P.image offset)
    (js : D → List ℕ)
    (hlist : ∀ d j, j ∈ js d ↔ (d, j) ∈ P ∧ e (offset (d, j)) = none)
    (hnodup : ∀ d, (js d).Nodup)
    (z : poissonFiberValue μ ν e) (d : D) :
    weightedBetaListsSum β μ ν (weights d) (js d)
      (poissonFiberRowsEquiv μ ν e js
        (poissonPivotIndexEquiv P offset hoffset e hnone js hlist hnodup) z d) =
      ∑ i, weights d ((js d).get i) * betaPivotWeight β ((js d).get i) *
        (z.1 (offset (d, (js d).get i)) : ℝ) := by
  rw [weighted_beta_lists_sum_eq_sum_fin]
  apply Finset.sum_congr rfl
  intro i _
  rw [poisson_fiber_rows_coordinate, poissonPivotIndexEquiv_symm_apply]

/-- The one-row bound under the actual central product mass, rather than an
unidentified auxiliary convolution. -/
theorem weighted_poisson_central_row_atom {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 < β)
    (v : Fin q → ℝ) (hv0 : v ≠ 0) (hv : realMatrixMap A v = β • v)
    (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1 / 4) :
    ∃ C_T gap : ℝ, 0 < C_T ∧ 0 < gap ∧
      ∀ μ ν : ℝ, ∀ hμ : 1 ≤ μ, ∀ hν : 2 ≤ ν,
      ∀ K : ℝ, 0 ≤ K → ∀ (w : ℕ → ℝ) (hw : ∀ j, w j ≠ 0) (js : List ℕ),
      ∀ k margin H0 ell : ℕ, 1 ≤ ell →
      js.Pairwise (fun j t => j + k < t) →
      (∀ j ∈ js, H0 ≤ j) → (∀ j ∈ js, j + margin ≤ ell) →
      (∀ j ∈ js, 1 ≤ |w j|) → (∀ j ∈ js, |w j| ≤ K) →
      (C_T * betaPivotWeight β margin +
        (β / (β - 1)) * ((2 * ν * sqrt μ) * K) * betaPivotWeight β k < 1) →
      ((β / (β - 1)) * ((2 * ν * sqrt μ) * K) * betaPivotWeight β H0 < gap) →
      ∀ θ shift : Fin q → ℝ, ∀ σ : ℝ, ∀ word : Fin ell → Fin q → Fin J,
      (∑ z : centralListsValues μ ν js,
        if cubeItinerary A J hJ θ (torusQuotient
          (shift + (σ + weightedBetaListsSum β μ ν w js z) • v)) ell 0 = word
        then centralListsMass μ ν js z else 0) ≤ (6 / sqrt μ) ^ js.length := by
  obtain ⟨CT, gap, hCT, hgap, hcap⟩ :=
    weighted_poisson_cubeItinerary_atom A β hβ v hv0 hv J hJ hgrid
  refine ⟨CT, gap, hCT, hgap, ?_⟩
  intro μ ν hμ hν K hK w hw js k margin H0 ell hell hsep hmin hword
    hlow hhigh hnum hsize θ shift σ word
  have heq :
      (∑ z : centralListsValues μ ν js,
        if cubeItinerary A J hJ θ (torusQuotient
          (shift + (σ + weightedBetaListsSum β μ ν w js z) • v)) ell 0 = word
        then centralListsMass μ ν js z else 0) =
      ∑ z : centralListsValues μ ν js, centralListsMass μ ν js z *
        (if cubeItinerary A J hJ θ (torusQuotient
          (shift + (σ + weightedBetaListsSum β μ ν w js z) • v)) ell 0 = word
        then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro z _
    split_ifs <;> simp
  rw [heq, weighted_lists_expectation_eq_convolution hμ hν hβ w hw js
    (fun x => if cubeItinerary A J hJ θ
      (torusQuotient (shift + (σ + x) • v)) ell 0 = word then 1 else 0)]
  exact hcap μ ν hμ hν K hK w hw js k margin H0 ell hell hsep hmin hword
    hlow hhigh hnum hsize θ shift σ word

/-- Only weights at retained pivots must be nonzero; all unused positions
are extended by one solely inside the auxiliary finite summand list. -/
theorem weighted_poisson_central_row_atom_on_list {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 < β)
    (v : Fin q → ℝ) (hv0 : v ≠ 0) (hv : realMatrixMap A v = β • v)
    (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1 / 4) :
    ∃ C_T gap : ℝ, 0 < C_T ∧ 0 < gap ∧
      ∀ μ ν : ℝ, ∀ hμ : 1 ≤ μ, ∀ hν : 2 ≤ ν,
      ∀ K : ℝ, 0 ≤ K → ∀ (w : ℕ → ℝ) (js : List ℕ),
      ∀ k margin H0 ell : ℕ, 1 ≤ ell →
      js.Pairwise (fun j t => j + k < t) →
      (∀ j ∈ js, H0 ≤ j) → (∀ j ∈ js, j + margin ≤ ell) →
      (∀ j ∈ js, 1 ≤ |w j|) → (∀ j ∈ js, |w j| ≤ K) →
      (C_T * betaPivotWeight β margin +
        (β / (β - 1)) * ((2 * ν * sqrt μ) * K) * betaPivotWeight β k < 1) →
      ((β / (β - 1)) * ((2 * ν * sqrt μ) * K) * betaPivotWeight β H0 < gap) →
      ∀ θ shift : Fin q → ℝ, ∀ σ : ℝ, ∀ word : Fin ell → Fin q → Fin J,
      (∑ z : centralListsValues μ ν js,
        if cubeItinerary A J hJ θ (torusQuotient
          (shift + (σ + weightedBetaListsSum β μ ν w js z) • v)) ell 0 = word
        then centralListsMass μ ν js z else 0) ≤ (6 / sqrt μ) ^ js.length := by
  obtain ⟨CT, gap, hCT, hgap, hcap⟩ :=
    weighted_poisson_central_row_atom A β hβ v hv0 hv J hJ hgrid
  refine ⟨CT, gap, hCT, hgap, ?_⟩
  intro μ ν hμ hν K hK w js k margin H0 ell hell hsep hmin hword
    hlow hhigh hnum hsize θ shift σ word
  let w' := nonzeroWeightExtension w
  have heq : ∀ j ∈ js, w' j = w j := fun j hj => nonzeroWeightExtension_eq (hlow j hj)
  have hlow' : ∀ j ∈ js, 1 ≤ |w' j| := by
    intro j hj
    rw [heq j hj]
    exact hlow j hj
  have hhigh' : ∀ j ∈ js, |w' j| ≤ K := by
    intro j hj
    rw [heq j hj]
    exact hhigh j hj
  have h := hcap μ ν hμ hν K hK w' (nonzeroWeightExtension_ne_zero w) js
    k margin H0 ell hell hsep hmin hword hlow' hhigh' hnum hsize θ shift σ word
  have hsum (z : centralListsValues μ ν js) :
      weightedBetaListsSum β μ ν w' js z = weightedBetaListsSum β μ ν w js z :=
    weighted_beta_lists_sum_congr β μ ν w' w js heq z
  simpa only [hsum] using h

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.weighted_lists_expectation_eq_convolution
#print axioms LambertDigits.Pisot.Twist.weighted_poisson_fiber_row_eq_model_sum
#print axioms LambertDigits.Pisot.Twist.weighted_poisson_central_row_atom
#print axioms LambertDigits.Pisot.Twist.weighted_poisson_central_row_atom_on_list
