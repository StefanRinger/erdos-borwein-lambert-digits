import LambertDigits.Pisot.Transfer.AdditiveReferenceRows

/-!
# Word atoms and gain of the actual active Poisson counters

The reference fiber is identified with the original candidate coordinates,
which are read injectively. Its row words are the actual cube itineraries.
The expected record amplification is obtained from the actual Poisson
marginals, without independence from a remainder source.
-/

noncomputable section
open Finset Real LambertDigits.Digits.Foundation.Pivot LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Transfer

theorem beta_lists_sum_eq_sum_fin (β μ ν : ℝ) (js : List ℕ)
    (z : centralListsValues μ ν js) :
    betaListsSum β μ ν js z =
      ∑ i, betaPivotWeight β (js.get i) * (centralListsEquivFin μ ν js z i : ℕ) := by
  induction js with
  | nil => simp [betaListsSum]
  | cons j js ih =>
      change betaPivotWeight β j * (z.1 : ℕ) + betaListsSum β μ ν js z.2 = _
      rw [ih z.2]
      exact (Fin.sum_univ_succ (fun i : Fin (js.length + 1) =>
        betaPivotWeight β ((j :: js).get i) *
          (centralListsEquivFin μ ν (j :: js) z i : ℕ))).symm

theorem beta_poisson_fiber_row_eq_model_sum
    {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
    {β μ ν : ℝ} (P : Finset (D × ℕ)) (offset : D × ℕ → I)
    (hoffset : Set.InjOn offset (↑P : Set (D × ℕ)))
    (e : I → Option ℕ) (hnone : ∀ i, e i = none → i ∈ P.image offset)
    (js : D → List ℕ)
    (hlist : ∀ d j, j ∈ js d ↔ (d, j) ∈ P ∧ e (offset (d, j)) = none)
    (hnodup : ∀ d, (js d).Nodup)
    (z : poissonFiberValue μ ν e) (d : D) :
    betaListsSum β μ ν (js d)
      (poissonFiberRowsEquiv μ ν e js
        (poissonPivotIndexEquiv P offset hoffset e hnone js hlist hnodup) z d) =
      ∑ i, betaPivotWeight β ((js d).get i) * (z.1 (offset (d, (js d).get i)) : ℝ) := by
  rw [beta_lists_sum_eq_sum_fin]
  apply sum_congr rfl
  intro i _
  rw [poisson_fiber_rows_coordinate, poissonPivotIndexEquiv_symm_apply]

/-- The exact joint atom estimate for actual cube words, with the reference
normalization and coordinate bijection discharged. The remaining `hX` is a
deterministic identity implication on the original model coordinates. -/
theorem poisson_cube_array_record {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 < β)
    (v : Fin q → ℝ) (hv0 : v ≠ 0) (hv : realMatrixMap A v = β • v)
    (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1 / 4) :
    ∃ C_T gap : ℝ, 0 < C_T ∧ 0 < gap ∧
      ∀ (I D W B : Type) [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq B],
      ∀ μ ν : ℝ, ∀ hμ : 1 ≤ μ, ∀ hν : 2 ≤ ν,
      ∀ c : ℝ, c ≠ 0 →
      ∀ P : Finset (D × ℕ), ∀ offset : D × ℕ → I,
      Set.InjOn offset (↑P : Set (D × ℕ)) →
      ∀ X : W → (I → ℕ) → B, ∀ w : W, ∀ x : B,
      ∀ e : I → Option ℕ, poissonCoarseRecordAdmissible μ ν (P.image offset) e →
      ∀ js : D → List ℕ,
      (∀ d j, j ∈ js d ↔ (d, j) ∈ P ∧ e (offset (d, j)) = none) →
      (∀ d, (js d).Nodup) →
      ∀ k margin H0 ell : ℕ, 1 ≤ ell →
      (∀ d, (js d).Pairwise (fun j t => j + k < t)) →
      (∀ d j, j ∈ js d → H0 ≤ j) → (∀ d j, j ∈ js d → j + margin ≤ ell) →
      ((C_T / |c|) * betaPivotWeight β margin +
        (β / (β - 1)) * (2 * ν * sqrt μ) * betaPivotWeight β k < 1) →
      ((β / (β - 1)) * (2 * ν * sqrt μ) * betaPivotWeight β H0 < gap / |c|) →
      ∀ θ : Fin q → ℝ, ∀ shift : D → Fin q → ℝ,
      ∀ σ : D → ℝ, ∀ words : D → Fin ell → Fin q → Fin J,
      (∀ z : poissonFiberValue μ ν e, X w z.val = x → ∀ d,
        cubeItinerary A J hJ θ
          (torusQuotient (shift d +
            (σ d + c * (∑ i, betaPivotWeight β ((js d).get i) *
              (z.val (offset (d, (js d).get i)) : ℝ))) • v)) ell 0 = words d) →
      weightedEventMass (poissonReferenceProduct (I := I) μ (by linarith)).mass
        {z | X w z = x ∧ poissonCoarseRecord μ ν (P.image offset) z = e} ≤
      weightedEventMass (poissonReferenceProduct (I := I) μ (by linarith)).mass
        {z | poissonCoarseRecord μ ν (P.image offset) z = e} *
          (2 : ℝ) ^ (-poissonRecordGain μ e) := by
  obtain ⟨C_T, gap, hCT, hgap, hrowatom⟩ :=
    poisson_cubeItinerary_atom A β hβ v hv0 hv J hJ hgrid
  refine ⟨C_T, gap, hCT, hgap, ?_⟩
  intro I D W B _ _ _ _ μ ν hμ hν c hc P offset hoffset X w x e he js hlist
    hnodup k margin H0 ell hell hsep hmin hword hnum hsize θ shift σ words hX
  have hμpos : 0 < μ := by linarith
  have hnone : ∀ i, e i = none → i ∈ P.image offset :=
    fun i hi => poisson_coarse_record_none_mem (P.image offset) e he i hi
  let κ := poissonPivotIndexEquiv P offset hoffset e hnone js hlist hnodup
  let E : ∀ d, centralListsValues μ ν (js d) → Prop := fun d z =>
    cubeItinerary A J hJ θ
      (torusQuotient (shift d + (σ d + c * betaListsSum β μ ν (js d) z) • v))
      ell 0 = words d
  apply poisson_coarse_record_atom_of_row_caps hμpos hν (P.image offset)
    X w x e js κ E
  · intro d
    have hid : (fun z : centralListsValues μ ν (js d) =>
        if E d z then centralListsMass μ ν (js d) z else 0) =
        (fun z => centralListsMass μ ν (js d) z *
          (if cubeItinerary A J hJ θ
            (torusQuotient (shift d +
              (σ d + c * betaListsSum β μ ν (js d) z) • v)) ell 0 = words d
            then 1 else 0)) := by
      funext z
      dsimp only [E]
      split_ifs <;> simp
    calc
      _ = ∑ z : centralListsValues μ ν (js d),
          centralListsMass μ ν (js d) z *
            (if cubeItinerary A J hJ θ
              (torusQuotient (shift d +
                (σ d + c * betaListsSum β μ ν (js d) z) • v)) ell 0 = words d
              then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro z _
        dsimp only [E]
        split_ifs <;> simp_all
      _ = _ := beta_lists_expectation_eq_convolution hμ hν hβ (js d)
        (fun t => if cubeItinerary A J hJ θ
          (torusQuotient (shift d + (σ d + c * t) • v)) ell 0 = words d then 1 else 0)
      _ ≤ _ := hrowatom μ ν hμ hν c hc (js d) k margin H0 ell hell (hsep d)
        (hmin d) (hword d) hnum hsize θ (shift d) (σ d) (words d)
  · intro z hz d
    change cubeItinerary A J hJ θ
      (torusQuotient (shift d + (σ d + c * betaListsSum β μ ν (js d)
        (poissonFiberRowsEquiv μ ν e js
          (poissonPivotIndexEquiv P offset hoffset e hnone js hlist hnodup) z d)) • v))
      ell 0 = words d
    rw [beta_poisson_fiber_row_eq_model_sum]
    exact hX z hz d

/-- Expected gain of the actual revelation record, for arbitrary coupled
sources with the stated genuine one-coordinate Poisson marginals. -/
theorem poisson_record_gain_expectation {I : Type} {Ω : Type*}
    [Fintype I] [DecidableEq I]
    (p : Ω → ℝ) (hs : HasSum p 1) (Z : Ω → I → ℕ)
    {μ ν : ℝ} (hμ : 36 ≤ μ) (hν : 0 < ν) (K : Finset I)
    (hZ : ∀ i ∈ K, ∀ n, weightedPushforward p (fun ω => Z ω i) n =
      LambertDigits.Digits.Foundation.PoissonCells.poissonWeight μ n) :
    (K.card : ℝ) * (1 - 1 / ν ^ 2) * (log (sqrt μ / 6) / log 2) ≤
      ∑' ω, p ω * poissonRecordGain μ (poissonCoarseRecord μ ν K (Z ω)) := by
  simp_rw [poisson_record_gain_from_counters]
  exact poisson_pivot_gain_expectation p hs Z hμ hν K hZ

theorem poisson_candidates_gain_expectation {I D : Type} {Ω : Type*}
    [Fintype I] [DecidableEq I]
    (p : Ω → ℝ) (hs : HasSum p 1) (Z : Ω → I → ℕ)
    {μ ν : ℝ} (hμ : 36 ≤ μ) (hν : 0 < ν)
    (P : Finset (D × ℕ)) (offset : D × ℕ → I)
    (hoffset : Set.InjOn offset (↑P : Set (D × ℕ)))
    (hZ : ∀ i ∈ P.image offset, ∀ n, weightedPushforward p (fun ω => Z ω i) n =
      LambertDigits.Digits.Foundation.PoissonCells.poissonWeight μ n) :
    (P.card : ℝ) * (1 - 1 / ν ^ 2) * (log (sqrt μ / 6) / log 2) ≤
      ∑' ω, p ω * poissonRecordGain μ
        (poissonCoarseRecord μ ν (P.image offset) (Z ω)) := by
  have hc : (P.image offset).card = P.card := card_image_of_injOn hoffset
  have h := poisson_record_gain_expectation p hs Z hμ hν (P.image offset) hZ
  simpa only [hc] using h

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.poisson_cube_array_record
#print axioms LambertDigits.Pisot.Transfer.poisson_candidates_gain_expectation
