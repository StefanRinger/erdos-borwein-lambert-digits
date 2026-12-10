import LambertDigits.Profiles.Adaptive.PositiveFiberTransportModel

/-! # Exact hidden-coordinate regrouping of the true model row -/
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveTower
open LambertDigits.Foundations.Entropy
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:positive (Proposition F.32), grouping all reads
of a hidden original coordinate is an exact finite identity.
-/
theorem hiddenReadSum {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (offset : J → I) (e : I → Option ℕ) (A : J → ℕ → ℝ) (z : I → ℕ) :
    (∑ j : J, if e (offset j) = none then A j (z (offset j)) else 0) =
      ∑ i : hiddenCoordinate e,
        ∑ j : J, if offset j = i.val then A j (z i.val) else 0 := by
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hj : e (offset j) = none
  · let i₀ : hiddenCoordinate e := ⟨offset j,hj⟩
    rw [if_pos hj,sum_eq_single i₀]
    · simp only [i₀,ite_true]
    · intro i _ hne
      have hval : offset j ≠ i.val := by
        intro heq
        apply hne
        exact Subtype.ext heq.symm
      rw [if_neg hval]
    · intro hn
      exact False.elim (hn (mem_univ i₀))
  · rw [if_neg hj]
    apply sum_eq_zero
    intro i _
    have hval : offset j ≠ i.val := by
      intro heq
      apply hj
      rw [heq]
      exact i.property
    rw [if_neg hval]

/-- Paper: prop:positive (Proposition F.32), the contribution
of one original shared model coordinate to a single actual row.
-/
def modelCoordinateContribution {I : Type*} (B : ℕ) (ψ : ℕ → ℤ) (L : ℕ)
    (offset : Fin L → I) (b : Fin L → ℕ) (center : Fin L → ℝ) (i : I) (n : ℕ) : ℝ :=
  ∑ j : Fin L, if offset j = i then
    integerImageValue (fun z => ψ (z+b j)) (center j) (baseWeight B (j.val+1)) n else 0

/-- Paper: prop:positive (Proposition F.32), the actual Poisson
record fiber fixes every revealed original value and leaves precisely
the sum of its hidden original-coordinate contributions.
-/
theorem modelProfileSumOnFiber {I : Type} [Fintype I] [DecidableEq I]
    (B : ℕ) (ψ : ℕ → ℤ) (L : ℕ) (offset : Fin L → I)
    (b : Fin L → ℕ) (correction : Fin L → ℤ)
    {μ χ : ℝ} (e : I → Option ℕ) (center : Fin L → ℝ)
    (z : poissonFiberValue μ χ e) :
    modelProfileSum B ψ L offset b correction z.val =
      modelProfileTranslation B ψ L offset b correction e center +
        ∑ i : hiddenCoordinate e,
          modelCoordinateContribution B ψ L offset b center i.val (z.val i.val) := by
  have hz (i : I) (n : ℕ) (he : e i = some n) : z.val i = n := by
    have h := Fintype.mem_piFinset.mp z.property i
    simpa only [he,poissonRecordSupport,mem_singleton] using h
  rw [modelProfileSumSplit B ψ L offset b correction e center z.val hz]
  congr 1
  convert! hiddenReadSum offset e
    (fun j => integerImageValue (fun z => ψ (z+b j)) (center j) (baseWeight B (j.val+1))) z.val using 1
  apply sum_congr rfl
  intro i _
  unfold modelCoordinateContribution
  apply sum_congr rfl
  intro j _
  split_ifs <;> rfl

end LambertDigits.Profiles.Adaptive.PositiveTower
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.hiddenReadSum
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.modelProfileSumOnFiber
