import LambertDigits.Profiles.Adaptive.PositiveBaseWeights

/-! # The finite profile-pivot list uses interval masses

The width bookkeeping is the finite B-adic argument. Its local
input is the proved interval concentration of the genuine profile image;
no spacing between distinct profile values is assumed.
-/
noncomputable section
open Filter Real Finset LambertDigits.Digits.Foundation.Pivot
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveTower
open LambertDigits.Foundations.Entropy

/-- Paper: prop:positive (Proposition F.32), the actual finite
later-pivot range fits inside each proved concentration interval.
-/
theorem pivotListConcentrationChain {B : ℕ} (hB : 2 ≤ B) {R : ℝ} (hR : 0 ≤ R)
    (F : ℕ → FiniteSummand) (js : List ℕ) {q : ℝ} {k L0 ell : ℕ}
    (hsep : js.Pairwise (fun j t => j+k < t))
    (hword : ∀ j ∈ js, j+L0 ≤ ell)
    (hwidth : ∀ j ∈ js, (F j).upper-(F j).lower ≤ R*baseWeight B j)
    (hconcentration : ∀ j ∈ js, IntervalConcentration (F j) (q*baseWeight B j) (F j).cap)
    (hnum : baseWeight B L0+2*R*baseWeight B k < q) :
    IntervalConcentrationChain (js.map F) (baseWeight B ell) := by
  induction js with
  | nil => trivial
  | cons j js ih =>
      obtain ⟨hfirst,htail⟩ := List.pairwise_cons.mp hsep
      have hsort : js.Pairwise (fun a b => a < b) :=
        htail.imp (by intro a b hab; omega)
      have hmin : ∀ t ∈ js, j+k ≤ t := by
        intro t ht
        have h := hfirst t ht
        omega
      have hwidthTail : ∀ t ∈ js, (F t).upper-(F t).lower ≤ R*baseWeight B t := by
        intro t ht
        exact hwidth t (by simp [ht])
      have htailbound := (pivotListWidthBound B R F js hwidthTail).trans
        (baseRangeSumBound hB hR js hsort hmin)
      have hdelta := baseWeightAntitone hB (hword j (by simp))
      change IntervalConcentration (F j) (baseWeight B ell+widthSum (js.map F)) (F j).cap ∧
        IntervalConcentrationChain (js.map F) (baseWeight B ell)
      refine ⟨?_,ih htail (fun t ht => hword t (by simp [ht])) hwidthTail
        (fun t ht => hconcentration t (by simp [ht]))⟩
      apply intervalConcentrationMono (hconcentration j (by simp))
      apply le_of_lt
      calc
        _ ≤ baseWeight B (j+L0)+2*R*baseWeight B (j+k) := add_le_add hdelta htailbound
        _ = baseWeight B j*(baseWeight B L0+2*R*baseWeight B k) := by
          rw [baseWeightAdd,baseWeightAdd]
          ring
        _ < baseWeight B j*q := mul_lt_mul_of_pos_left hnum (baseWeightPositive hB j)
        _ = q*baseWeight B j := mul_comm _ _

/-- Paper: prop:positive (Proposition F.32), the true finite
B-adic independent convolution has the product interval cap, uniformly
in the fixed shift and every family of separated digit targets.
-/
theorem pivotListIntervalTower {ι : Type*} {B : ℕ} (hB : 2 ≤ B)
    {R : ℝ} (hR : 0 ≤ R) (F : ℕ → FiniteSummand) (js : List ℕ)
    {q θ gap : ℝ} {k L0 H0 ell : ℕ}
    (hsep : js.Pairwise (fun j t => j+k < t))
    (hword : ∀ j ∈ js, j+L0 ≤ ell) (hmin : ∀ j ∈ js, H0 ≤ j)
    (hwidth : ∀ j ∈ js, (F j).upper-(F j).lower ≤ R*baseWeight B j)
    (hconcentration : ∀ j ∈ js, IntervalConcentration (F j) (q*baseWeight B j) (F j).cap)
    (hcap : ∀ j ∈ js, (F j).cap = θ)
    (hnum : baseWeight B L0+2*R*baseWeight B k < q)
    (hsize : 2*R*baseWeight B H0 < gap) (hgap : 0 < gap)
    (a b : ι → ℝ) (hlen : ∀ i, b i-a i ≤ baseWeight B ell)
    (htarget : ∀ i j, i ≠ j → b i+gap ≤ a j ∨ b j+gap ≤ a i)
    (σ : ℝ) :
    finiteSumEventMass (js.map F)
      (fun x => if σ+x ∈ ⋃ i, Set.Icc (a i) (b i) then 1 else 0) ≤ θ^js.length := by
  have hsort : js.Pairwise (fun i j => i < j) :=
    hsep.imp (by intro i j hij; omega)
  have h := finiteIntervalTowerPeriodic (js.map F) a b
    (baseWeightPositive hB ell).le hgap hlen htarget
    (pivotListConcentrationChain hB hR F js hsep hword hwidth hconcentration hnum)
    (pivotListFullWidth hB hR F js hsort hmin hwidth hsize) σ
  rwa [pivotListCapProduct F js θ hcap] at h

end LambertDigits.Profiles.Adaptive.PositiveTower
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.pivotListConcentrationChain
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.pivotListIntervalTower
