import LambertDigits.Probability.BudgetCountableBasis
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# The countable reading-site budget with finite remainder entropies

The site index set is finite; its alphabets are countable and discretely
measurable. No countable law is truncated. The measure KL divergence
is bounded directly by finite remainder entropies.
-/

noncomputable section
open scoped BigOperators Classical ENNReal
open Finset MeasureTheory InformationTheory

namespace LambertDigits.Probability

/-- The countable pair-field step: independence of the first vector and
finite entropies of the second marginals suffice for factor one. -/
theorem budget_pair_field_mass {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, Countable (α i)] [∀ i, Countable (β i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    [∀ i, MeasurableSingletonClass (α i)] [∀ i, MeasurableSingletonClass (β i)]
    (R : Measure (∀ i, α i × β i)) [IsProbabilityMeasure R]
    (p : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (p i)]
    (hZ : R.map (fun y => fun i => (y i).1) = Measure.pi p)
    (hH : ∀ i, finiteEntropy (R.map (fun y => (y i).2))) :
    let r := fun i => R.map (fun y => (y i).2)
    klDiv R (Measure.pi (fun i => (p i).prod (r i))) ≤
      ENNReal.ofReal (∑ i, entropyMass (r i)) := by
  dsimp only
  let r := fun i => R.map (fun y : ∀ i, α i × β i => (y i).2)
  let Q := Measure.pi (fun i => (p i).prod (r i))
  let U := fun y : ∀ i, α i × β i => ∏ i, (p i).real {(y i).1}
  let B := fun y : ∀ i, α i × β i => ∑ i, informationMass (r i) (y i).2
  have hrprob (i : ι) : IsProbabilityMeasure (r i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  have hRZ (y : ∀ i, α i × β i) : R {y} ≤ ∏ i, p i {(y i).1} := by
    have hh := atom_le_map_atom R (fun y => fun i => (y i).1)
      (measurable_of_countable _) y
    rw [hZ, Measure.pi_singleton] at hh
    exact hh
  have hRZreal (y : ∀ i, α i × β i) : R.real {y} ≤ U y := by
    have hh := atom_real_le_map_atom_real R (fun y => fun i => (y i).1)
      (measurable_of_countable _) y
    rw [hZ] at hh
    simpa only [U, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod] using hh
  have hRr (y : ∀ i, α i × β i) (i : ι) : R {y} ≤ r i {(y i).2} :=
    atom_le_map_atom R (fun y => (y i).2) (measurable_of_countable _) y
  have hQatom (y : ∀ i, α i × β i) :
      Q {y} = (∏ i, p i {(y i).1}) * (∏ i, r i {(y i).2}) := by
    dsimp only [Q]
    rw [Measure.pi_singleton, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    exact prod_atom (p i) (r i) (y i).1 (y i).2
  have hQreal (y : ∀ i, α i × β i) :
      Q.real {y} = U y * (∏ i, (r i).real {(y i).2}) := by
    simp only [measureReal_def, hQatom, ENNReal.toReal_mul, ENNReal.toReal_prod, U]
  have hri (y : ∀ i, α i × β i) (hy : R {y} ≠ 0) (i : ι) : r i {(y i).2} ≠ 0 :=
    ne_of_gt ((pos_iff_ne_zero.mpr hy).trans_le (hRr y i))
  have hprod (y : ∀ i, α i × β i) (hy : R {y} ≠ 0) : (∏ i, p i {(y i).1}) ≠ 0 :=
    ne_of_gt ((pos_iff_ne_zero.mpr hy).trans_le (hRZ y))
  have hac : R ≪ Q := by
    apply absolute_continuous_of_atoms
    intro y hy
    rw [hQatom]
    exact mul_ne_zero (hprod y hy) (prod_ne_zero_iff.mpr (fun i _ => hri y hy i))
  have hcomp (i : ι) : Integrable (fun y => informationMass (r i) (y i).2) R :=
    (hH i).comp_measurable (measurable_of_countable _)
  have hB : Integrable B R := integrable_finsetSum univ (fun i _ => hcomp i)
  have hupper : ∀ᵐ y ∂R, llr R Q y ≤ B y := by
    apply ae_iff_of_countable.mpr
    intro y hy
    have hRy : 0 < R.real {y} := ENNReal.toReal_pos hy (measure_ne_top R {y})
    have hUy : 0 < U y := hRy.trans_le (hRZreal y)
    have hry (i : ι) : 0 < (r i).real {(y i).2} :=
      ENNReal.toReal_pos (hri y hy i) (measure_ne_top (r i) {(y i).2})
    have hQy : Q {y} ≠ 0 := fun h => hy (hac h)
    have hQyreal : 0 < Q.real {y} := ENNReal.toReal_pos hQy (measure_ne_top Q {y})
    have hlogs := Real.log_le_log hRy (hRZreal y)
    rw [llr_atom R Q hac y hQy, Real.log_div hRy.ne' hQyreal.ne', hQreal,
      Real.log_mul hUy.ne' (prod_ne_zero_iff.mpr (fun i _ => (hry i).ne')),
      Real.log_prod (fun i _ => (hry i).ne')]
    change _ ≤ ∑ i, -Real.log ((r i).real {(y i).2})
    rw [sum_neg_distrib]
    linarith
  have hkl := klDiv_le_of_llr_le_integrable R Q hac B hB hupper
  have hEB : (∫ y, B y ∂R) = ∑ i, entropyMass (r i) := by
    rw [show B = (fun y => ∑ i, informationMass (r i) (y i).2) from rfl,
      integral_finsetSum univ (fun i _ => hcomp i)]
    apply sum_congr rfl
    intro i _
    symm
    exact integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable (informationMass (r i))).aestronglyMeasurable
  rw [hEB] at hkl
  exact hkl

/-- The actual marginal laws of the possibly fully coupled remainder vector. -/
def budgetRestMass {Ω ι : Type*} [MeasurableSpace Ω]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (P : Measure Ω) (W : Ω → ∀ i, β i) (i : ι) : Measure (β i) :=
  P.map (fun ω => W ω i)

/-- The countable one-site reference as the exact image of the independent product. -/
def budgetReferenceMass {ι : Type*} {α β γ : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    [∀ i, MeasurableSpace (γ i)]
    (p : ∀ i, Measure (α i)) (r : ∀ i, Measure (β i))
    (f : ∀ i, α i → β i → γ i) (i : ι) : Measure (γ i) :=
  ((p i).prod (r i)).map (fun zw => f i zw.1 zw.2)

/-- The complete countable budget adapter. The underlying space may even
be arbitrary; only the alphabets read are countable. -/
theorem budget_countable_sharp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {α β γ : ι → Type*}
    [∀ i, Countable (α i)] [∀ i, Countable (β i)] [∀ i, Countable (γ i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    [∀ i, MeasurableSpace (γ i)]
    [∀ i, MeasurableSingletonClass (α i)] [∀ i, MeasurableSingletonClass (β i)]
    [∀ i, MeasurableSingletonClass (γ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (p i)]
    (Z : Ω → ∀ i, α i) (W : Ω → ∀ i, β i) (f : ∀ i, α i → β i → γ i)
    (hZm : Measurable Z) (hWm : Measurable W)
    (hind : P.map Z = Measure.pi p)
    (hH : ∀ i, finiteEntropy (budgetRestMass P W i)) :
    klDiv (P.map (fun ω => fun i => f i (Z ω i) (W ω i)))
      (Measure.pi (budgetReferenceMass p (budgetRestMass P W) f)) ≤
        ENNReal.ofReal (∑ i, entropyMass (budgetRestMass P W i)) := by
  let Y : Ω → ∀ i, α i × β i := fun ω i => (Z ω i, W ω i)
  have hY : Measurable Y := by
    apply measurable_pi_iff.mpr
    intro i
    exact ((measurable_pi_apply i).comp hZm).prodMk ((measurable_pi_apply i).comp hWm)
  let R := P.map Y
  have : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  let r := fun i => R.map (fun y : ∀ i, α i × β i => (y i).2)
  have hrprob (i : ι) : IsProbabilityMeasure (r i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
  have hRZ : R.map (fun y => fun i => (y i).1) = Measure.pi p := by
    dsimp only [R]
    rw [Measure.map_map (measurable_of_countable _) hY]
    exact hind
  have hr (i : ι) : r i = budgetRestMass P W i := by
    dsimp only [r, R]
    rw [Measure.map_map (measurable_of_countable _) hY]
    rfl
  have hHR (i : ι) : finiteEntropy (r i) := by rw [hr]; exact hH i
  have hpair := budget_pair_field_mass R p hRZ hHR
  let Q := Measure.pi (fun i => (p i).prod (r i))
  have : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  let fY : (∀ i, α i × β i) → ∀ i, γ i := fun y i => f i (y i).1 (y i).2
  have hfY : Measurable fY := measurable_of_countable _
  have hPX : R.map fY = P.map (fun ω => fun i => f i (Z ω i) (W ω i)) := by
    dsimp only [R]
    rw [Measure.map_map hfY hY]
    rfl
  have hqprob (i : ι) : IsProbabilityMeasure
      (((p i).prod (r i)).map (fun zw => f i zw.1 zw.2)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr inferInstance
  have hQX : Q.map fY = Measure.pi (budgetReferenceMass p (budgetRestMass P W) f) := by
    dsimp only [Q, fY]
    rw [Measure.pi_map_pi (fun i => (measurable_of_countable
      (fun zw : α i × β i => f i zw.1 zw.2)).aemeasurable)]
    simp only [hr]
    rfl
  have hdpi := klDiv_map_le R Q hfY
  rw [hPX, hQX] at hdpi
  apply hdpi.trans
  change klDiv R Q ≤ ENNReal.ofReal (∑ i, entropyMass (r i)) at hpair
  simpa only [hr] using hpair

/-- Lemma / S-B for countable alphabets and finite entropies.
This is exactly the factor-two formulation with the paper's injectivity
assumption. No KL integrability is required as a residual assumption.
-/
theorem budget_countable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {α β γ : ι → Type*}
    [∀ i, Countable (α i)] [∀ i, Countable (β i)] [∀ i, Countable (γ i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    [∀ i, MeasurableSpace (γ i)]
    [∀ i, MeasurableSingletonClass (α i)] [∀ i, MeasurableSingletonClass (β i)]
    [∀ i, MeasurableSingletonClass (γ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (p i)]
    (Z : Ω → ∀ i, α i) (W : Ω → ∀ i, β i) (f : ∀ i, α i → β i → γ i)
    (hZm : Measurable Z) (hWm : Measurable W)
    (hind : P.map Z = Measure.pi p)
    (_hinjektiv : ∀ i w, Function.Injective (fun z => f i z w))
    (hH : ∀ i, finiteEntropy (budgetRestMass P W i)) :
    klDiv (P.map (fun ω => fun i => f i (Z ω i) (W ω i)))
      (Measure.pi (budgetReferenceMass p (budgetRestMass P W) f)) ≤
        ENNReal.ofReal (2 * ∑ i, entropyMass (budgetRestMass P W i)) := by
  have h := budget_countable_sharp P p Z W f hZm hWm hind hH
  have hrprob (i : ι) : IsProbabilityMeasure (budgetRestMass P W i) :=
    (Measure.isProbabilityMeasure_map_iff ((measurable_pi_apply i).comp hWm).aemeasurable).mpr inferInstance
  have hH0 : 0 ≤ ∑ i, entropyMass (budgetRestMass P W i) :=
    sum_nonneg (fun i _ => entropy_mass_nonneg _)
  exact h.trans (ENNReal.ofReal_le_ofReal (by linarith))

#print axioms budget_pair_field_mass
#print axioms budget_countable_sharp
#print axioms budget_countable

end LambertDigits.Probability
