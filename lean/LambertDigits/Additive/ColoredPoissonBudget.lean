import LambertDigits.Additive.ColoredPoisson

/-! # The actual coloured model budget with its dependent arithmetic remainder

The source and the full colour vector always use the one given joint
coupling.  Only the arithmetic remainder is masked at unread offsets.
The independent convolution is the reference marginal required by the
existing budget interface; it is not asserted to be the actual joint law.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators

namespace LambertDigits.Additive

set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal
weighted count of prime divisors above the upper model-window endpoint. -/
def weightedLargePrimeCount (w : ℕ → ℕ) (upper : ℝ) (n t : ℕ) : ℕ :=
  ∑ p ∈ (n + t).primeFactors.filter (fun p : ℕ => upper < (p : ℝ)), w p

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
large-prime remainder capped at C times the logarithmic-square cap. -/
def cappedWeightedPrimeRest (w : ℕ → ℕ) (C cap : ℕ)
    (upper : ℝ) (n t : ℕ) : ℕ :=
  min (C * cap) (weightedLargePrimeCount w upper n t)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), weighted
large-prime counts are bounded by C times their actual support size. -/
theorem weightedLargePrimeCountLe (w : ℕ → ℕ) (C : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (upper : ℝ) (n t : ℕ) :
    weightedLargePrimeCount w upper n t ≤
      C * ((n + t).primeFactors.filter (fun p : ℕ => upper < (p : ℝ))).card := by
  unfold weightedLargePrimeCount
  calc
    _ ≤ ∑ _p ∈ (n + t).primeFactors.filter (fun p : ℕ => upper < (p : ℝ)), C := by
      apply sum_le_sum
      intro p hp
      exact hC p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
    _ = _ := by simp [Nat.mul_comm]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), failure of
the weighted cap is contained in the existing unweighted tail-count event. -/
theorem weightedPrimeCapFailure (w : ℕ → ℕ) (C cap : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (upper : ℝ) (n t : ℕ)
    (hfail : C * cap < weightedLargePrimeCount w upper n t) :
    cap < ((n + t).primeFactors.filter (fun p : ℕ => upper < (p : ℝ))).card := by
  by_contra h
  have hcard := le_of_not_gt h
  exact (not_lt_of_ge ((weightedLargePrimeCountLe w C hC upper n t).trans
    (Nat.mul_le_mul_left C hcard))) hfail

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), an exact
enumeration of all offsets, retaining every independent colour row. -/
def coloredOffsetEquiv (T : Finset ℕ) : Fin T.card ≃ Offset T :=
  (Finset.equivFin T).symm

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the complete
weighted colour path in the finite-coordinate budget interface. -/
def weightedColorPath (C : ℕ) (T : Finset ℕ)
    (z : Offset T × Fin (C + 1) → ℕ) (i : Fin T.card) : ℕ :=
  collapseColors C T z (coloredOffsetEquiv T i)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), only the
actual arithmetic tail is set to zero at offsets fixed as unread. -/
def coloredRestPath (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (T : Finset ℕ)
    (read : Offset T → Prop) (n : ℕ) (i : Fin T.card) : ℕ :=
  if read (coloredOffsetEquiv T i) then
    cappedWeightedPrimeRest w C cap upper n (coloredOffsetEquiv T i).val else 0

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
masked rest is bounded on every source, before any distribution is formed. -/
theorem coloredRestPathLe (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (T : Finset ℕ)
    (read : Offset T → Prop) (n : ℕ) (i : Fin T.card) :
    coloredRestPath w C cap upper T read n i ≤ C * cap := by
  unfold coloredRestPath cappedWeightedPrimeRest
  split_ifs
  · exact Nat.min_le_left _ _
  · exact Nat.zero_le _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact
joint law of the independent weighted colour vector and its dependent rest. -/
def coloredJointLaw (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (read : Offset T → Prop) :
    DiscreteDistribution ((Fin T.card → ℕ) × (Fin T.card → ℕ)) :=
  K.law.image (fun nz => (weightedColorPath C T nz.2,
    coloredRestPath w C cap upper T read nz.1))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the first
marginal of the actual joint law is the full weighted product law. -/
theorem coloredJointLawPoissonMarginal
    (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (read : Offset T → Prop) (z : Fin T.card → ℕ) :
    (∑' v, (coloredJointLaw w C cap upper T P hC K read).mass (z, v)) =
      ∏ i : Fin T.card, (weightedColorPoissonLaw w C P hC).mass (z i) := by
  calc
    _ = ((coloredJointLaw w C cap upper T P hC K read).image Prod.fst).mass z :=
      (image_fst_mass _ _).symm
    _ = (K.law.image (fun nz => weightedColorPath C T nz.2)).mass z :=
      image_composition_mass _ _ _ _
    _ = ((K.law.image (fun nz => collapseColors C T nz.2)).image
        (fun v i => v (coloredOffsetEquiv T i))).mass z := by
      calc
        _ = (K.law.image (fun nz i => collapseColors C T nz.2
            (coloredOffsetEquiv T i))).mass z := rfl
        _ = _ := (image_composition_mass K.law
          (fun nz => collapseColors C T nz.2)
          (fun v i => v (coloredOffsetEquiv T i)) z).symm
    _ = ((productLaw (fun _t : Offset T => weightedColorPoissonLaw w C P hC)).image
        (fun v i => v (coloredOffsetEquiv T i))).mass z := by
      rw [coloredCouplingWeightedLaw]
    _ = _ := by rw [product_law_image_reindexing]; rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), support of
the dependent rest follows from its literal arithmetic cap. -/
theorem coloredJointLawRestSupport
    (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (read : Offset T → Prop) (zv : (Fin T.card → ℕ) × (Fin T.card → ℕ))
    (hzv : (coloredJointLaw w C cap upper T P hC K read).mass zv ≠ 0)
    (i : Fin T.card) : zv.2 i ≤ C * cap := by
  obtain ⟨nz, hnz, _⟩ := (image_mass_ne_zero_iff K.law
    (fun nz => (weightedColorPath C T nz.2,
      coloredRestPath w C cap upper T read nz.1)) zv).mp hzv
  rw [← hnz]
  exact coloredRestPathLe w C cap upper T read nz.1 i

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), genuine
budget data from the actual colour coupling and the actual dependent rest. -/
def coloredBudgetData (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (read : Offset T → Prop) : BudgetData T.card :=
  budgetDataFromAdditive (coloredJointLaw w C cap upper T P hC K read)
    (fun _ => weightedColorPoissonLaw w C P hC)
    (coloredJointLawPoissonMarginal w C cap upper T P hC K read) (C * cap)
    (coloredJointLawRestSupport w C cap upper T P hC K read)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), raw absolute
continuity follows from the actual model budget, with no rest independence. -/
theorem coloredBudgetRawAC
    (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (read : Offset T → Prop) (x : Fin T.card → ℕ)
    (hx : (coloredBudgetData w C cap upper T P hC K read).X.mass x ≠ 0)
    (i : Fin T.card) :
    ((coloredBudgetData w C cap upper T P hC K read).q i).mass (x i) ≠ 0 :=
  budget_data_from_additive_raw_ac _ _
    (coloredJointLawPoissonMarginal w C cap upper T P hC K read) x hx i

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
landing-shift law is the coupled colour sum plus that source's own rest. -/
theorem coloredBudgetActualLaw
    (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (read : Offset T → Prop) (x : Fin T.card → ℕ) :
    (coloredBudgetData w C cap upper T P hC K read).X.mass x =
      (K.law.image (fun nz i => weightedColorPath C T nz.2 i +
        coloredRestPath w C cap upper T read nz.1 i)).mass x :=
  image_composition_mass _ _ _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), each rest
marginal is the image of the same original arithmetic source. -/
theorem coloredBudgetRestLaw
    (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (read : Offset T → Prop) (i : Fin T.card) (v : ℕ) :
    ((coloredBudgetData w C cap upper T P hC K read).W i).mass v =
      (K.law.image (fun nz => coloredRestPath w C cap upper T read nz.1 i)).mass v :=
  image_composition_mass _ _ _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact
rest marginal vanishes above the literal weighted cap. -/
theorem coloredBudgetRestSupport
    (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (read : Offset T → Prop) (i : Fin T.card) (v : ℕ) (hv : C * cap < v) :
    ((coloredBudgetData w C cap upper T P hC K read).W i).mass v = 0 :=
  remainder_law_support _ (coloredJointLawRestSupport w C cap upper T P hC K read) i v hv

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the entropy
cost of the actual dependent rest needs only its finite arithmetic cap. -/
theorem coloredBudgetRestEntropyLe
    (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (read : Offset T → Prop) (i : Fin T.card) :
    discreteEntropy ((coloredBudgetData w C cap upper T P hC K read).W i) ≤
      Real.log ((C * cap : ℕ) + 1) :=
  entropy_le_log _ (C * cap) (coloredBudgetRestSupport w C cap upper T P hC K read i)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), an unread
offset has exactly the zero rest law, while its Poisson row is retained. -/
theorem coloredBudgetUnreadRest
    (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (read : Offset T → Prop) (i : Fin T.card)
    (hi : ¬ read (coloredOffsetEquiv T i)) (v : ℕ) :
    ((coloredBudgetData w C cap upper T P hC K read).W i).mass v =
      if v = 0 then 1 else 0 := by
  rw [coloredBudgetRestLaw]
  have hzero : (fun nz : ℕ × (Offset T × Fin (C + 1) → ℕ) =>
      coloredRestPath w C cap upper T read nz.1 i) = fun _ => 0 := by
    funext nz
    simp only [coloredRestPath, hi, ite_false]
  rw [hzero]
  by_cases hv : v = 0 <;>
    simpa only [hv, ite_true, ite_false] using image_constant K.law 0 v

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the reference
atom cap is inherited from the true weighted colour-Poisson distribution. -/
theorem coloredBudgetReferenceAtomLe
    (w : ℕ → ℕ) (C cap : ℕ) (hCpos : 0 < C) (upper : ℝ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) (hactive : ∀ p ∈ P, w p ≠ 0)
    (hmean : 2 * (C : ℝ) ≤ mean P) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (read : Offset T → Prop) (i : Fin T.card) (y : ℕ) :
    ((coloredBudgetData w C cap upper T P hC K read).q i).mass y ≤
      2 * Real.sqrt (C : ℝ) / Real.sqrt (mean P) :=
  additions_image_atom_le _ _ _
    (weightedColorPoissonAtomLeNormalized w C hCpos P hC hactive hmean) y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), adding the
same dependent arithmetic rest consumes no further coupling error. -/
theorem coloredBudgetCouplingError
    (w : ℕ → ℕ) (C cap : ℕ) (upper : ℝ) (T P : Finset ℕ)
    (hC : ∀ p ∈ P, w p ≤ C) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (read : Offset T → Prop) :
    K.law.eventMass (fun nz =>
      (fun i : Fin T.card => weightedPrimeCounts w T P nz.1 (coloredOffsetEquiv T i) +
        coloredRestPath w C cap upper T read nz.1 i) ≠
      (fun i : Fin T.card => weightedColorPath C T nz.2 i +
        coloredRestPath w C cap upper T read nz.1 i)) ≤ 4 / ξ ^ 4 := by
  apply le_trans _ (weightedColorCouplingError w C T P hC K)
  apply event_mass_mono
  intro nz hne he
  apply hne
  funext i
  exact congrArg (fun y => y + coloredRestPath w C cap upper T read nz.1 i)
    (congrFun he (coloredOffsetEquiv T i))

end LambertDigits.Additive
