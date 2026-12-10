import LambertDigits.Arithmetic.Model.CouplingLift

/-! # Total variation from small atoms and the reference remainder

Errors on an arbitrary
set of good atoms, together with only the reference mass of its
complement, control the entire total variation. No arithmetic moment
of large atoms is assumed. All series are summable from the two
`HasSum... 1` probability masses.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model.DiscreteDistribution

set_option backward.isDefEq.respectTransparency false

variable {A : Type}

/-- Total variation with the convention of half the full L¹ discrepancy. -/
def totalvariation (p q : DiscreteDistribution A) : ℝ :=
  (∑' a, |p.mass a - q.mass a|) / 2

/-- The L¹ discrepancy on an arbitrary set of good atoms. -/
def partialDeviation (p q : DiscreteDistribution A) (G : A → Prop) : ℝ :=
  ∑' a, if G a then |p.mass a - q.mass a| else 0

theorem abs_mass_sub_le (p q : DiscreteDistribution A) (a : A) :
    |p.mass a - q.mass a| ≤ p.mass a + q.mass a :=
  abs_le.mpr ⟨by linarith [p.nonneg a], by linarith [q.nonneg a]⟩

theorem abs_difference_summable (p q : DiscreteDistribution A) :
    Summable (fun a => |p.mass a - q.mass a|) :=
  Summable.of_nonneg_of_le (fun a => abs_nonneg _) (abs_mass_sub_le p q)
    (p.sum.summable.add q.sum.summable)

theorem partial_deviation_summable (p q : DiscreteDistribution A) (G : A → Prop) :
    Summable (fun a => if G a then |p.mass a - q.mass a| else 0) := by
  convert (abs_difference_summable p q).indicator {a | G a} using 1 <;> rfl

/-- The negative part of p−q; its sum is also the total variation. -/
def negativeDifference (p q : DiscreteDistribution A) (a : A) : ℝ :=
  if p.mass a ≤ q.mass a then q.mass a - p.mass a else 0

theorem negative_difference_nonneg (p q : DiscreteDistribution A) (a : A) :
    0 ≤ negativeDifference p q a := by
  unfold negativeDifference
  split_ifs with h
  · exact sub_nonneg.mpr h
  · exact le_rfl

theorem negative_difference_le_reference (p q : DiscreteDistribution A) (a : A) :
    negativeDifference p q a ≤ q.mass a := by
  unfold negativeDifference
  split_ifs <;> linarith [p.nonneg a, q.nonneg a]

theorem negative_difference_le_abs (p q : DiscreteDistribution A) (a : A) :
    negativeDifference p q a ≤ |p.mass a - q.mass a| := by
  unfold negativeDifference
  by_cases h : p.mass a ≤ q.mass a
  · rw [if_pos h, abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · rw [if_neg h]
    exact abs_nonneg _

theorem negative_difference_summable (p q : DiscreteDistribution A) :
    Summable (negativeDifference p q) :=
  Summable.of_nonneg_of_le (negative_difference_nonneg p q)
    (negative_difference_le_reference p q) q.sum.summable

theorem total_variation_eq_negative_sum (p q : DiscreteDistribution A) :
    totalvariation p q = ∑' a, negativeDifference p q a := by
  have heq : (fun a => |p.mass a - q.mass a|) =
      (fun a => (p.mass a - q.mass a) + 2 * negativeDifference p q a) := by
    funext a
    unfold negativeDifference
    by_cases h : p.mass a ≤ q.mass a
    · rw [if_pos h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [if_neg h, abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
      ring
  unfold totalvariation
  rw [heq, (p.sum.summable.sub q.sum.summable).tsum_add
    ((negative_difference_summable p q).mul_left 2),
    p.sum.summable.tsum_sub q.sum.summable, p.sum.tsum_eq, q.sum.tsum_eq,
    tsum_mul_left]
  ring

theorem totalvariation_nonneg (p q : DiscreteDistribution A) : 0 ≤ totalvariation p q := by
  unfold totalvariation
  positivity

theorem totalvariation_le_one (p q : DiscreteDistribution A) : totalvariation p q ≤ 1 := by
  rw [total_variation_eq_negative_sum]
  exact ((negative_difference_summable p q).tsum_le_tsum
    (negative_difference_le_reference p q) q.sum.summable).trans_eq q.sum.tsum_eq

/-- The exact maximizing event test needed in the coupling inequality. -/
theorem total_variation_eq_event_difference (p q : DiscreteDistribution A) :
    totalvariation p q =
      q.eventMass (fun a => p.mass a ≤ q.mass a) -
        p.eventMass (fun a => p.mass a ≤ q.mass a) := by
  rw [total_variation_eq_negative_sum]
  unfold eventMass
  rw [← (q.event_summable (fun a => p.mass a ≤ q.mass a)).tsum_sub
    (p.event_summable (fun a => p.mass a ≤ q.mass a))]
  apply tsum_congr
  intro a
  unfold negativeDifference
  by_cases h : p.mass a ≤ q.mass a <;> simp [h]

/-- The small- and large-atom conclusion: only the reference mass of the bad region is paid for. -/
theorem total_variation_le_small_atoms (p q : DiscreteDistribution A) (G : A → Prop) :
    totalvariation p q ≤ partialDeviation p q G +
      q.eventMass (fun a => ¬G a) := by
  rw [total_variation_eq_negative_sum]
  unfold partialDeviation eventMass
  calc
    _ ≤ ∑' a, ((if G a then |p.mass a - q.mass a| else 0) +
        (@ite ℝ (¬G a) (Classical.propDecidable _) (q.mass a) 0)) := by
      apply (negative_difference_summable p q).tsum_le_tsum _
        ((partial_deviation_summable p q G).add (q.event_summable (fun a => ¬G a)))
      intro a
      by_cases h : G a
      · simpa [h] using negative_difference_le_abs p q a
      · simpa [h] using negative_difference_le_reference p q a
    _ = _ := (partial_deviation_summable p q G).tsum_add
      (q.event_summable (fun a => ¬G a))

theorem total_variation_le_of_small_atoms (p q : DiscreteDistribution A) (G : A → Prop)
    {ε δ : ℝ} (hklein : partialDeviation p q G ≤ ε)
    (hrest : q.eventMass (fun a => ¬G a) ≤ δ) :
    totalvariation p q ≤ ε + δ :=
  (total_variation_le_small_atoms p q G).trans (add_le_add hklein hrest)

/-- Every concrete coupling controls all event tests by its discrepancy
probability. A maximal coupling is not assumed. -/
theorem event_difference_le_coupling_error (p q : DiscreteDistribution A)
    (C : DiscreteDistribution (A × A))
    (hlinks : C.image Prod.fst = p) (hrechts : C.image Prod.snd = q)
    (E : A → Prop) :
    |p.eventMass E - q.eventMass E| ≤
      C.eventMass (fun az => az.1 ≠ az.2) := by
  have hh := C.mean_global_error
    (fun az => if E az.1 then 1 else 0)
    (fun az => if E az.2 then 1 else 0)
    (fun az => az.1 ≠ az.2)
    (fun _ => by split_ifs <;> norm_num)
    (fun _ => by split_ifs <;> norm_num)
    (fun _ => by split_ifs <;> norm_num)
    (fun _ => by split_ifs <;> norm_num)
    (fun az _ h => by rw [not_not.mp h])
  have hfirst : p.eventMass E =
      C.mean (fun az => if E az.1 then 1 else 0) := by
    rw [← hlinks, event_mass_image, event_mass_eq_mean]
  have hsecond : q.eventMass E =
      C.mean (fun az => if E az.2 then 1 else 0) := by
    rw [← hrechts, event_mass_image, event_mass_eq_mean]
  rw [hfirst, hsecond]
  exact hh

/-- Total variation is at most the discrepancy mass of any existing
coupling with the correct marginal distributions. -/
theorem total_variation_le_coupling_error (p q : DiscreteDistribution A)
    (C : DiscreteDistribution (A × A))
    (hlinks : C.image Prod.fst = p) (hrechts : C.image Prod.snd = q) :
    totalvariation p q ≤ C.eventMass (fun az => az.1 ≠ az.2) := by
  rw [total_variation_eq_event_difference]
  calc
    _ ≤ |q.eventMass (fun a => p.mass a ≤ q.mass a) -
        p.eventMass (fun a => p.mass a ≤ q.mass a)| := le_abs_self _
    _ = |p.eventMass (fun a => p.mass a ≤ q.mass a) -
        q.eventMass (fun a => p.mass a ≤ q.mass a)| := abs_sub_comm _ _
    _ ≤ _ := event_difference_le_coupling_error p q C hlinks hrechts _

theorem total_variation_le_of_coupling (p q : DiscreteDistribution A)
    (C : DiscreteDistribution (A × A))
    (hlinks : C.image Prod.fst = p) (hrechts : C.image Prod.snd = q)
    {δ : ℝ} (hfehler : C.eventMass (fun az => az.1 ≠ az.2) ≤ δ) :
    totalvariation p q ≤ δ :=
  (total_variation_le_coupling_error p q C hlinks hrechts).trans hfehler

theorem event_difference_le_of_coupling (p q : DiscreteDistribution A)
    (C : DiscreteDistribution (A × A))
    (hlinks : C.image Prod.fst = p) (hrechts : C.image Prod.snd = q)
    {δ : ℝ} (hfehler : C.eventMass (fun az => az.1 ≠ az.2) ≤ δ)
    (E : A → Prop) : |p.eventMass E - q.eventMass E| ≤ δ :=
  (event_difference_le_coupling_error p q C hlinks hrechts E).trans hfehler

/-- Marginals may equivalently be specified as exact row and column sums,
as in the arithmetic model interface. -/
theorem total_variation_le_of_boundary_sums (p q : DiscreteDistribution A)
    (C : DiscreteDistribution (A × A))
    (hlinks : ∀ a, (∑' b, C.mass (a, b)) = p.mass a)
    (hrechts : ∀ b, (∑' a, C.mass (a, b)) = q.mass b)
    {δ : ℝ} (hfehler : C.eventMass (fun az => az.1 ≠ az.2) ≤ δ) :
    totalvariation p q ≤ δ := by
  apply total_variation_le_of_coupling p q C _ _ hfehler
  · apply ext_mass
    intro a
    exact (image_fst_mass C a).trans (hlinks a)
  · apply ext_mass
    intro b
    exact (image_snd_mass C b).trans (hrechts b)

#print axioms abs_difference_summable
#print axioms total_variation_eq_negative_sum
#print axioms total_variation_le_small_atoms
#print axioms total_variation_le_of_coupling
#print axioms event_difference_le_of_coupling
#print axioms total_variation_le_of_boundary_sums

end LambertDigits.Arithmetic.Model.DiscreteDistribution
