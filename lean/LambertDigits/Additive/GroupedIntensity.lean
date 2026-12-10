import LambertDigits.Additive.GroupedIncidences
import LambertDigits.Additive.GroupedTameGeometry
import LambertDigits.Additive.GroupedBudget
import LambertDigits.Arithmetic.Model.IntensityLowerValue

/-! # The exact pattern-size intensity of the independent grouping shift -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Additive.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace LambertDigits.Additive.GroupedTame
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual total grouped path size before averaging the original coupling. -/
def pathSize (F : Finset ℕ) (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (a : Fin (Q Y)) (r : Fin (patternSpan F))
    (nz : ℕ×(TameParameters.Offset C Y → ℕ)) : ℕ :=
  ∑i : Fin (k C Y),(modelPath F f C Y η good a r nz i).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), one
actual path still obeys the original incidence cap for every residue. -/
theorem pathSizeLeIncidences (F : Finset ℕ) (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (a : Fin (Q Y)) (r : Fin (patternSpan F))
    (nz : ℕ×(TameParameters.Offset C Y → ℕ)) :
    pathSize F f C Y η good a r nz≤TameParameters.I C Y η := by
  calc
    _ ≤ ∑i : Fin (k C Y),arrayMultiplicity C Y η good a i := by
      apply sum_le_sum
      intro i _
      exact groupedListCardLeMultiplicity _ _ _ _ _ _ _ _ _ _ _
    _ ≤ _ := by
      change (∑i : Fin (k C Y),listsMultiplicity (words Y η)
        (TameParameters.LPrime C Y) a.val (retained Y good a) i.val)≤_
      rw [Fin.sum_univ_eq_sum_range]
      exact sum_lists_multiplicity_le _ _ _ _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), after
averaging all residue choices, each genuine original read incidence is
used at most once for each fixed pattern member. -/
theorem sumPathSizeLe (F : Finset ℕ) (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (a : Fin (Q Y))
    (nz : ℕ×(TameParameters.Offset C Y → ℕ)) :
    (∑r : Fin (patternSpan F),pathSize F f C Y η good a r nz)≤
      F.card*TameParameters.I C Y η := by
  unfold pathSize
  rw [sum_comm]
  calc
    _ ≤ ∑i : Fin (k C Y),F.card*arrayMultiplicity C Y η good a i := by
      apply sum_le_sum
      intro i _
      exact sumGroupedListCardLe F (words Y η) (TameParameters.x0 C Y)
        (ell Y) (TameParameters.LPrime C Y) a.val (kappa f Y a)
        (retained Y good a) i.val
        (poissonPathEquiv C Y nz.2 i+remainderPath C Y η good a nz.1 i)
    _ = F.card*∑i : Fin (k C Y),arrayMultiplicity C Y η good a i := by rw [mul_sum]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      change (∑i : Fin (k C Y),listsMultiplicity (words Y η)
        (TameParameters.LPrime C Y) a.val (retained Y good a) i.val)≤_
      rw [Fin.sum_univ_eq_sum_range]
      exact sum_lists_multiplicity_le _ _ _ _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), every
class-and-residue total expectation is under the same original coupling. -/
theorem fieldTotalExpectation (F : Finset ℕ) (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop)
    (K : ∀a : Fin (Q Y),TameParameters.ModelCoupling C Y a)
    (s : Fin (Q Y)×Fin (patternSpan F)) :
    (∑c : Fin (cellCount F C Y η),(field F f C Y η good K).expectation s
      (fun x => (ReadField.hits x c : ℝ)))=
      (K s.1).law.mean (fun nz => (pathSize F f C Y η good s.1 s.2 nz : ℝ)) := by
  calc
    _ = (field F f C Y η good K).expectation s
        (fun x => ((∑c,ReadField.hits x c) : ℝ)) := by
      unfold ReadField.expectation
      simp only [Nat.cast_sum,mul_sum]
      rw [sum_comm]
    _ = _ := by
      rw [fieldExpectation]
      congr 1
      funext nz
      exact_mod_cast ReadField.sum_hits_eq_sum_card
        (modelPath F f C Y η good s.1 s.2 nz)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
actual uniform-residue intensity is at most pattern size times the exact
read/group normalization, without an independence or mean assumption. -/
theorem fieldIntensityLe (F : Finset ℕ) (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (good : Fin (Q Y) → Prop)
    (K : ∀a : Fin (Q Y),TameParameters.ModelCoupling C Y a) :
    (field F f C Y η good K).b≤
      (F.card : ℝ)*TameParameters.I C Y η/
        ((patternSpan F : ℝ)*cellCount F C Y η) := by
  have hmean (a : Fin (Q Y)) :
      (∑r : Fin (patternSpan F),(K a).law.mean
        (fun nz => (pathSize F f C Y η good a r nz : ℝ)))≤
        (F.card : ℝ)*TameParameters.I C Y η := by
    have hs (r : Fin (patternSpan F)) := (K a).law.mean_summable_of_bound
      (fun nz => (pathSize F f C Y η good a r nz : ℝ))
      (TameParameters.I C Y η) (fun _ => Nat.cast_nonneg _)
      (fun nz => Nat.cast_le.mpr (pathSizeLeIncidences F f C Y η good a r nz))
    rw [←(K a).law.mean_sum _ hs]
    have hbound (nz) : (∑r : Fin (patternSpan F),(pathSize F f C Y η good a r nz : ℝ))≤
        (F.card : ℝ)*TameParameters.I C Y η := by
      exact_mod_cast sumPathSizeLe F f C Y η good a nz
    have h := (K a).law.mean_le_mean _ (fun _ => (F.card : ℝ)*TameParameters.I C Y η)
      ((K a).law.mean_summable_of_bound _ ((F.card : ℝ)*TameParameters.I C Y η)
        (fun _ => sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hbound)
      ((K a).law.sum.summable.mul_right _) hbound
    simpa only [mean_const] using h
  unfold ReadField.b
  simp_rw [fieldTotalExpectation,fieldInitialWeight]
  have hsum : (∑s : Fin (Q Y)×Fin (patternSpan F),
      (Q Y : ℝ)⁻¹*(patternSpan F : ℝ)⁻¹*(K s.1).law.mean
        (fun nz => (pathSize F f C Y η good s.1 s.2 nz : ℝ)))≤
      (patternSpan F : ℝ)⁻¹*((F.card : ℝ)*TameParameters.I C Y η) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑a : Fin (Q Y),(Q Y : ℝ)⁻¹*(patternSpan F : ℝ)⁻¹*
          ∑r : Fin (patternSpan F),(K a).law.mean
            (fun nz => (pathSize F f C Y η good a r nz : ℝ)) := by simp only [mul_sum]
      _ ≤ ∑_a : Fin (Q Y),(Q Y : ℝ)⁻¹*(patternSpan F : ℝ)⁻¹*
          ((F.card : ℝ)*TameParameters.I C Y η) :=
        sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hmean a) (by positivity))
      _ = _ := by
        have hQ : (Q Y : ℝ)≠0 := by exact_mod_cast (Q_pos Y).ne'
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp
  exact (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)).trans_eq (by ring)

end LambertDigits.Additive.GroupedTame

#print axioms LambertDigits.Additive.GroupedTame.fieldIntensityLe
