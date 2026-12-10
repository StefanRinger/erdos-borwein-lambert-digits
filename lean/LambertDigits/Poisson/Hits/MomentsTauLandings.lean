import LambertDigits.Poisson.Hits.MarksStatistics
import LambertDigits.Arithmetic.Model.MinusIntensityLowerValue

/-!
# Central landings and the unweighted loss count in the tau model

The exponent v₂(τ(A/d)) is at most w by the existing good initial
class. Hence the same central source range as in the minus case
applies. The three costs are bad classes, deleted incidences and
the local Poisson tail. Creating marks does not change any list length.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Poisson.Hits.TauArray
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

theorem kappa_le_w_on_good_class (Y η : ℝ) (s : Fin (Q Y))
    (hs : goodClass Y s) (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (i : Fin (k Y)) {d j : ℕ}
    (hdj : (d, j) ∈ shiftIncidences (words Y η) (LPrime Y) s.val i.val) :
    kappa Y s d i.val ≤ w Y := by
  obtain ⟨hdj, ht⟩ := mem_filter.mp hdj
  have hd := (mem_product.mp hdj).1
  have hdAt : d ∣ smallPartial Y s i.val := dvd_small_partial Y s d i.val
    (hdQ d hd) (ht ▸ dvd_add_source_shift (dilations_pos hd))
  exact (vTau_div_le_totalFactors (small_partial_pos Y s i.val).ne' hdAt).trans
    (hs.2 i.val (mem_range.mpr i.isLt))

theorem central_fiber_le_lists_card (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (s : Fin (Q Y))
    (hs : goodClass Y s) (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hsmall : 2 * w Y ≤ x0 Y) (nz : ℕ × (Offset Y → ℕ)) (i : Fin (k Y))
    (hi : retained Y (goodClass Y) s i.val)
    (hz : poissonPathEquiv Y nz.2 i ≤ x0 Y - 2 * w Y) :
    (LambertDigits.Arithmetic.Model.MinusArray.centralFiber Y η s i).card ≤ (modelListsPath Y η R hR (goodClass Y) s nz i).card := by
  let y := poissonPathEquiv Y nz.2 i + remainderPath Y η (goodClass Y) s nz.1 i
  let land : ℕ × ℕ → ℕ × ℕ := fun dj => (dj.1, dj.2 - (y + kappa Y s dj.1 i.val))
  have hroom (dj : ℕ × ℕ) (hdj : dj ∈ LambertDigits.Arithmetic.Model.MinusArray.centralFiber Y η s i) :
      y + kappa Y s dj.1 i.val ≤ x0 Y ∧ 2 * x0 Y < dj.2 ∧ dj.2 ≤ ell Y := by
    have hfull := LambertDigits.Arithmetic.Model.MinusArray.central_fiber_subset Y η s i hdj
    have hc := (mem_filter.mp hdj).1
    have hj := mem_Ioc.mp (mem_product.mp hc).2
    have hk := kappa_le_w_on_good_class Y η s hs hdQ i hfull
    have hw := remainder_path_le Y η (goodClass Y) s nz.1 i
    dsimp only [y]
    exact ⟨by omega, hj⟩
  have hinj : Set.InjOn land (LambertDigits.Arithmetic.Model.MinusArray.centralFiber Y η s i) := by
    intro a ha b hb hab
    have hd : a.1 = b.1 := by
      simpa only [land] using (@congrArg (ℕ × ℕ) ℕ (land a) (land b) Prod.fst hab)
    have hj := @congrArg (ℕ × ℕ) ℕ (land a) (land b) Prod.snd hab
    have ha' := hroom a ha
    have hb' := hroom b hb
    dsimp only [land] at hj
    rw [hd] at hj ha'
    exact Prod.ext hd (by omega)
  have hsub : (LambertDigits.Arithmetic.Model.MinusArray.centralFiber Y η s i).image land ⊆
      rawMinusTargetList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
        (kappa Y s) (retained Y (goodClass Y) s) i.val y := by
    intro a ha
    obtain ⟨dj, hdj, rfl⟩ := mem_image.mp ha
    have hfull := LambertDigits.Arithmetic.Model.MinusArray.central_fiber_subset Y η s i hdj
    have hc := (mem_filter.mp hdj).1
    have hd := (mem_product.mp hc).1
    have hj := (mem_Icc.mp (mem_product.mp (mem_filter.mp hfull).1).2)
    have hr := hroom dj hdj
    apply mem_raw_minus_target_list_iff.mpr
    refine ⟨hi, hd, ?_, ?_, dj.2, hj.1, hj.2, (mem_filter.mp hfull).2, ?_⟩
    · omega
    · omega
    · omega
  change (LambertDigits.Arithmetic.Model.MinusArray.centralFiber Y η s i).card ≤
    (marksListLift _ (minusTargetList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
      (kappa Y s) (retained Y (goodClass Y) s) i.val y)).card
  rw [card_marks_list_lift, card_minus_target_list]
  exact (card_image_of_injOn hinj).symm.le.trans (card_le_card hsub)

theorem hits_sum_list_le_i (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) :
    hitsSum (fun i => list Y η R hR gut s i (y i)) ≤ I Y η := by
  unfold hitsSum
  exact_mod_cast list_card_sum_le Y η R hR gut s y

theorem central_number_le_hits_add_error (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (s : Fin (Q Y))
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) (hsmall : 2 * w Y ≤ x0 Y)
    (nz : ℕ × (Offset Y → ℕ)) :
    (LambertDigits.Arithmetic.Model.MinusArray.centralNumber Y η : ℝ) ≤ hitsSum (modelListsPath Y η R hR (goodClass Y) s nz) +
      (if ¬goodClass Y s then (I Y η : ℝ) else 0) +
      deletionSum Y η s + LambertDigits.Arithmetic.Model.MinusArray.poissonLoss Y η s nz := by
  by_cases hs : goodClass Y s
  · simp only [hs, not_true_eq_false, if_false, add_zero]
    rw [hits_sum_eq_sum, deletionSum, LambertDigits.Arithmetic.Model.MinusArray.poissonLoss, ← sum_add_distrib, ← sum_add_distrib]
    have hc : (LambertDigits.Arithmetic.Model.MinusArray.centralNumber Y η : ℝ) = ∑ i : Fin (k Y), ((LambertDigits.Arithmetic.Model.MinusArray.centralFiber Y η s i).card : ℝ) := by
      exact_mod_cast (LambertDigits.Arithmetic.Model.MinusArray.sum_central_fiber Y η s).symm
    rw [hc]
    apply sum_le_sum
    intro i _
    by_cases hz : x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i
    · simp only [hz, if_true]
      have hcard : 0 ≤ ((modelListsPath Y η R hR (goodClass Y) s nz i).card : ℝ) := Nat.cast_nonneg _
      split_ifs
      · linarith [Nat.cast_nonneg (α := ℝ) (shiftIncidences (words Y η) (LPrime Y) s.val i.val).card]
      · linarith
    · simp only [hz, if_false, add_zero]
      by_cases hi : retained Y (goodClass Y) s i.val
      · have hgood : ¬(mStar Y < wordDivisorMultiplicity (fullWords Y) (s.val + i.val) ∨
            smallBudget Y < smallOmega (D Y) (smallPartial Y s i.val)) := by
          rcases hi with ⟨_, hm, hB⟩
          omega
        rw [if_neg hgood, add_zero]
        exact_mod_cast central_fiber_le_lists_card Y η R hR s hs hdQ hsmall nz i hi (Nat.le_of_not_gt hz)
      · have hbad : mStar Y < wordDivisorMultiplicity (fullWords Y) (s.val + i.val) ∨
            smallBudget Y < smallOmega (D Y) (smallPartial Y s i.val) := by
          by_contra h
          apply hi
          refine ⟨hs, ?_, ?_⟩ <;> omega
        rw [if_pos hbad]
        have hle : ((LambertDigits.Arithmetic.Model.MinusArray.centralFiber Y η s i).card : ℝ) ≤
            (shiftIncidences (words Y η) (LPrime Y) s.val i.val).card := by
          exact_mod_cast card_le_card (LambertDigits.Arithmetic.Model.MinusArray.central_fiber_subset Y η s i)
        linarith [Nat.cast_nonneg (α := ℝ) (modelListsPath Y η R hR (goodClass Y) s nz i).card]
  · simp only [hs, not_false_eq_true, if_true]
    have hc : (LambertDigits.Arithmetic.Model.MinusArray.centralNumber Y η : ℝ) ≤ I Y η := by exact_mod_cast LambertDigits.Arithmetic.Model.MinusArray.central_number_le_i Y η
    linarith [hits_sum_nonneg (modelListsPath Y η R hR (goodClass Y) s nz),
      deletionSum_nonneg Y η s, LambertDigits.Arithmetic.Model.MinusArray.poisson_loss_nonneg Y η s nz]

theorem central_number_le_mean_hits_add_error (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) (hsmall : 2 * w Y ≤ x0 Y)
    (τ : ℝ) (hτ : 0 ≤ τ) (htail : ∀ i : Fin (k Y), K.law.eventMass
      (fun nz => x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i) ≤ τ) :
    (LambertDigits.Arithmetic.Model.MinusArray.centralNumber Y η : ℝ) ≤
      K.law.mean (fun nz => hitsSum (modelListsPath Y η R hR (goodClass Y) s nz)) +
      (if ¬goodClass Y s then (I Y η : ℝ) else 0) + deletionSum Y η s + (I Y η : ℝ) * τ := by
  let f := fun nz => hitsSum (modelListsPath Y η R hR (goodClass Y) s nz)
  let B : ℝ := if ¬goodClass Y s then (I Y η : ℝ) else 0
  let d := deletionSum Y η s
  have hf : Summable (fun nz => K.law.mass nz * f nz) := by
    apply K.law.mean_summable_of_bound f (I Y η : ℝ)
    · exact fun _ => hits_sum_nonneg _
    · intro nz
      exact hits_sum_list_le_i Y η R hR (goodClass Y) s _
  have hg := K.law.mean_summable_of_bound (LambertDigits.Arithmetic.Model.MinusArray.poissonLoss Y η s)
    (LambertDigits.Arithmetic.Model.MinusArray.centralNumber Y η : ℝ) (LambertDigits.Arithmetic.Model.MinusArray.poisson_loss_nonneg Y η s) (LambertDigits.Arithmetic.Model.MinusArray.poisson_loss_le_central_number Y η s)
  have hb := K.law.sum.summable.mul_right B
  have hd := K.law.sum.summable.mul_right d
  have hfb : Summable (fun nz => K.law.mass nz * (f nz + B)) := by
    simpa only [mul_add] using hf.add hb
  have hfbd : Summable (fun nz => K.law.mass nz * (f nz + B + d)) := by
    simpa only [mul_add] using hfb.add hd
  have hall : Summable (fun nz => K.law.mass nz * (f nz + B + d + LambertDigits.Arithmetic.Model.MinusArray.poissonLoss Y η s nz)) := by
    simpa only [mul_add] using hfbd.add hg
  have hh := K.law.mean_le_mean (fun _ => (LambertDigits.Arithmetic.Model.MinusArray.centralNumber Y η : ℝ))
    (fun nz => f nz + B + d + LambertDigits.Arithmetic.Model.MinusArray.poissonLoss Y η s nz)
    (K.law.sum.summable.mul_right _) hall
    (central_number_le_hits_add_error Y η R hR s hdQ hsmall)
  rw [K.law.mean_const,
    K.law.mean_add (fun nz => f nz + B + d) (LambertDigits.Arithmetic.Model.MinusArray.poissonLoss Y η s) hfbd hg,
    K.law.mean_add (fun nz => f nz + B) (fun _ => d) hfb hd,
    K.law.mean_add f (fun _ => B) hf hb,
    K.law.mean_const, K.law.mean_const] at hh
  have ht := LambertDigits.Arithmetic.Model.MinusArray.poisson_loss_mean_le Y η s K τ htail
  have hc : (LambertDigits.Arithmetic.Model.MinusArray.centralNumber Y η : ℝ) ≤ I Y η := by exact_mod_cast LambertDigits.Arithmetic.Model.MinusArray.central_number_le_i Y η
  have hct := mul_le_mul_of_nonneg_right hc hτ
  change (LambertDigits.Arithmetic.Model.MinusArray.centralNumber Y η : ℝ) ≤ K.law.mean f + B + d + (I Y η : ℝ) * τ
  linarith

/-- The total number of actual model landings under the original weights. -/
def modelAssemblyHits (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) : ℝ :=
  ∑ s, initialWeight Y s * (K s).law.mean
    (fun nz => hitsSum (modelListsPath Y η R hR (goodClass Y) s nz))

/-- Finite total accounting with the same three errors as for the minus array. -/
theorem central_number_le_assembly_hits_add_error (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) (hsmall : 2 * w Y ≤ x0 Y)
    (τ : ℝ) (hτ : 0 ≤ τ) (htail : ∀ (s : Fin (Q Y)) (i : Fin (k Y)),
      (K s).law.eventMass
        (fun nz => x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i) ≤ τ) :
    (LambertDigits.Arithmetic.Model.MinusArray.centralNumber Y η : ℝ) ≤ modelAssemblyHits Y η R hR K +
      (I Y η : ℝ) * badClassMass Y +
      (∑ s, initialWeight Y s * deletionSum Y η s) + (I Y η : ℝ) * τ := by
  have hh := sum_le_sum (s := (univ : Finset (Fin (Q Y))))
    (fun s _ => mul_le_mul_of_nonneg_left
      (central_number_le_mean_hits_add_error Y η R hR s (K s)
        hdQ hsmall τ hτ (htail s)) (initial_weight_nonneg Y s))
  have hbad : (∑ s : Fin (Q Y), initialWeight Y s *
      (if ¬goodClass Y s then (I Y η : ℝ) else 0)) = (I Y η : ℝ) * badClassMass Y := by
    unfold badClassMass
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    by_cases hs : goodClass Y s <;> simp [hs, mul_comm]
  simp_rw [mul_add, sum_add_distrib] at hh
  rw [hbad] at hh
  simp only [← sum_mul, initial_weight_sum, one_mul] at hh
  exact hh

#print axioms central_fiber_le_lists_card
#print axioms central_number_le_assembly_hits_add_error

end LambertDigits.Poisson.Hits.TauArray
