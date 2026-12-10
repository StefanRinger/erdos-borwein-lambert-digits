import LambertDigits.Arithmetic.Model.RecoveryFinite
import LambertDigits.Arithmetic.Model.PoissonTail

/-! # The central source range and lower model intensity

An optional transfer for Proposition. Central incidences
certainly land when the associated Poisson value is at most x₀−2w.
The tail parameter visible below is replaced by the Poisson threshold;
it is not a new named mathematical input.
-/

noncomputable section
open scoped BigOperators Classical
open Finset Filter
open scoped Topology

namespace LambertDigits.Arithmetic.Model

set_option backward.isDefEq.respectTransparency false

theorem omega_le_totalFactors (n : ℕ) : omega n ≤ ArithmeticFunction.cardFactors n := by
  rw [omega, ArithmeticFunction.cardDistinctFactors_apply, ArithmeticFunction.cardFactors_apply]
  exact (List.dedup_sublist _).length_le

theorem omega_div_le_totalFactors {A d : ℕ} (hA : A ≠ 0) (hdA : d ∣ A) :
    omega (A / d) ≤ ArithmeticFunction.cardFactors A := by
  apply le_trans _ (omega_le_totalFactors A)
  rw [array_omega_eq_card, array_omega_eq_card]
  exact card_le_card (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdA) hA)

def hitsSum {J k : ℕ} (x : Fin k → Finset (Fin J)) : ℝ :=
  (∑ i, (x i).card : ℕ)

theorem hits_sum_nonneg {J k : ℕ} (x : Fin k → Finset (Fin J)) :
    0 ≤ hitsSum x := Nat.cast_nonneg _

theorem hits_sum_eq_sum {J k : ℕ} (x : Fin k → Finset (Fin J)) :
    hitsSum x = ∑ i, ((x i).card : ℝ) := by simp only [hitsSum, Nat.cast_sum]

theorem sum_fin_source_fibers (A : Finset (ℕ × ℕ)) (s k : ℕ)
    (hA : ∀ dj ∈ A, sourceShift dj.1 s dj.2 < k) :
    (∑ i : Fin k, (A.filter (fun dj => sourceShift dj.1 s dj.2 = i.val)).card) = A.card := by
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro dj hdj
  let q : Fin k := ⟨sourceShift dj.1 s dj.2, hA dj hdj⟩
  change (∑ i : Fin k, if q.val = i.val then 1 else 0) = 1
  simp only [← Fin.ext_iff, sum_ite_eq, mem_univ, if_true]

namespace DiscreteDistribution

theorem mean_summable_of_bound {A : Type} (p : DiscreteDistribution A)
    (f : A → ℝ) (C : ℝ) (hf0 : ∀ a, 0 ≤ f a) (hfC : ∀ a, f a ≤ C) :
    Summable (fun a => p.mass a * f a) := by
  exact Summable.of_nonneg_of_le (fun a => mul_nonneg (p.nonneg a) (hf0 a))
    (fun a => mul_le_mul_of_nonneg_left (hfC a) (p.nonneg a)) (p.sum.summable.mul_right C)

theorem mean_const {A : Type} (p : DiscreteDistribution A) (c : ℝ) :
    p.mean (fun _ => c) = c := by
  exact (p.sum.mul_right c).tsum_eq.trans (one_mul c)

theorem mean_add {A : Type} (p : DiscreteDistribution A) (f g : A → ℝ)
    (hf : Summable (fun a => p.mass a * f a))
    (hg : Summable (fun a => p.mass a * g a)) :
    p.mean (fun a => f a + g a) = p.mean f + p.mean g := by
  unfold mean
  simp only [mul_add]
  exact hf.tsum_add hg

theorem mean_le_mean {A : Type} (p : DiscreteDistribution A) (f g : A → ℝ)
    (hf : Summable (fun a => p.mass a * f a))
    (hg : Summable (fun a => p.mass a * g a)) (hle : ∀ a, f a ≤ g a) :
    p.mean f ≤ p.mean g :=
  Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hle a) (p.nonneg a)) hf hg

theorem mean_sum {A B : Type} [Fintype B] (p : DiscreteDistribution A)
    (f : B → A → ℝ) (hf : ∀ b, Summable (fun a => p.mass a * f b a)) :
    p.mean (fun a => ∑ b, f b a) = ∑ b, p.mean (f b) := by
  unfold mean
  simp only [mul_sum]
  exact Summable.tsum_finsetSum (fun b _ => hf b)

theorem mean_indicator_mul {A : Type} (p : DiscreteDistribution A)
    (E : A → Prop) (c : ℝ) :
    p.mean (fun a => if E a then c else 0) = c * p.eventMass E := by
  unfold mean eventMass
  calc
    _ = ∑' a, c * (if E a then p.mass a else 0) := by
      apply tsum_congr
      intro a
      by_cases h : E a <;> simp only [h, if_true, if_false, mul_zero, zero_mul, mul_comm]
    _ = _ := (p.event_summable E).tsum_mul_left c

end DiscreteDistribution

namespace PaperArray

open PaperParameter

def centralIncidences (Y η : ℝ) : Finset (ℕ × ℕ) :=
  words Y η ×ˢ Ioc (x0 Y) (ell Y - x0 Y)

def centralFiber (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k Y)) : Finset (ℕ × ℕ) :=
  (centralIncidences Y η).filter (fun dj => sourceShift dj.1 s.val dj.2 = i.val)

def centralNumber (Y η : ℝ) : ℕ := (centralIncidences Y η).card

theorem central_incidences_subset (Y η : ℝ) :
    centralIncidences Y η ⊆ incidences (words Y η) (LPrime Y) := by
  intro dj hdj
  obtain ⟨hd, hj⟩ := mem_product.mp hdj
  apply mem_product.mpr
  refine ⟨hd, mem_Icc.mpr ⟨?_, ?_⟩⟩
  · have := (mem_Ioc.mp hj).1
    omega
  · have := (mem_Ioc.mp hj).2
    unfold LPrime
    omega

theorem central_fiber_subset (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k Y)) :
    centralFiber Y η s i ⊆ shiftIncidences (words Y η) (LPrime Y) s.val i.val := by
  intro dj hdj
  obtain ⟨hc, ht⟩ := mem_filter.mp hdj
  exact mem_filter.mpr ⟨central_incidences_subset Y η hc, ht⟩

theorem sum_central_fiber (Y η : ℝ) (s : Fin (Q Y)) :
    (∑ i : Fin (k Y), (centralFiber Y η s i).card) = centralNumber Y η := by
  apply sum_fin_source_fibers
  intro dj hdj
  have hfull := central_incidences_subset Y η hdj
  obtain ⟨hd, hj⟩ := mem_product.mp hfull
  exact (source_shift_lt (dilations_pos hd) (dilations_le hd) (mem_Icc.mp hj).2 s.val).trans_le
    (Nat.le_succ _)

theorem central_number_le_i (Y η : ℝ) : centralNumber Y η ≤ I Y η := by
  exact (card_le_card (central_incidences_subset Y η)).trans_eq (card_incidences _ _)

theorem central_number_eq (Y η : ℝ) :
    centralNumber Y η = M Y η * ((ell Y - x0 Y) - x0 Y) := by
  simp only [centralNumber, centralIncidences, card_product, Nat.card_Ioc, M]

theorem kappa_le_w_on_good_class (Y η : ℝ) (s : Fin (Q Y))
    (hs : goodClass Y s) (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (i : Fin (k Y)) {d j : ℕ}
    (hdj : (d, j) ∈ shiftIncidences (words Y η) (LPrime Y) s.val i.val) :
    kappa Y s d i.val ≤ w Y := by
  obtain ⟨hdj, ht⟩ := mem_filter.mp hdj
  have hd := (mem_product.mp hdj).1
  have hdAt : d ∣ smallPartial Y s i.val := dvd_small_partial Y s d i.val
    (hdQ d hd) (ht ▸ dvd_add_source_shift (dilations_pos hd))
  exact (omega_div_le_totalFactors (small_partial_pos Y s i.val).ne' hdAt).trans
    (hs.2 i.val (mem_range.mpr i.isLt))

/-- A central source slot is certainly read when the Poisson value is small. -/
theorem central_fiber_le_lists_card (Y η : ℝ) (s : Fin (Q Y))
    (hs : goodClass Y s) (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hsmall : 2 * w Y ≤ x0 Y) (nz : ℕ × (Offset Y → ℕ)) (i : Fin (k Y))
    (hi : retained Y (goodClass Y) s i.val)
    (hz : poissonPathEquiv Y nz.2 i ≤ x0 Y - 2 * w Y) :
    (centralFiber Y η s i).card ≤ (modelListsPath Y η (goodClass Y) s nz i).card := by
  let y := poissonPathEquiv Y nz.2 i + remainderPath Y η (goodClass Y) s nz.1 i
  let land : ℕ × ℕ → ℕ × ℕ := fun dj => (dj.1, dj.2 + y + kappa Y s dj.1 i.val)
  have hinj : Function.Injective land := by
    intro a b hab
    have hd : a.1 = b.1 := by
      simpa only [land] using (@congrArg (ℕ × ℕ) ℕ (land a) (land b) Prod.fst hab)
    have hj := @congrArg (ℕ × ℕ) ℕ (land a) (land b) Prod.snd hab
    dsimp only [land] at hj
    rw [hd] at hj
    exact Prod.ext hd (by omega)
  have hsub : (centralFiber Y η s i).image land ⊆
      rawTargetList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
        (kappa Y s) (retained Y (goodClass Y) s) i.val y := by
    intro a ha
    obtain ⟨dj, hdj, rfl⟩ := mem_image.mp ha
    have hfull := central_fiber_subset Y η s i hdj
    have hc := (mem_filter.mp hdj).1
    have hd := (mem_product.mp hc).1
    have hj := (mem_product.mp hc).2
    have hk := kappa_le_w_on_good_class Y η s hs hdQ i hfull
    have hw := remainder_path_le Y η (goodClass Y) s nz.1 i
    apply mem_raw_target_list_iff.mpr
    refine ⟨hi, hd, ?_, ?_, dj.2, (mem_Icc.mp ((mem_product.mp
      (mem_filter.mp hfull).1).2)).1, (mem_Icc.mp ((mem_product.mp
      (mem_filter.mp hfull).1).2)).2, (mem_filter.mp hfull).2, rfl⟩
    · have := (mem_Ioc.mp hj).1
      omega
    · have hjhi := (mem_Ioc.mp hj).2
      have hjlo := (mem_Ioc.mp hj).1
      dsimp only [land, y]
      omega
  change (centralFiber Y η s i).card ≤
    (targetList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
      (kappa Y s) (retained Y (goodClass Y) s) i.val y).card
  rw [card_target_list]
  exact (card_image_of_injective _ hinj).symm.le.trans (card_le_card hsub)

theorem hits_sum_list_le_i (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) :
    hitsSum (fun i => list Y η gut s i (y i)) ≤ I Y η := by
  have hnat : (∑ i : Fin (k Y), (list Y η gut s i (y i)).card) ≤ I Y η := by
    calc
      _ ≤ ∑ i : Fin (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
          (retained Y gut s) i.val := by
        apply sum_le_sum
        intro i _
        exact (card_target_list _ _ _ _ _ _ _ _ _).trans_le (card_raw_target_list_le _ _ _ _ _ _ _ _ _)
      _ = ∑ t ∈ range (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
          (retained Y gut s) t := Fin.sum_univ_eq_sum_range _ _
      _ ≤ I Y η := sum_lists_multiplicity_le _ _ _ _ _
  unfold hitsSum
  exact_mod_cast hnat

def poissonLoss (Y η : ℝ) (s : Fin (Q Y)) (nz : ℕ × (Offset Y → ℕ)) : ℝ :=
  ∑ i : Fin (k Y), if x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i
    then ((centralFiber Y η s i).card : ℝ) else 0

theorem poisson_loss_nonneg (Y η : ℝ) (s : Fin (Q Y)) (nz : ℕ × (Offset Y → ℕ)) :
    0 ≤ poissonLoss Y η s nz := by
  apply sum_nonneg
  intro i _
  split_ifs <;> positivity

theorem poisson_loss_le_central_number (Y η : ℝ) (s : Fin (Q Y))
    (nz : ℕ × (Offset Y → ℕ)) :
    poissonLoss Y η s nz ≤ centralNumber Y η := by
  have heq : (∑ i : Fin (k Y), ((centralFiber Y η s i).card : ℝ)) = centralNumber Y η := by
    exact_mod_cast sum_central_fiber Y η s
  rw [← heq]
  apply sum_le_sum
  intro i _
  split_ifs
  · exact le_rfl
  · positivity

/-- Pointwise, only the three specified classes of incidences are missing. -/
theorem central_number_le_hits_add_error (Y η : ℝ) (s : Fin (Q Y))
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) (hsmall : 2 * w Y ≤ x0 Y)
    (nz : ℕ × (Offset Y → ℕ)) :
    (centralNumber Y η : ℝ) ≤ hitsSum (modelListsPath Y η (goodClass Y) s nz) +
      (if ¬goodClass Y s then (I Y η : ℝ) else 0) +
      deletionSum Y η s + poissonLoss Y η s nz := by
  by_cases hs : goodClass Y s
  · simp only [hs, not_true_eq_false, if_false, add_zero]
    rw [hits_sum_eq_sum, deletionSum, poissonLoss, ← sum_add_distrib, ← sum_add_distrib]
    have hc : (centralNumber Y η : ℝ) = ∑ i : Fin (k Y), ((centralFiber Y η s i).card : ℝ) := by
      exact_mod_cast (sum_central_fiber Y η s).symm
    rw [hc]
    apply sum_le_sum
    intro i _
    by_cases hz : x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i
    · simp only [hz, if_true]
      have hcard : 0 ≤ ((modelListsPath Y η (goodClass Y) s nz i).card : ℝ) := Nat.cast_nonneg _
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
        exact_mod_cast central_fiber_le_lists_card Y η s hs hdQ hsmall nz i hi (Nat.le_of_not_gt hz)
      · have hbad : mStar Y < wordDivisorMultiplicity (fullWords Y) (s.val + i.val) ∨
            smallBudget Y < smallOmega (D Y) (smallPartial Y s i.val) := by
          by_contra h
          apply hi
          refine ⟨hs, ?_, ?_⟩ <;> omega
        rw [if_pos hbad]
        have hle : ((centralFiber Y η s i).card : ℝ) ≤
            (shiftIncidences (words Y η) (LPrime Y) s.val i.val).card := by
          exact_mod_cast card_le_card (central_fiber_subset Y η s i)
        linarith [Nat.cast_nonneg (α := ℝ) (modelListsPath Y η (goodClass Y) s nz i).card]
  · simp only [hs, not_false_eq_true, if_true]
    have hc : (centralNumber Y η : ℝ) ≤ I Y η := by exact_mod_cast central_number_le_i Y η
    linarith [hits_sum_nonneg (modelListsPath Y η (goodClass Y) s nz),
      deletionSum_nonneg Y η s, poisson_loss_nonneg Y η s nz]

theorem poisson_loss_mean_le (Y η : ℝ) (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (τ : ℝ) (htail : ∀ i : Fin (k Y), K.law.eventMass
      (fun nz => x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i) ≤ τ) :
    K.law.mean (poissonLoss Y η s) ≤ (centralNumber Y η : ℝ) * τ := by
  unfold poissonLoss
  rw [K.law.mean_sum]
  · calc
      _ = ∑ i : Fin (k Y), ((centralFiber Y η s i).card : ℝ) *
          K.law.eventMass (fun nz => x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i) := by
        apply sum_congr rfl
        intro i _
        have hh := K.law.mean_indicator_mul
          (fun nz => x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i)
          ((centralFiber Y η s i).card : ℝ)
        convert hh using 1
        congr 1
        funext nz
        by_cases h : x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i <;>
          simp only [h, if_true, if_false]
      _ ≤ ∑ i : Fin (k Y), ((centralFiber Y η s i).card : ℝ) * τ := by
        exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (htail i) (Nat.cast_nonneg _))
      _ = (centralNumber Y η : ℝ) * τ := by
        rw [← sum_mul]
        congr 1
        exact_mod_cast sum_central_fiber Y η s
  · intro i
    apply K.law.mean_summable_of_bound _ ((centralFiber Y η s i).card : ℝ)
    · intro nz; split_ifs <;> positivity
    · intro nz; split_ifs
      · exact le_rfl
      · positivity

theorem central_number_le_mean_hits_add_error (Y η : ℝ)
    (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) (hsmall : 2 * w Y ≤ x0 Y)
    (τ : ℝ) (hτ : 0 ≤ τ) (htail : ∀ i : Fin (k Y), K.law.eventMass
      (fun nz => x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i) ≤ τ) :
    (centralNumber Y η : ℝ) ≤
      K.law.mean (fun nz => hitsSum (modelListsPath Y η (goodClass Y) s nz)) +
      (if ¬goodClass Y s then (I Y η : ℝ) else 0) + deletionSum Y η s + (I Y η : ℝ) * τ := by
  let f := fun nz => hitsSum (modelListsPath Y η (goodClass Y) s nz)
  let B : ℝ := if ¬goodClass Y s then (I Y η : ℝ) else 0
  let d := deletionSum Y η s
  have hf : Summable (fun nz => K.law.mass nz * f nz) := by
    apply K.law.mean_summable_of_bound f (I Y η : ℝ)
    · exact fun _ => hits_sum_nonneg _
    · intro nz
      exact hits_sum_list_le_i Y η (goodClass Y) s _
  have hg := K.law.mean_summable_of_bound (poissonLoss Y η s)
    (centralNumber Y η : ℝ) (poisson_loss_nonneg Y η s) (poisson_loss_le_central_number Y η s)
  have hb := K.law.sum.summable.mul_right B
  have hd := K.law.sum.summable.mul_right d
  have hfb : Summable (fun nz => K.law.mass nz * (f nz + B)) := by
    simpa only [mul_add] using hf.add hb
  have hfbd : Summable (fun nz => K.law.mass nz * (f nz + B + d)) := by
    simpa only [mul_add] using hfb.add hd
  have hall : Summable (fun nz => K.law.mass nz * (f nz + B + d + poissonLoss Y η s nz)) := by
    simpa only [mul_add] using hfbd.add hg
  have hh := K.law.mean_le_mean (fun _ => (centralNumber Y η : ℝ))
    (fun nz => f nz + B + d + poissonLoss Y η s nz)
    (K.law.sum.summable.mul_right _) hall
    (central_number_le_hits_add_error Y η s hdQ hsmall)
  rw [K.law.mean_const,
    K.law.mean_add (fun nz => f nz + B + d) (poissonLoss Y η s) hfbd hg,
    K.law.mean_add (fun nz => f nz + B) (fun _ => d) hfb hd,
    K.law.mean_add f (fun _ => B) hf hb,
    K.law.mean_const, K.law.mean_const] at hh
  have ht := poisson_loss_mean_le Y η s K τ htail
  have hc : (centralNumber Y η : ℝ) ≤ I Y η := by exact_mod_cast central_number_le_i Y η
  have hct := mul_le_mul_of_nonneg_right hc hτ
  change (centralNumber Y η : ℝ) ≤ K.law.mean f + B + d + (I Y η : ℝ) * τ
  linarith

theorem kernel_field_b_eq (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    (kernelField Y η (goodClass Y) K).b =
      (∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => hitsSum (modelListsPath Y η (goodClass Y) s nz))) / J Y η := by
  change (modelField Y η (goodClass Y) K).b = _
  unfold ReadField.b ReadField.expectation
  congr 1
  apply sum_congr rfl
  intro s _
  change initialWeight Y s * _ = _
  congr 1
  rw [sum_comm]
  calc
    _ = ∑ x, (modelField Y η (goodClass Y) K).P s x * hitsSum x := by
      apply sum_congr rfl
      intro x _
      rw [← mul_sum]
      congr 1
      unfold hitsSum
      rw [← ReadField.sum_hits_eq_sum_card, Nat.cast_sum]
    _ = _ := by
      simp_rw [model_field_p_image]
      exact DiscreteDistribution.mean_image_fintype _ _ _

/-- A finite lower bound with an openly visible local coordinate tail parameter. -/
theorem intensity_lower_value_finite (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) (hsmall : 2 * w Y ≤ x0 Y)
    (τ : ℝ) (hτ : 0 ≤ τ) (htail : ∀ (s : Fin (Q Y)) (i : Fin (k Y)),
      (K s).law.eventMass
        (fun nz => x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i) ≤ τ) :
    (centralNumber Y η : ℝ) / J Y η -
      ((I Y η : ℝ) / J Y η) * badClassMass Y - deletionMass Y η -
      ((I Y η : ℝ) / J Y η) * τ ≤ (kernelField Y η (goodClass Y) K).b := by
  have hh := sum_le_sum (s := (univ : Finset (Fin (Q Y))))
    (fun s _ => mul_le_mul_of_nonneg_left
      (central_number_le_mean_hits_add_error Y η s (K s) hdQ hsmall τ hτ (htail s))
      (initial_weight_nonneg Y s))
  have hbad : (∑ s : Fin (Q Y), initialWeight Y s *
      (if ¬goodClass Y s then (I Y η : ℝ) else 0)) = (I Y η : ℝ) * badClassMass Y := by
    unfold badClassMass
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    by_cases hs : goodClass Y s <;> simp only [hs, not_true_eq_false, not_false_eq_true,
      if_true, if_false, mul_zero, mul_one] <;> ring
  simp_rw [mul_add, sum_add_distrib] at hh
  rw [hbad] at hh
  simp only [← sum_mul, initial_weight_sum, one_mul] at hh
  have hhdiv := div_le_div_of_nonneg_right hh (Nat.cast_nonneg (J Y η) : (0 : ℝ) ≤ J Y η)
  rw [add_div, add_div, add_div, ← kernel_field_b_eq, ← deletionMass] at hhdiv
  have h1 : (I Y η : ℝ) * badClassMass Y / J Y η =
      ((I Y η : ℝ) / J Y η) * badClassMass Y := by ring
  have h2 : (I Y η : ℝ) * τ / J Y η = ((I Y η : ℝ) / J Y η) * τ := by ring
  rw [h1, h2] at hhdiv
  linarith

/-- The two end boundaries asymptotically occupy no positive proportion of cells. -/
theorem eventually_central_boundary : ∀ᶠ Y : ℝ in atTop, 2 * x0 Y < ell Y := by
  have hx := (tendsto_order.mp x0_div_ell_tendsto).2 (1 / 2) (by norm_num)
  filter_upwards [hx, ell_tendsto.eventually_ge_atTop 1] with Y hxY he
  have hepos : (0 : ℝ) < ell Y := by exact_mod_cast he
  have hxmul := (div_lt_iff₀ hepos).mp hxY
  have h : (2 : ℝ) * x0 Y < ell Y := by linarith
  exact_mod_cast h

theorem central_normalization_eq (Y η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hrand : 2 * x0 Y < ell Y) :
    (centralNumber Y η : ℝ) / J Y η =
      ((ell Y : ℝ) - 2 * x0 Y) / ((ell Y : ℝ) - x0 Y) := by
  have hx : x0 Y ≤ ell Y := by omega
  have hxx : x0 Y ≤ ell Y - x0 Y := by omega
  have hM : (M Y η : ℝ) ≠ 0 := by exact_mod_cast (M_pos Y hη0 hη1).ne'
  have hden : (ell Y : ℝ) - x0 Y ≠ 0 := by
    have h : (x0 Y : ℝ) < ell Y := by exact_mod_cast (show x0 Y < ell Y by omega)
    linarith
  rw [central_number_eq, J, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hxx, Nat.cast_sub hx]
  field_simp
  ring

theorem central_normalization_tendsto (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    Tendsto (fun Y => (centralNumber Y η : ℝ) / J Y η) atTop (𝓝 1) := by
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (x0_div_ell_tendsto.const_mul 2)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub x0_div_ell_tendsto) (by norm_num)
  simp only [mul_zero, sub_zero, div_self one_ne_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_central_boundary] with Y hrand
  rw [central_normalization_eq Y η hη0 hη1 hrand]
  have he : (ell Y : ℝ) ≠ 0 := by
    exact_mod_cast (show ell Y ≠ 0 by omega)
  have hden : (ell Y : ℝ) - x0 Y ≠ 0 := by
    have h : (x0 Y : ℝ) < ell Y := by exact_mod_cast (show x0 Y < ell Y by omega)
    linarith
  change (1 - 2 * ((x0 Y : ℝ) / ell Y)) / (1 - (x0 Y : ℝ) / ell Y) = _
  field_simp

/-- Proposition: on the half-word dilations, model intensity
is at least 1−ε uniformly over all admitted couplings.
-/
theorem model_intensity_lower_value_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        1 - ε ≤ (kernelField Y (1 / 2) (goodClass Y) K).b := by
  have hc := (tendsto_order.mp
    (central_normalization_tendsto (1 / 2) (by norm_num) (by norm_num))).1
      (1 - ε / 4) (by linarith)
  have hr := (tendsto_order.mp normalization_tendsto).2 2 (by norm_num)
  have hb := badClassMass_tendsto.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 8))
  have ht := poissonTailRate_tendsto.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 8))
  obtain ⟨Yd, hYd⟩ := deletion_mass_threshold_half (1 / 2) (by norm_num) (by norm_num)
    (ε / 4) (by linarith)
  have hd : ∀ᶠ Y : ℝ in atTop, deletionMass Y (1 / 2) ≤ ε / 4 := eventually_atTop.mpr ⟨Yd, hYd⟩
  have hall : ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        1 - ε ≤ (kernelField Y (1 / 2) (goodClass Y) K).b := by
    filter_upwards [hc, hr, hb, ht, hd, eventually_poissonTailCut_lower,
      eventually_x0_lt_ell, lambda_tendsto.eventually_ge_atTop 1,
      nu_tendsto.eventually_ge_atTop 1] with Y hcY hrY hbY htY hdY hsmall hm hlam hnu
    intro K
    have hdQ : ∀ d ∈ words Y (1 / 2), d ∣ Q Y := by
      intro d hdword
      apply dvd_Q_of_le_D_sq hlam hnu (dilations_pos hdword)
      exact (dilations_le hdword).trans
        (le_self_pow (Nat.succ_le_of_lt (D_pos Y)) (by decide : (2 : ℕ) ≠ 0))
    have hr2 : (I Y (1 / 2) : ℝ) / J Y (1 / 2) ≤ 2 := by
      rw [normalization_eq Y (1 / 2) (by norm_num) (by norm_num) hm]
      exact hrY.le
    have hbadcost := mul_le_mul hr2 hbY (badClassMass_nonneg Y) (by norm_num : (0 : ℝ) ≤ 2)
    have htailcost := mul_le_mul hr2 htY (poissonTailRate_nonneg Y) (by norm_num : (0 : ℝ) ≤ 2)
    have hlower := intensity_lower_value_finite Y (1 / 2) K hdQ hsmall.1
      (poissonTailRate Y) (poissonTailRate_nonneg Y) (fun s i => by
        simpa only [poissonTailCut] using model_coupling_poisson_tail Y s (K s) i)
    linarith
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp hall
  exact ⟨max 1 Y₁, le_max_left _ _, fun Y hY => hY₁ Y ((le_max_right _ _).trans hY)⟩

#print axioms intensity_lower_value_finite
#print axioms model_intensity_lower_value_threshold

end PaperArray

end LambertDigits.Arithmetic.Model
