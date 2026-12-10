import LambertDigits.Additive.Model.TamePoissonTail
import LambertDigits.Additive.Model.TameDeletionCost
import LambertDigits.Additive.Model.TameExceptionRates
import LambertDigits.Additive.Model.TameRecovery
import LambertDigits.Arithmetic.Model.IntensityLowerValue
import LambertDigits.Poisson.Hits.MomentsMinus

/-!
# Central sources and the first model intensity for tame functions

The new C-candidates are used with their actual model height f(A/d).
Central sources are lost only through bad initial classes, deletion,
or the stated Poisson boundary. All finite averaging and fiber results
are reused from the existing development.
-/

noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model
open scoped Topology BigOperators Classical

namespace LambertDigits.Additive.Model.TameModel

open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

def centralIncidences (C : ℕ) (Y η : ℝ) : Finset (ℕ × ℕ) :=
  words Y η ×ˢ Ioc (TameParameters.x0 C Y) (ell Y - TameParameters.x0 C Y)

def centralFiber (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k C Y)) : Finset (ℕ × ℕ) :=
  (centralIncidences C Y η).filter (fun dj => sourceShift dj.1 s.val dj.2 = i.val)

def centralNumber (C : ℕ) (Y η : ℝ) : ℕ := (centralIncidences C Y η).card

theorem central_incidences_subset (C : ℕ) (Y η : ℝ) :
    centralIncidences C Y η ⊆ incidences (words Y η) (TameParameters.LPrime C Y) := by
  intro dj hdj
  obtain ⟨hd, hj⟩ := mem_product.mp hdj
  apply mem_product.mpr
  refine ⟨hd, mem_Icc.mpr ⟨?_, ?_⟩⟩
  · have := (mem_Ioc.mp hj).1
    omega
  · have := (mem_Ioc.mp hj).2
    unfold TameParameters.LPrime
    omega

theorem central_fiber_subset (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k C Y)) :
    centralFiber C Y η s i ⊆ shiftIncidences (words Y η) (TameParameters.LPrime C Y) s.val i.val := by
  intro dj hdj
  obtain ⟨hc, ht⟩ := mem_filter.mp hdj
  exact mem_filter.mpr ⟨central_incidences_subset C Y η hc, ht⟩

theorem sum_central_fiber (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) :
    (∑ i : Fin (k C Y), (centralFiber C Y η s i).card) = centralNumber C Y η := by
  apply sum_fin_source_fibers
  intro dj hdj
  have hfull := central_incidences_subset C Y η hdj
  obtain ⟨hd, hj⟩ := mem_product.mp hfull
  exact (source_shift_lt (dilations_pos hd) (dilations_le hd) (mem_Icc.mp hj).2 s.val).trans_le
    (Nat.le_succ _)

theorem central_number_le_i (C : ℕ) (Y η : ℝ) : centralNumber C Y η ≤ TameParameters.I C Y η := by
  exact (card_le_card (central_incidences_subset C Y η)).trans_eq (card_incidences _ _)

theorem central_number_eq (C : ℕ) (Y η : ℝ) :
    centralNumber C Y η = M Y η * ((ell Y - TameParameters.x0 C Y) - TameParameters.x0 C Y) := by
  simp only [centralNumber, centralIncidences, card_product, Nat.card_Ioc, M]

theorem kappa_le_mul_w_on_good_class {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (Y η : ℝ) (s : Fin (Q Y))
    (hs : goodClass C Y s) (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (i : Fin (k C Y)) {d j : ℕ}
    (hdj : (d, j) ∈ shiftIncidences (words Y η) (TameParameters.LPrime C Y) s.val i.val) :
    kappa f Y s d i.val ≤ C * w Y := by
  obtain ⟨hdj, ht⟩ := mem_filter.mp hdj
  have hd := (mem_product.mp hdj).1
  exact model_kappa_le_on_good_class hf hC Y s hs (mem_range.mpr i.isLt)
    (hdQ d hd) (ht ▸ dvd_add_source_shift (dilations_pos hd))

/-- A central source slot is certainly read when the Poisson value is small. -/
theorem central_fiber_le_lists_card {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v) (Y η : ℝ) (s : Fin (Q Y))
    (hs : goodClass C Y s) (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hsmall : (C + 1) * w Y ≤ TameParameters.x0 C Y) (nz : ℕ × (TameParameters.Offset C Y → ℕ)) (i : Fin (k C Y))
    (hi : retained Y (goodClass C Y) s i.val)
    (hz : poissonPathEquiv C Y nz.2 i ≤ TameParameters.x0 C Y - (C + 1) * w Y) :
    (centralFiber C Y η s i).card ≤ (modelListsPath f C Y η (goodClass C Y) s nz i).card := by
  let y := poissonPathEquiv C Y nz.2 i + remainderPath C Y η (goodClass C Y) s nz.1 i
  let land : ℕ × ℕ → ℕ × ℕ := fun dj => (dj.1, dj.2 + y + kappa f Y s dj.1 i.val)
  have hinj : Function.Injective land := by
    intro a b hab
    have hd : a.1 = b.1 := by
      simpa only [land] using (@congrArg (ℕ × ℕ) ℕ (land a) (land b) Prod.fst hab)
    have hj := @congrArg (ℕ × ℕ) ℕ (land a) (land b) Prod.snd hab
    dsimp only [land] at hj
    rw [hd] at hj
    exact Prod.ext hd (by omega)
  have hsub : (centralFiber C Y η s i).image land ⊆
      rawTargetList (words Y η) (TameParameters.x0 C Y) (ell Y) (TameParameters.LPrime C Y) s.val
        (kappa f Y s) (retained Y (goodClass C Y) s) i.val y := by
    intro a ha
    obtain ⟨dj, hdj, rfl⟩ := mem_image.mp ha
    have hfull := central_fiber_subset C Y η s i hdj
    have hc := (mem_filter.mp hdj).1
    have hd := (mem_product.mp hc).1
    have hj := (mem_product.mp hc).2
    have hk := kappa_le_mul_w_on_good_class hf C hC Y η s hs hdQ i hfull
    have hw := remainder_path_le C Y η (goodClass C Y) s nz.1 i
    apply mem_raw_target_list_iff.mpr
    refine ⟨hi, hd, ?_, ?_, dj.2, (mem_Icc.mp ((mem_product.mp
      (mem_filter.mp hfull).1).2)).1, (mem_Icc.mp ((mem_product.mp
      (mem_filter.mp hfull).1).2)).2, (mem_filter.mp hfull).2, rfl⟩
    · have := (mem_Ioc.mp hj).1
      omega
    · have hjhi := (mem_Ioc.mp hj).2
      simp only [Nat.add_mul, Nat.one_mul] at hsmall hz
      have hjlo := (mem_Ioc.mp hj).1
      dsimp only [land, y]
      omega
  change (centralFiber C Y η s i).card ≤
    (targetList (words Y η) (TameParameters.x0 C Y) (ell Y) (TameParameters.LPrime C Y) s.val
      (kappa f Y s) (retained Y (goodClass C Y) s) i.val y).card
  rw [card_target_list]
  exact (card_image_of_injective _ hinj).symm.le.trans (card_le_card hsub)

theorem hits_sum_list_le_i (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (y : Fin (k C Y) → ℕ) :
    hitsSum (fun i => list f C Y η gut s i (y i)) ≤ TameParameters.I C Y η := by
  have hnat : (∑ i : Fin (k C Y), (list f C Y η gut s i (y i)).card) ≤ TameParameters.I C Y η := by
    calc
      _ ≤ ∑ i : Fin (k C Y), listsMultiplicity (words Y η) (TameParameters.LPrime C Y) s.val
          (retained Y gut s) i.val := by
        apply sum_le_sum
        intro i _
        exact (card_target_list _ _ _ _ _ _ _ _ _).trans_le (card_raw_target_list_le _ _ _ _ _ _ _ _ _)
      _ = ∑ t ∈ range (k C Y), listsMultiplicity (words Y η) (TameParameters.LPrime C Y) s.val
          (retained Y gut s) t := Fin.sum_univ_eq_sum_range _ _
      _ ≤ TameParameters.I C Y η := sum_lists_multiplicity_le _ _ _ _ _
  unfold hitsSum
  exact_mod_cast hnat

def poissonLoss (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (nz : ℕ × (TameParameters.Offset C Y → ℕ)) : ℝ :=
  ∑ i : Fin (k C Y), if TameParameters.x0 C Y - (C + 1) * w Y < poissonPathEquiv C Y nz.2 i
    then ((centralFiber C Y η s i).card : ℝ) else 0

theorem poisson_loss_nonneg (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (nz : ℕ × (TameParameters.Offset C Y → ℕ)) :
    0 ≤ poissonLoss C Y η s nz := by
  apply sum_nonneg
  intro i _
  split_ifs <;> positivity

theorem poisson_loss_le_central_number (C : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (nz : ℕ × (TameParameters.Offset C Y → ℕ)) :
    poissonLoss C Y η s nz ≤ centralNumber C Y η := by
  have heq : (∑ i : Fin (k C Y), ((centralFiber C Y η s i).card : ℝ)) = centralNumber C Y η := by
    exact_mod_cast sum_central_fiber C Y η s
  rw [← heq]
  apply sum_le_sum
  intro i _
  split_ifs
  · exact le_rfl
  · positivity

/-- Pointwise, only the three specified classes of incidences are missing. -/
theorem central_number_le_hits_add_error {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v) (Y η : ℝ) (s : Fin (Q Y))
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) (hsmall : (C + 1) * w Y ≤ TameParameters.x0 C Y)
    (nz : ℕ × (TameParameters.Offset C Y → ℕ)) :
    (centralNumber C Y η : ℝ) ≤ hitsSum (modelListsPath f C Y η (goodClass C Y) s nz) +
      (if ¬goodClass C Y s then (TameParameters.I C Y η : ℝ) else 0) +
      deletionSum C Y η s + poissonLoss C Y η s nz := by
  by_cases hs : goodClass C Y s
  · simp only [hs, not_true_eq_false, if_false, add_zero]
    rw [hits_sum_eq_sum, deletionSum, poissonLoss, ← sum_add_distrib, ← sum_add_distrib]
    have hc : (centralNumber C Y η : ℝ) = ∑ i : Fin (k C Y), ((centralFiber C Y η s i).card : ℝ) := by
      exact_mod_cast (sum_central_fiber C Y η s).symm
    rw [hc]
    apply sum_le_sum
    intro i _
    by_cases hz : TameParameters.x0 C Y - (C + 1) * w Y < poissonPathEquiv C Y nz.2 i
    · simp only [hz, if_true]
      have hcard : 0 ≤ ((modelListsPath f C Y η (goodClass C Y) s nz i).card : ℝ) := Nat.cast_nonneg _
      split_ifs
      · linarith [Nat.cast_nonneg (α := ℝ) (shiftIncidences (words Y η) (TameParameters.LPrime C Y) s.val i.val).card]
      · linarith
    · simp only [hz, if_false, add_zero]
      by_cases hi : retained Y (goodClass C Y) s i.val
      · have hgood : ¬(mStar Y < wordDivisorMultiplicity (fullWords Y) (s.val + i.val) ∨
            smallBudget Y < smallOmega (D Y) (smallPartial Y s i.val)) := by
          rcases hi with ⟨_, hm, hB⟩
          omega
        rw [if_neg hgood, add_zero]
        exact_mod_cast central_fiber_le_lists_card hf C hC Y η s hs hdQ hsmall nz i hi (Nat.le_of_not_gt hz)
      · have hbad : mStar Y < wordDivisorMultiplicity (fullWords Y) (s.val + i.val) ∨
            smallBudget Y < smallOmega (D Y) (smallPartial Y s i.val) := by
          by_contra h
          apply hi
          refine ⟨hs, ?_, ?_⟩ <;> omega
        rw [if_pos hbad]
        have hle : ((centralFiber C Y η s i).card : ℝ) ≤
            (shiftIncidences (words Y η) (TameParameters.LPrime C Y) s.val i.val).card := by
          exact_mod_cast card_le_card (central_fiber_subset C Y η s i)
        linarith [Nat.cast_nonneg (α := ℝ) (modelListsPath f C Y η (goodClass C Y) s nz i).card]
  · simp only [hs, not_false_eq_true, if_true]
    have hc : (centralNumber C Y η : ℝ) ≤ TameParameters.I C Y η := by exact_mod_cast central_number_le_i C Y η
    linarith [hits_sum_nonneg (modelListsPath f C Y η (goodClass C Y) s nz),
      deletionSum_nonneg C Y η s, poisson_loss_nonneg C Y η s nz]

theorem poisson_loss_mean_le (C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (K : TameParameters.ModelCoupling C Y s)
    (τ : ℝ) (htail : ∀ i : Fin (k C Y), K.law.eventMass
      (fun nz => TameParameters.x0 C Y - (C + 1) * w Y < poissonPathEquiv C Y nz.2 i) ≤ τ) :
    K.law.mean (poissonLoss C Y η s) ≤ (centralNumber C Y η : ℝ) * τ := by
  unfold poissonLoss
  rw [K.law.mean_sum]
  · calc
      _ = ∑ i : Fin (k C Y), ((centralFiber C Y η s i).card : ℝ) *
          K.law.eventMass (fun nz => TameParameters.x0 C Y - (C + 1) * w Y < poissonPathEquiv C Y nz.2 i) := by
        apply sum_congr rfl
        intro i _
        have hh := K.law.mean_indicator_mul
          (fun nz => TameParameters.x0 C Y - (C + 1) * w Y < poissonPathEquiv C Y nz.2 i)
          ((centralFiber C Y η s i).card : ℝ)
        convert hh using 1
        congr 1
        funext nz
        by_cases h : TameParameters.x0 C Y - (C + 1) * w Y < poissonPathEquiv C Y nz.2 i <;>
          simp only [h, if_true, if_false]
      _ ≤ ∑ i : Fin (k C Y), ((centralFiber C Y η s i).card : ℝ) * τ := by
        exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (htail i) (Nat.cast_nonneg _))
      _ = (centralNumber C Y η : ℝ) * τ := by
        rw [← sum_mul]
        congr 1
        exact_mod_cast sum_central_fiber C Y η s
  · intro i
    apply K.law.mean_summable_of_bound _ ((centralFiber C Y η s i).card : ℝ)
    · intro nz; split_ifs <;> positivity
    · intro nz; split_ifs
      · exact le_rfl
      · positivity

theorem central_number_le_mean_hits_add_error {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v) (Y η : ℝ)
    (s : Fin (Q Y)) (K : TameParameters.ModelCoupling C Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) (hsmall : (C + 1) * w Y ≤ TameParameters.x0 C Y)
    (τ : ℝ) (hτ : 0 ≤ τ) (htail : ∀ i : Fin (k C Y), K.law.eventMass
      (fun nz => TameParameters.x0 C Y - (C + 1) * w Y < poissonPathEquiv C Y nz.2 i) ≤ τ) :
    (centralNumber C Y η : ℝ) ≤
      K.law.mean (fun nz => hitsSum (modelListsPath f C Y η (goodClass C Y) s nz)) +
      (if ¬goodClass C Y s then (TameParameters.I C Y η : ℝ) else 0) + deletionSum C Y η s + (TameParameters.I C Y η : ℝ) * τ := by
  let value := fun nz => hitsSum (modelListsPath f C Y η (goodClass C Y) s nz)
  let B : ℝ := if ¬goodClass C Y s then (TameParameters.I C Y η : ℝ) else 0
  let d := deletionSum C Y η s
  have hvalue : Summable (fun nz => K.law.mass nz * value nz) := by
    apply K.law.mean_summable_of_bound value (TameParameters.I C Y η : ℝ)
    · exact fun _ => hits_sum_nonneg _
    · intro nz
      exact hits_sum_list_le_i f C Y η (goodClass C Y) s _
  have hg := K.law.mean_summable_of_bound (poissonLoss C Y η s)
    (centralNumber C Y η : ℝ) (poisson_loss_nonneg C Y η s) (poisson_loss_le_central_number C Y η s)
  have hb := K.law.sum.summable.mul_right B
  have hd := K.law.sum.summable.mul_right d
  have hfb : Summable (fun nz => K.law.mass nz * (value nz + B)) := by
    simpa only [mul_add] using hvalue.add hb
  have hfbd : Summable (fun nz => K.law.mass nz * (value nz + B + d)) := by
    simpa only [mul_add] using hfb.add hd
  have hall : Summable (fun nz => K.law.mass nz * (value nz + B + d + poissonLoss C Y η s nz)) := by
    simpa only [mul_add] using hfbd.add hg
  have hh := K.law.mean_le_mean (fun _ => (centralNumber C Y η : ℝ))
    (fun nz => value nz + B + d + poissonLoss C Y η s nz)
    (K.law.sum.summable.mul_right _) hall
    (central_number_le_hits_add_error hf C hC Y η s hdQ hsmall)
  rw [K.law.mean_const,
    K.law.mean_add (fun nz => value nz + B + d) (poissonLoss C Y η s) hfbd hg,
    K.law.mean_add (fun nz => value nz + B) (fun _ => d) hfb hd,
    K.law.mean_add value (fun _ => B) hvalue hb,
    K.law.mean_const, K.law.mean_const] at hh
  have ht := poisson_loss_mean_le C Y η s K τ htail
  have hc : (centralNumber C Y η : ℝ) ≤ TameParameters.I C Y η := by exact_mod_cast central_number_le_i C Y η
  have hct := mul_le_mul_of_nonneg_right hc hτ
  change (centralNumber C Y η : ℝ) ≤ K.law.mean value + B + d + (TameParameters.I C Y η : ℝ) * τ
  linarith

theorem model_field_b_eq (f : ℕ → ℕ) (C : ℕ) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s) :
    (modelField f C Y η (goodClass C Y) K).b =
      (∑ s, initialWeight Y s * (K s).law.mean
        (fun nz => hitsSum (modelListsPath f C Y η (goodClass C Y) s nz))) / TameParameters.J C Y η := by
  change (modelField f C Y η (goodClass C Y) K).b = _
  unfold ReadField.b ReadField.expectation
  congr 1
  apply sum_congr rfl
  intro s _
  change initialWeight Y s * _ = _
  congr 1
  rw [sum_comm]
  calc
    _ = ∑ x, (modelField f C Y η (goodClass C Y) K).P s x * hitsSum x := by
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
theorem intensity_lower_value_finite {f : ℕ → ℕ} (hf : additive f) (C : ℕ)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) (hsmall : (C + 1) * w Y ≤ TameParameters.x0 C Y)
    (τ : ℝ) (hτ : 0 ≤ τ) (htail : ∀ (s : Fin (Q Y)) (i : Fin (k C Y)),
      (K s).law.eventMass
        (fun nz => TameParameters.x0 C Y - (C + 1) * w Y < poissonPathEquiv C Y nz.2 i) ≤ τ) :
    (centralNumber C Y η : ℝ) / TameParameters.J C Y η -
      ((TameParameters.I C Y η : ℝ) / TameParameters.J C Y η) * badClassMass C Y - deletionMass C Y η -
      ((TameParameters.I C Y η : ℝ) / TameParameters.J C Y η) * τ ≤ (modelField f C Y η (goodClass C Y) K).b := by
  have hh := sum_le_sum (s := (univ : Finset (Fin (Q Y))))
    (fun s _ => mul_le_mul_of_nonneg_left
      (central_number_le_mean_hits_add_error hf C hC Y η s (K s) hdQ hsmall τ hτ (htail s))
      (initial_weight_nonneg Y s))
  have hbad : (∑ s : Fin (Q Y), initialWeight Y s *
      (if ¬goodClass C Y s then (TameParameters.I C Y η : ℝ) else 0)) = (TameParameters.I C Y η : ℝ) * badClassMass C Y := by
    unfold badClassMass
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    by_cases hs : goodClass C Y s <;> simp only [hs, not_true_eq_false, not_false_eq_true,
      if_true, if_false, mul_zero, mul_one] <;> ring
  simp_rw [mul_add, sum_add_distrib] at hh
  rw [hbad] at hh
  simp only [← sum_mul, initial_weight_sum, one_mul] at hh
  have hhdiv := div_le_div_of_nonneg_right hh (Nat.cast_nonneg (TameParameters.J C Y η) : (0 : ℝ) ≤ TameParameters.J C Y η)
  rw [add_div, add_div, add_div, ← model_field_b_eq, ← deletionMass] at hhdiv
  have h1 : (TameParameters.I C Y η : ℝ) * badClassMass C Y / TameParameters.J C Y η =
      ((TameParameters.I C Y η : ℝ) / TameParameters.J C Y η) * badClassMass C Y := by ring
  have h2 : (TameParameters.I C Y η : ℝ) * τ / TameParameters.J C Y η = ((TameParameters.I C Y η : ℝ) / TameParameters.J C Y η) * τ := by ring
  rw [h1, h2] at hhdiv
  linarith

/-- The two end boundaries asymptotically occupy no positive proportion of cells. -/
theorem eventually_central_boundary (C : ℕ) : ∀ᶠ Y : ℝ in atTop, 2 * TameParameters.x0 C Y < ell Y := by
  have hx := (tendsto_order.mp (TameParameters.x0_div_ell_tendsto C)).2 (1 / 2) (by norm_num)
  filter_upwards [hx, ell_tendsto.eventually_ge_atTop 1] with Y hxY he
  have hepos : (0 : ℝ) < ell Y := by exact_mod_cast he
  have hxmul := (div_lt_iff₀ hepos).mp hxY
  have h : (2 : ℝ) * TameParameters.x0 C Y < ell Y := by linarith
  exact_mod_cast h

theorem central_normalization_eq (C : ℕ) (Y η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hrand : 2 * TameParameters.x0 C Y < ell Y) :
    (centralNumber C Y η : ℝ) / TameParameters.J C Y η =
      ((ell Y : ℝ) - 2 * TameParameters.x0 C Y) / ((ell Y : ℝ) - TameParameters.x0 C Y) := by
  have hx : TameParameters.x0 C Y ≤ ell Y := by omega
  have hxx : TameParameters.x0 C Y ≤ ell Y - TameParameters.x0 C Y := by omega
  have hM : (M Y η : ℝ) ≠ 0 := by exact_mod_cast (M_pos Y hη0 hη1).ne'
  have hden : (ell Y : ℝ) - TameParameters.x0 C Y ≠ 0 := by
    have h : (TameParameters.x0 C Y : ℝ) < ell Y := by exact_mod_cast (show TameParameters.x0 C Y < ell Y by omega)
    linarith
  rw [central_number_eq, TameParameters.J, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hxx, Nat.cast_sub hx]
  field_simp
  ring

theorem central_normalization_tendsto (C : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    Tendsto (fun Y => (centralNumber C Y η : ℝ) / TameParameters.J C Y η) atTop (𝓝 1) := by
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((TameParameters.x0_div_ell_tendsto C).const_mul 2)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (TameParameters.x0_div_ell_tendsto C)) (by norm_num)
  simp only [mul_zero, sub_zero, div_self one_ne_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_central_boundary C] with Y hrand
  rw [central_normalization_eq C Y η hη0 hη1 hrand]
  have he : (ell Y : ℝ) ≠ 0 := by
    exact_mod_cast (show ell Y ≠ 0 by omega)
  have hden : (ell Y : ℝ) - TameParameters.x0 C Y ≠ 0 := by
    have h : (TameParameters.x0 C Y : ℝ) < ell Y := by exact_mod_cast (show TameParameters.x0 C Y < ell Y by omega)
    linarith
  change (1 - 2 * ((TameParameters.x0 C Y : ℝ) / ell Y)) / (1 - (TameParameters.x0 C Y : ℝ) / ell Y) = _
  field_simp

/-- The actual finite losses, without a further model assumption. -/
def intensityLowerBound (C : ℕ) (Y η : ℝ) : ℝ :=
  (centralNumber C Y η : ℝ) / TameParameters.J C Y η -
    ((TameParameters.I C Y η : ℝ) / TameParameters.J C Y η) * badClassMass C Y -
    deletionMass C Y η -
    ((TameParameters.I C Y η : ℝ) / TameParameters.J C Y η) * poissonTailRate C Y

theorem intensity_lower_bound_tendsto (C : ℕ) (hC1 : 1 ≤ C) (η : ℝ)
    (hη0 : 0 < η) (hηhalf : η ≤ 1 / 2) :
    Tendsto (fun Y => intensityLowerBound C Y η) atTop (𝓝 1) := by
  have hη1 : η ≤ 1 := by linarith
  have hr := TameParameters.I_div_J_tendsto C hη0 hη1
  have h := (((central_normalization_tendsto C η hη0 hη1).sub
    (hr.mul (badClassMass_tendsto C))).sub
      (deletionMass_tendsto C η hη0 hηhalf)).sub
        (hr.mul (poissonTailRate_tendsto C hC1))
  simpa only [intensityLowerBound, mul_zero, sub_zero] using h

/-- Uniform over all model couplings; C and eta are fixed beforehand. -/
theorem model_intensity_lower_value_threshold {f : ℕ → ℕ} (hf : additive f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (η : ℝ) (hη0 : 0 < η) (hηhalf : η ≤ 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y0 : ℝ, 1 ≤ Y0 ∧ ∀ Y : ℝ, Y0 ≤ Y →
      ∀ K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s,
        1 - ε ≤ (modelField f C Y η (goodClass C Y) K).b := by
  have hlower := (intensity_lower_bound_tendsto C hC1 η hη0 hηhalf).eventually
    (le_mem_nhds (by linarith : 1 - ε < (1 : ℝ)))
  have hall : ∀ᶠ Y : ℝ in atTop,
      ∀ K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s,
        1 - ε ≤ (modelField f C Y η (goodClass C Y) K).b := by
    filter_upwards [hlower, eventually_poissonTailCut_lower C hC1,
      lambda_tendsto.eventually_ge_atTop 1, nu_tendsto.eventually_ge_atTop 1]
      with Y hlow hsmall hlam hnu
    intro K
    have hdQ : ∀ d ∈ words Y η, d ∣ Q Y := by
      intro d hdword
      exact dvd_Q_of_le_D_sq hlam hnu (dilations_pos hdword)
        ((dilations_le hdword).trans
          (le_self_pow (Nat.succ_le_of_lt (D_pos Y)) (by decide : (2 : ℕ) ≠ 0)))
    exact hlow.trans (intensity_lower_value_finite hf C hC Y η K hdQ hsmall.1
      (poissonTailRate C Y) (poissonTailRate_nonneg C Y) (fun s i =>
        model_coupling_poisson_tail C Y s (K s) i))
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp hall
  exact ⟨max 1 Y1, le_max_left _ _, fun Y hY => hY1 Y ((le_max_right _ _).trans hY)⟩

/-- The first intensity of every eventually concrete model family. -/
theorem model_intensity_tendsto {f : ℕ → ℕ} (hf : additive f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (η : ℝ) (hη0 : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (TameParameters.J C Y η) (k C Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s,
      F Y = modelField f C Y η (goodClass C Y) K) :
    Tendsto (fun Y => (F Y).b) l (𝓝 1) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨Y0, _, hY0⟩ := model_intensity_lower_value_threshold hf C hC1 hC
      η hη0 hηhalf ((1 - a) / 2) (by linarith)
    filter_upwards [hF, (eventually_ge_atTop Y0).filter_mono hl] with Y hFY hY
    obtain ⟨K, hK⟩ := hFY
    rw [hK]
    have h := hY0 Y hY K
    linarith
  · intro b hb
    have hr := (tendsto_order.mp
      ((TameParameters.I_div_J_tendsto C hη0 (by linarith : η ≤ 1)).mono_left hl)).2 b hb
    filter_upwards [hF, hr, (lambda_tendsto.eventually_ge_atTop 1).filter_mono hl,
      (nu_tendsto.eventually_ge_atTop 1).filter_mono hl] with Y hFY hrY hlam hnu
    obtain ⟨K, hK⟩ := hFY
    rw [hK]
    have hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y := by
      intro d hd hdD
      exact dvd_Q_of_le_D_sq hlam hnu hd
        (hdD.trans (le_self_pow (Nat.succ_le_of_lt (D_pos Y))
          (by decide : (2 : ℕ) ≠ 0)))
    exact lt_of_le_of_lt (model_field_intensity_le hf C hC Y η hηhalf hdQ
      (goodClass C Y) K) hrY

/-- The normalized first moment required for the Poisson window kernel. -/
theorem model_weighted_first_moment {f : ℕ → ℕ} (hf : additive f)
    (C : ℕ) (hC1 : 1 ≤ C)
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (η : ℝ) (hη0 : 0 < η) (hηhalf : η ≤ 1 / 2)
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y : ℝ, ReadField (Fin (Q Y)) (TameParameters.J C Y η) (k C Y))
    (hF : ∀ᶠ Y in l, ∃ K : ∀ s : Fin (Q Y), TameParameters.ModelCoupling C Y s,
      F Y = modelField f C Y η (goodClass C Y) K) :
    Tendsto (fun Y => ((F Y).fTarget (fun _ _ => 1) - (F Y).qTarget (fun _ _ => 1)) /
      TameParameters.J C Y η) l (𝓝 0) := by
  have h := (model_intensity_tendsto hf C hC1 hC η hη0 hηhalf hl F hF).sub_const 1
  simp only [sub_self] at h
  apply h.congr'
  filter_upwards [(TameParameters.eventually_x0_lt_ell C).filter_mono hl] with Y hm
  exact (LambertDigits.Poisson.Hits.unmarked_moment_error_eq (F Y)
    (TameParameters.J_pos C Y hη0 (by linarith) hm)).symm

#print axioms intensity_lower_value_finite
#print axioms model_intensity_lower_value_threshold
#print axioms model_intensity_tendsto
#print axioms model_weighted_first_moment

end LambertDigits.Additive.Model.TameModel
