import LambertDigits.Binary.ProxyModel
import LambertDigits.Arithmetic.Model.MinusIntensityLowerValue

/-! # Central source landings for a fixed scaled proxy

The parameter is x0 ~ 16 lambda. Dividing that cutoff by an arbitrary
fixed scaling would not give a vanishing Poisson tail. Instead the central
source interval is ((tau+1)*x0, ell]. The original Poisson cutoff and all
original coupling, deletion and bad-class estimates then remain applicable.
The additional central boundary has vanishing relative size.

The incidence estimate uses LambertDigits.Arithmetic.Model.MinusIntensityLowerValue.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyCentralLandings
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

def modelListsPath (τ : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (nz : ℕ × (Offset Y → ℕ)) (i : Fin (k Y)) :
    Finset (Fin (J Y η)) :=
  ProxyModel.sourceList τ Y η good s i
    (poissonPathEquiv Y nz.2 i + remainderPath Y η good s nz.1 i)

def centralIncidences (τ : ℕ) (Y η : ℝ) : Finset (ℕ × ℕ) :=
  words Y η ×ˢ Ioc ((τ + 1) * x0 Y) (ell Y)

def centralFiber (τ : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k Y)) : Finset (ℕ × ℕ) :=
  (centralIncidences τ Y η).filter (fun dj => sourceShift dj.1 s.val dj.2 = i.val)

def centralNumber (τ : ℕ) (Y η : ℝ) : ℕ := (centralIncidences τ Y η).card

theorem central_incidences_subset (τ : ℕ) (Y η : ℝ) :
    centralIncidences τ Y η ⊆ incidences (words Y η) (LPrime Y) := by
  intro dj hdj
  obtain ⟨hd, hj⟩ := mem_product.mp hdj
  apply mem_product.mpr
  refine ⟨hd, mem_Icc.mpr ⟨?_, ?_⟩⟩
  · have := (mem_Ioc.mp hj).1
    omega
  · have := (mem_Ioc.mp hj).2
    unfold LPrime
    omega

theorem central_fiber_subset (τ : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (i : Fin (k Y)) :
    centralFiber τ Y η s i ⊆ shiftIncidences (words Y η) (LPrime Y) s.val i.val := by
  intro dj hdj
  obtain ⟨hc, ht⟩ := mem_filter.mp hdj
  exact mem_filter.mpr ⟨central_incidences_subset τ Y η hc, ht⟩

theorem sum_central_fiber (τ : ℕ) (Y η : ℝ) (s : Fin (Q Y)) :
    (∑ i : Fin (k Y), (centralFiber τ Y η s i).card) = centralNumber τ Y η := by
  apply sum_fin_source_fibers
  intro dj hdj
  have hfull := central_incidences_subset τ Y η hdj
  obtain ⟨hd, hj⟩ := mem_product.mp hfull
  exact (source_shift_lt (dilations_pos hd) (dilations_le hd) (mem_Icc.mp hj).2 s.val).trans_le
    (Nat.le_succ _)

theorem central_number_le_i (τ : ℕ) (Y η : ℝ) : centralNumber τ Y η ≤ I Y η := by
  exact (card_le_card (central_incidences_subset τ Y η)).trans_eq (card_incidences _ _)

theorem central_number_eq (τ : ℕ) (Y η : ℝ) :
    centralNumber τ Y η = M Y η * (ell Y - (τ + 1) * x0 Y) := by
  simp only [centralNumber, centralIncidences, card_product, Nat.card_Ioc, M]

/-- In the central minus range, subtraction is not truncated and the
landing map is injective. Global injectivity is not asserted. -/
theorem central_fiber_le_lists_card (τ : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (hs : goodClass Y s) (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hsmall : 2 * w Y ≤ x0 Y) (nz : ℕ × (Offset Y → ℕ)) (i : Fin (k Y))
    (hi : retained Y (goodClass Y) s i.val)
    (hz : poissonPathEquiv Y nz.2 i ≤ x0 Y - 2 * w Y) :
    (centralFiber τ Y η s i).card ≤ (modelListsPath τ Y η (goodClass Y) s nz i).card := by
  let y := poissonPathEquiv Y nz.2 i + remainderPath Y η (goodClass Y) s nz.1 i
  let land : ℕ × ℕ → ℕ × ℕ := fun dj => (dj.1, dj.2 - τ * (y + kappa Y s dj.1 i.val))
  have hroom (dj : ℕ × ℕ) (hdj : dj ∈ centralFiber τ Y η s i) :
      τ * (y + kappa Y s dj.1 i.val) ≤ τ * x0 Y ∧ τ * x0 Y + x0 Y < dj.2 ∧ dj.2 ≤ ell Y := by
    have hfull := central_fiber_subset τ Y η s i hdj
    have hc := (mem_filter.mp hdj).1
    have hj := mem_Ioc.mp (mem_product.mp hc).2
    have hk := PaperArray.kappa_le_w_on_good_class Y η s hs hdQ i hfull
    have hw := remainder_path_le Y η (goodClass Y) s nz.1 i
    have hyroom : y + kappa Y s dj.1 i.val ≤ x0 Y := by dsimp only [y]; omega
    refine ⟨Nat.mul_le_mul_left τ hyroom, ?_⟩
    simpa only [Nat.add_mul, Nat.one_mul] using hj
  have hinj : Set.InjOn land (centralFiber τ Y η s i) := by
    intro a ha b hb hab
    have hd : a.1 = b.1 := by
      simpa only [land] using (@congrArg (ℕ × ℕ) ℕ (land a) (land b) Prod.fst hab)
    have hj := @congrArg (ℕ × ℕ) ℕ (land a) (land b) Prod.snd hab
    have ha' := hroom a ha
    have hb' := hroom b hb
    dsimp only [land] at hj
    rw [hd] at hj ha'
    exact Prod.ext hd (by omega)
  have hsub : (centralFiber τ Y η s i).image land ⊆
      ProxyLists.rawList τ (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
        (kappa Y s) (retained Y (goodClass Y) s) i.val y := by
    intro a ha
    obtain ⟨dj, hdj, rfl⟩ := mem_image.mp ha
    have hfull := central_fiber_subset τ Y η s i hdj
    have hc := (mem_filter.mp hdj).1
    have hd := (mem_product.mp hc).1
    have hj := (mem_Icc.mp (mem_product.mp (mem_filter.mp hfull).1).2)
    have hr := hroom dj hdj
    apply ProxyLists.mem_rawList_iff.mpr
    refine ⟨hi, hd, ?_, ?_, dj.2, hj.1, hj.2, (mem_filter.mp hfull).2, ?_⟩
    · omega
    · omega
    · omega
  change (centralFiber τ Y η s i).card ≤
    (ProxyLists.list τ (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
      (kappa Y s) (retained Y (goodClass Y) s) i.val y).card
  rw [ProxyLists.card_list]
  exact (card_image_of_injOn hinj).symm.le.trans (card_le_card hsub)

theorem hits_sum_list_le_i (τ : ℕ) (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (y : Fin (k Y) → ℕ) :
    hitsSum (fun i => ProxyModel.sourceList τ Y η gut s i (y i)) ≤ I Y η := by
  have hnat : (∑ i : Fin (k Y), (ProxyModel.sourceList τ Y η gut s i (y i)).card) ≤ I Y η := by
    calc
      _ ≤ ∑ i : Fin (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
          (retained Y gut s) i.val := by
        apply sum_le_sum
        intro i _
        exact ProxyLists.card_list_le τ _ _ _ _ _ _ _ _ _
      _ = ∑ t ∈ range (k Y), listsMultiplicity (words Y η) (LPrime Y) s.val
          (retained Y gut s) t := Fin.sum_univ_eq_sum_range _ _
      _ ≤ I Y η := sum_lists_multiplicity_le _ _ _ _ _
  unfold hitsSum
  exact_mod_cast hnat

def poissonLoss (τ : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (nz : ℕ × (Offset Y → ℕ)) : ℝ :=
  ∑ i : Fin (k Y), if x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i
    then ((centralFiber τ Y η s i).card : ℝ) else 0

theorem poisson_loss_nonneg (τ : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (nz : ℕ × (Offset Y → ℕ)) :
    0 ≤ poissonLoss τ Y η s nz := by
  apply sum_nonneg
  intro i _
  split_ifs <;> positivity

theorem poisson_loss_le_central_number (τ : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (nz : ℕ × (Offset Y → ℕ)) :
    poissonLoss τ Y η s nz ≤ centralNumber τ Y η := by
  have heq : (∑ i : Fin (k Y), ((centralFiber τ Y η s i).card : ℝ)) = centralNumber τ Y η := by
    exact_mod_cast sum_central_fiber τ Y η s
  rw [← heq]
  apply sum_le_sum
  intro i _
  split_ifs
  · exact le_rfl
  · positivity

/-- Pointwise, only the three specified classes of incidences are missing. -/
theorem central_number_le_hits_add_error (τ : ℕ) (Y η : ℝ) (s : Fin (Q Y))
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) (hsmall : 2 * w Y ≤ x0 Y)
    (nz : ℕ × (Offset Y → ℕ)) :
    (centralNumber τ Y η : ℝ) ≤ hitsSum (modelListsPath τ Y η (goodClass Y) s nz) +
      (if ¬goodClass Y s then (I Y η : ℝ) else 0) +
      deletionSum Y η s + poissonLoss τ Y η s nz := by
  by_cases hs : goodClass Y s
  · simp only [hs, not_true_eq_false, if_false, add_zero]
    rw [hits_sum_eq_sum, deletionSum, poissonLoss, ← sum_add_distrib, ← sum_add_distrib]
    have hc : (centralNumber τ Y η : ℝ) = ∑ i : Fin (k Y), ((centralFiber τ Y η s i).card : ℝ) := by
      exact_mod_cast (sum_central_fiber τ Y η s).symm
    rw [hc]
    apply sum_le_sum
    intro i _
    by_cases hz : x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i
    · simp only [hz, if_true]
      have hcard : 0 ≤ ((modelListsPath τ Y η (goodClass Y) s nz i).card : ℝ) := Nat.cast_nonneg _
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
        exact_mod_cast central_fiber_le_lists_card τ Y η s hs hdQ hsmall nz i hi (Nat.le_of_not_gt hz)
      · have hbad : mStar Y < wordDivisorMultiplicity (fullWords Y) (s.val + i.val) ∨
            smallBudget Y < smallOmega (D Y) (smallPartial Y s i.val) := by
          by_contra h
          apply hi
          refine ⟨hs, ?_, ?_⟩ <;> omega
        rw [if_pos hbad]
        have hle : ((centralFiber τ Y η s i).card : ℝ) ≤
            (shiftIncidences (words Y η) (LPrime Y) s.val i.val).card := by
          exact_mod_cast card_le_card (central_fiber_subset τ Y η s i)
        linarith [Nat.cast_nonneg (α := ℝ) (modelListsPath τ Y η (goodClass Y) s nz i).card]
  · simp only [hs, not_false_eq_true, if_true]
    have hc : (centralNumber τ Y η : ℝ) ≤ I Y η := by exact_mod_cast central_number_le_i τ Y η
    linarith [hits_sum_nonneg (modelListsPath τ Y η (goodClass Y) s nz),
      deletionSum_nonneg Y η s, poisson_loss_nonneg τ Y η s nz]

theorem poisson_loss_mean_le (τ : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (tail : ℝ) (htail : ∀ i : Fin (k Y), K.law.eventMass
      (fun nz => x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i) ≤ tail) :
    K.law.mean (poissonLoss τ Y η s) ≤ (centralNumber τ Y η : ℝ) * tail := by
  unfold poissonLoss
  rw [K.law.mean_sum]
  · calc
      _ = ∑ i : Fin (k Y), ((centralFiber τ Y η s i).card : ℝ) *
          K.law.eventMass (fun nz => x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i) := by
        apply sum_congr rfl
        intro i _
        have hh := K.law.mean_indicator_mul
          (fun nz => x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i)
          ((centralFiber τ Y η s i).card : ℝ)
        convert hh using 1
        congr 1
        funext nz
        by_cases h : x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i <;>
          simp only [h, if_true, if_false]
      _ ≤ ∑ i : Fin (k Y), ((centralFiber τ Y η s i).card : ℝ) * tail := by
        exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (htail i) (Nat.cast_nonneg _))
      _ = (centralNumber τ Y η : ℝ) * tail := by
        rw [← sum_mul]
        congr 1
        exact_mod_cast sum_central_fiber τ Y η s
  · intro i
    apply K.law.mean_summable_of_bound _ ((centralFiber τ Y η s i).card : ℝ)
    · intro nz; split_ifs <;> positivity
    · intro nz; split_ifs
      · exact le_rfl
      · positivity

theorem central_number_le_mean_hits_add_error (τ : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) (K : ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) (hsmall : 2 * w Y ≤ x0 Y)
    (tail : ℝ) (htail0 : 0 ≤ tail) (htail : ∀ i : Fin (k Y), K.law.eventMass
      (fun nz => x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i) ≤ tail) :
    (centralNumber τ Y η : ℝ) ≤
      K.law.mean (fun nz => hitsSum (modelListsPath τ Y η (goodClass Y) s nz)) +
      (if ¬goodClass Y s then (I Y η : ℝ) else 0) + deletionSum Y η s + (I Y η : ℝ) * tail := by
  let f := fun nz => hitsSum (modelListsPath τ Y η (goodClass Y) s nz)
  let B : ℝ := if ¬goodClass Y s then (I Y η : ℝ) else 0
  let d := deletionSum Y η s
  have hf : Summable (fun nz => K.law.mass nz * f nz) := by
    apply K.law.mean_summable_of_bound f (I Y η : ℝ)
    · exact fun _ => hits_sum_nonneg _
    · intro nz
      exact hits_sum_list_le_i τ Y η (goodClass Y) s _
  have hg := K.law.mean_summable_of_bound (poissonLoss τ Y η s)
    (centralNumber τ Y η : ℝ) (poisson_loss_nonneg τ Y η s) (poisson_loss_le_central_number τ Y η s)
  have hb := K.law.sum.summable.mul_right B
  have hd := K.law.sum.summable.mul_right d
  have hfb : Summable (fun nz => K.law.mass nz * (f nz + B)) := by
    simpa only [mul_add] using hf.add hb
  have hfbd : Summable (fun nz => K.law.mass nz * (f nz + B + d)) := by
    simpa only [mul_add] using hfb.add hd
  have hall : Summable (fun nz => K.law.mass nz * (f nz + B + d + poissonLoss τ Y η s nz)) := by
    simpa only [mul_add] using hfbd.add hg
  have hh := K.law.mean_le_mean (fun _ => (centralNumber τ Y η : ℝ))
    (fun nz => f nz + B + d + poissonLoss τ Y η s nz)
    (K.law.sum.summable.mul_right _) hall
    (central_number_le_hits_add_error τ Y η s hdQ hsmall)
  rw [K.law.mean_const,
    K.law.mean_add (fun nz => f nz + B + d) (poissonLoss τ Y η s) hfbd hg,
    K.law.mean_add (fun nz => f nz + B) (fun _ => d) hfb hd,
    K.law.mean_add f (fun _ => B) hf hb,
    K.law.mean_const, K.law.mean_const] at hh
  have ht := poisson_loss_mean_le τ Y η s K tail htail
  have hc : (centralNumber τ Y η : ℝ) ≤ I Y η := by exact_mod_cast central_number_le_i τ Y η
  have hct := mul_le_mul_of_nonneg_right hc htail0
  change (centralNumber τ Y η : ℝ) ≤ K.law.mean f + B + d + (I Y η : ℝ) * tail
  linarith

/-- The total number of actual model landings under the original weights. -/
def modelAssemblyHits (τ : ℕ) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) : ℝ :=
  ∑ s, initialWeight Y s * (K s).law.mean
    (fun nz => hitsSum (modelListsPath τ Y η (goodClass Y) s nz))

/-- Finite total accounting with the same three errors as for the minus array. -/
theorem central_number_le_assembly_hits_add_error (τ : ℕ) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) (hsmall : 2 * w Y ≤ x0 Y)
    (tail : ℝ) (htail0 : 0 ≤ tail) (htail : ∀ (s : Fin (Q Y)) (i : Fin (k Y)),
      (K s).law.eventMass
        (fun nz => x0 Y - 2 * w Y < poissonPathEquiv Y nz.2 i) ≤ tail) :
    (centralNumber τ Y η : ℝ) ≤ modelAssemblyHits τ Y η K +
      (I Y η : ℝ) * badClassMass Y +
      (∑ s, initialWeight Y s * deletionSum Y η s) + (I Y η : ℝ) * tail := by
  have hh := sum_le_sum (s := (univ : Finset (Fin (Q Y))))
    (fun s _ => mul_le_mul_of_nonneg_left
      (central_number_le_mean_hits_add_error τ Y η s (K s)
        hdQ hsmall tail htail0 (htail s)) (initial_weight_nonneg Y s))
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

/-- A fixed enlargement of the discarded boundary is still negligible. -/
theorem eventually_central_boundary (τ : ℕ) :
    ∀ᶠ Y : ℝ in atTop, (τ + 1) * x0 Y < ell Y := by
  have hlim := x0_div_ell_tendsto.const_mul ((τ + 1 : ℕ) : ℝ)
  simp only [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    ell_tendsto.eventually_ge_atTop 1] with Y hr he
  have hepos : (0 : ℝ) < ell Y := by exact_mod_cast (show 0 < ell Y by omega)
  have hh : (((τ + 1 : ℕ) : ℝ) * x0 Y) / ell Y < 1 := by
    simpa only [mul_div_assoc] using hr
  have hmul : ((τ + 1 : ℕ) : ℝ) * x0 Y < ell Y := by
    simpa only [one_mul] using (div_lt_iff₀ hepos).mp hh
  exact_mod_cast hmul

theorem central_normalization_eq (τ : ℕ) (Y η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hrand : (τ + 1) * x0 Y < ell Y) :
    (centralNumber τ Y η : ℝ) / J Y η =
      ((ell Y : ℝ) - (τ + 1 : ℕ) * x0 Y) / ((ell Y : ℝ) - x0 Y) := by
  have hx : x0 Y ≤ ell Y := by nlinarith
  have hM : (M Y η : ℝ) ≠ 0 := by exact_mod_cast (M_pos Y hη0 hη1).ne'
  rw [central_number_eq, J, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hrand.le, Nat.cast_sub hx, Nat.cast_mul]
  field_simp <;> ring

theorem central_normalization_tendsto (τ : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    Tendsto (fun Y => (centralNumber τ Y η : ℝ) / J Y η) atTop (𝓝 1) := by
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (x0_div_ell_tendsto.const_mul ((τ + 1 : ℕ) : ℝ))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub x0_div_ell_tendsto) (by norm_num)
  simp only [mul_zero, sub_zero, div_self one_ne_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_central_boundary τ] with Y hrand
  rw [central_normalization_eq τ Y η hη0 hη1 hrand]
  have he : (ell Y : ℝ) ≠ 0 := by
    exact_mod_cast (show ell Y ≠ 0 by omega)
  have hx : x0 Y < ell Y := by nlinarith
  have hden : (ell Y : ℝ) - x0 Y ≠ 0 := by
    have hh : (x0 Y : ℝ) < ell Y := by exact_mod_cast hx
    linarith
  change (1 - (τ + 1 : ℕ) * ((x0 Y : ℝ) / ell Y)) /
    (1 - (x0 Y : ℝ) / ell Y) = _
  field_simp

/-- All probability errors are the same errors, with the same
unscaled Poisson cutoff. The additional central boundary is negligible. -/
theorem central_number_le_assembly_hits (τ : ℕ) (Y η : ℝ)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) (hsmall : 2 * w Y ≤ x0 Y) :
    (centralNumber τ Y η : ℝ) ≤ modelAssemblyHits τ Y η K +
      (I Y η : ℝ) * badClassMass Y +
      (∑ s, initialWeight Y s * deletionSum Y η s) +
      (I Y η : ℝ) * poissonTailRate Y := by
  apply central_number_le_assembly_hits_add_error τ Y η K hdQ hsmall
    (poissonTailRate Y) (poissonTailRate_nonneg Y)
  intro s i
  exact model_coupling_poisson_tail Y s (K s) i

#print axioms central_fiber_le_lists_card
#print axioms central_normalization_tendsto
#print axioms central_number_le_assembly_hits

end LambertDigits.Binary.ProxyCentralLandings
