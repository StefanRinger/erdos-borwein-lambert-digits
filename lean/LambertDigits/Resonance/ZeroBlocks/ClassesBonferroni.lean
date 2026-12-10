import LambertDigits.Sieve.SieveHelpersBandMean
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Combinatorics
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.HitFactorials
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Taylor
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.FiniteProbability

/-!
# Finite Bonferroni reduction on a residue class

The inputs are relative comparisons of actual joint hit tests, including
one inserted nonnegative site weight. The no-hit event and the conditional
weighted tail are derived by finite sums. All additive errors remain
explicit; no limiting probability statement is an input.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Arithmetic.Model.ModelBandMoments LambertDigits.Arithmetic.Model.ModelBonferroni

def classHitCount (J : Finset ℕ) (H : ℕ → ℕ → Prop) (n : ℕ) : ℕ :=
  (J.filter (H n)).card

def classJointHitMass (s : Finset ℕ) (w : ℕ → ℝ) (H : ℕ → ℕ → Prop)
    (T : Finset ℕ) : ℝ :=
  ∑ n ∈ s, w n * (if ∀ j ∈ T, H n j then 1 else 0)

def classBinomialMoment (s J : Finset ℕ) (w : ℕ → ℝ)
    (H : ℕ → ℕ → Prop) (m : ℕ) : ℝ :=
  ∑ n ∈ s, w n * ((classHitCount J H n).choose m : ℝ)

def classNoHitMass (s J : Finset ℕ) (w : ℕ → ℝ) (H : ℕ → ℕ → Prop) : ℝ :=
  ∑ n ∈ s, w n * (if classHitCount J H n = 0 then 1 else 0)

def classWeightedNoHitMass (s J : Finset ℕ) (w : ℕ → ℝ)
    (H : ℕ → ℕ → Prop) (V : ℕ → ℕ → ℝ) : ℝ :=
  ∑ n ∈ s, w n * (∑ j ∈ J, V j n) *
    (if classHitCount J H n = 0 then 1 else 0)

def classGoodMass (s J : Finset ℕ) (w : ℕ → ℝ) (H : ℕ → ℕ → Prop)
    (V : ℕ → ℕ → ℝ) (M : ℝ) : ℝ :=
  ∑ n ∈ s with classHitCount J H n = 0 ∧ (∑ j ∈ J, V j n) < M, w n

theorem classBinomialMoment_expansion (s J : Finset ℕ) (w : ℕ → ℝ)
    (H : ℕ → ℕ → Prop) (m : ℕ) :
    classBinomialMoment s J w H m =
      ∑ T ∈ J.powersetCard m, classJointHitMass s w H T := by
  unfold classBinomialMoment classHitCount classJointHitMass
  simp_rw [choose_hit_count, mul_sum]
  rw [sum_comm]

/-- Tuple tests are summed without replacing their relative errors by an
unweighted bound. The additive error pays exactly the number of tuples. -/
theorem classBinomialMoment_error
    (s J : Finset ℕ) (w : ℕ → ℝ) (H : ℕ → ℕ → Prop) (p : ℕ → ℝ)
    (scale ε R : ℝ) (m : ℕ)
    (hraw : ∀ T ∈ J.powersetCard m,
      |classJointHitMass s w H T - scale * ∏ j ∈ T, p j| ≤
        ε * scale * (∏ j ∈ T, p j) + R) :
    |classBinomialMoment s J w H m - scale * elementaryBandSum J p m| ≤
      ε * scale * elementaryBandSum J p m + (J.card.choose m : ℝ) * R := by
  have hmodel : scale * elementaryBandSum J p m =
      ∑ T ∈ J.powersetCard m, scale * ∏ j ∈ T, p j := by
    rw [elementaryBandSum, mul_sum]
  rw [classBinomialMoment_expansion, hmodel, ← sum_sub_distrib]
  calc
    _ ≤ ∑ T ∈ J.powersetCard m,
        |classJointHitMass s w H T - scale * ∏ j ∈ T, p j| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ J.powersetCard m, (ε * scale * (∏ j ∈ T, p j) + R) :=
      sum_le_sum hraw
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
        card_powersetCard, elementaryBandSum]

theorem alternating_moment_error (actual model err : ℕ → ℝ) (d : ℕ)
    (h : ∀ m ∈ range d, |actual m - model m| ≤ err m) :
    |(∑ m ∈ range d, (-1 : ℝ) ^ m * actual m) -
      (∑ m ∈ range d, (-1 : ℝ) ^ m * model m)| ≤ ∑ m ∈ range d, err m := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro m hm
  rw [← mul_sub]
  simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using h m hm

/-- Bounds for the exact independent-model alternating polynomial. -/
theorem class_model_even_bounds (J : Finset ℕ) (p : ℕ → ℝ)
    (hp0 : ∀ j ∈ J, 0 ≤ p j) (hp1 : ∀ j ∈ J, p j ≤ 1)
    (d : ℕ) (hd : Even d) :
    (∏ j ∈ J, (1 - p j)) ≤
        (∑ m ∈ range (d + 1), (-1 : ℝ) ^ m * elementaryBandSum J p m) ∧
      (∑ m ∈ range (d + 1), (-1 : ℝ) ^ m * elementaryBandSum J p m) ≤
        (∏ j ∈ J, (1 - p j)) + (∑ j ∈ J, p j) ^ d / (d.factorial : ℝ) := by
  have hh := expectation_u_bounds (fun j : J => p j.val)
    (fun j => hp0 j.val j.property) (fun j => hp1 j.val j.property) d hd
  rw [← LambertDigits.Sieve.RelativeSieve.upper_band_mean_eq_expectation J d p hp0 hp1,
    LambertDigits.Sieve.RelativeSieve.upper_band_mean_eq_moments] at hh
  simpa only [prod_coe_sort J (fun i : ℕ => 1 - p i), sum_coe_sort J p] using hh

theorem class_model_odd_lower (J : Finset ℕ) (p : ℕ → ℝ)
    (hp0 : ∀ j ∈ J, 0 ≤ p j) (hp1 : ∀ j ∈ J, p j ≤ 1) (k : ℕ) :
    (∏ j ∈ J, (1 - p j)) - (∑ j ∈ J, p j) ^ (2 * k) / ((2 * k).factorial : ℝ) ≤
      ∑ m ∈ range (2 * k), (-1 : ℝ) ^ m * elementaryBandSum J p m := by
  have heven : Even (2 * k) := ⟨k, by omega⟩
  have hh := (class_model_even_bounds J p hp0 hp1 (2 * k) heven).1
  rw [sum_range_succ, heven.neg_one_pow, one_mul] at hh
  have hm := elementary_sum_le J p hp0 (2 * k)
  linarith

theorem class_model_partial_sum_le_exp (J : Finset ℕ) (p : ℕ → ℝ)
    (hp0 : ∀ j ∈ J, 0 ≤ p j) (d : ℕ) :
    (∑ m ∈ range d, elementaryBandSum J p m) ≤ Real.exp (∑ j ∈ J, p j) := by
  apply (sum_le_sum (fun m _ => elementary_sum_le J p hp0 m)).trans
  exact Real.sum_le_exp_of_nonneg (sum_nonneg hp0) d

/-- Deleting one site costs at most 4/3 when every hit probability is at most 1/4. -/
theorem class_product_erase_le_four_thirds
    (J : Finset ℕ) (p : ℕ → ℝ) (hp : ∀ i ∈ J, p i ≤ 1 / 4)
    (j : ℕ) (hj : j ∈ J) :
    (∏ i ∈ J.erase j, (1 - p i)) ≤ (4 / 3 : ℝ) * ∏ i ∈ J, (1 - p i) := by
  have hprod0 : 0 ≤ ∏ i ∈ J.erase j, (1 - p i) := by
    apply prod_nonneg
    intro i hi
    linarith [hp i (mem_of_mem_erase hi)]
  have hh := mul_le_mul_of_nonneg_right
    (show (3 / 4 : ℝ) ≤ 1 - p j by linarith [hp j hj]) hprod0
  rw [mul_prod_erase J (fun i => 1 - p i) hj] at hh
  linarith

/-- A finite no-hit lower bound directly from the relative joint tests. -/
theorem class_noHit_lower_of_tuples
    (s J : Finset ℕ) (w : ℕ → ℝ) (H : ℕ → ℕ → Prop) (p : ℕ → ℝ)
    (k : ℕ) (ε R : ℝ) (hw : ∀ n ∈ s, 0 ≤ w n)
    (hp0 : ∀ j ∈ J, 0 ≤ p j) (hp1 : ∀ j ∈ J, p j ≤ 1)
    (hraw : ∀ m ∈ range (2 * k), ∀ T ∈ J.powersetCard m,
      |classJointHitMass s w H T - ∏ j ∈ T, p j| ≤
        ε * (∏ j ∈ T, p j) + R) :
    (∏ j ∈ J, (1 - p j)) - (∑ j ∈ J, p j) ^ (2 * k) / ((2 * k).factorial : ℝ) -
      (∑ m ∈ range (2 * k),
        (ε * elementaryBandSum J p m + (J.card.choose m : ℝ) * R)) ≤
      classNoHitMass s J w H := by
  have hmom (m : ℕ) (hm : m ∈ range (2 * k)) :
      |classBinomialMoment s J w H m - elementaryBandSum J p m| ≤
        ε * elementaryBandSum J p m + (J.card.choose m : ℝ) * R := by
    simpa only [mul_one, one_mul] using
      classBinomialMoment_error s J w H p 1 ε R m (by
        simpa only [mul_one, one_mul] using hraw m hm)
  have herr := alternating_moment_error (classBinomialMoment s J w H)
    (elementaryBandSum J p)
    (fun m => ε * elementaryBandSum J p m + (J.card.choose m : ℝ) * R) (2 * k) hmom
  have hmodel := class_model_odd_lower J p hp0 hp1 k
  have hactual := weighted_bonferroni_lower s w (classHitCount J H) k hw
  change (∑ m ∈ range (2 * k), (-1 : ℝ) ^ m * classBinomialMoment s J w H m) ≤
    classNoHitMass s J w H at hactual
  linarith [(abs_le.mp herr).1]

theorem classHitCount_eq_zero_iff (J : Finset ℕ) (H : ℕ → ℕ → Prop) (n : ℕ) :
    classHitCount J H n = 0 ↔ ∀ j ∈ J, ¬H n j := by
  simp only [classHitCount, card_eq_zero, filter_eq_empty_iff]

/-- The inserted weight permits deletion of its own hit indicator because
it vanishes at a hit, exactly as required in the paper. -/
theorem weighted_noHit_delete
    (J : Finset ℕ) (H : ℕ → ℕ → Prop) (V : ℕ → ℕ → ℝ)
    (j n : ℕ) (hj : j ∈ J) (hV0 : 0 ≤ V j n)
    (hdisjoint : 0 < V j n → ¬H n j) :
    V j n * (if classHitCount J H n = 0 then 1 else 0) =
      V j n * (if classHitCount (J.erase j) H n = 0 then 1 else 0) := by
  by_cases hH : H n j
  · have hV : V j n = 0 := by
      by_contra hne
      exact hdisjoint (lt_of_le_of_ne hV0 (Ne.symm hne)) hH
    simp only [hV, zero_mul]
  · have hiff : classHitCount J H n = 0 ↔ classHitCount (J.erase j) H n = 0 := by
      simp only [classHitCount_eq_zero_iff]
      constructor
      · exact fun h i hi => h i (mem_of_mem_erase hi)
      · intro h i hi
        by_cases hij : i = j
        · simpa only [hij] using hH
        · exact h i (mem_erase.mpr ⟨hij, hi⟩)
    simp only [hiff]

/-- The upper even Bonferroni polynomial bounds the conditional weight.
Its moments involve the marked site and only `d` further sites. -/
theorem class_weightedNoHit_site_upper
    (s J : Finset ℕ) (w : ℕ → ℝ) (H : ℕ → ℕ → Prop) (V : ℕ → ℕ → ℝ)
    (p : ℕ → ℝ) (j d : ℕ) (v ε R : ℝ)
    (hj : j ∈ J) (hd : Even d) (hw : ∀ n ∈ s, 0 ≤ w n)
    (hV0 : ∀ n ∈ s, 0 ≤ V j n) (hv : 0 ≤ v)
    (hdisjoint : ∀ n ∈ s, 0 < V j n → ¬H n j)
    (hp0 : ∀ i ∈ J.erase j, 0 ≤ p i) (hp1 : ∀ i ∈ J.erase j, p i ≤ 1)
    (hraw : ∀ m ∈ range (d + 1), ∀ T ∈ (J.erase j).powersetCard m,
      |classJointHitMass s (fun n => w n * V j n) H T - v * ∏ i ∈ T, p i| ≤
        ε * v * (∏ i ∈ T, p i) + R) :
    (∑ n ∈ s, w n * V j n * (if classHitCount J H n = 0 then 1 else 0)) ≤
      v * ((∏ i ∈ J.erase j, (1 - p i)) +
        (∑ i ∈ J.erase j, p i) ^ d / (d.factorial : ℝ)) +
      (∑ m ∈ range (d + 1),
        (ε * v * elementaryBandSum (J.erase j) p m + ((J.erase j).card.choose m : ℝ) * R)) := by
  have hpoint :
      (∑ n ∈ s, w n * V j n * (if classHitCount J H n = 0 then 1 else 0)) ≤
        ∑ n ∈ s, (w n * V j n) * U d (classHitCount (J.erase j) H n) := by
    apply sum_le_sum
    intro n hn
    rw [mul_assoc, weighted_noHit_delete J H V j n hj (hV0 n hn) (hdisjoint n hn),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (show (if classHitCount (J.erase j) H n = 0 then (1 : ℝ) else 0) ≤
          U d (classHitCount (J.erase j) H n) from
        sub_nonneg.mp (U_error_bounds d _ hd).1)
      (mul_nonneg (hw n hn) (hV0 n hn))
  have hexpand : (∑ n ∈ s, (w n * V j n) * U d (classHitCount (J.erase j) H n)) =
      ∑ m ∈ range (d + 1), (-1 : ℝ) ^ m *
        classBinomialMoment s (J.erase j) (fun n => w n * V j n) H m := by
    unfold U classBinomialMoment
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro m hm
    apply sum_congr rfl
    intro n hn
    ring
  rw [hexpand] at hpoint
  have hmom (m : ℕ) (hm : m ∈ range (d + 1)) :=
    classBinomialMoment_error s (J.erase j) (fun n => w n * V j n) H p v ε R m (hraw m hm)
  have herr := alternating_moment_error
    (classBinomialMoment s (J.erase j) (fun n => w n * V j n) H)
    (fun m => v * elementaryBandSum (J.erase j) p m)
    (fun m => ε * v * elementaryBandSum (J.erase j) p m +
      ((J.erase j).card.choose m : ℝ) * R) (d + 1) hmom
  have hmodel := mul_le_mul_of_nonneg_left
    (class_model_even_bounds (J.erase j) p hp0 hp1 d hd).2 hv
  have heq : (∑ m ∈ range (d + 1), (-1 : ℝ) ^ m *
      (v * elementaryBandSum (J.erase j) p m)) =
      v * (∑ m ∈ range (d + 1), (-1 : ℝ) ^ m * elementaryBandSum (J.erase j) p m) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    ring
  rw [heq] at herr
  linarith [(abs_le.mp herr).2]

/-- Markov is applied after restriction to the no-hit event. -/
theorem class_good_mass_markov
    (s J : Finset ℕ) (w : ℕ → ℝ) (H : ℕ → ℕ → Prop) (V : ℕ → ℕ → ℝ)
    (M : ℝ) (hM : 0 < M) (hw : ∀ n ∈ s, 0 ≤ w n)
    (hV : ∀ j ∈ J, ∀ n ∈ s, 0 ≤ V j n) :
    classNoHitMass s J w H - classWeightedNoHitMass s J w H V / M ≤
      classGoodMass s J w H V M := by
  have hpoint (n : ℕ) (hn : n ∈ s) :
      (if classHitCount J H n = 0 then (1 : ℝ) else 0) ≤
        (if classHitCount J H n = 0 ∧ (∑ j ∈ J, V j n) < M then 1 else 0) +
        ((∑ j ∈ J, V j n) / M) * (if classHitCount J H n = 0 then 1 else 0) := by
    have hsum0 : 0 ≤ ∑ j ∈ J, V j n := sum_nonneg fun j hj => hV j hj n hn
    by_cases hzero : classHitCount J H n = 0
    · by_cases hsmall : (∑ j ∈ J, V j n) < M
      · simp only [hzero, hsmall, true_and, if_true, mul_one]
        linarith [div_nonneg hsum0 hM.le]
      · simp only [hzero, hsmall, true_and, if_true, if_false, mul_one, zero_add]
        exact (le_div_iff₀ hM).mpr (by simpa only [one_mul] using le_of_not_gt hsmall)
    · simp only [hzero, false_and, if_false, mul_zero, add_zero, le_refl]
  have hh := sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hpoint n hn) (hw n hn)
  have hgood : (∑ n ∈ s, w n *
      (if classHitCount J H n = 0 ∧ (∑ j ∈ J, V j n) < M then 1 else 0)) =
      classGoodMass s J w H V M := by
    simp only [classGoodMass, sum_filter, mul_ite, mul_one, mul_zero]
  have htail : (∑ n ∈ s, w n *
      (((∑ j ∈ J, V j n) / M) * (if classHitCount J H n = 0 then 1 else 0))) =
      classWeightedNoHitMass s J w H V / M := by
    unfold classWeightedNoHitMass
    rw [sum_div]
    apply sum_congr rfl
    intro n hn
    ring
  simp only [mul_add, sum_add_distrib, hgood, htail] at hh
  change classNoHitMass s J w H ≤
    classGoodMass s J w H V M + classWeightedNoHitMass s J w H V / M at hh
  linarith

/-- Exact finite version of the residue-class argument before numerical
majorization. All tuple tests below involve at most `2*k` sites, including
the marked site. Both relative and additive errors are displayed. -/
theorem class_good_mass_of_relative_tuples
    (s J : Finset ℕ) (w : ℕ → ℝ) (H : ℕ → ℕ → Prop) (V : ℕ → ℕ → ℝ)
    (p v : ℕ → ℝ) (k : ℕ) (ε R M : ℝ)
    (hk : 1 ≤ k) (hM : 0 < M) (hw : ∀ n ∈ s, 0 ≤ w n)
    (hV : ∀ j ∈ J, ∀ n ∈ s, 0 ≤ V j n ∧ V j n ≤ 1)
    (hdisjoint : ∀ j ∈ J, ∀ n ∈ s, 0 < V j n → ¬H n j)
    (hp0 : ∀ j ∈ J, 0 ≤ p j) (hp1 : ∀ j ∈ J, p j ≤ 1)
    (hv : ∀ j ∈ J, 0 ≤ v j)
    (hraw : ∀ T ⊆ J, T.card ≤ 2 * k →
      |classJointHitMass s w H T - ∏ j ∈ T, p j| ≤
        ε * (∏ j ∈ T, p j) + R)
    (hmarked : ∀ j ∈ J, ∀ T ⊆ J.erase j, T.card + 1 ≤ 2 * k →
      |classJointHitMass s (fun n => w n * V j n) H T - v j * ∏ i ∈ T, p i| ≤
        ε * v j * (∏ i ∈ T, p i) + R) :
    (∏ j ∈ J, (1 - p j)) -
        (∑ j ∈ J, p j) ^ (2 * k) / ((2 * k).factorial : ℝ) -
        (∑ m ∈ range (2 * k),
          (ε * elementaryBandSum J p m + (J.card.choose m : ℝ) * R)) -
        ((∑ j ∈ J,
          (v j * ((∏ i ∈ J.erase j, (1 - p i)) +
            (∑ i ∈ J.erase j, p i) ^ (2 * k - 2) / ((2 * k - 2).factorial : ℝ)) +
          (∑ m ∈ range (2 * k - 2 + 1),
            (ε * v j * elementaryBandSum (J.erase j) p m +
              ((J.erase j).card.choose m : ℝ) * R)))) / M) ≤
      classGoodMass s J w H V M := by
  have hno := class_noHit_lower_of_tuples s J w H p k ε R hw hp0 hp1 (by
    intro m hm T hT
    obtain ⟨hTJ, hcard⟩ := mem_powersetCard.mp hT
    exact hraw T hTJ (by have := mem_range.mp hm; omega))
  have hqEven : Even (2 * k - 2) := by
    refine ⟨k - 1, ?_⟩
    omega
  have hsite (j : ℕ) (hj : j ∈ J) :=
    class_weightedNoHit_site_upper s J w H V p j (2 * k - 2) (v j) ε R
      hj hqEven hw (fun n hn => (hV j hj n hn).1) (hv j hj) (hdisjoint j hj)
      (fun i hi => hp0 i (mem_of_mem_erase hi))
      (fun i hi => hp1 i (mem_of_mem_erase hi)) (by
        intro m hm T hT
        obtain ⟨hTJ, hcard⟩ := mem_powersetCard.mp hT
        apply hmarked j hj T hTJ
        have hqOrder : 2 * k - 2 + 1 ≤ 2 * k := by omega
        have := mem_range.mp hm
        omega)
  have hsum := sum_le_sum hsite
  have hexpand : (∑ j ∈ J, ∑ n ∈ s,
      w n * V j n * (if classHitCount J H n = 0 then 1 else 0)) =
      classWeightedNoHitMass s J w H V := by
    rw [sum_comm]
    unfold classWeightedNoHitMass
    apply sum_congr rfl
    intro n hn
    rw [← sum_mul, ← mul_sum]
  rw [hexpand] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hM.le
  have hm := class_good_mass_markov s J w H V M hM hw
    (fun j hj n hn => (hV j hj n hn).1)
  linarith

#print axioms class_noHit_lower_of_tuples
#print axioms class_weightedNoHit_site_upper
#print axioms class_good_mass_of_relative_tuples

end LambertDigits.Resonance.ZeroBlocks
