import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.HitFactorials
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Finite elementary symmetric sums

The factorial upper bound is proved by inserting one coordinate and applying
the elementary binomial inequality.  In particular it does not invoke a
Poisson approximation or any unproved factorial-moment hypothesis.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

@[simp] theorem elementarySum_zero {ι : Type*} [DecidableEq ι] (J : Finset ι) (a : ι → ℝ) :
    elementarySum J a 0 = 1 := by simp [elementarySum]

@[simp] theorem elementarySum_empty_succ {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (r : ℕ) :
    elementarySum ∅ a (r + 1) = 0 := by
  unfold elementarySum
  have h : (∅ : Finset ι).powersetCard (r + 1) = ∅ :=
    powersetCard_eq_empty.mpr (by simp)
  rw [h, sum_empty]

theorem elementarySum_nonneg {ι : Type*} [DecidableEq ι] (J : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ J, 0 ≤ a i) (r : ℕ) : 0 ≤ elementarySum J a r := by
  apply sum_nonneg
  intro u hu
  apply prod_nonneg
  intro i hi
  exact ha i ((mem_powersetCard.mp hu).1 hi)

theorem elementarySum_succ_insert {ι : Type*} [DecidableEq ι] (J : Finset ι) (a : ι → ℝ)
    {x : ι} (hx : x ∉ J) (r : ℕ) :
    elementarySum (insert x J) a (r + 1) =
      elementarySum J a (r + 1) + a x * elementarySum J a r := by
  unfold elementarySum
  have hd : Disjoint (J.powersetCard (r + 1)) ((J.powersetCard r).image (insert x)) := by
    apply disjoint_left.mpr
    intro u hu hv
    rcases mem_image.mp hv with ⟨v, hv, rfl⟩
    exact hx ((mem_powersetCard.mp hu).1 (mem_insert_self _ _))
  rw [powersetCard_succ_insert hx, sum_union hd, sum_image]
  · congr 1
    calc
      _ = ∑ u ∈ J.powersetCard r, a x * ∏ i ∈ u, a i := by
        apply sum_congr rfl
        intro u hu
        apply prod_insert
        exact fun h => hx ((mem_powersetCard.mp hu).1 h)
      _ = _ := (mul_sum _ _ _).symm
  · intro u hu v hv he
    have hxu : x ∉ u := fun h => hx ((mem_powersetCard.mp hu).1 h)
    have hxv : x ∉ v := fun h => hx ((mem_powersetCard.mp hv).1 h)
    have he' := congrArg (fun t => t.erase x) he
    simpa [hxu, hxv] using he'

theorem factorial_mul_elementarySum_le {ι : Type*} [DecidableEq ι] (J : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ J, 0 ≤ a i) (r : ℕ) :
    (r.factorial : ℝ) * elementarySum J a r ≤ (∑ i ∈ J, a i) ^ r := by
  induction J using Finset.induction_on generalizing r with
  | empty =>
      cases r <;> simp
  | @insert x J hx ih =>
      have hx0 : 0 ≤ a x := ha x (mem_insert_self _ _)
      have hJ : ∀ i ∈ J, 0 ≤ a i := fun i hi => ha i (mem_insert_of_mem hi)
      cases r with
      | zero => simp
      | succ r =>
          rw [elementarySum_succ_insert J a hx, sum_insert hx]
          have h0 : 0 ≤ ∑ i ∈ J, a i := sum_nonneg hJ
          have h1 := ih hJ (r + 1)
          have h2 := mul_le_mul_of_nonneg_left (ih hJ r)
            (show 0 ≤ ((r : ℝ) + 1) * a x by positivity)
          have hb := pow_add_mul_le_add_pow h0 (show 0 ≤ 2 * (∑ i ∈ J, a i) + a x by positivity)
            (r + 1)
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1 ⊢
          simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hb
          rw [add_comm (a x) (∑ i ∈ J, a i)]
          nlinarith

theorem elementarySum_le_pow_div_factorial {ι : Type*} [DecidableEq ι] (J : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ J, 0 ≤ a i) (r : ℕ) :
    elementarySum J a r ≤ (∑ i ∈ J, a i) ^ r / (r.factorial : ℝ) := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < r.factorial)).mpr
  simpa only [mul_comm] using factorial_mul_elementarySum_le J a ha r

theorem powersetCard_erase_eq_filter {ι : Type*} [DecidableEq ι] (J : Finset ι) (x : ι) (r : ℕ) :
    (J.erase x).powersetCard r = (J.powersetCard r).filter (fun u => x ∉ u) := by
  ext u
  simp only [mem_powersetCard, mem_filter, subset_erase]
  tauto

theorem sum_powersetCard_extensions {ι : Type*} [DecidableEq ι] (J : Finset ι) (r : ℕ)
    (f : Finset ι → ℝ) :
    (∑ u ∈ J.powersetCard r, ∑ i ∈ J with i ∉ u, f (insert i u)) =
      (r + 1 : ℝ) * ∑ v ∈ J.powersetCard (r + 1), f v := by
  let S := ((J.powersetCard r) ×ˢ J).filter (fun q => q.2 ∉ q.1)
  let T := ((J.powersetCard (r + 1)) ×ˢ J).filter (fun q => q.2 ∈ q.1)
  have he : (∑ q ∈ S, f (insert q.2 q.1)) = ∑ q ∈ T, f q.1 := by
    apply sum_bij' (fun q _ => (insert q.2 q.1, q.2))
      (fun q _ => (q.1.erase q.2, q.2))
    case hi =>
      intro q hq
      rcases mem_filter.mp hq with ⟨hq, hnot⟩
      rcases mem_product.mp hq with ⟨hu, hi⟩
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, hi⟩, mem_insert_self _ _⟩
      refine mem_powersetCard.mpr ⟨insert_subset hi (mem_powersetCard.mp hu).1, ?_⟩
      rw [card_insert_of_notMem hnot, (mem_powersetCard.mp hu).2]
    case hj =>
      intro q hq
      rcases mem_filter.mp hq with ⟨hq, hiu⟩
      rcases mem_product.mp hq with ⟨hu, hi⟩
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, hi⟩, notMem_erase _ _⟩
      refine mem_powersetCard.mpr ⟨(erase_subset _ _).trans (mem_powersetCard.mp hu).1, ?_⟩
      rw [card_erase_of_mem hiu, (mem_powersetCard.mp hu).2]
      omega
    case left_neg =>
      intro q hq
      have hn := (mem_filter.mp hq).2
      simp [hn]
    case right_neg =>
      intro q hq
      have hm := (mem_filter.mp hq).2
      simp [hm]
    case h =>
      intro q hq
      rfl
  have hS : (∑ q ∈ S, f (insert q.2 q.1)) =
      ∑ u ∈ J.powersetCard r, ∑ i ∈ J with i ∉ u, f (insert i u) := by
    simp only [S, sum_filter, sum_product]
  have hT : (∑ q ∈ T, f q.1) =
      (r + 1 : ℝ) * ∑ v ∈ J.powersetCard (r + 1), f v := by
    simp only [T, sum_filter, sum_product]
    calc
      _ = ∑ v ∈ J.powersetCard (r + 1), (r + 1 : ℝ) * f v := by
        apply sum_congr rfl
        intro v hv
        have hfilter : J.filter (fun i => i ∈ v) = v := by
          ext i
          simp only [mem_filter]
          exact ⟨And.right, fun hi => ⟨(mem_powersetCard.mp hv).1 hi, hi⟩⟩
        rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul, (mem_powersetCard.mp hv).2]
        norm_cast
      _ = _ := (mul_sum _ _ _).symm
  rw [hS, hT] at he
  exact he

theorem elementarySum_extension_identity {ι : Type*} [DecidableEq ι] (J : Finset ι) (a : ι → ℝ)
    (r : ℕ) :
    (r + 1 : ℝ) * elementarySum J a (r + 1) =
      ∑ u ∈ J.powersetCard r, (∏ i ∈ u, a i) * (∑ i ∈ J with i ∉ u, a i) := by
  rw [elementarySum, ← sum_powersetCard_extensions]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [prod_insert (mem_filter.mp hi).2, mul_comm]

theorem elementarySum_step_lower {ι : Type*} [DecidableEq ι] (J : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ J, 0 ≤ a i) (m : ℝ) (hm : ∀ i ∈ J, a i ≤ m) (r : ℕ) :
    ((∑ i ∈ J, a i) - r * m) * elementarySum J a r ≤
      (r + 1 : ℝ) * elementarySum J a (r + 1) := by
  rw [elementarySum_extension_identity, elementarySum, mul_sum]
  apply sum_le_sum
  intro u hu
  have hsub := (mem_powersetCard.mp hu).1
  have hcard := (mem_powersetCard.mp hu).2
  have hsum : (∑ i ∈ u, a i) ≤ r * m := by
    calc
      _ ≤ ∑ _i ∈ u, m := sum_le_sum fun i hi => hm i (hsub hi)
      _ = r * m := by rw [sum_const, nsmul_eq_mul, hcard]
  have hfilter : J.filter (fun i => ¬i ∉ u) = u := by
    ext i
    simp only [mem_filter, not_not]
    exact ⟨And.right, fun hi => ⟨hsub hi, hi⟩⟩
  have hsplit := sum_filter_add_sum_filter_not J (fun i => i ∉ u) a
  rw [hfilter] at hsplit
  have htail : (∑ i ∈ J, a i) - r * m ≤ ∑ i ∈ J with i ∉ u, a i := by linarith
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right htail
    (prod_nonneg fun i hi => ha i (hsub hi))

theorem factorial_mul_elementarySum_lower {ι : Type*} [DecidableEq ι] (J : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ J, 0 ≤ a i) (m : ℝ) (hm0 : 0 ≤ m)
    (hm : ∀ i ∈ J, a i ≤ m) (r : ℕ)
    (hr : (r : ℝ) * m ≤ ∑ i ∈ J, a i) :
    ((∑ i ∈ J, a i) - r * m) ^ r ≤ (r.factorial : ℝ) * elementarySum J a r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hr' : (r : ℝ) * m ≤ ∑ i ∈ J, a i := by
        norm_num only [Nat.cast_add, Nat.cast_one] at hr
        nlinarith
      have hnew : 0 ≤ (∑ i ∈ J, a i) - (r + 1 : ℝ) * m := by
        norm_num only [Nat.cast_add, Nat.cast_one] at hr
        linarith
      have hold : 0 ≤ (∑ i ∈ J, a i) - (r : ℝ) * m := by linarith
      have hbase : (∑ i ∈ J, a i) - (r + 1 : ℝ) * m ≤
          (∑ i ∈ J, a i) - (r : ℝ) * m := by nlinarith
      have hpower := (pow_le_pow_left₀ hnew hbase r).trans (ih hr')
      have hmul := mul_le_mul hbase hpower (pow_nonneg hnew r) hold
      have hstep := mul_le_mul_of_nonneg_left (elementarySum_step_lower J a ha m hm r)
        (show (0 : ℝ) ≤ r.factorial by positivity)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]
      nlinarith

theorem elementarySum_lower {ι : Type*} [DecidableEq ι] (J : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ J, 0 ≤ a i) (m : ℝ) (hm0 : 0 ≤ m)
    (hm : ∀ i ∈ J, a i ≤ m) (r : ℕ)
    (hr : (r : ℝ) * m ≤ ∑ i ∈ J, a i) :
    ((∑ i ∈ J, a i) - r * m) ^ r / (r.factorial : ℝ) ≤ elementarySum J a r := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < r.factorial)).mpr
  simpa only [mul_comm] using factorial_mul_elementarySum_lower J a ha m hm0 hm r hr

theorem elementarySum_poisson_error {ι : Type*} [DecidableEq ι] (J : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ J, 0 ≤ a i) (m : ℝ) (hm0 : 0 ≤ m)
    (hm : ∀ i ∈ J, a i ≤ m) (r : ℕ)
    (hr : (r : ℝ) * m ≤ ∑ i ∈ J, a i) :
    |elementarySum J a r - (∑ i ∈ J, a i) ^ r / (r.factorial : ℝ)| ≤
      ((∑ i ∈ J, a i) ^ r - ((∑ i ∈ J, a i) - r * m) ^ r) / (r.factorial : ℝ) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (elementarySum_le_pow_div_factorial J a ha r))]
  have hlo := elementarySum_lower J a ha m hm0 hm r hr
  rw [sub_div]
  linarith

theorem elementarySum_lower_posPart {ι : Type*} [DecidableEq ι] (J : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ J, 0 ≤ a i) (m : ℝ) (hm0 : 0 ≤ m)
    (hm : ∀ i ∈ J, a i ≤ m) (r : ℕ) :
    (max 0 ((∑ i ∈ J, a i) - r * m)) ^ r / (r.factorial : ℝ) ≤
      elementarySum J a r := by
  by_cases hr : (r : ℝ) * m ≤ ∑ i ∈ J, a i
  · rw [max_eq_right (sub_nonneg.mpr hr)]
    exact elementarySum_lower J a ha m hm0 hm r hr
  · have hn : r ≠ 0 := by
      intro he
      subst r
      simp only [Nat.cast_zero, zero_mul] at hr
      exact hr (sum_nonneg ha)
    rw [max_eq_left (by linarith : (∑ i ∈ J, a i) - r * m ≤ 0), zero_pow hn, zero_div]
    exact elementarySum_nonneg J a ha r

theorem elementarySum_poisson_error_posPart {ι : Type*} [DecidableEq ι] (J : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ J, 0 ≤ a i) (m : ℝ) (hm0 : 0 ≤ m)
    (hm : ∀ i ∈ J, a i ≤ m) (r : ℕ) :
    |elementarySum J a r - (∑ i ∈ J, a i) ^ r / (r.factorial : ℝ)| ≤
      ((∑ i ∈ J, a i) ^ r - (max 0 ((∑ i ∈ J, a i) - r * m)) ^ r) /
        (r.factorial : ℝ) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (elementarySum_le_pow_div_factorial J a ha r)), sub_div]
  have hlo := elementarySum_lower_posPart J a ha m hm0 hm r
  linarith

theorem pow_difference_le {x y C : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hxC : x ≤ C)
    (r : ℕ) : x ^ (r + 1) - y ^ (r + 1) ≤ (r + 1 : ℝ) * C ^ r * (x - y) := by
  have hx : 0 ≤ x := hy.trans hyx
  have hC : 0 ≤ C := hx.trans hxC
  have hgap : 0 ≤ x - y := sub_nonneg.mpr hyx
  induction r with
  | zero => simp
  | succ r ih =>
      have hprev := mul_le_mul_of_nonneg_left ih hx
      have hyPow := pow_le_pow_left₀ hy (hyx.trans hxC) (r + 1)
      have hlast := mul_le_mul_of_nonneg_left hyPow hgap
      have hcoeff : 0 ≤ (r + 1 : ℝ) * C ^ r * (x - y) := by positivity
      have hxmul := mul_le_mul_of_nonneg_right hxC hcoeff
      rw [pow_succ C r] at hlast
      rw [pow_succ x (r + 1), pow_succ y (r + 1), pow_succ C r]
      norm_num only [Nat.cast_add, Nat.cast_one]
      nlinarith

theorem elementarySum_poisson_error_capped {ι : Type*} [DecidableEq ι] (J : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ J, 0 ≤ a i) (m C : ℝ) (hm0 : 0 ≤ m)
    (hm : ∀ i ∈ J, a i ≤ m) (hC : (∑ i ∈ J, a i) ≤ C) (r : ℕ) :
    |elementarySum J a r - (∑ i ∈ J, a i) ^ r / (r.factorial : ℝ)| ≤
      (r : ℝ) ^ 2 * m * C ^ (r - 1) / (r.factorial : ℝ) := by
  cases r with
  | zero => simp
  | succ r =>
      let Λ := ∑ i ∈ J, a i
      let y := max 0 (Λ - (r + 1 : ℝ) * m)
      have hΛ : 0 ≤ Λ := sum_nonneg ha
      have hy : 0 ≤ y := le_max_left _ _
      have hyΛ : y ≤ Λ := max_le hΛ (by nlinarith)
      have hgap : Λ - y ≤ (r + 1 : ℝ) * m := by
        have h := le_max_right 0 (Λ - (r + 1 : ℝ) * m)
        dsimp [y]
        linarith
      have hp := pow_difference_le hy hyΛ hC r
      have hcoef : 0 ≤ (r + 1 : ℝ) * C ^ r := by
        have : 0 ≤ C := hΛ.trans hC
        positivity
      have hgapmul := mul_le_mul_of_nonneg_left hgap hcoef
      have hnum : Λ ^ (r + 1) - y ^ (r + 1) ≤
          (r + 1 : ℝ) ^ 2 * m * C ^ r := by nlinarith
      have hbase := elementarySum_poisson_error_posPart J a ha m hm0 hm (r + 1)
      apply hbase.trans
      norm_num only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      exact div_le_div_of_nonneg_right hnum (by positivity)

end LambertDigits.Digits.Foundation.Resonant
