import LambertDigits.Pisot.Geometry.GreedyPrefix

/-! # The digit identity for the actual beta map

The statements use `LambertDigits.Pisot.Geometry.betaMap` and `LambertDigits.Pisot.Geometry.greedyDigit` unchanged.
The finite identity holds for every nonnegative starting value; the
series identity includes, in particular, the boundary start `x = 1`
from the Parry density. No identification with fractional powers is used.
-/

noncomputable section

open Finset Filter
open scoped Topology

namespace LambertDigits.Pisot.Parry

open LambertDigits.Pisot.Geometry

theorem betaMap_mem_Ico (β x : ℝ) : betaMap β x ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem betaMap_iterate_nonneg (β : ℝ) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (betaMap β)^[n] x := by
  cases n with
  | zero => simpa using hx
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact (betaMap_mem_Ico β _).1

theorem betaMap_iterate_mem_Icc (β : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (betaMap β)^[n] x ∈ Set.Icc (0 : ℝ) 1 := by
  cases n with
  | zero => simpa using hx
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact ⟨(betaMap_mem_Ico β _).1, (betaMap_mem_Ico β _).2.le⟩

theorem betaMap_iterate_mem_Ico (β : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    (betaMap β)^[n] x ∈ Set.Ico (0 : ℝ) 1 := by
  cases n with
  | zero => simpa using hx
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact betaMap_mem_Ico β _

/-- The digit bound includes starting value one. -/
theorem greedyDigit_le_floor {β x : ℝ} (hβ : 0 ≤ β)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    greedyDigit β x n ≤ ⌊β⌋₊ := by
  have hy := betaMap_iterate_mem_Icc β hx n
  change ⌊β * ((betaMap β)^[n] x)⌋₊ ≤ ⌊β⌋₊
  apply Nat.floor_mono
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2 hβ

/-- The natural-number digit actually used is the integer part. -/
theorem greedyDigit_add_iterate {β x : ℝ} (hβ : 0 ≤ β)
    (hx : 0 ≤ x) (n : ℕ) :
    (greedyDigit β x n : ℝ) + (betaMap β)^[n + 1] x =
      β * ((betaMap β)^[n] x) := by
  have hy := betaMap_iterate_nonneg β hx n
  rw [Function.iterate_succ_apply']
  change (⌊β * ((betaMap β)^[n] x)⌋₊ : ℝ) +
    Int.fract (β * ((betaMap β)^[n] x)) = _
  rw [natCast_floor_eq_intCast_floor (mul_nonneg hβ hy)]
  exact Int.floor_add_fract _

/-- Finite digit identity with the actual greedy remainder. -/
theorem greedyPrefix_add_remainder {β x : ℝ} (hβ : 0 < β)
    (hx : 0 ≤ x) (n : ℕ) :
    (∑ j ∈ range n, (greedyDigit β x j : ℝ) / β ^ (j + 1)) +
      ((betaMap β)^[n] x) / β ^ n = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hstep : (greedyDigit β x n : ℝ) / β ^ (n + 1) +
        ((betaMap β)^[n + 1] x) / β ^ (n + 1) =
          ((betaMap β)^[n] x) / β ^ n := by
      rw [← add_div, greedyDigit_add_iterate hβ.le hx n, pow_succ]
      field_simp [ne_of_gt hβ]
    calc
      (∑ j ∈ range n, (greedyDigit β x j : ℝ) / β ^ (j + 1)) +
          (greedyDigit β x n : ℝ) / β ^ (n + 1) +
            ((betaMap β)^[n + 1] x) / β ^ (n + 1) =
          (∑ j ∈ range n, (greedyDigit β x j : ℝ) / β ^ (j + 1)) +
            ((greedyDigit β x n : ℝ) / β ^ (n + 1) +
              ((betaMap β)^[n + 1] x) / β ^ (n + 1)) := by ring
      _ = (∑ j ∈ range n, (greedyDigit β x j : ℝ) / β ^ (j + 1)) +
          ((betaMap β)^[n] x) / β ^ n := by rw [hstep]
      _ = x := ih

/-- The error after `n` digits lies between zero and `β⁻ⁿ`. -/
theorem greedyPrefix_error_mem_Icc {β x : ℝ} (hβ : 0 < β)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    x - (∑ j ∈ range n, (greedyDigit β x j : ℝ) / β ^ (j + 1)) ∈
      Set.Icc (0 : ℝ) ((β ^ n)⁻¹) := by
  have heq : x - (∑ j ∈ range n,
      (greedyDigit β x j : ℝ) / β ^ (j + 1)) =
        ((betaMap β)^[n] x) / β ^ n := by
    linarith [greedyPrefix_add_remainder hβ hx.1 n]
  rw [heq]
  have hy := betaMap_iterate_mem_Icc β hx n
  refine ⟨div_nonneg hy.1 (pow_pos hβ n).le, ?_⟩
  simpa only [one_div] using div_le_div_of_nonneg_right hy.2 (pow_pos hβ n).le

/-- For a start in the half-open unit interval, the upper error
bound is strict, including for the empty prefix. -/
theorem greedyPrefix_error_mem_Ico {β x : ℝ} (hβ : 0 < β)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    x - (∑ j ∈ range n, (greedyDigit β x j : ℝ) / β ^ (j + 1)) ∈
      Set.Ico (0 : ℝ) ((β ^ n)⁻¹) := by
  have heq : x - (∑ j ∈ range n,
      (greedyDigit β x j : ℝ) / β ^ (j + 1)) =
        ((betaMap β)^[n] x) / β ^ n := by
    linarith [greedyPrefix_add_remainder hβ hx.1 n]
  rw [heq]
  have hy := betaMap_iterate_mem_Ico β hx n
  refine ⟨div_nonneg hy.1 (pow_pos hβ n).le, ?_⟩
  simpa only [one_div] using (div_lt_div_iff_of_pos_right (pow_pos hβ n)).mpr hy.2

theorem greedy_remainder_tendsto_zero {β x : ℝ} (hβ : 1 < β)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => ((betaMap β)^[n] x) / β ^ n) atTop (𝓝 0) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hinv : Tendsto (fun n : ℕ => (β ^ n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr hβ0.le) (inv_lt_one_of_one_lt₀ hβ)
  apply squeeze_zero
    (fun n => div_nonneg (betaMap_iterate_mem_Icc β hx n).1 (pow_pos hβ0 n).le)
    (fun n => ?_)
    hinv
  simpa only [one_div] using
    div_le_div_of_nonneg_right (betaMap_iterate_mem_Icc β hx n).2 (pow_pos hβ0 n).le

/-- The digit series of the actual beta map sums to `x`.
The allowed start `x = 1` is essential for Parry's density formula. -/
theorem hasSum_greedyDigit {β x : ℝ} (hβ : 1 < β)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => (greedyDigit β x n : ℝ) / β ^ (n + 1)) x := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun n => div_nonneg (Nat.cast_nonneg _) (pow_pos hβ0 (n + 1)).le)]
  have heq : (fun n : ℕ => ∑ j ∈ range n,
      (greedyDigit β x j : ℝ) / β ^ (j + 1)) =
        fun n => x - ((betaMap β)^[n] x) / β ^ n := by
    funext n
    linarith [greedyPrefix_add_remainder hβ0 hx.1 n]
  rw [heq]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := x)).sub (greedy_remainder_tendsto_zero hβ hx)

theorem tsum_greedyDigit {β x : ℝ} (hβ : 1 < β)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∑' n : ℕ, (greedyDigit β x n : ℝ) / β ^ (n + 1)) = x :=
  (hasSum_greedyDigit hβ hx).tsum_eq

/-- Every tail is the expansion of the actual greedy iterate. -/
theorem hasSum_greedyDigit_shift {β x : ℝ} (hβ : 1 < β)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    HasSum (fun n : ℕ => (greedyDigit β x (k + n) : ℝ) / β ^ (n + 1))
      ((betaMap β)^[k] x) := by
  simpa only [greedyDigit_iterate, Nat.add_comm] using
    hasSum_greedyDigit hβ (betaMap_iterate_mem_Icc β hx k)

/-- Equal actual prefixes imply distance less than `β⁻ʳ`. -/
theorem dist_lt_inv_pow_of_greedyWord_eq {β x y : ℝ} (hβ : 0 < β)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1)
    (r : ℕ) (hword : greedyWord β x r 0 = greedyWord β y r 0) :
    dist x y < (β ^ r)⁻¹ := by
  have hsum : (∑ j ∈ range r, (greedyDigit β x j : ℝ) / β ^ (j + 1)) =
      ∑ j ∈ range r, (greedyDigit β y j : ℝ) / β ^ (j + 1) := by
    apply sum_congr rfl
    intro j hj
    have hd := congrFun hword ⟨j, mem_range.mp hj⟩
    have hd' : greedyDigit β x j = greedyDigit β y j := by
      simpa only [greedyWord, Nat.zero_add] using hd
    rw [hd']
  have hxe := greedyPrefix_error_mem_Ico hβ hx r
  have hye := greedyPrefix_error_mem_Ico hβ hy r
  rw [hsum] at hxe
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hxe.1, hxe.2, hye.1, hye.2]

theorem greedyCylinder_dist_lt_inv_pow {β : ℝ} (hβ : 0 < β)
    (r : ℕ) (w : Fin r → ℕ) {x y : ℝ}
    (hx : x ∈ greedyCylinder β r w) (hy : y ∈ greedyCylinder β r w) :
    dist x y < (β ^ r)⁻¹ :=
  dist_lt_inv_pow_of_greedyWord_eq hβ hx.1 hy.1 r (hx.2.trans hy.2.symm)

/-- The left endpoint of the actual word cylinder. -/
def greedyCylinderLeft (β : ℝ) : (r : ℕ) → (Fin r → ℕ) → ℝ
  | 0, _ => 0
  | r + 1, w => ((w 0 : ℝ) + greedyCylinderLeft β r (fun i => w i.succ)) / β

/-- The right endpoint, with truncation at one wherever needed.
For invalid words, it may lie to the left of the left endpoint. -/
def greedyCylinderRight (β : ℝ) : (r : ℕ) → (Fin r → ℕ) → ℝ
  | 0, _ => 1
  | r + 1, w => min 1
      (((w 0 : ℝ) + greedyCylinderRight β r (fun i => w i.succ)) / β)

theorem greedyCylinderLeft_nonneg {β : ℝ} (hβ : 0 < β)
    (r : ℕ) (w : Fin r → ℕ) : 0 ≤ greedyCylinderLeft β r w := by
  induction r with
  | zero => simp [greedyCylinderLeft]
  | succ r ih =>
    exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (ih _)) hβ.le

theorem greedyCylinderRight_le_one (β : ℝ) (r : ℕ) (w : Fin r → ℕ) :
    greedyCylinderRight β r w ≤ 1 := by
  cases r with
  | zero => simp [greedyCylinderRight]
  | succ r => exact min_le_left _ _

theorem greedyDigit_betaMap (β x : ℝ) (n : ℕ) :
    greedyDigit β (betaMap β x) n = greedyDigit β x (n + 1) := by
  simpa only [Function.iterate_one] using greedyDigit_iterate β x 1 n

theorem greedyWord_succ_eq_iff (β x : ℝ) (r : ℕ) (w : Fin (r + 1) → ℕ) :
    greedyWord β x (r + 1) 0 = w ↔
      greedyDigit β x 0 = w 0 ∧
        greedyWord β (betaMap β x) r 0 = (fun i => w i.succ) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa only [greedyWord, Nat.zero_add, Fin.val_zero] using congrFun h 0
    · funext i
      simpa only [greedyWord, Nat.zero_add, greedyDigit_betaMap, Fin.val_succ]
        using congrFun h i.succ
  · rintro ⟨hzero, htail⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [greedyWord, Nat.zero_add, Fin.val_zero] using hzero
    · simpa only [greedyWord, Nat.zero_add, greedyDigit_betaMap, Fin.val_succ]
        using congrFun htail j

/-- Every actual cylinder is a half-open interval, including
for empty or invalid words. -/
theorem greedyCylinder_eq_Ico {β : ℝ} (hβ : 0 < β)
    (r : ℕ) (w : Fin r → ℕ) :
    greedyCylinder β r w = Set.Ico
      (greedyCylinderLeft β r w) (greedyCylinderRight β r w) := by
  induction r with
  | zero =>
    ext x
    change (x ∈ Set.Ico (0 : ℝ) 1 ∧ greedyWord β x 0 0 = w) ↔
      x ∈ Set.Ico (0 : ℝ) 1
    exact ⟨And.left, fun hx => ⟨hx, Subsingleton.elim _ _⟩⟩
  | succ r ih =>
    ext x
    let a := greedyCylinderLeft β r (fun i => w i.succ)
    let b := greedyCylinderRight β r (fun i => w i.succ)
    have ha : 0 ≤ a := greedyCylinderLeft_nonneg hβ _ _
    have hb : b ≤ 1 := greedyCylinderRight_le_one β _ _
    change (x ∈ Set.Ico (0 : ℝ) 1 ∧ greedyWord β x (r + 1) 0 = w) ↔
      ((w 0 : ℝ) + a) / β ≤ x ∧
        x < min 1 (((w 0 : ℝ) + b) / β)
    rw [greedyWord_succ_eq_iff]
    constructor
    · rintro ⟨hx, hd, hw⟩
      have htail : betaMap β x ∈ greedyCylinder β r (fun i => w i.succ) :=
        ⟨betaMap_mem_Ico β x, hw⟩
      rw [ih] at htail
      have hmap : betaMap β x = β * x - (w 0 : ℝ) := by
        have hs := greedyDigit_add_iterate hβ.le hx.1 0
        simp only [Nat.zero_add, Function.iterate_zero, Function.iterate_one, id_eq, hd] at hs
        linarith
      change a ≤ betaMap β x ∧ betaMap β x < b at htail
      rw [hmap] at htail
      refine ⟨(div_le_iff₀ hβ).mpr (by nlinarith [htail.1]), ?_⟩
      exact lt_min hx.2 ((lt_div_iff₀ hβ).mpr (by nlinarith [htail.2]))
    · intro hx
      have hlo := (div_le_iff₀ hβ).mp hx.1
      have hhi := (lt_div_iff₀ hβ).mp (hx.2.trans_le (min_le_right _ _))
      have hx0 : 0 ≤ x :=
        (div_nonneg (add_nonneg (Nat.cast_nonneg _) ha) hβ.le).trans hx.1
      have hx1 : x < 1 := hx.2.trans_le (min_le_left _ _)
      have hd : greedyDigit β x 0 = w 0 := by
        change ⌊β * x⌋₊ = w 0
        apply (Nat.floor_eq_iff (mul_nonneg hβ.le hx0)).mpr
        exact ⟨by nlinarith, by nlinarith⟩
      have hmap : betaMap β x = β * x - (w 0 : ℝ) := by
        have hs := greedyDigit_add_iterate hβ.le hx0 0
        simp only [Nat.zero_add, Function.iterate_zero, Function.iterate_one, id_eq, hd] at hs
        linarith
      have htail : betaMap β x ∈ greedyCylinder β r (fun i => w i.succ) := by
        rw [ih]
        change a ≤ betaMap β x ∧ betaMap β x < b
        rw [hmap]
        exact ⟨by nlinarith, by nlinarith⟩
      exact ⟨⟨hx0, hx1⟩, hd, htail.2⟩

theorem greedyCylinderRight_sub_left_le {β : ℝ} (hβ : 0 < β)
    (r : ℕ) (w : Fin r → ℕ) :
    greedyCylinderRight β r w - greedyCylinderLeft β r w ≤ (β ^ r)⁻¹ := by
  induction r with
  | zero => simp [greedyCylinderRight, greedyCylinderLeft]
  | succ r ih =>
    calc
      greedyCylinderRight β (r + 1) w - greedyCylinderLeft β (r + 1) w ≤
          ((w 0 : ℝ) + greedyCylinderRight β r (fun i => w i.succ)) / β -
            ((w 0 : ℝ) + greedyCylinderLeft β r (fun i => w i.succ)) / β :=
        sub_le_sub_right (min_le_right _ _) _
      _ = (greedyCylinderRight β r (fun i => w i.succ) -
          greedyCylinderLeft β r (fun i => w i.succ)) / β := by ring
      _ ≤ (β ^ r)⁻¹ / β := (div_le_div_iff_of_pos_right hβ).mpr (ih _)
      _ = (β ^ (r + 1))⁻¹ := by simp only [pow_succ, mul_inv_rev, div_eq_mul_inv]; ring

theorem volume_greedyCylinder_le {β : ℝ} (hβ : 0 < β)
    (r : ℕ) (w : Fin r → ℕ) :
    MeasureTheory.volume (greedyCylinder β r w) ≤ ENNReal.ofReal ((β ^ r)⁻¹) := by
  rw [greedyCylinder_eq_Ico hβ, Real.volume_Ico]
  exact ENNReal.ofReal_le_ofReal (greedyCylinderRight_sub_left_le hβ r w)

/-- On the cylinder, the actual `r`-th iterate is affine. -/
theorem betaMap_iterate_eq_on_greedyCylinder {β : ℝ} (hβ : 0 < β)
    (r : ℕ) (w : Fin r → ℕ) {x : ℝ} (hx : x ∈ greedyCylinder β r w) :
    (betaMap β)^[r] x = β ^ r * (x - greedyCylinderLeft β r w) := by
  induction r generalizing x with
  | zero => simp [greedyCylinderLeft]
  | succ r ih =>
    obtain ⟨hd, hw⟩ := (greedyWord_succ_eq_iff β x r w).mp hx.2
    have htail : betaMap β x ∈ greedyCylinder β r (fun i => w i.succ) :=
      ⟨betaMap_mem_Ico β x, hw⟩
    rw [Function.iterate_succ_apply, ih _ htail]
    have hmap : betaMap β x = β * x - (w 0 : ℝ) := by
      have hs := greedyDigit_add_iterate hβ.le hx.1.1 0
      simp only [Nat.zero_add, Function.iterate_zero, Function.iterate_one, id_eq, hd] at hs
      linarith
    rw [hmap]
    simp only [greedyCylinderLeft, pow_succ]
    field_simp [ne_of_gt hβ] <;> ring

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.greedyPrefix_add_remainder
#print axioms LambertDigits.Pisot.Parry.hasSum_greedyDigit
#print axioms LambertDigits.Pisot.Parry.hasSum_greedyDigit_shift
#print axioms LambertDigits.Pisot.Parry.greedyCylinder_dist_lt_inv_pow
#print axioms LambertDigits.Pisot.Parry.greedyCylinder_eq_Ico
#print axioms LambertDigits.Pisot.Parry.volume_greedyCylinder_le
#print axioms LambertDigits.Pisot.Parry.betaMap_iterate_eq_on_greedyCylinder
