import LambertDigits.Resonance.ZeroBlocks.Definitions
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Signed deterministic zero-block mechanism

Paper: Section, Step 1 and `lem:zero:det`.
All statements concern the actual real series. Integer contributions may
have either sign. The analytic counting estimates are not assumptions here:
these are the deterministic implications to be used after their proof.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Resonance.ZeroBlocks

/-- The displayed minimum really is bounded by the distance to every integer. -/
theorem nearestIntDist_le_abs_sub_int (x : ℝ) (m : ℤ) :
    nearestIntDist x ≤ |x - (m : ℝ)| := by
  by_cases hm : m ≤ ⌊x⌋
  · have hm' : (m : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hm
    apply (min_le_left (Int.fract x) (1 - Int.fract x)).trans
    dsimp only [Int.fract]
    linarith [le_abs_self (x - (m : ℝ))]
  · have hm' : (⌊x⌋ : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (show ⌊x⌋ + 1 ≤ m by omega)
    apply (min_le_right (Int.fract x) (1 - Int.fract x)).trans
    dsimp only [Int.fract]
    linarith [neg_le_abs (x - (m : ℝ))]

/-- An explicit nearest integer, so the minimum is attained. -/
theorem nearestIntDist_exists_integer (x : ℝ) :
    ∃ m : ℤ, nearestIntDist x = |x - (m : ℝ)| := by
  by_cases h : Int.fract x ≤ 1 - Int.fract x
  · refine ⟨⌊x⌋, ?_⟩
    rw [nearestIntDist, min_eq_left h]
    exact (abs_of_nonneg (Int.fract_nonneg x)).symm
  · refine ⟨⌊x⌋ + 1, ?_⟩
    rw [nearestIntDist, min_eq_right (le_of_not_ge h)]
    have hneg : x - ((⌊x⌋ + 1 : ℤ) : ℝ) ≤ 0 := by
      have hh := Int.fract_lt_one x
      simp only [Int.fract, Int.cast_add, Int.cast_one] at *
      linarith
    rw [abs_of_nonpos hneg]
    simp only [Int.fract, Int.cast_add, Int.cast_one]
    ring

theorem nearestIntDist_nonneg (x : ℝ) : 0 ≤ nearestIntDist x :=
  le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

/-- The three quarter-budgets in the paper leave strict room below `ρ`. -/
theorem zero_block_of_three_remainders (x : ℝ) (m : ℤ)
    (good bad tail ρ : ℝ) (hρ : 0 < ρ)
    (hx : x = (m : ℝ) + good + bad + tail)
    (hg : |good| < ρ / 4) (hb : |bad| < ρ / 4) (ht : |tail| < ρ / 4) :
    nearestIntDist x < ρ := by
  have hdist := nearestIntDist_le_abs_sub_int x m
  have heq : x - (m : ℝ) = good + bad + tail := by rw [hx]; ring
  rw [heq] at hdist
  have htri : |good + bad + tail| ≤ |good| + |bad| + |tail| :=
    (abs_add_le (good + bad) tail).trans (add_le_add (abs_add_le good bad) le_rfl)
  linarith

/-- The nonnegative remainder gives the one-sided zero-block event. -/
theorem one_sided_block_of_three_remainders (x : ℝ) (m : ℤ)
    (good bad tail ρ : ℝ) (hρ : 0 < ρ) (hρone : ρ ≤ 1)
    (hx : x = (m : ℝ) + good + bad + tail)
    (hg0 : 0 ≤ good) (hb0 : 0 ≤ bad) (ht0 : 0 ≤ tail)
    (hg : good < ρ / 4) (hb : bad < ρ / 4) (ht : tail < ρ / 4) :
    Int.fract x < ρ := by
  have hr0 : 0 ≤ good + bad + tail := by linarith
  have hr1 : good + bad + tail < 1 := by linarith
  have hx' : x = (m : ℝ) + (good + bad + tail) := by rw [hx]; ring
  rw [hx', Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hr0, hr1⟩]
  linarith

/-- A site in the actual scaled coefficient series. The relevant indices are positive. -/
def siteTerm (B : ℕ) (g : ℕ → ℤ) (n j : ℕ) : ℝ :=
  (g (n + j) : ℝ) / (B : ℝ) ^ j

/-- The actual infinite tail after the `n`-th digit. -/
def seriesTail (B : ℕ) (g : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, siteTerm B g n (j + 1)

/-- Integer prefix; the index-zero term is subtracted explicitly. -/
def integerPrefix (B : ℕ) (g : ℕ → ℤ) (n : ℕ) : ℤ :=
  (∑ i ∈ range (n + 1), g i * (B : ℤ) ^ (n - i)) - g 0 * (B : ℤ) ^ n

private theorem scale_div_pow_le {b : ℝ} (hb : b ≠ 0) (n i : ℕ)
    (hi : i ≤ n) (x : ℝ) : b ^ n * (x / b ^ i) = x * b ^ (n - i) := by
  have hp : b ^ n = b ^ (n - i) * b ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  rw [hp]
  field_simp

private theorem scale_div_pow_add {b : ℝ} (hb : b ≠ 0) (n j : ℕ) (x : ℝ) :
    b ^ n * (x / b ^ (n + j)) = x / b ^ j := by
  rw [pow_add]
  field_simp

theorem summable_seriesTail_terms {B : ℕ} {g : ℕ → ℤ} (hB : 2 ≤ B)
    (hs : Summable (fun i : ℕ+ => (g (i : ℕ) : ℝ) / (B : ℝ) ^ (i : ℕ))) (n : ℕ) :
    Summable (fun j : ℕ => siteTerm B g n (j + 1)) := by
  have hsNat : Summable (fun i : ℕ => (g i : ℝ) / (B : ℝ) ^ i) :=
    summable_pnat_iff_summable_nat.mp hs
  have ht := (summable_nat_add_iff (n + 1)).mpr hsNat
  apply (ht.mul_left ((B : ℝ) ^ n)).congr
  intro j
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  rw [show j + (n + 1) = n + (j + 1) by omega]
  exact scale_div_pow_add hb n (j + 1) (g (n + (j + 1)) : ℝ)

/-- Removing the past coefficients leaves a genuine integer, even with signs. -/
theorem scaled_seriesValue_eq_integer_add_tail {B : ℕ} {g : ℕ → ℤ} (hB : 2 ≤ B)
    (hs : Summable (fun i : ℕ+ => (g (i : ℕ) : ℝ) / (B : ℝ) ^ (i : ℕ))) (n : ℕ) :
    (B : ℝ) ^ n * seriesValue B g = (integerPrefix B g n : ℝ) + seriesTail B g n := by
  have hsNat : Summable (fun i : ℕ => (g i : ℝ) / (B : ℝ) ^ i) :=
    summable_pnat_iff_summable_nat.mp hs
  have hb : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  have hfull : (B : ℝ) ^ n * (∑' i : ℕ, (g i : ℝ) / (B : ℝ) ^ i) =
      ((∑ i ∈ range (n + 1), g i * (B : ℤ) ^ (n - i) : ℤ) : ℝ) + seriesTail B g n := by
    rw [← hsNat.sum_add_tsum_nat_add (n + 1), mul_add]
    congr 1
    · rw [Finset.mul_sum]
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      apply sum_congr rfl
      intro i hi
      exact scale_div_pow_le hb n i (by have := mem_range.mp hi; omega) _
    · rw [← tsum_mul_left]
      unfold seriesTail siteTerm
      apply tsum_congr
      intro j
      rw [show j + (n + 1) = n + (j + 1) by omega]
      exact scale_div_pow_add hb n (j + 1) _
  have hpos : (∑' i : ℕ, (g i : ℝ) / (B : ℝ) ^ i) = (g 0 : ℝ) + seriesValue B g := by
    simpa only [seriesValue, pow_zero, div_one] using
      (tsum_zero_pnat_eq_tsum_nat hsNat).symm
  rw [hpos, mul_add] at hfull
  simp only [integerPrefix, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  linarith

/-- Finite head and actual infinite remainder after a fixed site cutoff. -/
theorem seriesTail_split {B : ℕ} {g : ℕ → ℤ} (hB : 2 ≤ B)
    (hs : Summable (fun i : ℕ+ => (g (i : ℕ) : ℝ) / (B : ℝ) ^ (i : ℕ))) (n S : ℕ) :
    seriesTail B g n = (∑ j ∈ range S, siteTerm B g n (j + 1)) +
      ∑' j : ℕ, siteTerm B g n (j + S + 1) := by
  simpa only [seriesTail, Nat.add_assoc] using
    ((summable_seriesTail_terms hB hs n).sum_add_tsum_nat_add S).symm

/-- Concrete finite partition version of `lem:zero:det` for the actual real number.
The three budgets control the retained small sites, exceptional small sites,
and the actual infinite tail. Every integral site is represented by an integer. -/
theorem zero_event_of_finite_partition {B : ℕ} {g : ℕ → ℤ} (hB : 2 ≤ B)
    (hs : Summable (fun i : ℕ+ => (g (i : ℕ) : ℝ) / (B : ℝ) ^ (i : ℕ)))
    (n L S : ℕ) (Jint Jgood Jbad : Finset ℕ) (carry : ℕ → ℤ)
    (hpartition : range S = Jint ∪ Jgood ∪ Jbad)
    (hdisj1 : Disjoint Jint Jgood) (hdisj2 : Disjoint (Jint ∪ Jgood) Jbad)
    (hinteger : ∀ j ∈ Jint, siteTerm B g n (j + 1) = (carry j : ℝ))
    (hgood : (∑ j ∈ Jgood, |siteTerm B g n (j + 1)|) < ((B : ℝ) ^ L)⁻¹ / 4)
    (hbad : (∑ j ∈ Jbad, |siteTerm B g n (j + 1)|) < ((B : ℝ) ^ L)⁻¹ / 4)
    (htail : |∑' j : ℕ, siteTerm B g n (j + S + 1)| < ((B : ℝ) ^ L)⁻¹ / 4) :
    zeroEvent B (seriesValue B g) L n := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  let m : ℤ := integerPrefix B g n + ∑ j ∈ Jint, carry j
  have heq : (B : ℝ) ^ n * seriesValue B g = (m : ℝ) +
      (∑ j ∈ Jgood, siteTerm B g n (j + 1)) +
      (∑ j ∈ Jbad, siteTerm B g n (j + 1)) +
      ∑' j : ℕ, siteTerm B g n (j + S + 1) := by
    rw [scaled_seriesValue_eq_integer_add_tail hB hs,
      seriesTail_split hB hs, hpartition, sum_union hdisj2, sum_union hdisj1]
    have hint : (∑ j ∈ Jint, siteTerm B g n (j + 1)) = ((∑ j ∈ Jint, carry j : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      exact sum_congr rfl hinteger
    rw [hint]
    simp only [m, Int.cast_add]
    ring
  apply zero_block_of_three_remainders _ m _ _ _ _ (by positivity) heq
  · exact (abs_sum_le_sum_abs _ _).trans_lt hgood
  · exact (abs_sum_le_sum_abs _ _).trans_lt hbad
  · exact htail

/-- The same actual partition gives the one-sided conclusion for nonnegative coefficients. -/
theorem one_sided_event_of_finite_partition {B : ℕ} {g : ℕ → ℤ} (hB : 2 ≤ B)
    (hs : Summable (fun i : ℕ+ => (g (i : ℕ) : ℝ) / (B : ℝ) ^ (i : ℕ)))
    (hg : ∀ i : ℕ, 0 < i → 0 ≤ g i)
    (n L S : ℕ) (Jint Jgood Jbad : Finset ℕ) (carry : ℕ → ℤ)
    (hpartition : range S = Jint ∪ Jgood ∪ Jbad)
    (hdisj1 : Disjoint Jint Jgood) (hdisj2 : Disjoint (Jint ∪ Jgood) Jbad)
    (hinteger : ∀ j ∈ Jint, siteTerm B g n (j + 1) = (carry j : ℝ))
    (hgood : (∑ j ∈ Jgood, |siteTerm B g n (j + 1)|) < ((B : ℝ) ^ L)⁻¹ / 4)
    (hbad : (∑ j ∈ Jbad, |siteTerm B g n (j + 1)|) < ((B : ℝ) ^ L)⁻¹ / 4)
    (htail : |∑' j : ℕ, siteTerm B g n (j + S + 1)| < ((B : ℝ) ^ L)⁻¹ / 4) :
    oneSidedEvent B (seriesValue B g) L n := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  let m : ℤ := integerPrefix B g n + ∑ j ∈ Jint, carry j
  have hsite : ∀ j : ℕ, 0 < j → 0 ≤ siteTerm B g n j := by
    intro j hj
    exact div_nonneg (by exact_mod_cast hg (n + j) (by omega)) (by positivity)
  have hgood0 : 0 ≤ ∑ j ∈ Jgood, siteTerm B g n (j + 1) :=
    sum_nonneg (fun j _ => hsite _ (by omega))
  have hbad0 : 0 ≤ ∑ j ∈ Jbad, siteTerm B g n (j + 1) :=
    sum_nonneg (fun j _ => hsite _ (by omega))
  have htail0 : 0 ≤ ∑' j : ℕ, siteTerm B g n (j + S + 1) :=
    tsum_nonneg (fun j => hsite _ (by omega))
  have heq : (B : ℝ) ^ n * seriesValue B g = (m : ℝ) +
      (∑ j ∈ Jgood, siteTerm B g n (j + 1)) +
      (∑ j ∈ Jbad, siteTerm B g n (j + 1)) +
      ∑' j : ℕ, siteTerm B g n (j + S + 1) := by
    rw [scaled_seriesValue_eq_integer_add_tail hB hs,
      seriesTail_split hB hs, hpartition, sum_union hdisj2, sum_union hdisj1]
    have hint : (∑ j ∈ Jint, siteTerm B g n (j + 1)) = ((∑ j ∈ Jint, carry j : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      exact sum_congr rfl hinteger
    rw [hint]
    simp only [m, Int.cast_add]
    ring
  have hρone : ((B : ℝ) ^ L)⁻¹ ≤ 1 := by
    have hp : 1 ≤ (B : ℝ) ^ L := one_le_pow₀ (by exact_mod_cast (show 1 ≤ B by omega))
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp
  apply one_sided_block_of_three_remainders _ m _ _ _ _ (by positivity) hρone heq
    hgood0 hbad0 htail0
  · exact (le_abs_self _).trans_lt ((abs_sum_le_sum_abs _ _).trans_lt hgood)
  · exact (le_abs_self _).trans_lt ((abs_sum_le_sum_abs _ _).trans_lt hbad)
  · exact (le_abs_self _).trans_lt htail

/-- A true hit lies in the enlarged core window if the omitted count is bounded. -/
theorem buffered_hit_of_true_hit {r x large width Δ : ℤ}
    (hr : 0 ≤ r) (hl : 0 ≤ large) (hlΔ : large ≤ Δ)
    (hhit : 1 ≤ x ∧ x ≤ width) :
    1 ≤ x + r * large ∧ x + r * large ≤ width + r * Δ := by
  have hmul0 := mul_nonneg hr hl
  have hmul := mul_le_mul_of_nonneg_left hlΔ hr
  constructor <;> linarith [hhit.1, hhit.2]

/-- Excluding the enlarged hit window forces the positive buffered gap. -/
theorem small_buffer_gap {r x large width Δ : ℤ}
    (hr : 0 ≤ r) (hl : 0 ≤ large) (hsmall : width < x) (hwidth : 0 ≤ width)
    (hno : ¬(1 ≤ x + r * large ∧ x + r * large ≤ width + r * Δ)) :
    1 ≤ x + r * large - width - r * Δ := by
  have hmul0 := mul_nonneg hr hl
  omega

/-- An integral-height site is an actual signed integer contribution. -/
theorem resonant_term_integral (c : ℕ) (u : ℤ) (e j : ℕ)
    (hc : 0 < c) (hj : j ≤ e) :
    (u : ℝ) * (c : ℝ) ^ e / (c : ℝ) ^ j = ((u * (c : ℤ) ^ (e - j) : ℤ) : ℝ) := by
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hc)
  rw [show (c : ℝ) ^ e = (c : ℝ) ^ (e - j) * (c : ℝ) ^ j by
    rw [← pow_add, Nat.sub_add_cancel hj]]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  field_simp

/-- A positive height gap makes a signed resonant term absolutely small. -/
theorem resonant_term_small {c u : ℝ} {e j width h : ℕ}
    (hc : 1 < c) (hu : |u| ≤ c ^ h) (hgap : e + width + h < j) :
    |u * c ^ e / c ^ j| < (c ^ width)⁻¹ := by
  have hc0 : 0 < c := by linarith
  rw [abs_div, abs_mul, abs_of_pos (pow_pos hc0 e), abs_of_pos (pow_pos hc0 j), ← one_div]
  apply (div_lt_div_iff₀ (pow_pos hc0 j) (pow_pos hc0 width)).mpr
  rw [one_mul]
  calc
    (|u| * c ^ e) * c ^ width ≤ (c ^ h * c ^ e) * c ^ width :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hu (pow_nonneg hc0.le e)) (pow_nonneg hc0.le width)
    _ = c ^ (e + width + h) := by simp only [pow_add]; ring
    _ < c ^ j := pow_lt_pow_right₀ hc hgap

/-- The sharp pointwise weighted-tail bound from Step 1, with signs retained. -/
theorem resonant_small_tail_majorant {c u : ℝ} {J E r K F width h Δ : ℕ}
    (hc : 1 ≤ c) (hu : |u| ≤ c ^ h)
    (hsmall : E + r * K + r * F + width + h < J) (hF : F ≤ Δ) :
    c ^ width * |u * c ^ (E + r * K + r * F) / c ^ J| ≤
      1 / c ^ (J - (E + r * K + h + width + r * Δ)) := by
  have hc0 : 0 < c := by linarith
  have hmul := Nat.mul_le_mul_left r hF
  have hbudget : width + h + (E + r * K + r * F) +
      (J - (E + r * K + h + width + r * Δ)) ≤ J := by omega
  let e := E + r * K + r * F
  let s := J - (E + r * K + h + width + r * Δ)
  change c ^ width * |u * c ^ e / c ^ J| ≤ 1 / c ^ s
  rw [abs_div, abs_mul, abs_of_pos (pow_pos hc0 e), abs_of_pos (pow_pos hc0 J), ← mul_div_assoc]
  apply (div_le_div_iff₀ (pow_pos hc0 J) (pow_pos hc0 s)).mpr
  rw [one_mul]
  calc
    (c ^ width * (|u| * c ^ e)) * c ^ s ≤
        (c ^ width * (c ^ h * c ^ e)) * c ^ s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hu (pow_nonneg hc0.le e))
            (pow_nonneg hc0.le width)) (pow_nonneg hc0.le s)
    _ = c ^ (width + h + e + s) := by simp only [pow_add]; ring
    _ ≤ c ^ J := pow_le_pow_right₀ hc hbudget

#print axioms nearestIntDist_le_abs_sub_int
#print axioms nearestIntDist_exists_integer
#print axioms scaled_seriesValue_eq_integer_add_tail
#print axioms zero_event_of_finite_partition
#print axioms one_sided_event_of_finite_partition
#print axioms resonant_small_tail_majorant
#print axioms buffered_hit_of_true_hit
#print axioms resonant_term_integral

end LambertDigits.Resonance.ZeroBlocks
