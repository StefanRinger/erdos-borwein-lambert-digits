import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Elementary grid sums for the low frequency kernel

In the binary case, the center is the
integer difference of two Poisson counts. The integral test is carried
out quantitatively so that the summed remainder cost is w/L.
-/

noncomputable section
open MeasureTheory Filter Finset Set
open scoped Topology BigOperators

namespace LambertDigits.Collision

def inverseSquareProfile (L x : ℝ) : ℝ := 1 / (1 + x / L) ^ 2

def gridProfile (L x : ℝ) : ℝ := inverseSquareProfile L |x|

theorem inverseSquareProfile_eq {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    inverseSquareProfile L x = L ^ 2 / (x + L) ^ 2 := by
  have he : (x + L) / L = 1 + x / L := by
    rw [add_div, div_self hL, add_comm]
  rw [inverseSquareProfile, ← he, div_pow, one_div_div]

theorem inverseSquareProfile_nonneg (L x : ℝ) : 0 ≤ inverseSquareProfile L x := by
  unfold inverseSquareProfile
  positivity

theorem gridProfile_nonneg (L x : ℝ) : 0 ≤ gridProfile L x :=
  inverseSquareProfile_nonneg L |x|

@[simp] theorem gridProfile_natCast (L : ℝ) (n : ℕ) :
    gridProfile L n = inverseSquareProfile L n := by
  simp [gridProfile]

@[simp] theorem gridProfile_neg (L x : ℝ) : gridProfile L (-x) = gridProfile L x := by
  simp [gridProfile]

theorem inverseSquareProfile_antitone {L : ℝ} (hL : 0 < L) :
    AntitoneOn (inverseSquareProfile L) (Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  unfold inverseSquareProfile
  exact one_div_le_one_div_of_le (pow_pos (by positivity : 0 < 1 + x / L) 2)
    (pow_le_pow_left₀ (by positivity)
      (by have h := div_le_div_of_nonneg_right hxy hL.le; linarith) 2)

theorem inverseSquareProfile_integrable {L N : ℝ} (hL : 0 < L) (hN : 0 ≤ N) :
    IntegrableOn (inverseSquareProfile L) (Ioi N) := by
  have hr := integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := N) (m := L)
    (by norm_num) (by linarith)
  have hi : IntegrableOn (fun x : ℝ => ((x + L) ^ 2)⁻¹) (Ioi N) := by
    rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num] at hr
    simpa only [Real.rpow_intCast, zpow_neg, zpow_natCast] using! hr
  rw [show inverseSquareProfile L = (fun x => L ^ 2 / (x + L) ^ 2)
    from funext (inverseSquareProfile_eq hL.ne')]
  simpa only [div_eq_mul_inv] using! hi.const_mul (L ^ 2)

theorem inverseSquareProfile_integral {L N : ℝ} (hL : 0 < L) (hN : 0 ≤ N) :
    (∫ x in Ioi N, inverseSquareProfile L x) = L ^ 2 / (N + L) := by
  have hd : ∀ x ∈ Ici N, HasDerivAt (fun t : ℝ => -(L ^ 2) / (t + L))
      (inverseSquareProfile L x) x := by
    intro x hx
    have hden : x + L ≠ 0 := ne_of_gt (by have hxN : N ≤ x := hx; linarith)
    have h := (hasDerivAt_const x (-(L ^ 2))).div
      ((hasDerivAt_id x).add_const L) hden
    simpa only [inverseSquareProfile_eq hL.ne', Pi.div_apply, id_eq,
      zero_mul, mul_one, zero_sub, neg_neg] using! h
  have ht : Tendsto (fun t : ℝ => -(L ^ 2) / (t + L)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ L tendsto_id)
  simpa only [zero_sub, neg_div, neg_neg] using
    integral_Ioi_of_hasDerivAt_of_tendsto' hd (inverseSquareProfile_integrable hL hN) ht

theorem inverseSquareProfile_nat_summable {L : ℝ} (hL : 0 < L) :
    Summable (fun n : ℕ => inverseSquareProfile L n) :=
  (inverseSquareProfile_antitone hL).summable_of_integrableOn_Ioi_zero
    (inverseSquareProfile_integrable hL le_rfl)
    (fun x hx => inverseSquareProfile_nonneg L x)

theorem inverseSquareProfile_tsum_succ_le {L : ℝ} (hL : 0 < L) :
    (∑' n : ℕ, inverseSquareProfile L (n + 1 : ℕ)) ≤ L := by
  have h := (inverseSquareProfile_antitone hL).tsum_add_one_le_integral
    (inverseSquareProfile_integrable hL le_rfl)
    (fun x hx => inverseSquareProfile_nonneg L x)
  rw [inverseSquareProfile_integral hL le_rfl] at h
  simpa [pow_two, hL.ne'] using h

theorem inverseSquareProfile_tsum_le {L : ℝ} (hL : 0 < L) :
    (∑' n : ℕ, inverseSquareProfile L n) ≤ 1 + L := by
  have h := (inverseSquareProfile_antitone hL).tsum_le_integral
    (inverseSquareProfile_integrable hL le_rfl)
    (fun x hx => inverseSquareProfile_nonneg L x)
  rw [inverseSquareProfile_integral hL le_rfl] at h
  simpa [inverseSquareProfile, pow_two, hL.ne'] using h

theorem gridProfile_int_summable {L : ℝ} (hL : 0 < L) :
    Summable (fun n : ℤ => gridProfile L n) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simpa only [Int.cast_natCast, gridProfile_natCast] using
      inverseSquareProfile_nat_summable hL
  · simpa only [Int.cast_neg, gridProfile_neg, Int.cast_natCast, gridProfile_natCast] using
      inverseSquareProfile_nat_summable hL

theorem gridProfile_int_nat_apply (L : ℝ) (n : ℕ) :
    gridProfile L (n : ℤ) = inverseSquareProfile L n := by
  simpa only [Int.cast_natCast] using gridProfile_natCast L n

theorem gridProfile_int_neg_succ_apply (L : ℝ) (n : ℕ) :
    gridProfile L ((-((n : ℤ) + 1) : ℤ) : ℝ) = inverseSquareProfile L (n + 1 : ℕ) := by
  simp only [gridProfile, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
    abs_neg, Nat.cast_add, Nat.cast_one,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]

theorem gridProfile_int_nat_tsum_eq (L : ℝ) :
    (∑' n : ℕ, gridProfile L (n : ℤ)) = ∑' n : ℕ, inverseSquareProfile L n := by
  exact tsum_congr (gridProfile_int_nat_apply L)

theorem gridProfile_int_neg_succ_tsum_eq (L : ℝ) :
    (∑' n : ℕ, gridProfile L ((-((n : ℤ) + 1) : ℤ) : ℝ)) =
      ∑' n : ℕ, inverseSquareProfile L (n + 1 : ℕ) := by
  exact tsum_congr (gridProfile_int_neg_succ_apply L)

theorem gridProfile_int_neg_succ_summable {L : ℝ} (hL : 0 < L) :
    Summable (fun n : ℕ => gridProfile L ((-((n : ℤ) + 1) : ℤ) : ℝ)) := by
  rw [show (fun n : ℕ => gridProfile L ((-((n : ℤ) + 1) : ℤ) : ℝ)) =
    (fun n : ℕ => inverseSquareProfile L (n + 1 : ℕ)) from
      funext (gridProfile_int_neg_succ_apply L)]
  exact (summable_nat_add_iff 1).mpr (inverseSquareProfile_nat_summable hL)

theorem gridProfile_int_tsum_split {L : ℝ} (hL : 0 < L) :
    (∑' n : ℤ, gridProfile L n) =
      (∑' n : ℕ, gridProfile L (n : ℤ)) +
        ∑' n : ℕ, gridProfile L ((-((n : ℤ) + 1) : ℤ) : ℝ) := by
  have hnat : Summable (fun n : ℕ => gridProfile L (n : ℤ)) :=
    (summable_int_iff_summable_nat_and_neg.mp (gridProfile_int_summable hL)).1
  simpa only using! (tsum_of_nat_of_neg_add_one
    (f := fun n : ℤ => gridProfile L (n : ℝ)) hnat
    (gridProfile_int_neg_succ_summable hL))

theorem gridProfile_int_tsum_le {L : ℝ} (hL : 0 < L) :
    (∑' n : ℤ, gridProfile L n) ≤ 1 + 2 * L := by
  rw [gridProfile_int_tsum_split hL, gridProfile_int_nat_tsum_eq,
    gridProfile_int_neg_succ_tsum_eq]
  exact (add_le_add (inverseSquareProfile_tsum_le hL)
    (inverseSquareProfile_tsum_succ_le hL)).trans_eq (by ring)

/-- The binary grid estimate for every finite set of gaps.
The center is an integer, as is the Poisson difference used afterwards. -/
theorem gridProfile_finset_sum_le {L : ℝ} (hL : 1 ≤ L)
    (S : Finset ℤ) (J : ℤ) :
    (∑ b ∈ S, gridProfile L ((J - b : ℤ) : ℝ)) ≤ 3 * L := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have he : (∑ b ∈ S, gridProfile L ((J - b : ℤ) : ℝ)) =
      ∑ a ∈ S.image (fun b => J - b), gridProfile L a := by
    rw [sum_image]
    intro a ha b hb hab
    change J - a = J - b at hab
    omega
  rw [he]
  calc
    _ ≤ ∑' a : ℤ, gridProfile L a :=
      (gridProfile_int_summable hLp).sum_le_tsum _
        (fun a ha => gridProfile_nonneg L a)
    _ ≤ 1 + 2 * L := gridProfile_int_tsum_le hLp
    _ ≤ 3 * L := by linarith

#print axioms inverseSquareProfile_integral
#print axioms gridProfile_finset_sum_le

end LambertDigits.Collision
