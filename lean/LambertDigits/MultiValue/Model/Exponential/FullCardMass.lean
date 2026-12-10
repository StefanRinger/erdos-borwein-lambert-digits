import LambertDigits.MultiValue.Model.Exponential.PoissonTypicalScale
import LambertDigits.MultiValue.Model.PoissonMixture
import LambertDigits.Resonance.Geometry.Converse.OccupancyPoisson
import Mathlib.Logic.Equiv.Prod

/-! # Local masses of actual full Poisson cards

The source is the complete
product-Poisson vector. The proof conditions only on its nonpivot vector,
uses a half-open translated pivot interval, and then averages over the
genuine nonpivot law. Zero means in nonpivot classes are permitted.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset Filter LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical Topology

variable {rank : ℕ} (pivot : Fin rank)

/-- Exact conditioning on every nonpivot count.
The product and the conditional probabilities are literal countable sums.
-/
theorem fullPoisson_conditional_event {mean : Fin rank → ℝ}
    (hmean : ∀ b, 0 ≤ mean b) (E : (NonPivot pivot → ℕ) → Set ℕ) :
    weightedEventMass (poissonProductWeight mean)
      {counts | counts pivot ∈ E (fun b => counts b)} =
      ∑' z : NonPivot pivot → ℕ,
        poissonProductWeight (fun b : NonPivot pivot => mean b) z *
          poissonEventMass (mean pivot) (E z) := by
  let e : (Fin rank → ℕ) ≃ (NonPivot pivot → ℕ) × ℕ :=
    (Equiv.funSplitAt pivot ℕ).trans (Equiv.prodComm _ _)
  let w : ((NonPivot pivot → ℕ) × ℕ) → ℝ := fun z =>
    poissonProductWeight (fun b : NonPivot pivot => mean b) z.1 *
      poissonWeight (mean pivot) z.2
  have hw : w ∘ e = poissonProductWeight mean := by
    funext counts
    change (∏ b : NonPivot pivot, poissonWeight (mean b) (counts b)) *
      poissonWeight (mean pivot) (counts pivot) =
        ∏ b : Fin rank, poissonWeight (mean b) (counts b)
    rw [product_eq_pivot_mul_other pivot]
    ring
  have hs : Summable w :=
    (hasSum_poissonProductWeight (fun b : NonPivot pivot => hmean b)).summable.mul_of_nonneg
      (hasSum_poissonWeight (hmean pivot)).summable
      (poissonProductWeight_nonneg (fun b : NonPivot pivot => hmean b))
      (poissonWeight_nonneg (hmean pivot))
  rw [← hw]
  change weightedEventMass (w ∘ e) (e ⁻¹' {z | z.2 ∈ E z.1}) = _
  rw [weightedEventMass_equiv]
  unfold weightedEventMass
  rw [(hs.indicator {z | z.2 ∈ E z.1}).tsum_prod]
  apply tsum_congr
  intro z
  unfold poissonEventMass
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n ∈ E z <;> simp [Set.indicator, hn, w]

/-- A nonnegative half-open real interval has precisely the integer
Poisson mass from the corrected local-window construction. -/
theorem poisson_real_interval_mass {μ x length : ℝ} (hx : 0 ≤ x) :
    poissonEventMass μ {n : ℕ | x ≤ (n : ℝ) ∧ (n : ℝ) < x + length} =
      poissonWindowMass μ x length := by
  have hn : ∀ q ∈ halfOpenIntegerWindow x length, 0 ≤ (0 : ℤ) + q := by
    intro q hq
    have hqR := (mem_halfOpenIntegerWindow x length q).mp hq
    have : (0 : ℝ) ≤ q := hx.trans hqR.1
    simp only [zero_add]
    exact_mod_cast this
  have h := poisson_height_interval_mass (μ := μ) 0 (halfOpenIntegerWindow x length) hn
  simpa only [sub_zero, zero_add, mem_halfOpenIntegerWindow, Int.cast_natCast,
    poissonWindowMass] using h

/-- The literal full-card size event has the stated shifted pivot
interval after conditioning on its complete nonpivot vector. -/
theorem fullCard_size_interval_conditional
    {mean : Fin rank → ℝ} (hmean : ∀ b, 0 ≤ mean b)
    (theta : Fin rank → ℝ) (vbar : Fin rank → ℤ) (offset : ℤ)
    (good : Set (NonPivot pivot → ℕ)) (x length : ℝ) :
    weightedEventMass (poissonProductWeight mean)
      {counts | (fun b : NonPivot pivot => counts b) ∈ good ∧
        cardSize theta vbar (cardOfCounts pivot offset counts) ∈ Set.Ico x (x + length)} =
      ∑' z : NonPivot pivot → ℕ,
        poissonProductWeight (fun b : NonPivot pivot => mean b) z *
          poissonEventMass (mean pivot)
            {n : ℕ | z ∈ good ∧
              x ≤ (n : ℝ) - (offset : ℝ) +
                ∑ b : NonPivot pivot, theta b * ((z b : ℝ) + (vbar b : ℝ)) ∧
              (n : ℝ) - (offset : ℝ) +
                (∑ b : NonPivot pivot, theta b * ((z b : ℝ) + (vbar b : ℝ))) <
                  x + length} := by
  convert fullPoisson_conditional_event pivot hmean
    (fun z => {n : ℕ | z ∈ good ∧
      x ≤ (n : ℝ) - (offset : ℝ) +
        ∑ b : NonPivot pivot, theta b * ((z b : ℝ) + (vbar b : ℝ)) ∧
      (n : ℝ) - (offset : ℝ) +
        (∑ b : NonPivot pivot, theta b * ((z b : ℝ) + (vbar b : ℝ))) < x + length}) using 2
  ext counts
  simp only [Set.mem_setOf_eq, Set.mem_Ico, cardSize, cardOfCounts, Int.cast_sub,
    Int.cast_natCast]

/-- The constant in the corrected local-mass statement is uniform over
all cells, sites, nonpivot means and interval positions. -/
def fullCardLocalConstant (C : ℝ) : ℝ :=
  fixedRadiusPoissonConstant (goodShiftConstant C + 5) / 8

theorem fullCardLocalConstant_pos (C : ℝ) : 0 < fullCardLocalConstant C := by
  exact div_pos (fixedRadiusPoissonConstant_pos _) (by norm_num)

/-- For the literal full product law.
All parameters after the pivot mean are uniform: in particular nonpivot
means and the selected cell may vary with the scale.
-/
theorem fullCard_local_mass_lower_eventually (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ μ : ℝ in atTop, ∀ (mean theta : Fin rank → ℝ) (vbar : Fin rank → ℤ)
      (α b H L x length : ℝ) (j : ℤ),
      (∀ a, 0 ≤ mean a) → mean pivot = μ →
      1 ≤ H → H ^ 2 ≤ μ → μ ≤ 2 * H ^ 2 → goodShiftConstant C ≤ L →
      (∑ a : NonPivot pivot, theta a ^ 2 * mean a) ≤ C * μ →
      InMultiCell (pivot := pivot) theta mean vbar α b H j →
      1 ≤ length → b - 2 * H ≤ x → x + length ≤ b + H →
      fullCardLocalConstant C * length / H ≤
        weightedEventMass (poissonProductWeight mean)
          {counts | IsTypicalCard theta mean L H
              (cardOfCounts pivot (siteOffset α (vbar pivot) j) counts) ∧
            cardSize theta vbar (cardOfCounts pivot (siteOffset α (vbar pivot) j) counts) ∈
              Set.Ico x (x + length)} := by
  let T := goodShiftConstant C + 5
  have hT : 0 ≤ T := by dsimp [T]; linarith [goodShiftConstant_pos C]
  filter_upwards [poissonWindowMass_lower_eventually T hT,
    eventually_ge_atTop ((T + 1) ^ 2)] with μ hlocal hμlarge
  intro mean theta vbar α b H L x length j hmean hpivot hH hHsq hμH hL hvariance
    hcell hlength hxlo hxhi
  have hHpos : 0 < H := by linarith
  have hμ : 0 ≤ μ := (sq_nonneg H).trans hHsq
  have hsqrt := Real.sqrt_nonneg μ
  have hsquare := Real.sq_sqrt hμ
  have hHs : H ≤ Real.sqrt μ := by nlinarith
  have hsH : Real.sqrt μ ≤ 2 * H := by nlinarith
  have hsT : T ≤ Real.sqrt μ := by nlinarith
  have hμpos : 0 < μ := by nlinarith
  have hspos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμpos
  let otherWeight := poissonProductWeight (fun a : NonPivot pivot => mean a)
  let deviation := centeredPoissonLinearForm
    (fun a : NonPivot pivot => theta a) (fun a : NonPivot pivot => mean a)
  let good : Set (NonPivot pivot → ℕ) := {z | |deviation z| ≤ goodShiftConstant C * H}
  let offset := siteOffset α (vbar pivot) j
  let shift : (NonPivot pivot → ℕ) → ℝ := fun z =>
    -(offset : ℝ) + ∑ a : NonPivot pivot, theta a * ((z a : ℝ) + (vbar a : ℝ))
  let event : (NonPivot pivot → ℕ) → Set ℕ := fun z =>
    {n | |deviation z| ≤ L * H ∧ x ≤ (n : ℝ) + shift z ∧
      (n : ℝ) + shift z < x + length}
  have hmass : (1 / 2 : ℝ) ≤ weightedEventMass otherWeight good :=
    poisson_good_shift_mass_half (fun a : NonPivot pivot => hmean a)
      (fun a : NonPivot pivot => theta a) hC hHpos hμH hvariance
  have hshift (z : NonPivot pivot → ℕ) :
      shift z = otherMeanSize (pivot := pivot) theta mean vbar - (offset : ℝ) + deviation z := by
    dsimp [shift, otherMeanSize, deviation, centeredPoissonLinearForm]
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    ring
  have hn := siteOffset_bounds hcell
  rw [hpivot] at hn
  have hband (z : NonPivot pivot → ℕ) (hz : z ∈ good) :
      μ - T * Real.sqrt μ ≤ x - shift z ∧
        x - shift z + length ≤ μ + T * Real.sqrt μ := by
    have hz' : |deviation z| ≤ goodShiftConstant C * H := hz
    obtain ⟨hzlo, hzhi⟩ := abs_le.mp hz'
    rw [hshift z]
    have hg : goodShiftConstant C ≥ 0 := (goodShiftConstant_pos C).le
    have hprod := mul_le_mul_of_nonneg_left hHs hT
    dsimp only [T] at hprod ⊢
    change μ + otherMeanSize (pivot := pivot) theta mean vbar - b - H ≤
        (offset : ℝ) ∧ (offset : ℝ) ≤
        μ + otherMeanSize (pivot := pivot) theta mean vbar - b + 1 at hn
    constructor <;> nlinarith [hn.1, hn.2]
  let lower := (length / 2) * (fixedRadiusPoissonConstant T / Real.sqrt μ)
  have hlower : 0 ≤ lower := by
    dsimp [lower]
    exact mul_nonneg (by linarith)
      (div_nonneg (fixedRadiusPoissonConstant_pos T).le hsqrt)
  have hresponse (z : NonPivot pivot → ℕ) :
      0 ≤ poissonEventMass (mean pivot) (event z) ∧
        poissonEventMass (mean pivot) (event z) ≤ 1 :=
    ⟨poissonEventMass_nonneg (hmean pivot) _, poissonEventMass_le_one (hmean pivot) _⟩
  have hresponseLower (z : NonPivot pivot → ℕ) (hz : z ∈ good) :
      lower ≤ poissonEventMass (mean pivot) (event z) := by
    have htypical : |deviation z| ≤ L * H :=
      hz.trans (mul_le_mul_of_nonneg_right hL hHpos.le)
    have hevent : event z =
        {n : ℕ | x - shift z ≤ (n : ℝ) ∧ (n : ℝ) < x - shift z + length} := by
      ext n
      dsimp [event]
      constructor
      · rintro ⟨_, hlo, hhi⟩
        constructor <;> linarith
      · rintro ⟨hlo, hhi⟩
        exact ⟨htypical, by linarith, by linarith⟩
    rw [hevent, hpivot, poisson_real_interval_mass]
    · exact hlocal _ _ hlength (hband z hz).1 (hband z hz).2
    · have hprod := mul_nonneg (sub_nonneg.mpr hsT) hsqrt
      nlinarith [(hband z hz).1]
  have hmix := mixture_lower_of_good_mass otherWeight
    (fun z => poissonEventMass (mean pivot) (event z))
    (poissonProductWeight_nonneg (fun a : NonPivot pivot => hmean a))
    (hasSum_poissonProductWeight (fun a : NonPivot pivot => hmean a)).summable
    hresponse good hlower hresponseLower
  have hhalf := mul_le_mul_of_nonneg_left hmass hlower
  have hfull : weightedEventMass (poissonProductWeight mean)
      {counts | IsTypicalCard theta mean L H
          (cardOfCounts pivot (siteOffset α (vbar pivot) j) counts) ∧
        cardSize theta vbar (cardOfCounts pivot (siteOffset α (vbar pivot) j) counts) ∈
          Set.Ico x (x + length)} =
        ∑' z, otherWeight z * poissonEventMass (mean pivot) (event z) := by
    convert fullPoisson_conditional_event pivot hmean event using 2
    ext counts
    dsimp [event, shift, deviation, IsTypicalCard, cardDeviation, cardSize,
      cardOfCounts, offset, centeredPoissonLinearForm]
    simp only [Set.mem_Ico, Int.cast_sub, Int.cast_natCast]
    constructor <;> rintro ⟨ht, hlo, hhi⟩ <;> exact ⟨ht, by linarith, by linarith⟩
  rw [hfull]
  apply le_trans ?_ (hhalf.trans hmix)
  dsimp only [lower, fullCardLocalConstant]
  have hc : 0 ≤ fixedRadiusPoissonConstant T := (fixedRadiusPoissonConstant_pos T).le
  have hlen : 0 ≤ length := by linarith
  apply (div_le_iff₀ hHpos).mpr
  change fixedRadiusPoissonConstant T / 8 * length ≤ _
  rw [show length / 2 * (fixedRadiusPoissonConstant T / Real.sqrt μ) * (1 / 2) * H =
    fixedRadiusPoissonConstant T * length * H / (4 * Real.sqrt μ) by ring]
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hspos)).mpr
  have hm := mul_le_mul_of_nonneg_left hsH (mul_nonneg hc hlen)
  nlinarith

#print axioms fullPoisson_conditional_event
#print axioms fullCard_size_interval_conditional
#print axioms fullCard_local_mass_lower_eventually

end LambertDigits.MultiValue.Model.Exponential
