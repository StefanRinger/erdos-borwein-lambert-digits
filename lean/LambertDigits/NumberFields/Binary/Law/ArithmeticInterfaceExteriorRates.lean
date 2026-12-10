import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison

import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceExteriorSources
import LambertDigits.NumberFields.Binary.Law.ResonanceEmptyMean
import LambertDigits.Poisson.Hits.OutsideMinus

/-! # Vanishing exterior costs for the actual integer heights -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveEmptyField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : PartiallyActiveData c t)

def outerWordTest (r m L x₀ ell : ℕ) : ℝ :=
  (∑ x ∈ Ioc x₀ ell, if outerHit d r m L x then (1 : ℝ) else 0) / (ell - x₀ : ℕ)

theorem outerMean_eq_words (r C : ℕ) (Y η : ℝ) :
    outerMean d r C Y η = (∑ a ∈ words Y η, ∑ n ∈ probe Y,
      totalWeight Y n * outerWordTest d r (coverIndex a n)
        (LambertDigits.Additive.Model.TameParameters.LPrime C Y) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)) /
      M Y η := by
  have hcell (n : ℕ) : outerCellTest d r C Y η n =
      (∑ a ∈ words Y η, outerWordTest d r (coverIndex a n)
        (LambertDigits.Additive.Model.TameParameters.LPrime C Y) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)) /
        M Y η := by
    simp only [outerCellTest, cells, sum_product, outerWordTest,
      LambertDigits.Additive.Model.TameParameters.J, Nat.cast_mul]
    simp_rw [← sum_div]
    ring
  unfold outerMean
  simp_rw [hcell, ← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]

theorem outerMean_nonneg (r C : ℕ) (Y η : ℝ) : 0 ≤ outerMean d r C Y η := by
  unfold outerMean outerCellTest
  apply sum_nonneg
  intro n hn
  have hw : 0 ≤ totalWeight Y n := sum_nonneg
    (fun s hs => mul_nonneg (initial_weight_nonneg Y s) (sample_weight_nonneg Y s n))
  exact mul_nonneg hw (div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _))

/-- The atomic landing kernel is evaluated at the actual height. -/
theorem weighted_outerWord_le (r : ℕ) (T sources : Finset ℕ)
    {a L x₀ ell : ℕ} (ha : 0 < a) (hmargin : x₀ < ell)
    (weight : ℕ → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hw0 : ∀ n ∈ T, 0 ≤ weight n) (hw1 : ∀ n ∈ T, weight n ≤ α)
    (hsource : ∀ n ∈ T, ∀ x ∈ Ioc x₀ ell, outerHit d r (coverIndex a n) L x →
      ∃ q ∈ sources, (d.height r q).toNat = coverIndex a n + x) :
    (∑ n ∈ T, weight n * outerWordTest d r (coverIndex a n) L x₀ ell) ≤
      (a : ℝ) * α * sources.card := by
  have hp (x : ℕ) (hx : x ∈ Ioc x₀ ell) :
      (∑ n ∈ T, weight n * if outerHit d r (coverIndex a n) L x then (1 : ℝ) else 0) ≤
      (a : ℝ) * α * sources.card := by
    have hi (n : ℕ) (hn : n ∈ T) :
        (if outerHit d r (coverIndex a n) L x then (1 : ℝ) else 0) ≤
          ∑ q ∈ sources, if (d.height r q).toNat = coverIndex a n + x then (1 : ℝ) else 0 := by
      by_cases hh : outerHit d r (coverIndex a n) L x
      · obtain ⟨q, hq, hl⟩ := hsource n hn x hx hh
        have hs := single_le_sum (f := fun q =>
          if (d.height r q).toNat = coverIndex a n + x then (1 : ℝ) else 0)
          (fun q _ => by split_ifs <;> norm_num) hq
        simpa only [if_pos hh, if_pos hl] using hs
      · simp only [if_neg hh]
        exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
    calc
      _ ≤ ∑ n ∈ T, weight n * ∑ q ∈ sources,
          if (d.height r q).toNat = coverIndex a n + x then (1 : ℝ) else 0 :=
        sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (hi n hn) (hw0 n hn))
      _ = ∑ q ∈ sources, ∑ n ∈ T,
          weight n * if (d.height r q).toNat = coverIndex a n + x then (1 : ℝ) else 0 := by
        simp_rw [mul_sum]
        rw [sum_comm]
      _ ≤ ∑ _q ∈ sources, (a : ℝ) * α :=
        sum_le_sum (fun q hq => weighted_landing_le_atom T ha _ x weight hα hw0 hw1)
      _ = _ := by simp [mul_comm]
  have hspan : (0 : ℝ) < (ell - x₀ : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hmargin
  have heq : (∑ n ∈ T, weight n * outerWordTest d r (coverIndex a n) L x₀ ell) =
      (∑ x ∈ Ioc x₀ ell, ∑ n ∈ T,
        weight n * if outerHit d r (coverIndex a n) L x then (1 : ℝ) else 0) /
          (ell - x₀ : ℕ) := by
    unfold outerWordTest
    simp_rw [← mul_div_assoc, mul_sum, ← sum_div]
    rw [sum_comm]
  rw [heq]
  apply (div_le_iff₀ hspan).mpr
  exact (sum_le_sum hp).trans_eq (by simp [mul_comm])

theorem outer_word_le_error_half (r C n₀ : ℕ)
    (hC : (d.initialExponent : ℝ) + d.C ≤ C) (hC1 : 1 ≤ C)
    (hhalf : ∀ q : ℕ, n₀ ≤ q → 2 * d.exponent q ≤ q)
    {Y η : ℝ} (hY : 3 ≤ Y) (hn₀ : (n₀ : ℝ) ≤ Y) (hη : η ≤ 1 / 2)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : LambertDigits.Additive.Model.TameParameters.x0 C Y < ell Y)
    (hell : (ell Y : ℝ) ≤ Y) {a : ℕ} (ha : a ∈ words Y η) :
    (∑ n ∈ probe Y, totalWeight Y n * outerWordTest d r (coverIndex a n)
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)) ≤
      outsideErrorHalf C Y := by
  have hY0 : 0 < Y := by linarith
  have hD0 : (0 : ℝ) < D Y := by exact_mod_cast D_pos Y
  have hN0 := N_pos hY0
  have hfin := weighted_outerWord_le d r (probe Y)
    (L := LambertDigits.Additive.Model.TameParameters.LPrime C Y)
    (outsideSources (omegaMajorant C) ⌊12 * Y⌋₊ (LambertDigits.Additive.Model.TameParameters.x0 C Y))
    (dilations_pos ha) hmargin (totalWeight Y) (by positivity : 0 ≤ 2 / N Y)
    (fun n hn => by rw [total_weight_eq_point_mass]; exact point_mass_nonneg _ _ _)
    (fun n hn => by rw [total_weight_eq_point_mass]; exact point_mass_le_two_div (Q_pos Y) hN) ?_
  · have htail := outside_sources_card_le (omegaMajorant_additive C) C hC1
      (fun p v hp hv => (omegaMajorant_prime_power C p v hp).le)
      ⌊12 * Y⌋₊ (LambertDigits.Additive.Model.TameParameters.x0 C Y)
      (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2)
    norm_num only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at htail
    change ((outsideSources (omegaMajorant C) ⌊12 * Y⌋₊
      (LambertDigits.Additive.Model.TameParameters.x0 C Y)).card : ℝ) ≤
      (3 / 2 : ℝ) ^ (-((LambertDigits.Additive.Model.TameParameters.x0 C Y : ℝ) / C)) * (⌊12 * Y⌋₊ : ℝ) *
        Real.exp ((1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2)) at htail
    have haD : (a : ℝ) ≤ D Y := by exact_mod_cast dilations_le ha
    have hfactor : (a : ℝ) * (2 / N Y) ≤ 2 / Y := by
      calc
        _ ≤ (D Y : ℝ) * (2 / N Y) := mul_le_mul_of_nonneg_right haD (by positivity)
        _ = _ := by unfold N; field_simp
    have hUfactor : (2 / Y) * (⌊12 * Y⌋₊ : ℝ) ≤ 24 := by
      have hh := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ 12 * Y))
        (by positivity : 0 ≤ 2 / Y)
      have heq : (2 / Y) * (12 * Y) = 24 := by field_simp; norm_num
      exact hh.trans_eq heq
    have hh := hfin.trans (mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _))
    have ht := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2 / Y)
    have hu := mul_le_mul_of_nonneg_right hUfactor
      (show 0 ≤ (3 / 2 : ℝ) ^ (-((LambertDigits.Additive.Model.TameParameters.x0 C Y : ℝ) / C)) *
        Real.exp ((1 / 2 : ℝ) * primeReciprocal (12 * Y) + momentError (3 / 2)) by positivity)
    unfold outsideErrorHalf
    nlinarith
  · intro n hn x hx ho
    have hm : n₀ ≤ coverIndex a n := by
      exact_mod_cast hn₀.trans (probe_start_lower (by linarith : 0 ≤ Y) ha hn).le
    have hL0 : 1 ≤ LambertDigits.Additive.Model.TameParameters.LPrime C Y := by
      unfold LambertDigits.Additive.Model.TameParameters.LPrime
      omega
    have hahalf : a ∈ words Y (1 / 2) := by
      refine mem_filter.mpr ⟨(mem_filter.mp ha).1, ?_⟩
      have hnear := dilations_restricted ha
      have hηD := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (D Y))
      nlinarith
    have hU := LambertDigits.Poisson.Hits.minus_outside_index_le_twelve_y (by linarith : 1 ≤ Y) hell hahalf hn
    exact outerHit_source d r C n₀ _ _ _ _ _ _ hC hhalf hm hL0 hx le_rfl hU ho

/-- The original near-word interface is preserved. -/
theorem outerWord_le_error (r C n₀ : ℕ)
    (hC : (d.initialExponent : ℝ) + d.C ≤ C) (hC1 : 1 ≤ C)
    (hhalf : ∀ q : ℕ, n₀ ≤ q → 2 * d.exponent q ≤ q)
    {Y η : ℝ} (hY : 3 ≤ Y) (hn₀ : (n₀ : ℝ) ≤ Y) (hη : η ≤ 1 / 4)
    (hN : 4 * (Q Y : ℝ) ≤ N Y) (hmargin : LambertDigits.Additive.Model.TameParameters.x0 C Y < ell Y)
    (hell : (ell Y : ℝ) ≤ Y) {a : ℕ} (ha : a ∈ words Y η) :
    (∑ n ∈ probe Y, totalWeight Y n * outerWordTest d r (coverIndex a n)
      (LambertDigits.Additive.Model.TameParameters.LPrime C Y) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)) ≤
      outsideErrorHalf C Y :=
  outer_word_le_error_half d r C n₀ hC hC1 hhalf hY hn₀ (by linarith) hN hmargin hell ha

theorem outer_mean_eventually_le_error_half (r C : ℕ)
    (hC : (d.initialExponent : ℝ) + d.C ≤ C) (hC1 : 1 ≤ C)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∀ᶠ Y : ℝ in atTop, outerMean d r C Y η ≤ outsideErrorHalf C Y := by
  obtain ⟨n₀, hhalf⟩ := d.eventually_twice_exponent_le C
    (by linarith [Nat.cast_nonneg (α := ℝ) d.initialExponent])
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (n₀ : ℝ),
    eventually_four_Q_le_N, LambertDigits.Additive.Model.TameParameters.eventually_x0_lt_ell C,
    ell_div_Y_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with Y hY hn₀ hN hmargin hell
  have hellY : (ell Y : ℝ) ≤ Y := (div_le_one (by linarith : 0 < Y)).mp hell
  have hM : (0 : ℝ) < M Y η := by exact_mod_cast M_pos Y hη0 (by linarith : η ≤ 1)
  rw [outerMean_eq_words]
  apply (div_le_iff₀ hM).mpr
  exact (sum_le_sum (fun a ha => outer_word_le_error_half d r C n₀ hC hC1 hhalf hY hn₀ hη1
    hN hmargin hellY ha)).trans_eq (by simp [M, mul_comm])

theorem outerMean_eventually_le_error (r C : ℕ)
    (hC : (d.initialExponent : ℝ) + d.C ≤ C) (hC1 : 1 ≤ C)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    ∀ᶠ Y : ℝ in atTop, outerMean d r C Y η ≤ outsideErrorHalf C Y :=
  outer_mean_eventually_le_error_half d r C hC hC1 η hη0 (by linarith)

theorem outer_mean_tendsto_half (r C : ℕ)
    (hC : (d.initialExponent : ℝ) + d.C ≤ C) (hC1 : 1 ≤ C)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    Tendsto (fun Y => outerMean d r C Y η) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall (outerMean_nonneg d r C · η))
    (outer_mean_eventually_le_error_half d r C hC hC1 η hη0 hη1) (outside_error_half_tendsto C hC1)

theorem outerMean_tendsto (r C : ℕ)
    (hC : (d.initialExponent : ℝ) + d.C ≤ C) (hC1 : 1 ≤ C)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) :
    Tendsto (fun Y => outerMean d r C Y η) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall (outerMean_nonneg d r C · η))
    (outerMean_eventually_le_error d r C hC hC1 η hη0 hη1) (outside_error_half_tendsto C hC1)

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveEmptyField
