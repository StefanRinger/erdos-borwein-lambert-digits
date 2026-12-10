import LambertDigits.Rates.ArithmeticWindow
import LambertDigits.Normality.Divergence.Exponential.PaperVariance

/-! Actual optimized variance cutoff and AP boundary, adapted from the existing finite proof. -/
namespace LambertDigits.Rates.Arithmetic

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open APMoments PaperVariance LambertDigits.Resonance.Geometry.Converse.APVariance
open scoped Classical Topology
noncomputable section
variable {a : ℕ} (d : MStarDataDiv a)

/-- The literal cube-root prime cutoff. -/
def varianceCut (Y : ℕ) : ℕ := ⌊(N d Y : ℝ) ^ (1 / 3 : ℝ)⌋₊

/-- Actual omitted active primes below the cutoff. -/
def variancePrimes (Y : ℕ) : Finset ℕ :=
  truncatedOutsidePrimes d (D d Y)
    (activePrimeWindow d.P₀ (w d Y) (z d Y)) (varianceCut d Y)

/-- One center fixed before residues and offsets. -/
def sigma (Y : ℕ) : ℝ := reciprocalMean (variancePrimes d Y)

/-- Rounding the common center to an integer. -/
def vbar (Y : ℕ) : ℤ := roundedCenter (sigma d Y)

/-- The actual cutoff tends to infinity. -/
theorem varianceCut_tendsto : Tendsto (varianceCut d) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp (N_tendsto d))

/-- At most three prime factors lie beyond the cutoff. -/
theorem varianceCut_size_eventually :
    ∀ᶠ Y in atTop, 3 * N d Y < (varianceCut d Y + 1) ^ 4 := by
  filter_upwards [(varianceCut_tendsto d).eventually_ge_atTop 3] with Y hC
  have hr : ((N d Y : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = N d Y := by
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hf : (N d Y : ℝ) ^ (1 / 3 : ℝ) < (varianceCut d Y : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hcub := pow_lt_pow_left₀ hf (rpow_nonneg (Nat.cast_nonneg _) _)
    (by decide : (3 : ℕ) ≠ 0)
  rw [hr] at hcub
  have hcubNat : N d Y < (varianceCut d Y + 1) ^ 3 := by exact_mod_cast hcub
  calc
    3 * N d Y < 3 * (varianceCut d Y + 1) ^ 3 :=
      Nat.mul_lt_mul_of_pos_left hcubNat (by decide)
    _ ≤ (varianceCut d Y + 1) * (varianceCut d Y + 1) ^ 3 :=
      Nat.mul_le_mul_right _ (show 3 ≤ varianceCut d Y + 1 by omega)
    _ = (varianceCut d Y + 1) ^ 4 := by ring

/-- The actual cutoff is below the sample size. -/
theorem varianceCut_le_N_eventually :
    ∀ᶠ Y in atTop, varianceCut d Y ≤ N d Y := by
  filter_upwards [(N_tendsto d).eventually_ge_atTop 1] with Y hN
  have hr : (N d Y : ℝ) ^ (1 / 3 : ℝ) ≤ N d Y := by
    calc
      _ ≤ (N d Y : ℝ) ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le hN (by norm_num)
      _ = _ := rpow_one _
  have hh := (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) (1 / 3))).trans hr
  exact_mod_cast hh

/-- The finite omitted set has the literal size bound. -/
theorem variancePrimes_card_le (Y : ℕ) :
    (variancePrimes d Y).card ≤ varianceCut d Y := by
  have hsub : variancePrimes d Y ⊆ Ioc 0 (varianceCut d Y) := by
    intro p hp
    obtain ⟨hprime, _hD, hC, _⟩ :=
      (mem_truncatedOutsidePrimes d (D d Y)
        (activePrimeWindow d.P₀ (w d Y) (z d Y)) (varianceCut d Y) p).mp hp
    exact mem_Ioc.mpr ⟨hprime.pos, hC⟩
  simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub

/-- The actual AP pair-counting boundary error. -/
def varianceBoundary (Y : ℕ) : ℝ :=
  24 * (Q d Y : ℝ) * (varianceCut d Y : ℝ) ^ 2 / N d Y

/-- The pair-counting boundary vanishes without
an active-density hypothesis. -/
theorem varianceBoundary_tendsto_zero : Tendsto (varianceBoundary d) atTop (𝓝 0) := by
  have hlim := ((tendsto_rpow_neg_atTop
    (by norm_num : (0 : ℝ) < 5 / 24)).comp (N_tendsto d)).const_mul 24
  simp only [mul_zero, Function.comp_def] at hlim
  apply squeeze_zero' (Eventually.of_forall fun Y => by
    unfold varianceBoundary; positivity) _ hlim
  filter_upwards [Q_le_N_rpow_eventually d (ε := 1 / 8) (by norm_num),
    (N_tendsto d).eventually_gt_atTop 0] with Y hQ hN
  have hC : (varianceCut d Y : ℝ) ≤ (N d Y : ℝ) ^ (1 / 3 : ℝ) :=
    Nat.floor_le (by positivity)
  unfold varianceBoundary
  calc
    _ ≤ 24 * (N d Y : ℝ) ^ (1 / 8 : ℝ) *
        ((N d Y : ℝ) ^ (1 / 3 : ℝ)) ^ 2 / N d Y := by gcongr
    _ = 24 * (N d Y : ℝ) ^ (-(5 / 24 : ℝ)) := by
      rw [← rpow_natCast, ← rpow_mul hN.le]
      have he : (N d Y : ℝ) ^ (1 / 8 : ℝ) *
          (N d Y : ℝ) ^ ((1 / 3 : ℝ) * (2 : ℝ)) / N d Y =
          (N d Y : ℝ) ^ (-(5 / 24 : ℝ)) := by
        calc
          _ = (N d Y : ℝ) ^ ((1 / 8 : ℝ) + (1 / 3 : ℝ) * 2) /
              (N d Y : ℝ) ^ (1 : ℝ) := by rw [rpow_add hN, rpow_one]
          _ = (N d Y : ℝ) ^ ((1 / 8 : ℝ) + (1 / 3 : ℝ) * 2 - 1) :=
            (rpow_sub hN _ _).symm
          _ = _ := by congr 1; norm_num
      calc
        _ = 24 * ((N d Y : ℝ) ^ (1 / 8 : ℝ) *
            (N d Y : ℝ) ^ ((1 / 3 : ℝ) * (2 : ℝ)) / N d Y) := by ring
        _ = _ := by rw [he]

#check varianceCut_tendsto
#print axioms varianceCut_tendsto
#check varianceCut_size_eventually
#print axioms varianceCut_size_eventually
#check varianceCut_le_N_eventually
#print axioms varianceCut_le_N_eventually
#check variancePrimes_card_le
#print axioms variancePrimes_card_le
#check varianceBoundary_tendsto_zero
#print axioms varianceBoundary_tendsto_zero

end
end LambertDigits.Rates.Arithmetic
