import LambertDigits.Foundations.Entropy.FrameworkParameter
import LambertDigits.Foundations.Canonical.Facades.Foundations_Entropy.PreparationKernel

/-!
# Localization of mean entropy to the original scale

The proportion of dilations near D is obtained from the existing count,
valid for every D. The conclusion below uses the sum of the nonnegative
deficits; no scale-dependent choice or inadmissible interchange of limits
is needed.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace LambertDigits.Foundations.Entropy

/-- A lower bound on a positive proportion of nonnegative deficits is
bounded by three times the full average divided by θ. -/
theorem deficit_localization {D : ℕ} (hD : 0 < D) {θ : ℝ}
    (hθ : 0 < θ) (hθmax : θ ≤ 1 / 6) (E : ℕ → ℝ)
    (hE : ∀ d ∈ dilations D, 0 ≤ E d) (v : ℝ)
    (hlocal : ∀ d ∈ Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D, v ≤ E d) :
    v ≤ 3 * ((∑ d ∈ dilations D, E d) / ((dilations D).card : ℝ)) / θ := by
  have hD1 : 1 ≤ D := hD
  have hθhalf : θ ≤ 1 / 2 := by linarith
  have hsubset := LambertDigits.Averages.octave_near_right_subset hD1 hθ hθhalf
  have hcard := LambertDigits.Averages.octave_near_right_card_ge hD1 hθ hθhalf
  have hM : (0 : ℝ) < (dilations D).card := by
    exact_mod_cast dilations_card_pos hD
  have hMDnat : (dilations D).card ≤ D := by
    rw [dilations_card]
    exact Nat.sub_le _ _
  have hMD : ((dilations D).card : ℝ) ≤ D := by exact_mod_cast hMDnat
  have hsum : 0 ≤ ∑ d ∈ dilations D, E d := Finset.sum_nonneg hE
  by_cases hv : v ≤ 0
  · exact hv.trans (by positivity)
  · have hv0 : 0 ≤ v := le_of_lt (lt_of_not_ge hv)
    have hnear : θ * ((dilations D).card : ℝ) / 3 ≤
        ((Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D).card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hMD hθ.le
      nlinarith
    have htotal : (θ * ((dilations D).card : ℝ) / 3) * v ≤
        ∑ d ∈ dilations D, E d := by
      calc
        _ ≤ ((Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D).card : ℝ) * v :=
          mul_le_mul_of_nonneg_right hnear hv0
        _ = ∑ _d ∈ Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D, v := by simp
        _ ≤ ∑ d ∈ Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D, E d :=
          Finset.sum_le_sum hlocal
        _ ≤ ∑ d ∈ dilations D, E d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun d hd _ => hE d hd)
    have hnorm : θ * v / 3 ≤
        (∑ d ∈ dilations D, E d) / ((dilations D).card : ℝ) := by
      apply (le_div_iff₀ hM).mpr
      nlinarith
    apply (le_div_iff₀ hθ).mpr
    nlinarith

/-- The lower bound used in the last paragraph of Proposition,
with the sufficient comparison constant fourteen instead of three.
`b` is the per-letter alphabet capacity, `H d` a normalized long-word
entropy at N/d, and `A` its counterpart at Y.
-/
theorem long_entropy_localize {D : ℕ} (hD : 0 < D) {θ : ℝ}
    (hθ : 0 < θ) (hθmax : θ ≤ 1 / 6) (b c A : ℝ) (H : ℕ → ℝ)
    (hcap : ∀ d ∈ dilations D, H d ≤ b)
    (hclose : ∀ d ∈ Icc ⌈(D : ℝ) / (1 + θ)⌉₊ D,
      H d ≤ A + 14 * θ * b + c) :
    (1 - 14 * θ) * b -
      3 * ((∑ d ∈ dilations D, (b - H d)) / ((dilations D).card : ℝ)) / θ - c ≤ A := by
  have h := deficit_localization hD hθ hθmax (fun d => b - H d)
    (fun d hd => sub_nonneg.mpr (hcap d hd)) ((1 - 14 * θ) * b - c - A)
    (fun d hd => by have hh := hclose d hd; nlinarith)
  linarith

#print axioms deficit_localization
#print axioms long_entropy_localize

end LambertDigits.Foundations.Entropy
