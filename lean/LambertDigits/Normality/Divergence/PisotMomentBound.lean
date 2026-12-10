import LambertDigits.Normality.Divergence.PisotSourceMoment
import LambertDigits.Normality.Divergence.PisotSeries
import LambertDigits.Pisot.Transfer.MultiplicativeTruncationMatrix

/-! Actual common-cut matrix moments with the active mass and the fixed
fractional exponent from the divergence class. -/
noncomputable section
open Finset Filter LambertDigits.Pisot.Transfer
open scoped Classical Topology
namespace LambertDigits.Normality.Divergence

/-- Paper: lem:truncation (Lemma A.12), the actual arithmetic moment
majorant on a dilated source interval. -/
def activePisotMoment {a : ℕ} (d : MStarDataDiv a) (C : ℝ) (N D : ℕ) : ℝ :=
  C * (D : ℝ) * Real.exp (d.activeScale (4 * (N : ℝ)) / 2)

/-- Paper: lem:truncation (Lemma A.12), a common bilateral matrix cut
on the actual arithmetic sample. Both source and pointwise coefficient
moments are proved for the divergence class, with its prescribed η₀.
The remaining hypotheses are only the displayed finite sample geometry
and expanding/stable spectral data. -/
theorem exists_pisotCommonTruncation_momentBound
    {a : ℕ} (d : MStarDataDiv a) {u : ℕ → ℤ}
    (hu : ∀ n : ℕ, 0 < n → u n = d.coeff n)
    {q : ℕ} (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ))
    {β B ρ : ℝ} (hβ : 1 < β) (hB : 0 ≤ B) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {v : Fin q → ℝ} (hv : E v = β • v) (w : Fin q → ℝ)
    (hdecay : ∀ j, ‖(E ^ j) w‖ ≤ B * ρ ^ j) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (S : LambertDigits.Averages.Sample ℕ) (N Q D e ell k H : ℕ),
      S.s = LambertDigits.Arithmetic.Model.sample (N : ℝ) →
      S.w = LambertDigits.Arithmetic.Model.pointMass (N : ℝ) Q →
      0 < N → 0 < Q → 0 < e → e ≤ D →
      4 * (Q : ℝ) ≤ N →
      (∀ n ∈ S.s, LambertDigits.Arithmetic.Model.coverIndex e n ≤ N) →
      k ≤ ell → 2 * ell ≤ N →
      (∑ n ∈ S.s, S.w n *
        ‖(E ^ k) (bilateralTruncationError β u v (fun j => (E ^ j) w)
          (LambertDigits.Arithmetic.Model.coverIndex e n) (ell + H) H)‖ ^ d.tailExponent) ≤
        ‖v‖ ^ d.tailExponent *
          (activePisotMoment d C₁ N D * ((β ^ d.tailExponent)⁻¹) ^ (H + 1) /
              (1 - (β ^ d.tailExponent)⁻¹) +
            (2 * C₂ * (β ^ d.tailExponent)⁻¹) *
              natTail (fun j : ℕ => ((j : ℝ) + 1) *
                (Real.sqrt ((β ^ d.tailExponent)⁻¹)) ^ j) N) +
        activePisotMoment d C₁ N D * B ^ d.tailExponent *
          ((ρ ^ d.tailExponent) ^ (H + 1) / (1 - ρ ^ d.tailExponent)) := by
  obtain ⟨C₁, hC₁, hsource⟩ := pisotActiveSourceMomentBound d hu
  obtain ⟨C₂, hC₂, hpoint⟩ := activeMomentPointwiseBound d hu
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro S N Q D e ell k H hset hweight hN hQ he heD hQN hm hk hell
  let A := activePisotMoment d C₁ N D
  have hA : 0 ≤ A := by dsimp [A, activePisotMoment]; positivity
  have hplus (j : ℕ) (hj : j < N) :
      (∑ n ∈ S.s, S.w n *
        |(u (LambertDigits.Arithmetic.Model.coverIndex e n + j + 1) : ℝ)| ^ d.tailExponent) ≤ A := by
    have hjR : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hj
    have hh := hsource hN hQ he heD hQN
      (j := ((j + 1 : ℕ) : ℤ)) (by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (j + 1))]
        exact hjR)
    change _ ≤ A at hh
    rw [hset, hweight]
    convert hh using 1
    apply sum_congr rfl
    intro n _
    congr 3
    have heq : (LambertDigits.Arithmetic.Model.coverIndex e n : ℤ) + ((j + 1 : ℕ) : ℤ) =
        ((LambertDigits.Arithmetic.Model.coverIndex e n + j + 1 : ℕ) : ℤ) := by omega
    rw [heq, zeroExtendedCoefficient_nat _ (by omega)]
  have hminus (j : ℕ) (hj : j < N) :
      (∑ n ∈ S.s, S.w n *
        |zeroExtendedCoefficient (fun m => (u m : ℝ))
          ((LambertDigits.Arithmetic.Model.coverIndex e n : ℤ) - j)| ^ d.tailExponent) ≤ A := by
    have hjR : (j : ℝ) ≤ N := by exact_mod_cast hj.le
    have hh := hsource hN hQ he heD hQN (j := -(j : ℤ)) (by simpa using hjR)
    rw [hset, hweight]
    simpa only [A, activePisotMoment, sub_eq_add_neg] using hh
  have hh := equiv_commonTruncation_fractional_moment_le S E hβ
    d.tailExponent_pos d.tailExponent_le_one hC₂.le hA hB hρ0 hρ1 hv w u
    (hasSum_betaSeries_divergent hβ ⟨d, hu⟩)
    (e := 1) (fun n hn => by simpa only [pow_one] using hpoint n hn)
    (LambertDigits.Arithmetic.Model.coverIndex e) hm hplus hminus hdecay hk hell H
  simpa only [pow_one, A] using hh

#print axioms exists_pisotCommonTruncation_momentBound
end LambertDigits.Normality.Divergence
