import LambertDigits.Rates.ArithmeticVarianceCenter
import LambertDigits.Rates.ArithmeticVarianceBoundary
import LambertDigits.Rates.ArithmeticIndexBounds
import LambertDigits.Normality.Divergence.Exponential.PaperMembershipLoss

/-! The quantitative membership loss for the actual optimized source. -/
namespace LambertDigits.Rates.Pisot.Arithmetic
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Exponential
open LambertDigits.Rates.Arithmetic
open APMoments LambertDigits.Resonance.Geometry.Converse.APVariance PaperVariance
open scoped Classical Topology
noncomputable section
variable {a : ℕ}

/-- The actual common-center membership loss. -/
theorem paperMembershipBad_mass_eventually (d : MStarDataDiv a)
    :
    ∃ C:ℝ, 0≤C ∧ ∀ᶠ Y in atTop, ∀s t:ℕ, t≤N d Y →
      ∀L:ℕ, 0<L → ∀hN:2*Q d Y≤N d Y,
      (apSample (N d Y) (Q d Y) s (Q_pos d Y) hN).expectation (fun n =>
        if paperMembershipBad d (D d Y) (activePrimeWindow d.P₀ (w d Y) (z d Y)) (vbar d Y) L (n+t)
        then 1 else 0) ≤ 2/(D d Y:ℝ)+(10*nu d Y+C)/(L:ℝ)^2 := by
  obtain ⟨C,hC,hmean⟩ := sigma_le_eventually d
  refine ⟨2*C+26,by linarith,?_⟩
  filter_upwards [hmean,varianceCut_size_eventually d,
    (varianceBoundary_tendsto_zero d).eventually_le_const (by norm_num : (0:ℝ)<1),
    repeatedMoment_le_two_div_eventually d] with Y hs hsize hbd hrep
  intro s t ht L hL hN
  have hX : ∀n∈apClass (N d Y) (Q d Y) s,n+t≤3*N d Y := by
    intro n hn
    have hh := (mem_Ioc.mp ((mem_filter.mp hn).1)).2
    omega
  have hm := ap_membership_bad_le d (activePrimeWindow d.P₀ (w d Y) (z d Y))
    (Q_pos d Y) hN (D_pos d Y) (Q_prime_support d Y) s t L hL
    (fun n hn => (hX n hn).trans_lt hsize) hX
  apply hm.trans
  apply add_le_add hrep
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hc : ((variancePrimes d Y).card:ℝ)≤varianceCut d Y := by exact_mod_cast variancePrimes_card_le d Y
  have hvar : 24*(Q d Y:ℝ)*((variancePrimes d Y).card:ℝ)^2/N d Y≤varianceBoundary d Y := by
    unfold varianceBoundary
    gcongr
  change 2*sigma d Y+24*(Q d Y:ℝ)*((variancePrimes d Y).card:ℝ)^2/N d Y+25≤_
  linarith

end
end LambertDigits.Rates.Pisot.Arithmetic

#print axioms LambertDigits.Rates.Pisot.Arithmetic.paperMembershipBad_mass_eventually
