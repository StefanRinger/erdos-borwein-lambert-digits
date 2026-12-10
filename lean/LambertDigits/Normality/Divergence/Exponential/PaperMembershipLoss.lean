import LambertDigits.Normality.Divergence.Exponential.VarianceBoundary
import LambertDigits.Normality.Divergence.Exponential.Members

/-!
# The actual arithmetic membership loss

This closes the arithmetic input using exactly `paperMembershipBad`:
a repeated prime above D, or the actual outside count far from one
fixed integer vbar. The estimate is uniform in every AP residue and
every physical offset in the full paper read window.
-/
namespace LambertDigits.Normality.Divergence.Exponential.PaperVariance

open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open APMoments LambertDigits.Resonance.Geometry.Converse.APVariance LambertDigits.Resonance.Geometry.Converse.RemainderEntropy
open scoped Classical Topology
noncomputable section
variable {a : ℕ}

/-- Paper: lem:var (Lemma F.2) and lem:Q (Lemma F.9), the actual common-center membership loss. -/
theorem large_square_indicator_le_excess (d : MStarDataDiv a) (D : ℕ)
    (P : Finset ℕ) {n : ℕ} (hn : 0<n) :
    (if ∃p:ℕ, p.Prime ∧ D<p ∧ p^2∣n then (1:ℝ) else 0) ≤
      excessWeight (paperRestRecord d D P n).repeatedLarge := by
  split_ifs with h
  · obtain ⟨p,hp,hD,hpow⟩ := h
    have hv : 2≤n.factorization p := (hp.pow_dvd_iff_le_factorization hn.ne').mp hpow
    have hpL : p∈paperLargePrimes D n := mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr (by omega),hD⟩
    rw [RecordEntropy.excessWeight_paperRestRecord]
    exact_mod_cast (show 1≤∑q∈paperLargePrimes D n, (n.factorization q-1) from
      (show 1≤n.factorization p-1 by omega).trans (single_le_sum (f := fun q => n.factorization q - 1) (fun _ _ => Nat.zero_le _) hpL))
  · positivity

/-- Paper: lem:var (Lemma F.2) and lem:Q (Lemma F.9), the actual common-center membership loss. -/
theorem ap_large_square_mass_le {N Q D X : ℕ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hQ : 0<Q) (hN : 2*Q≤N) (hD : 0<D)
    (hmod : ∀p∈Q.factorization.support,p≤D) (s t : ℕ)
    (hX : ∀n∈apClass N Q s,n+t≤X) :
    (apSample N Q s hQ hN).expectation (fun n =>
      if ∃p:ℕ,p.Prime ∧ D<p ∧ p^2∣n+t then 1 else 0) ≤
      repeatedMomentBound N Q D X := by
  apply le_trans _ (ap_paperRepeated_expectation_le_uniform d hQ hN hD hmod s t P hX)
  apply sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left _ ((apSample N Q s hQ hN).w_nonneg n hn)
  have hn0 : 0<n+t := by
    have hh := (mem_Ioc.mp ((mem_filter.mp hn).1)).1
    omega
  exact large_square_indicator_le_excess d D P hn0

/-- Paper: lem:var (Lemma F.2) and lem:Q (Lemma F.9), the actual common-center membership loss. -/
theorem int_deviation_iff_real (v L : ℕ) (b : ℤ) :
    (L:ℤ)< |(v:ℤ)-b| ↔ (L:ℝ)< |(v:ℝ)-(b:ℝ)| := by
  exact_mod_cast (Iff.rfl : (L:ℤ)< |(v:ℤ)-b| ↔ (L:ℤ)< |(v:ℤ)-b|)

/-- Paper: lem:var (Lemma F.2) and lem:Q (Lemma F.9), the actual common-center membership loss. -/
theorem ap_membership_bad_le {N Q D C : ℕ} (d : MStarDataDiv a)
    (P : Finset ℕ) (hQ : 0<Q) (hN : 2*Q≤N) (hD : 0<D)
    (hmod : ∀p∈Q.factorization.support,p≤D) (s t L : ℕ) (hL : 0<L)
    (hsize : ∀n∈apClass N Q s,n+t<(C+1)^4)
    (hX : ∀n∈apClass N Q s,n+t≤3*N) :
    (apSample N Q s hQ hN).expectation (fun n =>
      if paperMembershipBad d D P (roundedCenter (outsideMean d D P C)) L (n+t) then 1 else 0) ≤
      repeatedMomentBound N Q D (3*N) +
        (2*outsideMean d D P C + 24*(Q:ℝ)*(truncatedOutsidePrimes d D P C).card^2/N+25)/(L:ℝ)^2 := by
  let S := apSample N Q s hQ hN
  let rep (n:ℕ) : Prop := ∃p:ℕ,p.Prime ∧ D<p ∧ p^2∣n+t
  let dev (n:ℕ) : Prop := (L:ℝ)< |((paperOutsideActivePrimes d D P (n+t)).card:ℝ)-
    (roundedCenter (outsideMean d D P C):ℝ)|
  have hbad (n:ℕ) : paperMembershipBad d D P (roundedCenter (outsideMean d D P C)) L (n+t) ↔ rep n ∨ dev n := by
    dsimp [paperMembershipBad,rep,dev,paperRestRecord]
    rw [int_deviation_iff_real]
  have hpoint (n:ℕ) : (if paperMembershipBad d D P (roundedCenter (outsideMean d D P C)) L (n+t) then (1:ℝ) else 0) ≤
      (if rep n then 1 else 0)+(if dev n then 1 else 0) := by
    by_cases hr:rep n <;> by_cases hd:dev n <;> simp [hbad,hr,hd]
  have he := sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (hpoint n) (S.w_nonneg n hn))
  change S.expectation _ ≤ S.expectation _ at he
  have hadd : S.expectation (fun n => (if rep n then (1:ℝ) else 0)+(if dev n then 1 else 0)) =
      S.expectation (fun n => if rep n then 1 else 0)+S.expectation (fun n => if dev n then 1 else 0) := by
    simp only [Sample.expectation,mul_add,sum_add_distrib]
  rw [hadd] at he
  apply he.trans
  apply add_le_add
  · exact ap_large_square_mass_le d P hQ hN hD hmod s t hX
  · have ht := real_centered_tail_le S
      (fun n => ((paperOutsideActivePrimes d D P (n+t)).card:ℝ))
      (roundedCenter (outsideMean d D P C):ℝ) (by exact_mod_cast hL : (0:ℝ)<L)
    apply ht.trans
    exact div_le_div_of_nonneg_right
      (ap_actual_outside_centered_secondMoment_le d P hQ hN hmod s t hsize) (sq_nonneg _)

end
end LambertDigits.Normality.Divergence.Exponential.PaperVariance

namespace LambertDigits.Normality.Divergence.Exponential.ActiveParameters
open Finset Filter Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open APMoments LambertDigits.Resonance.Geometry.Converse.APVariance PaperVariance
open scoped Classical Topology
noncomputable section
variable {a : ℕ}

/-- Paper: lem:var (Lemma F.2) and lem:Q (Lemma F.9), the actual common-center membership loss. -/
theorem paperMembershipBad_mass_eventually (d : MStarDataDiv a)
    {B:ℕ} (hB:2≤B) :
    ∃ C:ℝ, 0≤C ∧ ∀ᶠ Y in atTop, ∀s t:ℕ, t≤T d B Y →
      ∀L:ℕ, 0<L → ∀hN:2*Q d Y≤N d Y,
      (apSample (N d Y) (Q d Y) s (Q_pos d Y) hN).expectation (fun n =>
        if paperMembershipBad d (D d Y) (activePrimeWindow d.P₀ (w d Y) (z d Y)) (vbar d Y) L (n+t)
        then 1 else 0) ≤ 2/(D d Y:ℝ)+(10*nu d Y+C)/(L:ℝ)^2 := by
  obtain ⟨C,hC,hmean⟩ := sigma_le_eventually d
  refine ⟨2*C+26,by linarith,?_⟩
  filter_upwards [hmean,varianceCut_size_eventually d,T_le_N_eventually d hB,
    (varianceBoundary_tendsto_zero d).eventually_le_const (by norm_num : (0:ℝ)<1),
    repeatedMoment_le_two_div_eventually d] with Y hs hsize hT hbd hrep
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
end LambertDigits.Normality.Divergence.Exponential.ActiveParameters

#check LambertDigits.Normality.Divergence.Exponential.PaperVariance.large_square_indicator_le_excess
#print axioms LambertDigits.Normality.Divergence.Exponential.PaperVariance.large_square_indicator_le_excess

#check LambertDigits.Normality.Divergence.Exponential.PaperVariance.ap_large_square_mass_le
#print axioms LambertDigits.Normality.Divergence.Exponential.PaperVariance.ap_large_square_mass_le

#check LambertDigits.Normality.Divergence.Exponential.PaperVariance.int_deviation_iff_real
#print axioms LambertDigits.Normality.Divergence.Exponential.PaperVariance.int_deviation_iff_real

#check LambertDigits.Normality.Divergence.Exponential.PaperVariance.ap_membership_bad_le
#print axioms LambertDigits.Normality.Divergence.Exponential.PaperVariance.ap_membership_bad_le

#check LambertDigits.Normality.Divergence.Exponential.ActiveParameters.paperMembershipBad_mass_eventually
#print axioms LambertDigits.Normality.Divergence.Exponential.ActiveParameters.paperMembershipBad_mass_eventually
