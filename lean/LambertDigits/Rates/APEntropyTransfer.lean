import LambertDigits.Rates.OrbitEntropy
import LambertDigits.Rates.CeilingPositions
import LambertDigits.Normality.Divergence.Exponential.EntropyConnection

/-!
# Actual AP entropy to the genuine dyadic digit words

The signed tail, residue mixture, and ceiling maps are used literally.
The two finite alphabet flags and the exact boundary terms remain visible.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Averages
open scoped Classical
namespace LambertDigits.Rates
open LambertDigits.Digits.Foundation.EntropyTransfer

/-- The ceiling marginal and the true real-scale word sample differ only
by their explicit position boundary. Entropies here are in bits. -/
theorem ceiling_orbit_entropy_comparison {B N d : ℕ} (hB : 0 < B)
    (hd : 0 < d) (hN : 2 ≤ N) (hNd : 2 ≤ (N : ℝ) / d) (ell : ℕ) (x : ℝ) :
    |LambertDigits.Digits.Foundation.EntropyTransfer.ceilingDyadicEntropy (orbitWord hB ell x) d N / log 2 -
      empiricalNamesEntropy (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) ell ((N : ℝ) / d)| ≤
      1 + (2 * (d : ℝ) / N) * ((ell : ℝ) * logb 2 B) := by
  letI : Nonempty (Fin (B ^ ell)) := ⟨⟨0, Nat.pow_pos hB⟩⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : 0 < N := by omega
  have hh := samples_entropy_coarse_from_events
    (LambertDigits.Averages.dyadicSample (N : ℝ) (by linarith))
    (LambertDigits.Averages.dyadicSample ((N : ℝ) / d) (by linarith))
    (fun n => orbitWord hB ell x (ceilIndex d n)) (orbitWord hB ell x)
    (fun F => dyadic_ceil_law hd hNr hNd (fun n => F (orbitWord hB ell x n)) true)
  rw [dyadicSample_nat_entropy _ hn, ← empirical_names_entropy_eq_orbit hB ell x (by linarith)] at hh
  simpa only [Fintype.card_fin, word_log_capacity, LambertDigits.Digits.Foundation.EntropyTransfer.ceilingDyadicEntropy,
    LambertDigits.Digits.Foundation.EntropyTransfer.ceilingDyadicLaw, LambertDigits.Digits.Foundation.EntropyTransfer.dyadicEntropy] using hh

/-- Joint actual entropy bounds the average true marginal entropy,
with the sharper `2D/N` ceiling cost. -/
theorem meanDyadicLetterDeficit_le_joint {B ell D Y : ℕ}
    (hB : 2 ≤ B) (hell : 0 < ell) (hD : 0 < D) (hY : 2 ≤ Y) (x : ℝ) :
    meanDyadicLetterDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) B ell D Y ≤
      logb 2 B * jointCeilingWordDeficit (by omega : 0 < B) x ell D (D * Y) +
        1 / (ell : ℝ) + (2 * (D : ℝ) / (D * Y : ℕ)) * logb 2 B := by
  have hNr : 0 < D * Y := Nat.mul_pos hD (by omega)
  have hN2 : 2 ≤ D * Y := by nlinarith
  have hlog := digit_entropy_pos hB
  have hellR : (0 : ℝ) < ell := Nat.cast_pos.mpr hell
  have hlB : 0 < log (B : ℝ) := log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlog2 := log_pos one_lt_two
  have hM : 0 < (dilations D).card := by
    change 0 < (Ioc (D / 2) D).card
    rw [Nat.card_Ioc]
    exact Nat.sub_pos_of_lt (Nat.div_lt_self hD (by norm_num))
  have hMr : (0 : ℝ) < (dilations D).card := Nat.cast_pos.mpr hM
  have hpoint (r : ↥(dilations D)) :
      logb 2 B - empiricalNamesEntropy (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) ell
        ((D : ℝ) * Y / (r.val : ℝ)) / ell ≤
      logb 2 B * ceilingWordDeficit (by omega : 0 < B) x ell r (D * Y) +
        (1 / (ell : ℝ) + (2 * (D : ℝ) / (D * Y : ℕ)) * logb 2 B) := by
    have hr := mem_Ioc.mp r.2
    have hr0 : 0 < r.val := by omega
    have hrr : (0 : ℝ) < r.val := Nat.cast_pos.mpr hr0
    have hrD : (r.val : ℝ) ≤ D := by exact_mod_cast hr.2
    have hVr : (2 : ℝ) ≤ (D * Y : ℕ) / (r.val : ℝ) := by
      apply (le_div_iff₀ hrr).mpr
      push_cast
      have hy : (2 : ℝ) ≤ Y := by exact_mod_cast hY
      nlinarith
    have hc := ceiling_orbit_entropy_comparison (by omega : 0 < B) hr0 hN2 hVr ell x
    have hh := (abs_le.mp hc).2
    have he := div_le_div_of_nonneg_right hh hellR.le
    have hd := div_le_div_of_nonneg_right (show 2 * (r.val : ℝ) ≤ 2 * D by linarith)
      (by positivity : (0 : ℝ) ≤ (D * Y : ℕ))
    have he' : logb 2 B - empiricalNamesEntropy (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) ell
        ((D : ℝ) * Y / (r.val : ℝ)) / ell ≤
      logb 2 B * ceilingWordDeficit (by omega : 0 < B) x ell r (D * Y) +
        1 / (ell : ℝ) + (2 * (r.val : ℝ) / (D * Y : ℕ)) * logb 2 B := by
      have hcEq : logb 2 (B : ℝ) * ceilingWordDeficit (by omega : 0 < B) x ell r (D * Y) =
          logb 2 B - (ceilingDyadicEntropy (orbitWord (by omega : 0 < B) ell x) r (D * Y) / log 2) / ell := by
        unfold ceilingWordDeficit logb
        field_simp
        <;> ring
      have heR : (1 + (2 * (r.val : ℝ) / (D * Y : ℕ)) * ((ell : ℝ) * logb 2 B)) / ell =
          1 / (ell : ℝ) + (2 * (r.val : ℝ) / (D * Y : ℕ)) * logb 2 B := by
        field_simp
      rw [heR, sub_div] at he
      rw [hcEq]
      simp only [Nat.cast_mul] at he ⊢
      linarith
    have hm := mul_le_mul_of_nonneg_right hd hlog.le
    linarith
  have hs := sum_le_sum (fun r (_ : r ∈ (univ : Finset ↥(dilations D))) => hpoint r)
  have hs' := div_le_div_of_nonneg_right hs hMr.le
  have hsum :
      (∑ r : ↥(dilations D), (logb 2 B * ceilingWordDeficit (by omega : 0 < B) x ell r (D * Y) +
        (1 / (ell : ℝ) + (2 * (D : ℝ) / (D * Y : ℕ)) * logb 2 B))) /
          (dilations D).card =
      logb 2 B * ((∑ r ∈ Ioc (D / 2) D,
        ceilingWordDeficit (by omega : 0 < B) x ell r (D * Y)) / (dilations D).card) +
        (1 / (ell : ℝ) + (2 * (D : ℝ) / (D * Y : ℕ)) * logb 2 B) := by
    rw [sum_add_distrib, ← mul_sum, sum_const]
    simp only [card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [show (∑ r : ↥(dilations D), ceilingWordDeficit (by omega : 0 < B) x ell r (D * Y)) =
      ∑ r ∈ Ioc (D / 2) D, ceilingWordDeficit (by omega : 0 < B) x ell r (D * Y) from
        Finset.sum_coe_sort (dilations D) (fun r : ℕ => ceilingWordDeficit (by omega : 0 < B) x ell r (D * Y))]
    field_simp
  rw [hsum] at hs'
  have hj := average_ceiling_deficit_le_joint hB hell hD hNr x
  have hm := mul_le_mul_of_nonneg_left hj hlog.le
  change logb 2 B * ((∑ r ∈ Ioc (D / 2) D,
    ceilingWordDeficit (by omega : 0 < B) x ell r (D * Y)) / (dilations D).card) ≤ _ at hm
  change meanDyadicLetterDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) B ell D Y ≤ _ at hs'
  linarith

/-- The actual uniform AP mixture has no coordinate-dependent boundary loss. -/
theorem jointDeficit_le_APJoint {B ell D N Q : ℕ} (hB : 2 ≤ B)
    (hell : 0 < ell) (hD : 0 < D) (hQ : 0 < Q) (hN : 2 * Q ≤ N) (x : ℝ) :
    jointCeilingWordDeficit (by omega : 0 < B) x ell D N ≤
      averageAPJointCeilingDeficit (by omega : 0 < B) x ell D N Q +
        log 2 / ((ell : ℝ) * log B) + (Q : ℝ) / N := by
  let X := jointCeilingWord (by omega : 0 < B) x ell D
  have hn : 0 < N := by omega
  have h := abs_jointWordLawDeficit_sub_le_finiteTV hB hell hD
    (LambertDigits.Digits.Foundation.EntropyTransfer.dyadicLaw X N) (residueMixtureLaw X N Q)
    (dyadicLaw_nonneg _ _) (residueMixtureLaw_nonneg _ _ _)
    (sum_dyadicLaw X hn) (sum_residueMixtureLaw X hQ hN)
  have hm := residueMixture_jointDeficit_le_average hB hell hD hQ hN x
  have ht := finiteTV_dyadicLaw_residueMixtureLaw_le X hQ hN
  have ha := (abs_le.mp h).2
  change jointCeilingWordDeficit (by omega : 0 < B) x ell D N -
    jointWordLawDeficit B ell D (residueMixtureLaw X N Q) ≤ _ at ha
  linarith

/-- Exact AP-to-mean transfer for the true digit sequence. -/
theorem meanDyadicLetterDeficit_le_APJoint {B ell D Y Q : ℕ}
    (hB : 2 ≤ B) (hell : 0 < ell) (hD : 0 < D) (hY : 2 ≤ Y)
    (hQ : 0 < Q) (hN : 2 * Q ≤ D * Y) (x : ℝ) :
    meanDyadicLetterDeficit (LambertDigits.Digits.Foundation.BinaryObstruction.digitAt B x) B ell D Y ≤
      logb 2 B * averageAPJointCeilingDeficit (by omega : 0 < B) x ell D (D * Y) Q +
        2 / (ell : ℝ) + logb 2 B * ((Q : ℝ) / (D * Y : ℕ) + 2 * (D : ℝ) / (D * Y : ℕ)) := by
  have h1 := meanDyadicLetterDeficit_le_joint hB hell hD hY x
  have h2 := jointDeficit_le_APJoint hB hell hD hQ hN x
  have hm := mul_le_mul_of_nonneg_left h2 (digit_entropy_pos hB).le
  have hc : logb 2 (B : ℝ) * (log 2 / ((ell : ℝ) * log B)) = 1 / (ell : ℝ) := by
    have hB1 : 0 < log (B : ℝ) := log_pos (by exact_mod_cast (show 1 < B by omega))
    unfold logb
    field_simp
  rw [mul_add, mul_add, hc] at hm
  ring_nf at h1 hm ⊢
  linarith

end LambertDigits.Rates

#print axioms LambertDigits.Rates.meanDyadicLetterDeficit_le_APJoint
