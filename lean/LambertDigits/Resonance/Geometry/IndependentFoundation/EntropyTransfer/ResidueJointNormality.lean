import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ResidueMixture
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.JointWordEntropyTransfer

/-!
# Actual residue-class joint entropy to ordinary normality

The input is the uniform average of the actual joint ceiling-word entropies
on the literal arithmetic classes inside `(D(M)M,2D(M)M]`. Concavity gives
high entropy of their actual mixture. The proved `Q/N` TV bound and the
quantitative growing-alphabet transfer give high entropy for the whole
dyad. The moving fixed-short-word theorem then reaches ordinary normality.
No Poisson law or surrogate entropy is inserted in these elementary steps.
-/

open Finset Real Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

/-- The displayed normalized deficit of the average actual AP entropy. -/
def averageAPJointCeilingDeficit {B : ℕ} (hB : 0 < B) (x : ℝ)
    (L D N Q : ℕ) : ℝ :=
  1 - ((∑ a ∈ range Q, apEntropy (jointCeilingWord hB x L D) N Q a)/(Q : ℝ)) /
    (((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B)

theorem jointWord_capacity_pos {B L D : ℕ}
    (hB : 2 ≤ B) (hL : 0 < L) (hD : 1 ≤ D) :
    0 < ((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B := by
  have hc : 0 < (Ioc (D/2) D).card := by
    rw [Nat.card_Ioc]
    exact Nat.sub_pos_of_lt (Nat.div_lt_self hD (by norm_num : 1 < 2))
  exact mul_pos (mul_pos (by exact_mod_cast hc) (by exact_mod_cast hL))
    (Real.log_pos (by exact_mod_cast (show 1 < B by omega)))

theorem log_card_jointWordAlphabet (B L D : ℕ) :
    log (Fintype.card (JointWordAlphabet B L D)) =
      ((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B := by
  simp only [JointWordAlphabet,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,Nat.cast_pow,Real.log_pow]
  ring

theorem residueMixture_jointDeficit_nonneg {B L D N Q : ℕ}
    (hB : 2 ≤ B) (hL : 0 < L) (hD : 1 ≤ D)
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (x : ℝ) :
    0 ≤ jointWordLawDeficit B L D
      (residueMixtureLaw (jointCeilingWord (by omega : 0 < B) x L D) N Q) := by
  have hcap := jointWord_capacity_pos hB hL hD
  have hh := residueMixtureEntropy_le_log_card
    (jointCeilingWord (by omega : 0 < B) x L D) hQ hN
  change residueMixtureEntropy _ N Q ≤ log (Fintype.card (JointWordAlphabet B L D)) at hh
  rw [log_card_jointWordAlphabet] at hh
  unfold jointWordLawDeficit
  change 0 ≤ 1-residueMixtureEntropy _ N Q / _
  have h := (div_le_one hcap).mpr hh
  linarith

/-- Concavity lowers the mixture deficit below the actual class average. -/
theorem residueMixture_jointDeficit_le_average {B L D N Q : ℕ}
    (hB : 2 ≤ B) (hL : 0 < L) (hD : 1 ≤ D)
    (hQ : 0 < Q) (hN : 2*Q ≤ N) (x : ℝ) :
    jointWordLawDeficit B L D
      (residueMixtureLaw (jointCeilingWord (by omega : 0 < B) x L D) N Q) ≤
        averageAPJointCeilingDeficit (by omega : 0 < B) x L D N Q := by
  have h := div_le_div_of_nonneg_right
    (average_apEntropy_le_residueMixtureEntropy
      (jointCeilingWord (by omega : 0 < B) x L D) hQ hN)
    (jointWord_capacity_pos hB hL hD).le
  unfold jointWordLawDeficit averageAPJointCeilingDeficit
  change 1-residueMixtureEntropy _ N Q / _ ≤ _
  linarith

/-- Vanishing relative residue modulus supplies the actual nonempty-fiber
condition eventually. The denominator is a genuine positive sample size. -/
theorem eventually_two_mul_le_of_ratio_tendsto_zero (N Q : ℕ → ℕ)
    (hN : ∀ᶠ M in atTop, 0 < N M)
    (hratio : Tendsto (fun M => (Q M : ℝ)/(N M : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ M in atTop, 2*Q M ≤ N M := by
  filter_upwards [hN,hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))]
    with M hNM hsmall
  have hNR : (0 : ℝ) < N M := by exact_mod_cast hNM
  have hmul := (div_lt_iff₀ hNR).mp hsmall
  have hreal : 2*(Q M : ℝ) ≤ N M := by linarith
  exact_mod_cast hreal

/-- Ordinary normality from the actual average residue-class joint entropy.
All normalization and size conditions are eventual, so literal floor-based
parameter plans may vanish at finitely many initial scales. -/
theorem isNormal_of_averageAP_jointCeiling_entropy {B : ℕ}
    (hB : 2 ≤ B) (x : ℝ) (D L Q : ℕ → ℕ)
    (hD : ∀ᶠ M in atTop, 1 ≤ D M)
    (hQ : ∀ᶠ M in atTop, 0 < Q M)
    (hL : Tendsto L atTop atTop)
    (hscale : Tendsto (fun M => (L M : ℝ)/(M : ℝ)) atTop (𝓝 0))
    (hrescale : Tendsto (fun M => (Q M : ℝ)/((D M*M : ℕ) : ℝ)) atTop (𝓝 0))
    (hAP : Tendsto (fun M => averageAPJointCeilingDeficit (by omega : 0 < B)
      x (L M) (D M) (D M*M) (Q M)) atTop (𝓝 0)) : BinaryObstruction.IsNormal B x := by
  have hB0 : 0 < B := by omega
  let X := fun M => jointCeilingWord hB0 x (L M) (D M)
  let q := fun M => residueMixtureLaw (X M) (D M*M) (Q M)
  have hN : ∀ᶠ M in atTop, 0 < D M*M := by
    filter_upwards [hD,eventually_gt_atTop (0 : ℕ)] with M hDM hM
    exact Nat.mul_pos hDM hM
  have hsize := eventually_two_mul_le_of_ratio_tendsto_zero
    (fun M => D M*M) Q hN hrescale
  have hq : ∀ᶠ M in atTop, ∑ a, q M a = 1 := by
    filter_upwards [hQ,hsize] with M hQM hsz
    exact sum_residueMixtureLaw (X M) hQM hsz
  have hmodel : Tendsto (fun M => jointWordLawDeficit B (L M) (D M) (q M))
      atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hAP
    · filter_upwards [hD,hQ,hsize,hL.eventually_gt_atTop 0] with M hDM hQM hsz hLM
      exact residueMixture_jointDeficit_nonneg hB hLM hDM hQM hsz x
    · filter_upwards [hD,hQ,hsize,hL.eventually_gt_atTop 0] with M hDM hQM hsz hLM
      exact residueMixture_jointDeficit_le_average hB hLM hDM hQM hsz x
  have hTV : Tendsto (fun M => finiteTV (dyadicLaw (X M) (D M*M)) (q M))
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun M =>
      div_nonneg (finiteL1_nonneg _ _) (by norm_num : (0 : ℝ) ≤ 2)) _ hrescale
    filter_upwards [hQ,hsize] with M hQM hsz
    exact finiteTV_dyadicLaw_residueMixtureLaw_le (X M) hQM hsz
  exact isNormal_of_model_jointCeiling_entropy_and_TV hB x D L hD hL hscale q
    (fun M => residueMixtureLaw_nonneg (X M) (D M*M) (Q M)) hq hmodel hTV

end
end LambertDigits.Digits.Foundation.EntropyTransfer
