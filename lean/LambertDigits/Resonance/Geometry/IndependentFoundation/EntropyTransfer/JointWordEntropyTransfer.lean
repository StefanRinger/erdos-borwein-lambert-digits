import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.JointCeilingNormality
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.GrowingWordEntropyTransfer

/-!
# Quantitative transfer on the actual growing joint ceiling-word alphabet

Both the word length and the number of dilations may grow. The finite
Fano estimate is applied to that actual product alphabet at each scale.
Its normalized loss is bounded by `log 2 / (L log B) + TV`, uniformly in
the number of positive dilation coordinates. The final theorem exposes
the two remaining model inputs: vanishing normalized model entropy
deficit and a vanishing TV distance to the actual empirical joint law.
-/

open Finset Real Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

abbrev JointWordAlphabet (B L D : ℕ) := ↥(Ioc (D/2) D) → Fin (B^L)

def jointWordLawDeficit (B L D : ℕ) (p : JointWordAlphabet B L D → ℝ) : ℝ :=
  1 - finiteEntropy p / (((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B)

theorem jointWordLawDeficit_actual {B : ℕ} (hB : 0 < B)
    (x : ℝ) (L D N : ℕ) :
    jointWordLawDeficit B L D (dyadicLaw (jointCeilingWord hB x L D) N) =
      jointCeilingWordDeficit hB x L D N := rfl

/-- One finite bound, with no fixed-alphabet modulus or hidden coordinate
factor. The weak flag bound suffices for every growing dilation set. -/
theorem abs_jointWordLawDeficit_sub_le_finiteTV {B L D : ℕ}
    (hB : 2 ≤ B) (hL : 0 < L) (hD : 1 ≤ D)
    (p q : JointWordAlphabet B L D → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a)
    (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    |jointWordLawDeficit B L D p - jointWordLawDeficit B L D q| ≤
      log 2 / ((L : ℝ)*log B) + finiteTV p q := by
  have hB0 : 0 < B := by omega
  letI : Nonempty (Fin (B^L)) := ⟨⟨0, pow_pos hB0 L⟩⟩
  have hc : 1 ≤ (Ioc (D/2) D).card := by
    rw [Nat.card_Ioc]
    have hh := Nat.div_lt_self hD (by norm_num : 1 < 2)
    omega
  have hcR : (1 : ℝ) ≤ (Ioc (D/2) D).card := by exact_mod_cast hc
  have hshort : 0 < (L : ℝ)*log B := mul_pos (by exact_mod_cast hL)
    (Real.log_pos (by exact_mod_cast (show 1 < B by omega)))
  have hcap : 0 < ((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B := by
    rw [mul_assoc]
    exact mul_pos (by linarith) hshort
  have hlogcard : log (Fintype.card (JointWordAlphabet B L D)) =
      ((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B := by
    simp only [JointWordAlphabet, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, Nat.cast_pow, Real.log_pow]
    ring
  have h := abs_finiteEntropy_sub_le_finiteTV p q hp0 hq0 hp hq
  rw [hlogcard] at h
  have heq : |jointWordLawDeficit B L D p - jointWordLawDeficit B L D q| =
      |finiteEntropy p-finiteEntropy q| /
        (((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B) := by
    unfold jointWordLawDeficit
    rw [show (1-finiteEntropy p/(((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B)) -
        (1-finiteEntropy q/(((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B)) =
        -(finiteEntropy p-finiteEntropy q)/
          (((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B) by ring]
    rw [abs_div, abs_neg, abs_of_pos hcap]
  rw [heq]
  calc
    _ ≤ (log 2+finiteTV p q*(((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B)) /
        (((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B) :=
      div_le_div_of_nonneg_right h hcap.le
    _ = log 2/(((Ioc (D/2) D).card : ℝ)*(L : ℝ)*log B)+finiteTV p q := by
      rw [add_div, mul_div_cancel_right₀ _ hcap.ne']
    _ ≤ _ := by
      apply add_le_add _ (le_refl (finiteTV p q))
      apply div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) hshort
      rw [mul_assoc]
      nlinarith

/-- An explicit approximation criterion for the actual ordinary word
frequencies. Model entropy and TV remain named analytic premises. -/
theorem isNormal_of_model_jointCeiling_entropy_and_TV {B : ℕ}
    (hB : 2 ≤ B) (x : ℝ) (D L : ℕ → ℕ)
    (hD : ∀ᶠ M in atTop, 1 ≤ D M)
    (hL : Tendsto L atTop atTop)
    (hscale : Tendsto (fun M => (L M : ℝ)/(M : ℝ)) atTop (𝓝 0))
    (q : ∀ M, JointWordAlphabet B (L M) (D M) → ℝ)
    (hq0 : ∀ M a, 0 ≤ q M a)
    (hq : ∀ᶠ M in atTop, ∑ a, q M a = 1)
    (hmodel : Tendsto (fun M => jointWordLawDeficit B (L M) (D M) (q M))
      atTop (𝓝 0))
    (hTV : Tendsto (fun M => finiteTV
      (dyadicLaw (jointCeilingWord (by omega : 0 < B) x (L M) (D M)) (D M*M))
      (q M)) atTop (𝓝 0)) : BinaryObstruction.IsNormal B x := by
  have hB0 : 0 < B := by omega
  let p := fun M => dyadicLaw (jointCeilingWord hB0 x (L M) (D M)) (D M*M)
  have hloss : Tendsto (fun M => log 2/((L M : ℝ)*log B)+finiteTV (p M) (q M))
      atTop (𝓝 0) := by
    simpa only [add_zero] using
      (word_entropy_flag_cost_tendsto_zero L hL (B := B)).add hTV
  have hdiff : Tendsto (fun M => jointWordLawDeficit B (L M) (D M) (p M) -
      jointWordLawDeficit B (L M) (D M) (q M)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun M => abs_nonneg _) _ hloss
    filter_upwards [hD, hL.eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℕ), hq] with M hDM hLM hM hqM
    exact abs_jointWordLawDeficit_sub_le_finiteTV hB hLM hDM (p M) (q M)
      (dyadicLaw_nonneg _ _) (hq0 M)
      (sum_dyadicLaw _ (Nat.mul_pos hDM hM)) hqM
  apply isNormal_of_joint_movingCeilingLongWordEntropy hB x D L hD hL hscale
  have h := hdiff.add hmodel
  simpa only [sub_add_cancel, add_zero, p, jointWordLawDeficit_actual] using h

end
end LambertDigits.Digits.Foundation.EntropyTransfer
