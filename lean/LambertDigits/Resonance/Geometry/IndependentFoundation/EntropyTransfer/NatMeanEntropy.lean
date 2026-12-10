import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.FiniteEntropy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Entropy of an actual natural observable from its first moment

An explicit geometric comparison law gives the entropy bound directly
from the finite Gibbs inequality. The bound tends to zero with the mean,
which is needed for the genuine repeated-prime record. For a large mean
the simpler logarithmic bound suffices for the outside-prime count.
No distributional independence or finite-alphabet continuity is assumed.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset Real Filter
open scoped Topology
noncomputable section

/-- The entropy of a geometric law with the displayed mean, in nats. -/
def natMeanEntropyBound (mu : ℝ) : ℝ :=
  (mu+1)*log (mu+1)-mu*log mu

theorem natMeanEntropyBound_eq {mu : ℝ} (hmu : 0 < mu) :
    natMeanEntropyBound mu = log (mu+1)+mu*log ((mu+1)/mu) := by
  rw [log_div (by linarith : mu+1 ≠ 0) hmu.ne']
  unfold natMeanEntropyBound
  ring

theorem natMeanEntropyBound_le_log_add_one {mu : ℝ} (hmu : 0 < mu) :
    natMeanEntropyBound mu ≤ log (mu+1)+1 := by
  rw [natMeanEntropyBound_eq hmu]
  have hp : 0 < (mu+1)/mu := div_pos (by linarith) hmu
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hmu.le
  have he : mu*((mu+1)/mu-1) = 1 := by field_simp; ring
  rw [he] at h
  linarith

theorem continuous_natMeanEntropyBound : Continuous natMeanEntropyBound := by
  exact (continuous_mul_log.comp (continuous_id.add continuous_const)).sub continuous_mul_log

theorem natMeanEntropyBound_tendsto_zero {mu : ℕ → ℝ}
    (hmu : Tendsto mu atTop (𝓝 0)) :
    Tendsto (fun N => natMeanEntropyBound (mu N)) atTop (𝓝 0) := by
  have h := continuous_natMeanEntropyBound.continuousAt.tendsto.comp hmu
  simpa only [Function.comp_def,natMeanEntropyBound,zero_add,one_mul,log_one,zero_mul,sub_zero] using h

namespace Sample

variable {ι : Type*} (S : Sample ι)

/-- A true first-moment bound controls entropy, with no assumption about
the actual distribution of the natural observable. -/
theorem H_nat_le_of_mean (X : ι → ℕ) {mu : ℝ} (hmu : 0 < mu)
    (hmean : S.expectation (fun i => (X i : ℝ)) ≤ mu) :
    S.H X ≤ natMeanEntropyBound mu := by
  let r := mu/(mu+1)
  let q := fun n : ℕ => 1/(mu+1)*r^n
  have hp : 0 < mu+1 := by linarith
  have hr : 0 < r := div_pos hmu hp
  have hr1 : r < 1 := (div_lt_one hp).mpr (by linarith)
  have hcomp : 1-r = 1/(mu+1) := by dsimp [r]; field_simp; ring
  have hsum : HasSum q 1 := by
    have h := (hasSum_geometric_of_lt_one hr.le hr1).mul_left (1/(mu+1))
    rw [hcomp,one_div,inv_inv,inv_mul_cancel₀ hp.ne'] at h
    simpa only [q,one_div] using h
  have hqpos (n : ℕ) : 0 < q n := mul_pos (one_div_pos.mpr hp) (pow_pos hr n)
  have hqlog (n : ℕ) : -log (q n) = log (mu+1)+(n : ℝ)*log ((mu+1)/mu) := by
    dsimp only [q]
    rw [log_mul (one_div_ne_zero hp.ne') (pow_ne_zero n hr.ne'),log_pow]
    dsimp only [r]
    rw [log_div one_ne_zero hp.ne',log_one,log_div hmu.ne' hp.ne',
      log_div hp.ne' hmu.ne']
    ring
  have hlognonneg : 0 ≤ log ((mu+1)/mu) :=
    log_nonneg ((one_le_div hmu).mpr (by linarith))
  have hcross := S.H_le_crossEntropy X q (fun n _ => (hqpos n).le)
    ((hsum.summable.sum_le_tsum (S.s.image X) (fun n _ => (hqpos n).le)).trans_eq hsum.tsum_eq)
    (fun i _ _ => hqpos (X i))
  have hexpect : S.expectation (fun i => -log (q (X i))) =
      log (mu+1)+S.expectation (fun i => (X i : ℝ))*log ((mu+1)/mu) := by
    unfold expectation
    simp_rw [hqlog,mul_add,← mul_assoc]
    rw [sum_add_distrib,← sum_mul,S.sum_w,one_mul,← sum_mul]
  rw [hexpect] at hcross
  rw [natMeanEntropyBound_eq hmu]
  exact hcross.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hmean hlognonneg))

theorem H_nat_le_log_of_mean (X : ι → ℕ) {mu : ℝ} (hmu : 0 < mu)
    (hmean : S.expectation (fun i => (X i : ℝ)) ≤ mu) :
    S.H X ≤ log (mu+1)+1 :=
  (S.H_nat_le_of_mean X hmu hmean).trans (natMeanEntropyBound_le_log_add_one hmu)

/-- The alphabet may vary with N and the source may be arbitrary at each
scale. Only the actual natural first moment enters this small-cost limit. -/
theorem H_nat_tendsto_zero_of_mean
    {Ω : ℕ → Type*} (SN : ∀ N, Sample (Ω N)) (X : ∀ N, Ω N → ℕ)
    (mu : ℕ → ℝ) (hmu : ∀ᶠ N in atTop, 0 < mu N)
    (hmean : ∀ᶠ N in atTop, (SN N).expectation (fun i => (X N i : ℝ)) ≤ mu N)
    (hlim : Tendsto mu atTop (𝓝 0)) :
    Tendsto (fun N => (SN N).H (X N)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun N => (SN N).H_nonneg (X N)) _
    (natMeanEntropyBound_tendsto_zero hlim)
  filter_upwards [hmu,hmean] with N hp hm
  exact (SN N).H_nat_le_of_mean (X N) hp hm

end Sample
end
end LambertDigits.Digits.Foundation.EntropyTransfer
