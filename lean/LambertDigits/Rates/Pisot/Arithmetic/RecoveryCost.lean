import LambertDigits.Pisot.Transfer.PerturbationEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Explicit bit-entropy cost of exponentially rare cube mismatches -/
noncomputable section
open Filter Real LambertDigits.Pisot.Transfer
open scoped Topology
namespace LambertDigits.Rates.Pisot.Arithmetic

/-- The non-leading Bernoulli entropy summand costs at most p. -/
theorem binary_entropy_remainder_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (1-p)*log (1-p)⁻¹ ≤ p := by
  have ht : 0 < 1-p := sub_pos.mpr hp1
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr ht)) ht.le
  have he : (1-p)*((1-p)⁻¹-1)=p := by
    rw [mul_sub,mul_inv_cancel₀ ht.ne']
    ring
  exact h.trans_eq he

/-- The complete Bernoulli entropy of exp(-2x), in natural units. -/
theorem binEntropy_exp_neg_two_le {x : ℝ} (hx : 0 < x) :
    binEntropy (exp (-2*x)) ≤ (2*x+1)*exp (-2*x) := by
  have hp0 := exp_pos (-2*x)
  have hp1 : exp (-2*x) < 1 := exp_lt_one_iff.mpr (by linarith)
  have h := binary_entropy_remainder_le hp0.le hp1
  unfold binEntropy
  rw [log_inv,log_exp]
  nlinarith

/-- Fano's bit cost is monotone over the small-error interval. -/
theorem perturbationEntropyCost_mono_half {A : ℕ} (hA : 0 < A)
    {p t : ℝ} (hp0 : 0 ≤ p) (hpt : p ≤ t) (ht : t ≤ 1/2) :
    perturbationEntropyCost A p ≤ perturbationEntropyCost A t := by
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hlogA : 0 ≤ logb 2 A := by
    unfold logb
    exact div_nonneg (log_nonneg (by exact_mod_cast hA)) hlog.le
  exact add_le_add (div_le_div_of_nonneg_right
    (LambertDigits.Averages.binEntropy_le_of_le hp0 hpt ht) hlog.le)
    (mul_le_mul_of_nonneg_right hpt hlogA)

/-- Mismatch at most exp(-2x) has bit-entropy
cost at most 3 exp(-x), eventually for every smaller nonnegative error. -/
theorem perturbationEntropyCost_exponential (A : ℕ) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ exp (-2*x) →
      perturbationEntropyCost A p ≤ 3*exp (-x) := by
  have hlim1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) 1
    (by norm_num)).const_mul (2/log 2)
  have hlim2 := tendsto_exp_neg_atTop_nhds_zero.const_mul (1/log 2+logb 2 A)
  have hlim := hlim1.add hlim2
  simp only [rpow_one,neg_one_mul,mul_zero,zero_add] at hlim
  have hsmall := tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  filter_upwards [hlim.eventually_le_const (by norm_num : (0:ℝ)<3),
    hsmall.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    eventually_gt_atTop (0:ℝ)] with x hbound hhalf hx
  intro p hp0 hp
  have hhalf' : exp (-2*x) ≤ 1/2 := by simpa only [Function.comp_def, id_eq, neg_mul] using hhalf
  have hmain := perturbationEntropyCost_mono_half hA hp0 hp hhalf'
  have hcost : perturbationEntropyCost A (exp (-2*x)) ≤
      ((2*x+1)/log 2+logb 2 A)*exp (-2*x) := by
    unfold perturbationEntropyCost
    have hb := div_le_div_of_nonneg_right (binEntropy_exp_neg_two_le hx)
      (log_pos one_lt_two).le
    calc
      _ ≤ ((2*x+1)*exp (-2*x))/log 2 + exp (-2*x)*logb 2 A := add_le_add hb le_rfl
      _ = _ := by ring
  have he : exp (-2*x)=exp (-x)*exp (-x) := by
    rw [← exp_add]
    congr 1
    ring
  have hnum : ((2*x+1)/log 2+logb 2 A)*exp (-x) ≤ 3 := by
    convert hbound using 1 <;> ring
  have hfinal := mul_le_mul_of_nonneg_right hnum (exp_pos (-x)).le
  apply hmain.trans (hcost.trans ?_)
  rw [he]
  nlinarith

end LambertDigits.Rates.Pisot.Arithmetic
#print axioms LambertDigits.Rates.Pisot.Arithmetic.perturbationEntropyCost_exponential
