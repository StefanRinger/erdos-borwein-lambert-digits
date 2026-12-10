import LambertDigits.Normality.Divergence.ZeroClassExponential

/-! # The finite exponential class estimate and Jensen transfer -/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Digits.Foundation.Resonant

namespace ZeroWindow
/-- Paper: app:zero-blocks (Appendix F.4). Literal finite class lower bound for the divergence data.
-/
theorem tupleTestCount_nonneg (f : ZeroWindow) (k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ f.tupleTestCount k M := by
  unfold tupleTestCount
  positivity

/-- Paper: app:zero-blocks (Appendix F.4). Literal finite class lower bound for the divergence data.
-/
theorem tupleRemainder_nat_nonneg (f : ZeroWindow) (N k : ℕ) :
    0 ≤ f.tupleRemainder (N : ℝ) k := by
  have hlog := Real.log_natCast_nonneg N
  unfold tupleRemainder
  positivity

/-- Paper: app:zero-blocks (Appendix F.4). Literal finite class lower bound for the divergence data.
-/
theorem dyadic_good_lower_jensen {a c : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (hc : 2 ≤ c) (r t N L k u : ℕ) (hN : 0 < N) (ht : 0 < t)
    (hfL : f.L = L) (hkL : k = Parameter.order L)
    (hsieve : f.SieveSetup (N : ℝ) k u) (hk : 2 ≤ k)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w)
    (δ heightCut atom p : ℝ) (hδ : 0 < δ) (hp : 0 < p)
    (hatom : 0 ≤ atom) (hatomquarter : atom ≤ 1 / 4)
    (hmass : p ≤ ((f.goodResidues d c r t k δ heightCut).card : ℝ) / supportModulus f.w)
    (hlocal : ∀ s ∈ f.goodResidues d c r t k δ heightCut,
      ∀ j ∈ Ioc 0 f.S, f.modelHit d c r t s j ≤ atom)
    (hbudget : (5 / δ) / f.M₀ c t ≤ 1 / 2) :
    (1 / 3 : ℝ) * p * Real.exp (-((1 + 2 * atom) * f.meanBound d c r t) / p) -
      Parameter.eta L - f.tupleRemainder (N : ℝ) k * f.tupleTestCount k (f.M₀ c t) -
      (1 / 3 : ℝ) * (supportModulus f.w : ℝ) / N ≤
        LambertDigits.Resonance.ZeroBlocks.dyadicFrequency (f.good d c r t) N := by
  let G := f.goodResidues d c r t k δ heightCut
  let U := fun s => (1 + 2 * atom) * f.Upsilon d c r t s
  let e := Parameter.eta L + f.tupleRemainder (N : ℝ) k * f.tupleTestCount k (f.M₀ c t)
  have hM : 0 < f.M₀ c t := by
    unfold M₀
    have hc0 : 0 < c := by omega
    positivity
  have hmean := f.mean_Upsilon_le d hc r t ht hS
  have hmean0 : 0 ≤ f.meanBound d c r t :=
    (mul_nonneg (by positivity) (sum_nonneg (fun s _ => f.Upsilon_nonneg d c r t s))).trans hmean
  have hUmean : (1 / (supportModulus f.w : ℝ)) *
      (∑ s ∈ range (supportModulus f.w), U s) ≤
        (1 + 2 * atom) * f.meanBound d c r t := by
    have hh := mul_le_mul_of_nonneg_left hmean (by linarith : 0 ≤ 1 + 2 * atom)
    dsimp only [U]
    rw [← mul_sum]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hh
  have he : 0 ≤ e := add_nonneg (Parameter.eta_nonneg L)
    (mul_nonneg (f.tupleRemainder_nat_nonneg N k) (f.tupleTestCount_nonneg k hM.le))
  have hGsub : G ⊆ range (supportModulus f.w) := by
    intro s hs
    simp only [G, goodResidues, mem_filter] at hs
    exact hs.1
  have hJ := dyadic_event_lower_scaled_jensen hN (supportModulus_pos f.w)
    G hGsub U (f.good d c r t) (fun _ => False)
    (1 / 3 : ℝ) p ((1 + 2 * atom) * f.meanBound d c r t) e
    (by norm_num) hp (mul_nonneg (by linarith) hmean0) he
    (fun s _ => mul_nonneg (by linarith) (f.Upsilon_nonneg d c r t s)) hmass hUmean
    (by
      intro s hs
      have hsData := hs
      simp only [G, goodResidues, mem_filter] at hsData
      let s' : Fin (supportModulus f.w) := ⟨s, mem_range.mp hsData.1⟩
      have hh := f.class_good_probability_exponential d hc r t (N : ℝ) L k u
        hfL hkL hsieve hk hS s' δ heightCut atom hδ hs hatom hatomquarter
        (hlocal s hs) hbudget
      rw [f.classGoodProbability_eq_apMean d c r t N s'] at hh
      simpa only [U, e, if_false, sum_const_zero, apMean, zero_div, sub_zero,
        neg_mul, sub_add_eq_sub_sub] using hh)
  simpa only [e, LambertDigits.Digits.Foundation.Resonant.dyadicMean, if_false, sum_const_zero, zero_div, sub_zero,
    sub_add_eq_sub_sub, LambertDigits.Resonance.ZeroBlocks.dyadicFrequency, card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hJ

#check @tupleTestCount_nonneg
#print axioms tupleTestCount_nonneg
#check @tupleRemainder_nat_nonneg
#print axioms tupleRemainder_nat_nonneg
#check @dyadic_good_lower_jensen
#print axioms dyadic_good_lower_jensen

end ZeroWindow
end LambertDigits.Normality.Divergence
