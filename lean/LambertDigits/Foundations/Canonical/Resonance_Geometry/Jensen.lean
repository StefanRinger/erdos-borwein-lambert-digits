import LambertDigits.Foundations.Canonical.Resonance_Geometry.ClassesExponential
import LambertDigits.Foundations.Canonical.Resonance_Geometry.ModelScales

/-!
# Finite Jensen with the true class lengths and the literal error counts

All sums and indicators refer to the actual Z,W event.  The arithmetic
progression endpoint error Q/N is retained until the N-limit.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical

namespace LambertDigits.Resonance.Geometry
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.Resonant
namespace Window

theorem tupleTestCount_nonneg (f : Window) (k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ f.tupleTestCount k M := by
  unfold tupleTestCount
  positivity

theorem tupleRemainder_nat_nonneg (f : Window) (N k : ℕ) :
    0 ≤ f.tupleRemainder (N : ℝ) k := by
  have hlog := Real.log_natCast_nonneg N
  unfold tupleRemainder
  positivity

/-- Only a fixed polynomial in the actual number of sites is lost. -/
theorem tupleTestCount_le_polynomial (f : Window) {k : ℕ} (hk : 1 ≤ k)
    {M : ℝ} (hM : 0 < M) :
    f.tupleTestCount k M ≤
      (2 * (k : ℝ) * (1 + 1 / M)) * ((f.S : ℝ) + 1) ^ (2 * k + 1) := by
  let J := Ioc 0 f.S
  have hJ : J.card = f.S := by simp [J]
  have hchoose {n m : ℕ} (hn : n ≤ f.S) (hm : m ≤ 2 * k) :
      (n.choose m : ℝ) ≤ ((f.S : ℝ) + 1) ^ (2 * k) := by
    have hnat : n.choose m ≤ (f.S + 1) ^ (2 * k) :=
      (Nat.choose_le_pow n m).trans
        ((Nat.pow_le_pow_left (by omega : n ≤ f.S + 1) m).trans
          (Nat.pow_le_pow_right (by omega : 0 < f.S + 1) hm))
    exact_mod_cast hnat
  have hC0 : (∑ m ∈ range (2 * k), (J.card.choose m : ℝ)) ≤
      (2 * (k : ℝ)) * ((f.S : ℝ) + 1) ^ (2 * k) := by
    calc
      _ ≤ ∑ _m ∈ range (2 * k), ((f.S : ℝ) + 1) ^ (2 * k) := by
        apply sum_le_sum
        intro m hm
        exact hchoose hJ.le (by have := mem_range.mp hm; omega)
      _ = _ := by simp
  have hC1 : (∑ j ∈ J, ∑ m ∈ range (2 * k - 2 + 1), ((J.erase j).card.choose m : ℝ)) ≤
      (f.S : ℝ) * (2 * (k : ℝ)) * ((f.S : ℝ) + 1) ^ (2 * k) := by
    have hinner (j : ℕ) :
        (∑ m ∈ range (2 * k - 2 + 1), ((J.erase j).card.choose m : ℝ)) ≤
          (2 * (k : ℝ)) * ((f.S : ℝ) + 1) ^ (2 * k) := by
      calc
        _ ≤ ∑ _m ∈ range (2 * k - 2 + 1), ((f.S : ℝ) + 1) ^ (2 * k) := by
          apply sum_le_sum
          intro m hm
          exact hchoose ((card_le_card (erase_subset j J)).trans hJ.le)
            (by have := mem_range.mp hm; omega)
        _ = ((2 * k - 2 + 1 : ℕ) : ℝ) * ((f.S : ℝ) + 1) ^ (2 * k) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show 2 * k - 2 + 1 ≤ 2 * k by omega)) (by positivity)
    calc
      _ ≤ ∑ _j ∈ J, (2 * (k : ℝ)) * ((f.S : ℝ) + 1) ^ (2 * k) :=
        sum_le_sum (fun j _ => hinner j)
      _ = _ := by simp [hJ]; ring
  have hbase : (0 : ℝ) ≤ ((f.S : ℝ) + 1) ^ (2 * k) := by positivity
  have hC0' : (∑ m ∈ range (2 * k), (J.card.choose m : ℝ)) ≤
      (2 * (k : ℝ)) * ((f.S : ℝ) + 1) ^ (2 * k + 1) := by
    apply hC0.trans
    have hh := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (f.S : ℝ) + 1 by
      have hs : (0 : ℝ) ≤ f.S := Nat.cast_nonneg _
      linarith)
      (show 0 ≤ 2 * (k : ℝ) * ((f.S : ℝ) + 1) ^ (2 * k) by positivity)
    simpa only [mul_one, pow_succ, mul_assoc] using hh
  have hC1' : (∑ j ∈ J, ∑ m ∈ range (2 * k - 2 + 1), ((J.erase j).card.choose m : ℝ)) ≤
      (2 * (k : ℝ)) * ((f.S : ℝ) + 1) ^ (2 * k + 1) := by
    apply hC1.trans
    have hh := mul_le_mul_of_nonneg_left (show (f.S : ℝ) ≤ (f.S : ℝ) + 1 by linarith)
      (show 0 ≤ 2 * (k : ℝ) * ((f.S : ℝ) + 1) ^ (2 * k) by positivity)
    simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hh
  unfold tupleTestCount
  change _ + _ / M ≤ _
  have hdiv := div_le_div_of_nonneg_right hC1' hM.le
  calc
    _ ≤ (2 * (k : ℝ)) * ((f.S : ℝ) + 1) ^ (2 * k + 1) +
        ((2 * (k : ℝ)) * ((f.S : ℝ) + 1) ^ (2 * k + 1)) / M := add_le_add hC0' hdiv
    _ = _ := by ring

theorem literal_bonferroni_remainder_tendsto_zero {B : ℕ} {η : ℝ}
    (hB : 2 ≤ B) (hη : 0 < η) {k : ℕ} (hk : 1 ≤ k)
    {M : ℝ} (hM : 0 < M) (f : ℕ → Window)
    (hw : ∀ N, (f N).w = resonanceSmallCutoff N)
    (hS : ∀ N, (f N).S = Parameter.window B η N) :
    Tendsto (fun N : ℕ => (f N).tupleRemainder (N : ℝ) k *
      (f N).tupleTestCount k M) atTop (𝓝 0) := by
  have hlim := (literal_tupleRemainder_tendsto_zero hB hη k (2 * k + 1) f hw hS).const_mul
    (2 * (k : ℝ) * (1 + 1 / M))
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N =>
    mul_nonneg ((f N).tupleRemainder_nat_nonneg N k) ((f N).tupleTestCount_nonneg k hM.le))) _ hlim
  filter_upwards [] with N
  have hh := mul_le_mul_of_nonneg_left ((f N).tupleTestCount_le_polynomial hk hM)
    ((f N).tupleRemainder_nat_nonneg N k)
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hh

theorem dyadic_good_lower_jensen {a c : ℕ} (f : Window) (d : MStarData a)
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
  simpa only [e, dyadicMean, if_false, sum_const_zero, zero_div, sub_zero,
    sub_add_eq_sub_sub, LambertDigits.Resonance.ZeroBlocks.dyadicFrequency, card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hJ

end Window

#print axioms Window.tupleTestCount_le_polynomial
#print axioms Window.literal_bonferroni_remainder_tendsto_zero
#print axioms Window.dyadic_good_lower_jensen

end LambertDigits.Resonance.Geometry
