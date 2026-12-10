import LambertDigits.Transcendence.LinearForms.AnalyticCWIdentities
import LambertDigits.Transcendence.LinearForms.ExtrapolationThreshold
import LambertDigits.Transcendence.LinearForms.ExtrapolationBudget

/-! Algebraic zero jets give small normalized analytic jets. -/

noncomputable section
open scoped BigOperators

namespace LambertDigits.Transcendence.LinearForms

theorem cwAnalyticJet_iteratedDeriv_norm_le (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q J r k m : ℕ) (c : CWCoefficients P) (z : ℂ) (δ : ℝ)
    (hj : ∀ v : ℕ, v ≤ m →
      ‖cwAnalyticJet b P p q J (r + v) (k + (m - v)) c z‖ ≤ δ) :
    ‖iteratedDeriv m (cwAnalyticJet b P p q J r k c) z‖ ≤
      (1 + |Real.log (b.u : ℝ)|) ^ m * δ := by
  rw [cwAnalyticJet_iteratedDeriv]
  have hbin :
      (∑ v ∈ Finset.range (m + 1), (m.choose v : ℝ) *
        |Real.log (b.u : ℝ)| ^ (m - v)) = (1 + |Real.log (b.u : ℝ)|) ^ m := by
    simpa only [one_pow, one_mul, mul_comm] using
      (add_pow (1 : ℝ) |Real.log (b.u : ℝ)| m).symm
  calc
    _ ≤ ∑ v ∈ Finset.range (m + 1),
        ‖(m.choose v : ℂ) * (Real.log (b.u : ℝ) : ℂ) ^ (m - v) *
          cwAnalyticJet b P p q J (r + v) (k + (m - v)) c z‖ := norm_sum_le _ _
    _ ≤ ∑ v ∈ Finset.range (m + 1), (m.choose v : ℝ) *
        |Real.log (b.u : ℝ)| ^ (m - v) * δ := by
      apply Finset.sum_le_sum
      intro v hv
      simp only [norm_mul, norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hj v (by simpa using Finset.mem_range.mp hv))
        (by positivity)
    _ = _ := by rw [← Finset.sum_mul, hbin]

theorem cwComplexJet_old_zero (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q J : ℕ) (c : CWCoefficients P)
    (hc : cwIntegerJets b P p q J c) (r k s : ℕ)
    (hrk : (r + k) * 2 ^ J < P.T) (hs : s < 2 ^ J * P.S) (hodd : Odd s) :
    cwComplexJet b P p q J r k c (s : ℂ) = 0 := by
  have he := cwComplexJet_ofReal b P p q J r k c (s : ℝ)
  have hz := hc r k s hrk hs hodd
  simpa only [Complex.ofReal_natCast, hz, Complex.ofReal_zero] using he

theorem cwAnalyticJet_normalized_deriv_le (b : BakerPair) (P : CWParameters)
    (p : ℤ) (q J r k m s : ℕ) (c : CWCoefficients P) (δ : ℝ)
    (_hδ : 0 ≤ δ) (hc : cwIntegerJets b P p q J c)
    (hrk : (r + k) * 2 ^ (J + 1) < P.T)
    (hm : m < P.T / 2 ^ (J + 1)) (hs : s < 2 ^ J * P.S) (hodd : Odd s)
    (hcompare : ∀ R K : ℕ, (R + K) * 2 ^ J < P.T →
      ‖cwAnalyticJet b P p q J R K c (s : ℂ) -
        cwComplexJet b P p q J R K c (s : ℂ)‖ ≤ δ) :
    ‖iteratedDeriv m (cwAnalyticJet b P p q J r k c) (s : ℂ) /
      (m.factorial : ℂ)‖ ≤ (1 + |Real.log (b.u : ℝ)|) ^ m * δ := by
  have horder := cw_interpolation_jet_order hrk hm
  have hj : ∀ v : ℕ, v ≤ m →
      ‖cwAnalyticJet b P p q J (r + v) (k + (m - v)) c (s : ℂ)‖ ≤ δ := by
    intro v hv
    have he : r + v + (k + (m - v)) = r + m + k := by omega
    have ho : ((r + v) + (k + (m - v))) * 2 ^ J < P.T := by
      simpa only [he] using horder
    have hh := hcompare (r + v) (k + (m - v)) ho
    rw [cwComplexJet_old_zero b P p q J c hc _ _ s ho hs hodd, sub_zero] at hh
    exact hh
  have hd := cwAnalyticJet_iteratedDeriv_norm_le b P p q J r k m c (s : ℂ) δ hj
  rw [norm_div, Complex.norm_natCast]
  have hfact : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  calc
    _ ≤ ‖iteratedDeriv m (cwAnalyticJet b P p q J r k c) (s : ℂ)‖ :=
      div_le_self (norm_nonneg _) hfact
    _ ≤ _ := hd

theorem cwAnalyticJet_normalized_deriv_exp_bound (b : BakerPair) (ν : ℕ) (B : ℝ)
    (p : ℤ) (q J r k m s : ℕ) (c : CWCoefficients (cwParameters b.degree ν B))
    (hν : 1 ≤ ν) (hB : 2 ≤ B)
    (hmargin : 6 * (1 + |Real.log (b.u : ℝ)|) ≤ (ν : ℝ) ^ 2)
    (hc : cwIntegerJets b (cwParameters b.degree ν B) p q J c)
    (hrk : (r + k) * 2 ^ (J + 1) < (cwParameters b.degree ν B).T)
    (hm : m < (cwParameters b.degree ν B).T / 2 ^ (J + 1))
    (hs : s < 2 ^ J * (cwParameters b.degree ν B).S) (hodd : Odd s)
    (hcompare : ∀ R K : ℕ, (R + K) * 2 ^ J < (cwParameters b.degree ν B).T →
      ‖cwAnalyticJet b (cwParameters b.degree ν B) p q J R K c (s : ℂ) -
        cwComplexJet b (cwParameters b.degree ν B) p q J R K c (s : ℂ)‖ ≤
          Real.exp (-cwScale ν 9 B / 2)) :
    ‖(m.factorial : ℂ)⁻¹ *
      iteratedDeriv m (cwAnalyticJet b (cwParameters b.degree ν B) p q J r k c)
        (s : ℂ)‖ ≤ Real.exp (-cwScale ν 9 B / 3) := by
  have hraw := cwAnalyticJet_normalized_deriv_le b (cwParameters b.degree ν B)
    p q J r k m s c (Real.exp (-cwScale ν 9 B / 2)) (Real.exp_nonneg _)
    hc hrk hm hs hodd hcompare
  rw [div_eq_mul_inv, mul_comm] at hraw
  have hmT : m ≤ (cwParameters b.degree ν B).T :=
    (Nat.le_of_lt hm).trans (Nat.div_le_self _ _)
  apply hraw.trans
  calc
    _ ≤ Real.exp ((1 + |Real.log (b.u : ℝ)|) * cwScale ν 7 B) *
        Real.exp (-cwScale ν 9 B / 2) :=
      mul_le_mul_of_nonneg_right
        (cw_analytic_taylor_power_le b.degree ν m B (Real.log (b.u : ℝ)) hν hB hmT)
        (Real.exp_nonneg _)
    _ ≤ _ := cw_analytic_taylor_error_budget (Real.log (b.u : ℝ)) ν B hB hmargin

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.cwAnalyticJet_iteratedDeriv_norm_le
#print axioms LambertDigits.Transcendence.LinearForms.cwComplexJet_old_zero
#print axioms LambertDigits.Transcendence.LinearForms.cwAnalyticJet_normalized_deriv_le
#print axioms LambertDigits.Transcendence.LinearForms.cwAnalyticJet_normalized_deriv_exp_bound
