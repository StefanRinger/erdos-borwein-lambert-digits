import LambertDigits.Rates.EventEntropy

/-!
# Word-length independent entropy estimates

The small mass of one uniform word cancels the factor coming from its length.
These are the finite numeric and prefix steps behind the constant `15` in
the quantitative word estimate.
-/

noncomputable section
open scoped BigOperators Classical
open Finset Real LambertDigits.Probability LambertDigits.Averages

namespace LambertDigits.Rates

/-- The elementary exponential domination needed for the word reference mass. -/
theorem two_mul_nat_le_two_pow (r : ℕ) : 2 * r ≤ 2 ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rcases r with _ | r
    · norm_num
    · rw [pow_succ]
      nlinarith

/-- For every positive word length the length times its uniform mass is at
most one half. -/
theorem word_length_mul_uniform_mass_le_half {B : ℕ} (hB : 2 ≤ B) (r : ℕ) :
    (r : ℝ) * (1 / (B : ℝ) ^ r) ≤ 1 / 2 := by
  have hpow : 0 < (B : ℝ) ^ r := pow_pos (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hB)) _
  have hn : 2 * r ≤ B ^ r :=
    (two_mul_nat_le_two_pow r).trans (Nat.pow_le_pow_left hB r)
  have hr : 2 * (r : ℝ) ≤ (B : ℝ) ^ r := by exact_mod_cast hn
  rw [mul_one_div]
  apply (div_le_div_iff₀ hpow (by norm_num : (0 : ℝ) < 2)).2
  nlinarith

/-- The numeric estimate at lengths up to the logarithmic cutoff. It is
stronger than the coefficient needed for the corrected constant `15`. -/
theorem small_reference_entropy_bound {u r b K : ℝ}
    (hu : 0 < u) (hr : 0 ≤ r) (hru : r ≤ u) (hb : 0 ≤ b)
    (hrb : r * b ≤ 1 / 2) (hK : 0 ≤ K)
    (hbudget : K ≤ 6 * log 2 * r / u ^ 2) :
    K + 2 * sqrt (b * K) ≤ 10 / u := by
  have hlog : log 2 ≤ 1 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  have hK0 : K ≤ 6 * r / u ^ 2 := hbudget.trans
    (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hr (sub_nonneg.mpr hlog)]) hu2.le)
  have hKu : K ≤ 6 / u := by
    apply (le_div_iff₀ hu).2
    have hk := (le_div_iff₀ hu2).1 hK0
    nlinarith [mul_nonneg (sub_nonneg.mpr hru) (by norm_num : (0 : ℝ) ≤ 6)]
  have hbK : b * K ≤ 3 / u ^ 2 := by
    have hk := mul_le_mul_of_nonneg_left hK0 hb
    apply hk.trans
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hu2.le
    nlinarith
  have hsqrt : sqrt (b * K) ≤ 2 / u := by
    apply (sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    calc
      b * K ≤ 3 / u ^ 2 := hbK
      _ ≤ (2 / u) ^ 2 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_right (by norm_num) hu2.le
  have hsum := add_le_add hKu (mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 2))
  convert hsum using 1 <;> ring

/-- One word in any finite word law with the correct natural-log budget. -/
theorem uniform_word_entropy_bound {B r : ℕ} (hB : 2 ≤ B)
    (p : (Fin r → Fin B) → ℝ) (hp : ∀ w, 0 ≤ p w) (hp1 : ∑ w, p w = 1)
    (w : Fin r → Fin B) {u : ℝ} (hu : 0 < u) (hru : (r : ℝ) ≤ u)
    (hbudget : log 2 * (logb 2 (Fintype.card (Fin r → Fin B)) - finiteEntropy p) ≤
      6 * log 2 * r / u ^ 2) :
    |p w - 1 / (B : ℝ) ^ r| ≤ 10 / u := by
  letI : NeZero B := ⟨by omega⟩
  let K := log 2 * (logb 2 (Fintype.card (Fin r → Fin B)) - finiteEntropy p)
  have hK : 0 ≤ K := by
    dsimp only [K]
    rw [← finiteKL_uniform_eq_entropy_gap p hp1]
    exact kl_nonneg hp (fun _ => by positivity) hp1 sum_uniform
      (fun _ _ => by positivity)
  have h := uniform_coordinate_kl_bound p hp hp1 w (le_refl K)
  have hc : (Fintype.card (Fin r → Fin B) : ℝ) = (B : ℝ) ^ r := by simp
  rw [hc] at h
  exact h.trans (small_reference_entropy_bound hu (Nat.cast_nonneg r) hru
    (by positivity) (word_length_mul_uniform_mass_le_half hB r) hK hbudget)

/-- Prefix domination extends a short-word estimate to all longer words.
It concerns start positions, so no relation between word length and sample
length is required. -/
theorem prefix_discrepancy_bound {v vprefix b bprefix ε : ℝ}
    (hv : 0 ≤ v) (hvprefix : v ≤ vprefix) (hb : 0 ≤ b)
    (hbb : b ≤ bprefix) (hpref : |vprefix - bprefix| ≤ ε) :
    |v - b| ≤ ε + bprefix := by
  have hε := (abs_nonneg (vprefix - bprefix)).trans hpref
  rcases abs_le.mp hpref with ⟨hl, hh⟩
  rw [abs_le]
  constructor <;> linarith

/-- The constant `15` after the finite entropy, position and prefix steps.
The current entropy calculation leaves one unit of slack. -/
theorem uniform_fifteen_of_short_or_prefix {u boundary v b : ℝ}
    (hu : 0 < u) (hboundary : 0 ≤ boundary)
    (h : |v - b| ≤ 10 / u + (3 / u + boundary) + 1 / u) :
    |v - b| ≤ 15 / u + boundary := by
  calc
    |v - b| ≤ 10 / u + (3 / u + boundary) + 1 / u := h
    _ = 14 / u + boundary := by ring
    _ ≤ 15 / u + boundary := add_le_add
      (div_le_div_of_nonneg_right (by norm_num) hu.le) le_rfl

#print axioms word_length_mul_uniform_mass_le_half
#print axioms uniform_word_entropy_bound
#print axioms prefix_discrepancy_bound
#print axioms uniform_fifteen_of_short_or_prefix

end LambertDigits.Rates
