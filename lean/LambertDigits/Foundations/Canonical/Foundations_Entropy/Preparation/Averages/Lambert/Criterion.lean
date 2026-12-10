import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.ZeroEntropy
import LambertDigits.Averages.Basic.LogAverage

/-! # Theorem, directions (ii) ⇒ (iii) ⇒ (i)

For a set of primes `P` and `α_{P,B} = ∑_{p ∈ P} 1/(B^p - 1)`:

* (ii) ⇒ (iii): a logarithmically normal number has positive asymptotic block entropy
  along the logarithmic prefix measures (`isLogNormal_imp_positiveEntropy`);
* (iii) ⇒ (i): if `∑_{p ∈ P} 1/p < ∞` the block entropy rate is zero, so
  (iii) fails (`theorem_1_3_iii_imp_i`).

Hence `∑_{p ∈ P} 1/p < ∞ ⇒ α_{P,B}` is neither logarithmically normal
(`theorem_1_3_not_logNormal`) nor normal (`theorem_1_3_not_normal`).

Condition (iii) is used in its finite-word form
`limsup_{R→∞} limsup_{X→∞} H_R(μ_X^pref(α))/R > 0`, written as
`∃ η > 0, ∃ᶠ R, ∃ᶠ X, η R < H_R(μ_X^pref(α))`.  The Kolmogorov–Sinai formulation of (iii)
is not formalized.
-/

open Finset Filter Topology Real

namespace LambertDigits.Averages

open PrimeGapNormality.BFree

/-! ### The prime Lambert series is a summable Lambert series -/

/-- Integer weights `c_q = 1_{q ∈ P}`. -/
noncomputable def primeWeights (P : Set ℕ) : ℕ → ℤ := P.indicator fun _ => (1 : ℤ)

/-- The prime Lambert series is the integer-weighted Lambert series of Theorem.
-/
theorem primeLambert_eq_lambert (B : ℕ) (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) :
    primeLambert B P = lambert B (primeWeights P) := by
  unfold primeLambert lambert
  refine tsum_congr fun q => ?_
  unfold lambertTerm primeWeights
  by_cases hq : q ∈ P
  · simp [Set.indicator_of_mem hq, (hP q hq).two_le]
  · simp [Set.indicator_of_notMem hq]

/-- The reciprocal-prime hypothesis of Theorem implies the Lambert weight bound.
-/
theorem summable_primeWeights (P : Set ℕ)
    (hsum : Summable (P.indicator fun p : ℕ => (1 : ℝ) / p)) :
    Summable fun q : ℕ => |((primeWeights P q : ℤ) : ℝ)| / q := by
  refine hsum.congr fun q => ?_
  unfold primeWeights
  by_cases hq : q ∈ P
  · simp [Set.indicator_of_mem hq]
  · simp [Set.indicator_of_notMem hq]

/-! ### Logarithmic normality forces full block entropy -/

open Classical in
/-- Logarithmic cylinder convergence also holds with harmonic normalization.
-/
theorem tendsto_prefFreq_of_isLogNormal {B : ℕ} (hB : 2 ≤ B) {α : ℝ} (h : IsLogNormal B α)
    (R v : ℕ) (hv : v < B ^ R) :
    Tendsto (fun X : ℕ => prefFreq B R α X v) atTop (𝓝 ((B : ℝ) ^ R)⁻¹) := by
  have h1 := h R v hv
  have h2 := h1.div tendsto_harm_div_log one_ne_zero
  rw [div_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hlog : Real.log X ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hnum : (∑ m ∈ (Icc 1 X).filter
        (fun m => Int.fract ((B : ℝ) ^ m * α) ∈ digitCylinder B R v), (1 : ℝ) / m) =
      ∑ m ∈ (Icc 1 X).filter (fun m => wordCode B R ((B : ℝ) ^ m * α) = v), (1 : ℝ) / m := by
    congr 1
    exact filter_congr fun m _ => fract_mem_digitCylinder_iff (by omega) R v _
  unfold prefFreq
  simp only [Pi.div_apply]
  rw [hnum]
  have hharm : ∑ m ∈ Icc 1 X, (1 : ℝ) / m = harm X := rfl
  rw [hharm]
  exact div_div_div_cancel_right₀ hlog _ _

/-- If `α` is logarithmically normal, then `H_R(μ_X^pref(α)) → R log₂ B`. -/
theorem tendsto_blockEntropy_of_isLogNormal {B : ℕ} (hB : 2 ≤ B) {α : ℝ} (h : IsLogNormal B α)
    (R : ℕ) :
    Tendsto (fun X : ℕ => blockEntropy B R (prefFreq B R α X)) atTop
      (𝓝 (R * Real.log B / Real.log 2)) := by
  have hBR : (0 : ℝ) < (B : ℝ) ^ R := pow_pos (by exact_mod_cast (by omega : 0 < B)) R
  have hsum : Tendsto (fun X : ℕ => ∑ v ∈ range (B ^ R), Real.negMulLog (prefFreq B R α X v))
      atTop (𝓝 (∑ _v ∈ range (B ^ R), Real.negMulLog (((B : ℝ) ^ R)⁻¹))) := by
    refine tendsto_finsetSum _ fun v hv => ?_
    exact (Real.continuous_negMulLog.tendsto _).comp
      (tendsto_prefFreq_of_isLogNormal hB h R v (mem_range.1 hv))
  have hval : ∑ _v ∈ range (B ^ R), Real.negMulLog (((B : ℝ) ^ R)⁻¹) = R * Real.log B := by
    rw [sum_const, card_range, nsmul_eq_mul]
    unfold Real.negMulLog
    rw [Real.log_inv, Real.log_pow, neg_mul_neg]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hBR.ne', one_mul]
  rw [hval] at hsum
  exact hsum.div_const (Real.log 2)

/-- **Theorem, (ii) ⇒ (iii)**, for every real `α`.
-/
theorem isLogNormal_imp_positiveEntropy {B : ℕ} (hB : 2 ≤ B) {α : ℝ} (h : IsLogNormal B α) :
    ∃ η > 0, ∃ᶠ R : ℕ in atTop, ∃ᶠ X : ℕ in atTop,
      η * R < blockEntropy B R (prefFreq B R α X) := by
  have hlogB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log B / Real.log 2 / 2, by positivity, ?_⟩
  refine Eventually.frequently ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  refine Eventually.frequently ?_
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hq : 0 < Real.log B / Real.log 2 := div_pos hlogB hlog2
  have hlt : Real.log B / Real.log 2 / 2 * R < R * Real.log B / Real.log 2 := by
    have e1 : (R : ℝ) * Real.log B / Real.log 2 = R * (Real.log B / Real.log 2) := by ring
    rw [e1]
    nlinarith
  exact (tendsto_blockEntropy_of_isLogNormal hB h R).eventually (lt_mem_nhds hlt)

/-- Zero entropy of `α_{P,B}` (Lemma, logarithmic prefix form) when
`∑_{p ∈ P} 1/p < ∞`.
-/
theorem primeLambert_zeroEntropy_prefix {B : ℕ} (hB : 2 ≤ B) (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hsum : Summable (P.indicator fun p : ℕ => (1 : ℝ) / p)) :
    ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      blockEntropy B R (prefFreq B R (primeLambert B P) X) ≤ ε * R := by
  rw [primeLambert_eq_lambert B P hP]
  exact lemma_5_2_prefix hB (summable_primeWeights P hsum)

/-- Zero entropy of `α_{P,B}` along dyadic blocks when `∑_{p ∈ P} 1/p < ∞`. -/
theorem primeLambert_zeroEntropy_dyadic {B : ℕ} (hB : 2 ≤ B) (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hsum : Summable (P.indicator fun p : ℕ => (1 : ℝ) / p)) :
    ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ᶠ N : ℝ in atTop,
      blockEntropy B R (dyadicFreq B R (primeLambert B P) N) ≤ ε * R := by
  rw [primeLambert_eq_lambert B P hP]
  exact lemma_5_2_dyadic hB (summable_primeWeights P hsum)

/-- **Theorem, (iii) ⇒ (i).**
-/
theorem theorem_1_3_iii_imp_i {B : ℕ} (hB : 2 ≤ B) (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime)
    (h : ∃ η > 0, ∃ᶠ R : ℕ in atTop, ∃ᶠ X : ℕ in atTop,
      η * R < blockEntropy B R (prefFreq B R (primeLambert B P) X)) :
    ¬ Summable (P.indicator fun p : ℕ => (1 : ℝ) / p) := by
  intro hsum
  obtain ⟨η, hη, hfreq⟩ := h
  have hzero := primeLambert_zeroEntropy_prefix hB P hP hsum η hη
  obtain ⟨R, hRfreq, hRev⟩ := (hfreq.and_eventually hzero).exists
  obtain ⟨X, hX1, hX2⟩ := (hRfreq.and_eventually hRev).exists
  linarith

/-- **Theorem, "⇒"**: if `∑_{p ∈ P} 1/p < ∞`, then `α_{P,B}` is not logarithmically
normal to base `B`.
-/
theorem theorem_1_3_not_logNormal {B : ℕ} (hB : 2 ≤ B) (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hsum : Summable (P.indicator fun p : ℕ => (1 : ℝ) / p)) :
    ¬ IsLogNormal B (primeLambert B P) := fun h =>
  theorem_1_3_iii_imp_i hB P hP (isLogNormal_imp_positiveEntropy hB h) hsum

/-! ### Normal implies logarithmically normal -/

open Classical in
/-- Ordinary normality implies logarithmic normality by Abel summation.
-/
theorem isNormal_imp_isLogNormal {b : ℕ} {α : ℝ} (h : IsNormal b α) : IsLogNormal b α := by
  intro K v hv
  set a : ℕ → ℝ := fun n =>
    if Int.fract ((b : ℝ) ^ n * α) ∈ digitCylinder b K v then 1 else 0 with ha
  have h1 : Tendsto (fun N : ℕ => (∑ n ∈ range N, a n) / N) atTop (𝓝 ((b : ℝ) ^ K)⁻¹) := by
    refine (h K v hv).congr' (Eventually.of_forall fun N => ?_)
    simp only [ha]
    rw [sum_boole]
  have h2 := tendsto_logAvg_of_tendsto_avg a
    (fun n => by
      simp only [ha]
      split_ifs <;> norm_num)
    (fun n => by
      simp only [ha]
      split_ifs <;> norm_num) h1
  refine h2.congr' (Eventually.of_forall fun X => ?_)
  simp only [ha]
  rw [sum_filter]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

/-- **Theorem, "⇒"** (ordinary normality): if `∑_{p ∈ P} 1/p < ∞`, then `α_{P,B}` is not
normal to base `B`.
-/
theorem theorem_1_3_not_normal {B : ℕ} (hB : 2 ≤ B) (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hsum : Summable (P.indicator fun p : ℕ => (1 : ℝ) / p)) :
    ¬ IsNormal B (primeLambert B P) := fun h =>
  theorem_1_3_not_logNormal hB P hP hsum (isNormal_imp_isLogNormal h)

end LambertDigits.Averages
