import LambertDigits.Arithmetic.Model.Mertens
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

/-! # The quantitative Mertens form (the corresponding statement)

The unchanged base supplies Abel summation and a bounded error in the
weighted prime sum. The remaining tail bound O(1/log x) is established
here. The main correction is bounded directly by the positive
telescoping Abel kernel; no prime number theorem is used.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators
open PrimeGapNormality.Prime

namespace LambertDigits.Arithmetic.Model

private theorem mertens_log_nat_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))

/-- The positive main correction is already bounded by the summable
    Abel kernel. This immediately suffices for a remainder of size 1/log N. -/
theorem mertensMainCorrection_le_delta (N : ℕ) :
    mertensSecondMainCorrection N ≤ mertensInvLogDelta N := by
  by_cases hN : 2 ≤ N
  · let a : ℝ := Real.log N
    let b : ℝ := Real.log (N + 1)
    have ha : 0 < a := mertens_log_nat_pos hN
    have hb : 0 < b := by
      simpa only [b, Nat.cast_add, Nat.cast_one] using
        mertens_log_nat_pos (by omega : 2 ≤ N + 1)
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hNp1 : 0 < (N : ℝ) + 1 := by positivity
    have hratio : ((N : ℝ) + 1) / N ≤ 2 := (div_le_iff₀ hN0).mpr (by linarith)
    have hgap := Real.log_le_sub_one_of_pos (div_pos hNp1 hN0)
    rw [Real.log_div hNp1.ne' hN0.ne'] at hgap
    have hd : b - a ≤ 1 := by dsimp [a, b]; linarith
    have hdelta : 0 ≤ 1 / a - 1 / b := by
      simpa only [mertensInvLogDelta, if_pos hN, a, b] using mertensInvLogDelta_nonneg N
    simp only [mertensSecondMainCorrection, mertensInvLogDelta, if_pos hN]
    change (Real.log b - Real.log a) - a * (1 / a - 1 / b) ≤ 1 / a - 1 / b
    rw [← Real.log_div hb.ne' ha.ne']
    calc
      Real.log (b / a) - a * (1 / a - 1 / b) ≤
          (b / a - 1) - a * (1 / a - 1 / b) :=
        sub_le_sub_right (Real.log_le_sub_one_of_pos (div_pos hb ha)) _
      _ = (b - a) * (1 / a - 1 / b) := by field_simp
      _ ≤ 1 * (1 / a - 1 / b) := mul_le_mul_of_nonneg_right hd hdelta
      _ = 1 / a - 1 / b := one_mul _
  · simp only [mertensSecondMainCorrection, mertensInvLogDelta, if_neg hN, le_refl]

private theorem mertens_sum_Ico_forward (f : ℕ → ℝ) {N M : ℕ} (hNM : N ≤ M) :
    (∑ n ∈ Ico N M, (f (n + 1) - f n)) = f M - f N := by
  refine Nat.le_induction ?_ ?_ M hNM
  · simp
  · intro m hNm ih
    rw [sum_Ico_succ_top hNm, ih]
    ring

theorem mertens_sum_delta {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M) :
    (∑ n ∈ Ico N M, mertensInvLogDelta n) =
      1 / Real.log N - 1 / Real.log M := by
  have hterms : ∀ n ∈ Ico N M,
      mertensInvLogDelta n = 1 / Real.log n - 1 / Real.log (n + 1) := by
    intro n hn
    rw [mertensInvLogDelta, if_pos (hN.trans (mem_Ico.mp hn).1)]
  rw [sum_congr rfl hterms]
  have h := mertens_sum_Ico_forward (fun n => 1 / Real.log n) hNM
  simp only [Nat.cast_add, Nat.cast_one] at h
  have heq : (∑ n ∈ Ico N M, (1 / Real.log n - 1 / Real.log (n + 1))) =
      -(∑ n ∈ Ico N M, (1 / Real.log (n + 1) - 1 / Real.log n)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro n hn
    ring
  rw [heq, h]
  ring

private def mertensAbelRestTerm (n : ℕ) : ℝ :=
  mertensSecondErrorTerm n - mertensSecondMainCorrection n

private theorem mertensAbelRestTerm_eq {n : ℕ} (hn : 2 ≤ n) :
    mertensAbelRestTerm n =
      mertensPrimeLogOverSum n * (1 / Real.log n - 1 / Real.log (n + 1)) -
        (Real.log (Real.log (n + 1)) - Real.log (Real.log n)) := by
  simp only [mertensAbelRestTerm, mertensSecondErrorTerm, mertensPrimeWeightedError,
    mertensSecondMainCorrection, mertensInvLogDelta, if_pos hn]
  ring

private theorem mertens_rate_decomposition {N : ℕ} (hN : 2 ≤ N) :
    mertensPrimeReciprocalSum N - Real.log (Real.log N) =
      1 - Real.log (Real.log 2) + mertensPrimeWeightedError N / Real.log N +
        ∑ n ∈ Ico 2 N, mertensAbelRestTerm n := by
  have hI : Icc 2 (N - 1) = Ico 2 N := by
    ext n
    simp only [mem_Icc, mem_Ico]
    omega
  have htel : (∑ n ∈ Ico 2 N,
      (Real.log (Real.log (n + 1)) - Real.log (Real.log n))) =
        Real.log (Real.log N) - Real.log (Real.log 2) := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      mertens_sum_Ico_forward (fun n => Real.log (Real.log n)) hN
  have hsum : (∑ n ∈ Ico 2 N, mertensAbelRestTerm n) =
      (∑ n ∈ Ico 2 N, mertensPrimeLogOverSum n *
        (1 / Real.log n - 1 / Real.log (n + 1))) -
          (Real.log (Real.log N) - Real.log (Real.log 2)) := by
    rw [sum_congr rfl (fun n hn => mertensAbelRestTerm_eq (mem_Ico.mp hn).1),
      sum_sub_distrib, htel]
  have hend : mertensPrimeLogOverSum N / Real.log N =
      1 + mertensPrimeWeightedError N / Real.log N := by
    rw [mertensPrimeWeightedError]
    field_simp [(mertens_log_nat_pos hN).ne']
    <;> ring
  rw [mertensPrimeReciprocalSum_eq_abel hN, hI, hsum, hend]
  ring

private theorem mertensAbelRestTerm_abs_le {C : ℝ} (_hC : 0 ≤ C) {n : ℕ}
    (hn : |mertensPrimeWeightedError n| ≤ C) :
    |mertensAbelRestTerm n| ≤ (C + 1) * mertensInvLogDelta n := by
  have hdelta := mertensInvLogDelta_nonneg n
  have hcorr := mertensSecondMainCorrection_nonneg n
  have hbound := mertensMainCorrection_le_delta n
  calc
    |mertensAbelRestTerm n| ≤ |mertensSecondErrorTerm n| + |mertensSecondMainCorrection n| :=
      abs_sub _ _
    _ = |mertensPrimeWeightedError n| * mertensInvLogDelta n + mertensSecondMainCorrection n := by
      rw [mertensSecondErrorTerm, abs_mul, abs_of_nonneg hdelta, abs_of_nonneg hcorr]
    _ ≤ C * mertensInvLogDelta n + mertensInvLogDelta n :=
      add_le_add (mul_le_mul_of_nonneg_right hn hdelta) hbound
    _ = (C + 1) * mertensInvLogDelta n := by ring

private theorem mertens_rate_cauchy {C : ℝ} (hC : 0 ≤ C) {N M : ℕ}
    (hN : 2 ≤ N) (hNM : N ≤ M)
    (herror : ∀ n : ℕ, N ≤ n → |mertensPrimeWeightedError n| ≤ C) :
    |(mertensPrimeReciprocalSum M - Real.log (Real.log M)) -
      (mertensPrimeReciprocalSum N - Real.log (Real.log N))| ≤
        (3 * C + 1) / Real.log N := by
  have hM : 2 ≤ M := hN.trans hNM
  have hlogN := mertens_log_nat_pos hN
  have hlogM := mertens_log_nat_pos hM
  have hlogNM : Real.log (N : ℝ) ≤ Real.log M :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hNM)
  have hsum := sum_Ico_consecutive mertensAbelRestTerm hN hNM
  have hdiff : (mertensPrimeReciprocalSum M - Real.log (Real.log M)) -
      (mertensPrimeReciprocalSum N - Real.log (Real.log N)) =
        mertensPrimeWeightedError M / Real.log M - mertensPrimeWeightedError N / Real.log N +
          ∑ n ∈ Ico N M, mertensAbelRestTerm n := by
    rw [mertens_rate_decomposition hM, mertens_rate_decomposition hN]
    linarith
  have htail : |∑ n ∈ Ico N M, mertensAbelRestTerm n| ≤ (C + 1) / Real.log N := by
    calc
      |∑ n ∈ Ico N M, mertensAbelRestTerm n| ≤
          ∑ n ∈ Ico N M, |mertensAbelRestTerm n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Ico N M, (C + 1) * mertensInvLogDelta n :=
        sum_le_sum fun n hn => mertensAbelRestTerm_abs_le hC (herror n (mem_Ico.mp hn).1)
      _ = (C + 1) * (1 / Real.log N - 1 / Real.log M) := by
        rw [← mul_sum, mertens_sum_delta hN hNM]
      _ ≤ (C + 1) * (1 / Real.log N) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
          (by linarith)
      _ = (C + 1) / Real.log N := by ring
  have hboundN : |mertensPrimeWeightedError N / Real.log N| ≤ C / Real.log N := by
    rw [abs_div, abs_of_pos hlogN]
    exact div_le_div_of_nonneg_right (herror N le_rfl) hlogN.le
  have hboundM : |mertensPrimeWeightedError M / Real.log M| ≤ C / Real.log N := by
    rw [abs_div, abs_of_pos hlogM]
    exact (div_le_div_of_nonneg_right (herror M hNM) hlogM.le).trans
      (div_le_div_of_nonneg_left hC hlogN hlogNM)
  rw [hdiff]
  have hadd := abs_add_le
    (mertensPrimeWeightedError M / Real.log M - mertensPrimeWeightedError N / Real.log N)
    (∑ n ∈ Ico N M, mertensAbelRestTerm n)
  have hsub := abs_sub (mertensPrimeWeightedError M / Real.log M)
    (mertensPrimeWeightedError N / Real.log N)
  have heq : C / Real.log N + C / Real.log N + (C + 1) / Real.log N =
      (3 * C + 1) / Real.log N := by ring
  linarith

/-- The quantitative Mertens-II rate at natural endpoints. The Mertens
    constant remains real; only the error constant is required to be positive. -/
theorem mertens_rate_nat :
    ∃ B : ℝ, ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      |mertensPrimeReciprocalSum N - Real.log (Real.log N) - B| ≤ K / Real.log N := by
  obtain ⟨B, hB⟩ := exists_tendsto_mertensPrimeReciprocalSum_sub_log_log
  obtain ⟨C₀, hC₀⟩ := eventually_abs_mertensPrimeLogOverSum_sub_log_le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hC₀
  let C : ℝ := |C₀| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨B, 3 * C + 1, by positivity, max 2 N₀, le_max_left _ _, ?_⟩
  intro N hN
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have herror : ∀ n : ℕ, N ≤ n → |mertensPrimeWeightedError n| ≤ C := by
    intro n hn
    have h := hN₀ n ((le_max_right _ _).trans (hN.trans hn))
    exact h.trans ((le_abs_self C₀).trans (by dsimp [C]; linarith))
  have hlimit := (hB.sub_const (mertensPrimeReciprocalSum N - Real.log (Real.log N))).abs
  have hbound : ∀ᶠ M : ℕ in atTop,
      |(mertensPrimeReciprocalSum M - Real.log (Real.log M)) -
        (mertensPrimeReciprocalSum N - Real.log (Real.log N))| ≤ (3 * C + 1) / Real.log N := by
    filter_upwards [eventually_ge_atTop N] with M hNM
    exact mertens_rate_cauchy hC.le hN2 hNM herror
  have h := le_of_tendsto hlimit hbound
  rw [abs_sub_comm] at h
  exact h

private theorem mertens_floor_log_bounds {x : ℝ} (hx : 3 ≤ x) :
    0 < Real.log (⌊x⌋₊ : ℝ) ∧
      |Real.log (Real.log (⌊x⌋₊ : ℝ)) - Real.log (Real.log x)| ≤
        1 / Real.log (⌊x⌋₊ : ℝ) ∧
      Real.log x ≤ 2 * Real.log (⌊x⌋₊ : ℝ) := by
  let n : ℕ := ⌊x⌋₊
  have hx0 : 0 ≤ x := by linarith
  have hn2 : 2 ≤ n := (Nat.le_floor_iff hx0).mpr (by norm_num; linarith)
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn := mertens_log_nat_pos hn2
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one x).le
  have hlognx : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hn0 hnx
  have hratio : x / n ≤ 2 := (div_le_iff₀ hn0).mpr (by linarith)
  have hgap : Real.log x - Real.log n ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x) hn0)
    rw [Real.log_div (by linarith : x ≠ 0) hn0.ne'] at h
    linarith
  have hll : Real.log (Real.log x) - Real.log (Real.log n) ≤ 1 / Real.log n := by
    have h := Real.log_le_sub_one_of_pos (div_pos hlogx hlogn)
    rw [Real.log_div hlogx.ne' hlogn.ne'] at h
    calc
      _ ≤ Real.log x / Real.log n - 1 := h
      _ = (Real.log x - Real.log n) / Real.log n := by
        field_simp [hlogn.ne']
      _ ≤ 1 / Real.log n := div_le_div_of_nonneg_right hgap hlogn.le
  have hllmono : Real.log (Real.log n) ≤ Real.log (Real.log x) :=
    Real.log_le_log hlogn hlognx
  have habs : |Real.log (Real.log n) - Real.log (Real.log x)| ≤ 1 / Real.log n := by
    rw [abs_of_nonpos (sub_nonpos.mpr hllmono)]
    linarith
  have hsq : x ≤ (n : ℝ) ^ 2 := by nlinarith
  have hlogsq : Real.log x ≤ 2 * Real.log (n : ℝ) := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by linarith : 0 < x) hsq
  exact ⟨hlogn, habs, hlogsq⟩

/-- (the corresponding statement), literally with real output scale and an explicit threshold.
    The constant B is real, while the error constant K is strictly positive.
-/
theorem mertens_rate_threshold :
    ∃ B : ℝ, ∃ K : ℝ, 0 < K ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |primeReciprocal x - Real.log (Real.log x) - B| ≤ K / Real.log x := by
  obtain ⟨B, K, hK, N₀, hN₀, hrate⟩ := mertens_rate_nat
  refine ⟨B, 2 * (K + 1), by positivity, max 3 (N₀ : ℝ), ?_, ?_⟩
  · exact (by norm_num : (2 : ℝ) ≤ 3).trans (le_max_left _ _)
  intro x hx
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hn : N₀ ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr ((le_max_right _ _).trans hx)
  obtain ⟨hlogn, hfloor, hratio⟩ := mertens_floor_log_bounds hx3
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hnat := hrate ⌊x⌋₊ hn
  calc
    |primeReciprocal x - Real.log (Real.log x) - B| =
        |(mertensPrimeReciprocalSum ⌊x⌋₊ - Real.log (Real.log (⌊x⌋₊ : ℝ)) - B) +
          (Real.log (Real.log (⌊x⌋₊ : ℝ)) - Real.log (Real.log x))| := by
      unfold primeReciprocal
      congr 1
      ring
    _ ≤ |mertensPrimeReciprocalSum ⌊x⌋₊ - Real.log (Real.log (⌊x⌋₊ : ℝ)) - B| +
        |Real.log (Real.log (⌊x⌋₊ : ℝ)) - Real.log (Real.log x)| := abs_add_le _ _
    _ ≤ K / Real.log (⌊x⌋₊ : ℝ) + 1 / Real.log (⌊x⌋₊ : ℝ) := add_le_add hnat hfloor
    _ = (K + 1) / Real.log (⌊x⌋₊ : ℝ) := by ring
    _ ≤ (2 * (K + 1)) / Real.log x := by
      apply (div_le_div_iff₀ hlogn hlogx).mpr
      nlinarith

/-- The product part of (the corresponding statement), with the explicit constants already available.
-/
theorem mertens_product_bounds {x : ℝ} (hx : 16 ≤ x) :
    Real.exp (-30) / Real.log x ≤
        (∏ p ∈ (⌊x⌋₊).primesLE, (1 - (p : ℝ)⁻¹)) ∧
      (∏ p ∈ (⌊x⌋₊).primesLE, (1 - (p : ℝ)⁻¹)) ≤ 1 / Real.log x := by
  simpa only [eulerProdLowerConst, eulerProd, eulerProdNat] using eulerProd_two_sided hx

/-- The product part of (the corresponding statement) on the full paper range x≥2. The lower
    absolute constant is reduced only on the finite initial interval;
    the upper constant is already one.
-/
theorem mertens_product_A1 :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x →
      c / Real.log x ≤ (∏ p ∈ (⌊x⌋₊).primesLE, (1 - (p : ℝ)⁻¹)) ∧
        (∏ p ∈ (⌊x⌋₊).primesLE, (1 - (p : ℝ)⁻¹)) ≤ 1 / Real.log x := by
  let c : ℝ := min (Real.exp (-30)) (eulerProd 16 * Real.log 2)
  have hc : 0 < c := lt_min (Real.exp_pos _) (mul_pos (eulerProd_pos _)
    (Real.log_pos (by norm_num)))
  refine ⟨c, hc, ?_⟩
  intro x hx
  change c / Real.log x ≤ eulerProd x ∧ eulerProd x ≤ 1 / Real.log x
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  refine ⟨?_, eulerProd_le_inv_log hx⟩
  by_cases hx16 : 16 ≤ x
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) hlogx.le).trans
      (eulerProd_two_sided hx16).1
  · have hp : eulerProd 16 ≤ eulerProd x :=
      eulerProd_anti (le_of_not_ge hx16) (by linarith)
    have hl : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hm : eulerProd 16 * Real.log 2 ≤ eulerProd x * Real.log x :=
      mul_le_mul hp hl (Real.log_pos (by norm_num)).le (eulerProd_pos _).le
    exact (div_le_iff₀ hlogx).mpr ((min_le_right _ _).trans hm)

#print axioms mertens_rate_nat
#print axioms mertens_rate_threshold
#print axioms mertens_product_bounds
#print axioms mertens_product_A1

end LambertDigits.Arithmetic.Model
