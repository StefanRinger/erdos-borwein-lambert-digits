import LambertDigits.Rates.MertensGlobal

/-! The explicit `22/log N` and `46/log x` prime-reciprocal error bounds. -/
namespace LambertDigits.Rates
open Finset Filter Real PrimeGapNormality.Prime LambertDigits.Arithmetic.Model
open scoped Classical Topology
noncomputable section

private theorem mertens_log_nat_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))

private theorem mertens_sum_Ico_forward (f : ℕ → ℝ) {N M : ℕ} (hNM : N ≤ M) :
    (∑ n ∈ Ico N M, (f (n + 1) - f n)) = f M - f N := by
  refine Nat.le_induction ?_ ?_ M hNM
  · simp
  · intro m hNm ih
    rw [sum_Ico_succ_top hNm, ih]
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

/-- The natural prime-reciprocal error has the fixed constant 22 from N=2 onward. -/
theorem exists_explicit_mertens_rate_nat :
    ∃ B : ℝ, ∀ N : ℕ, 2≤N →
      |mertensPrimeReciprocalSum N-log (log N)-B|≤22/log N := by
  obtain ⟨B,hB⟩ := exists_tendsto_mertensPrimeReciprocalSum_sub_log_log
  refine ⟨B,fun N hN=>?_⟩
  have hlimit := (hB.sub_const (mertensPrimeReciprocalSum N-log (log N))).abs
  have hbound : ∀ᶠ M : ℕ in atTop,
      |(mertensPrimeReciprocalSum M-log (log M))-
        (mertensPrimeReciprocalSum N-log (log N))|≤22/log N := by
    filter_upwards [eventually_ge_atTop N] with M hNM
    have h := mertens_rate_cauchy (by norm_num : (0:ℝ)≤7) hN hNM
      (fun n hn=>mertensPrimeWeightedError_abs_le_seven (by omega))
    norm_num only [show (3:ℝ)*7+1=22 by norm_num] at h
    exact h
  have h := le_of_tendsto hlimit hbound
  rw [abs_sub_comm] at h
  exact h

/-- The real-endpoint Mertens-II error is at most 46/log x for every x≥3. -/
theorem exists_explicit_mertens_rate :
    ∃ B : ℝ, ∀ x : ℝ, 3≤x →
      |LambertDigits.Arithmetic.Model.primeReciprocal x-log (log x)-B|≤46/log x := by
  obtain ⟨B,hB⟩ := exists_explicit_mertens_rate_nat
  refine ⟨B,fun x hx=>?_⟩
  have hx0 : 0≤x := by linarith
  have hn : 2≤⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by norm_num; linarith)
  obtain ⟨hlogn,hfloor,hratio⟩ := mertens_floor_log_bounds hx
  have hlogx : 0<log x := log_pos (by linarith)
  have hnat := hB ⌊x⌋₊ hn
  calc
    |primeReciprocal x-log (log x)-B| =
        |(mertensPrimeReciprocalSum ⌊x⌋₊-log (log (⌊x⌋₊:ℝ))-B)+
          (log (log (⌊x⌋₊:ℝ))-log (log x))| := by
      unfold primeReciprocal
      congr 1
      ring
    _ ≤ |mertensPrimeReciprocalSum ⌊x⌋₊-log (log (⌊x⌋₊:ℝ))-B|+
        |log (log (⌊x⌋₊:ℝ))-log (log x)| := abs_add_le _ _
    _ ≤ 22/log (⌊x⌋₊:ℝ)+1/log (⌊x⌋₊:ℝ) := add_le_add hnat hfloor
    _ ≤ 46/log x := by
      rw [←add_div]
      apply (div_le_div_iff₀ hlogn hlogx).mpr
      nlinarith

/-- An elementary explicit common threshold for all prime windows. -/
def mertensWindowThreshold (ε : ℝ) : ℝ := max 3 (exp (92/ε))

/-- The Mertens constant cancels, leaving a fully explicit threshold and error. -/
theorem primeWindow_explicit_bound {x y : ℝ} (hx : 3≤x) (hxy : x≤y) :
    |LambertDigits.Arithmetic.Model.primeWindow x y-(log (log y)-log (log x))|≤92/log x := by
  obtain ⟨B,hB⟩ := exists_explicit_mertens_rate
  have hlogx : 0<log x := log_pos (by linarith)
  have hlogxy : log x≤log y := log_le_log (by linarith) hxy
  rw [LambertDigits.Arithmetic.Model.primeWindow_eq_sub (by linarith) hxy]
  have he : primeReciprocal y-primeReciprocal x-(log (log y)-log (log x)) =
      (primeReciprocal y-log (log y)-B)-(primeReciprocal x-log (log x)-B) := by ring
  rw [he]
  have habs := (abs_sub _ _).trans (add_le_add (hB y (hx.trans hxy)) (hB x hx))
  have hmono := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤46) hlogx hlogxy
  have hh := add_le_add hmono (le_refl ((46:ℝ)/log x))
  exact habs.trans (hh.trans_eq (by ring))

/-- All ordered prime windows beginning above the printed threshold satisfy the requested error. -/
theorem primeWindow_explicit_threshold {ε x y : ℝ} (hε : 0<ε)
    (hx : mertensWindowThreshold ε≤x) (hxy : x≤y) :
    |LambertDigits.Arithmetic.Model.primeWindow x y-(log (log y)-log (log x))|≤ε := by
  have hx3 : 3≤x := (le_max_left _ _).trans hx
  have hxe : exp (92/ε)≤x := (le_max_right _ _).trans hx
  have hl := log_le_log (exp_pos _) hxe
  rw [log_exp] at hl
  apply (primeWindow_explicit_bound hx3 hxy).trans
  have hlog : 0<log x := log_pos (by linarith)
  apply (div_le_iff₀ hlog).mpr
  have hh := (div_le_iff₀ hε).mp hl
  linarith

/-- The same Mertens constant can be chosen with absolute value at most fifty. -/
theorem exists_explicit_mertens_rate_bounded_constant :
    ∃ B : ℝ, |B|≤50 ∧ ∀ x : ℝ, 3≤x →
      |LambertDigits.Arithmetic.Model.primeReciprocal x-log (log x)-B|≤46/log x := by
  obtain ⟨B,hB⟩ := exists_explicit_mertens_rate
  refine ⟨B,?_,hB⟩
  have h3 := hB 3 (by norm_num)
  have hsum : LambertDigits.Arithmetic.Model.primeReciprocal (3:ℝ)=(5/6:ℝ) := by
    have hp : Nat.primesBelow 4={2,3} := by decide
    norm_num [LambertDigits.Arithmetic.Model.primeReciprocal,mertensPrimeReciprocalSum,Nat.primesLE,hp]
  rw [hsum] at h3
  have hl3 : 1≤log (3:ℝ) := by linarith [erdos_log_three_lower]
  have hl0 : 0<log (3:ℝ) := by linarith
  have hll0 : 0≤log (log (3:ℝ)) := log_nonneg hl3
  have hll1 : log (log (3:ℝ))≤1 := by
    have hh := log_le_sub_one_of_pos hl0
    linarith [erdos_log_three_upper]
  have hr : (46:ℝ)/log 3≤46 := (div_le_iff₀ hl0).mpr (by nlinarith)
  have hh := abs_le.mp (h3.trans hr)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A global absolute error sufficient for explicit active-mass crossing comparisons. -/
theorem primeReciprocal_abs_sub_loglog_le {x : ℝ} (hx : 3≤x) :
    |LambertDigits.Arithmetic.Model.primeReciprocal x-log (log x)|≤96 := by
  obtain ⟨B,hB,herr⟩ := exists_explicit_mertens_rate_bounded_constant
  have hl3 : 1≤log (3:ℝ) := by linarith [erdos_log_three_lower]
  have hl : 1≤log x := hl3.trans (log_le_log (by norm_num) hx)
  have he : |LambertDigits.Arithmetic.Model.primeReciprocal x-log (log x)-B|≤46 :=
    (herr x hx).trans ((div_le_iff₀ (by linarith : 0<log x)).mpr (by nlinarith))
  have hh := abs_add_le (LambertDigits.Arithmetic.Model.primeReciprocal x-log (log x)-B) B
  simpa only [sub_add_cancel,show (46:ℝ)+50=96 by norm_num] using hh.trans (add_le_add he hB)

end
end LambertDigits.Rates
