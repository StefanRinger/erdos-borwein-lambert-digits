import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Lambert.Defs
import LambertDigits.Averages.Basic.Harmonic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Lemma: mean rational approximation of summable Lambert orbits

For `β = ∑_{q ≥ 2} c_q/(B^q - 1)` with `∑ |c_q|/q < ∞` and its rational truncation
`β^{(≤M)}`:

* `(5.1)`  `(1/N) ∑_{n=1}^{N} d_𝕋(B^n β, B^n β^{(≤M)}) ≤ δ(M)`   (`lemma_5_1_ordinary`);
* `(5.2)`  `(1/log(C/A)) ∑_{A<n≤C} (1/n) d_𝕋(…) ≤ δ(M) (1 + 1/log(C/A))`
                                                                  (`lemma_5_1_log`).

Proof as in the paper: `B^n c_q/(B^q-1) ≡ c_q B^{n mod q}/(B^q-1) (mod 1)`, and
`(1/N) ∑_{n ≤ N} B^{n mod q}/(B^q-1) ≤ 4/q`.
-/

open Finset Filter Topology

namespace LambertDigits.Averages

variable {B : ℕ} {c : ℕ → ℤ}

/-- `r_q(n) = B^{n mod q}/(B^q - 1)`. -/
noncomputable def orbRem (B q n : ℕ) : ℝ := (B : ℝ) ^ (n % q) / ((B : ℝ) ^ q - 1)

/-- The integer `(B^n - B^{n mod q})/(B^q - 1)`. -/
def orbInt (B q n : ℕ) : ℤ := ((B : ℤ) ^ n - (B : ℤ) ^ (n % q)) / ((B : ℤ) ^ q - 1)

/-! ### Elementary bounds -/

/-- Elementary denominator bound used in Lemma.
-/
theorem two_le_pow_of_two_le (hB : 2 ≤ B) {q : ℕ} (hq : 1 ≤ q) :
    (2 : ℝ) ≤ (B : ℝ) ^ q := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq
    _ ≤ (B : ℝ) ^ q := pow_le_pow_left₀ (by norm_num) hB' q

/-- The Lambert denominator dominates `q`, as used for convergence in Lemma.
-/
theorem natCast_le_pow_sub_one (hB : 2 ≤ B) (q : ℕ) : (q : ℝ) ≤ (B : ℝ) ^ q - 1 := by
  have h1 : q < 2 ^ q := Nat.lt_two_pow_self
  have h2 : 2 ^ q ≤ B ^ q := Nat.pow_le_pow_left hB q
  have h3 : q + 1 ≤ B ^ q := by omega
  have h4 : ((q + 1 : ℕ) : ℝ) ≤ ((B ^ q : ℕ) : ℝ) := by exact_mod_cast h3
  push_cast at h4
  linarith

/-- Positivity of the Lambert denominator in Lemma.
-/
theorem pow_sub_one_pos (hB : 2 ≤ B) {q : ℕ} (hq : 1 ≤ q) : 0 < (B : ℝ) ^ q - 1 := by
  have := two_le_pow_of_two_le hB hq
  linarith

/-- The periodic majorant in Lemma is nonnegative.
-/
theorem orbRem_nonneg (hB : 2 ≤ B) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : 0 ≤ orbRem B q n :=
  div_nonneg (pow_nonneg (Nat.cast_nonneg B) _) (pow_sub_one_pos hB hq).le

/-- `r_q(n) ≤ B^n / q`. -/
theorem orbRem_le (hB : 2 ≤ B) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    orbRem B q n ≤ (B : ℝ) ^ n / q := by
  have hB1 : (1 : ℝ) ≤ B := by
    have : (2 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  unfold orbRem
  calc (B : ℝ) ^ (n % q) / ((B : ℝ) ^ q - 1) ≤ (B : ℝ) ^ n / ((B : ℝ) ^ q - 1) :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ hB1 (Nat.mod_le n q))
          (pow_sub_one_pos hB hq).le
    _ ≤ (B : ℝ) ^ n / q :=
        div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg B) n) hqpos
          (natCast_le_pow_sub_one hB q)

/-- The integer correction in Lemma has an exact quotient.
-/
theorem orbInt_dvd (B q n : ℕ) : ((B : ℤ) ^ q - 1) ∣ ((B : ℤ) ^ n - (B : ℤ) ^ (n % q)) := by
  have hpow : (B : ℤ) ^ n = ((B : ℤ) ^ q) ^ (n / q) * (B : ℤ) ^ (n % q) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hfac : (B : ℤ) ^ n - (B : ℤ) ^ (n % q) =
      (((B : ℤ) ^ q) ^ (n / q) - 1) * (B : ℤ) ^ (n % q) := by
    rw [hpow]
    ring
  rw [hfac]
  exact Dvd.dvd.mul_right (sub_one_dvd_pow_sub_one _ _) _

/-- Real-valued form of the integer correction in Lemma.
-/
theorem orbInt_cast (hB : 2 ≤ B) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (orbInt B q n : ℝ) = ((B : ℝ) ^ n - (B : ℝ) ^ (n % q)) / ((B : ℝ) ^ q - 1) := by
  have hne : (((B : ℤ) ^ q - 1 : ℤ) : ℝ) ≠ 0 := by
    push_cast
    exact (pow_sub_one_pos hB hq).ne'
  unfold orbInt
  rw [Int.cast_div (orbInt_dvd B q n) hne]
  push_cast
  rfl

/-- The integer correction in Lemma vanishes before the first complete period.
-/
theorem orbInt_eq_zero {q n : ℕ} (h : n < q) : orbInt B q n = 0 := by
  simp [orbInt, Nat.mod_eq_of_lt h]

/-- `B^n c_q/(B^q - 1) = c_q r_q(n) + (integer)`. -/
theorem pow_mul_lambert_term (hB : 2 ≤ B) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) (z : ℤ) :
    (B : ℝ) ^ n * ((z : ℝ) / ((B : ℝ) ^ q - 1)) =
      (z : ℝ) * orbRem B q n + ((z * orbInt B q n : ℤ) : ℝ) := by
  have hD := (pow_sub_one_pos hB hq).ne'
  push_cast
  rw [orbInt_cast hB hq]
  unfold orbRem
  field_simp
  ring

/-! ### Summability -/

/-- The summable reciprocal majorant for a Lambert coefficient in Lemma.
-/
theorem abs_lambertTerm_le (hB : 2 ≤ B) (q : ℕ) :
    |lambertTerm B c q| ≤ |(c q : ℝ)| / q := by
  unfold lambertTerm
  split_ifs with hq
  · have hq1 : 1 ≤ q := by omega
    rw [abs_div, abs_of_pos (pow_sub_one_pos hB hq1)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by exact_mod_cast hq1)
      (natCast_le_pow_sub_one hB q)
  · simp only [abs_zero]
    positivity

/-- Reciprocal summability implies convergence of the Lambert series in Lemma.
-/
theorem summable_lambertTerm (hB : 2 ≤ B) (hc : Summable fun q : ℕ => |(c q : ℝ)| / q) :
    Summable (lambertTerm B c) :=
  Summable.of_norm_bounded hc fun q => by
    rw [Real.norm_eq_abs]
    exact abs_lambertTerm_le hB q

/-- The approximation budget `δ(M)` in Lemma is nonnegative.
-/
theorem lambertDelta_nonneg (c : ℕ → ℤ) (M : ℕ) : 0 ≤ lambertDelta c M := by
  unfold lambertDelta
  refine mul_nonneg (by norm_num) (tsum_nonneg fun q => ?_)
  split_ifs
  · positivity
  · exact le_rfl

/-- Summability of the tail weights `q ↦ [M < q] |c_q| r_q(n)`. -/
theorem summable_tail_orbRem (hB : 2 ≤ B) (hc : Summable fun q : ℕ => |(c q : ℝ)| / q)
    (M n : ℕ) :
    Summable fun q : ℕ => if M < q then |(c q : ℝ)| * orbRem B q n else 0 := by
  refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) (hc.mul_left ((B : ℝ) ^ n))
  · split_ifs with h
    · exact mul_nonneg (abs_nonneg _) (orbRem_nonneg hB (by omega) n)
    · exact le_rfl
  · split_ifs with h
    · have hq : 1 ≤ q := by omega
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
      calc |(c q : ℝ)| * orbRem B q n ≤ |(c q : ℝ)| * ((B : ℝ) ^ n / q) :=
            mul_le_mul_of_nonneg_left (orbRem_le hB hq n) (abs_nonneg _)
        _ = (B : ℝ) ^ n * (|(c q : ℝ)| / q) := by ring
    · positivity

/-! ### The pointwise bound -/

/-- `d_𝕋(B^n β, B^n β^{(≤M)}) ≤ ∑_{q > M} |c_q| B^{n mod q}/(B^q - 1)`. -/
theorem circDist_lambert_le (hB : 2 ≤ B) (hc : Summable fun q : ℕ => |(c q : ℝ)| / q)
    {M : ℕ} (hM : 2 ≤ M) (n : ℕ) :
    circDist ((B : ℝ) ^ n * lambert B c) ((B : ℝ) ^ n * lambertTrunc B c M) ≤
      ∑' q : ℕ, if M < q then |(c q : ℝ)| * orbRem B q n else 0 := by
  set A : ℕ → ℝ := fun q => if M < q then (c q : ℝ) * orbRem B q n else 0 with hAdef
  set Z : ℕ → ℝ := fun q => if M < q then ((c q * orbInt B q n : ℤ) : ℝ) else 0 with hZdef
  set T : ℕ → ℝ := fun q => if M < q then lambertTerm B c q else 0 with hTdef
  set L : ℕ → ℝ := fun q => if M < q then 0 else lambertTerm B c q with hLdef
  have hAbs : Summable fun q : ℕ => if M < q then |(c q : ℝ)| * orbRem B q n else 0 :=
    summable_tail_orbRem hB hc M n
  have hAabs : ∀ q, |A q| = if M < q then |(c q : ℝ)| * orbRem B q n else 0 := by
    intro q
    simp only [hAdef]
    split_ifs with h
    · rw [abs_mul, abs_of_nonneg (orbRem_nonneg hB (by omega) n)]
    · exact abs_zero
  have hA : Summable A := by
    refine Summable.of_norm ?_
    simpa [Real.norm_eq_abs, hAabs] using hAbs
  have hZfin : ∀ q ∉ range (n + 1), Z q = 0 := by
    intro q hq
    simp only [hZdef]
    rw [mem_range, not_lt] at hq
    rw [orbInt_eq_zero (by omega : n < q)]
    simp
  have hZ : Summable Z := summable_of_ne_finset_zero hZfin
  have hLfin : ∀ q ∉ range (M + 1), L q = 0 := by
    intro q hq
    simp only [hLdef]
    rw [mem_range, not_lt] at hq
    rw [if_pos (by omega)]
  have hL : Summable L := summable_of_ne_finset_zero hLfin
  have hT : Summable T := by
    refine Summable.of_norm_bounded hc fun q => ?_
    simp only [hTdef, Real.norm_eq_abs]
    split_ifs
    · exact abs_lambertTerm_le hB q
    · simp only [abs_zero]
      positivity
  
  have hβ : lambert B c = lambertTrunc B c M + ∑' q, T q := by
    have h1 : lambert B c = ∑' q, (L q + T q) := by
      unfold lambert
      refine tsum_congr fun q => ?_
      simp only [hLdef, hTdef]
      split_ifs <;> simp
    have h2 : ∑ q ∈ range (M + 1), L q = lambertTrunc B c M := by
      unfold lambertTrunc
      refine sum_congr rfl fun q hq => ?_
      simp only [hLdef]
      rw [mem_range] at hq
      rw [if_neg (by omega)]
    rw [h1, Summable.tsum_add hL hT, tsum_eq_sum hLfin, h2]
  
  have hBT : ∀ q, (B : ℝ) ^ n * T q = A q + Z q := by
    intro q
    simp only [hTdef, hAdef, hZdef]
    split_ifs with h
    · have hq2 : 2 ≤ q := by omega
      rw [lambertTerm, if_pos hq2]
      exact pow_mul_lambert_term hB (by omega) n (c q)
    · simp
  have hdiff : (B : ℝ) ^ n * lambert B c - (B : ℝ) ^ n * lambertTrunc B c M =
      ∑' q, A q + ∑ q ∈ range (n + 1), Z q := by
    rw [hβ, mul_add, add_sub_cancel_left, ← tsum_mul_left]
    simp_rw [hBT]
    rw [Summable.tsum_add hA hZ, tsum_eq_sum hZfin]
  
  set K : ℤ := ∑ q ∈ range (n + 1), if M < q then c q * orbInt B q n else 0 with hKdef
  have hKcast : (K : ℝ) = ∑ q ∈ range (n + 1), Z q := by
    simp [hKdef, hZdef]
  calc circDist ((B : ℝ) ^ n * lambert B c) ((B : ℝ) ^ n * lambertTrunc B c M)
      ≤ |(B : ℝ) ^ n * lambert B c - (B : ℝ) ^ n * lambertTrunc B c M - K| :=
        circDist_le_abs_sub_int _ _ K
    _ = |∑' q, A q| := by rw [hdiff, hKcast, add_sub_cancel_right]
    _ ≤ ∑' q, |A q| := by
        have h := norm_tsum_le_tsum_norm (f := A) (by simpa [Real.norm_eq_abs, hAabs] using hAbs)
        simpa [Real.norm_eq_abs] using h
    _ = ∑' q : ℕ, if M < q then |(c q : ℝ)| * orbRem B q n else 0 := by
        congr 1
        funext q
        exact hAabs q

/-! ### Averages of `r_q` -/

/-- Summing a periodic function over complete periods, as used in Lemma.
-/
theorem sum_range_mul_mod (g : ℕ → ℝ) (q : ℕ) :
    ∀ k : ℕ, ∑ n ∈ range (q * k), g (n % q) = k * ∑ r ∈ range q, g r
  | 0 => by simp
  | k + 1 => by
    rw [mul_add, mul_one, sum_range_add, sum_range_mul_mod g q k]
    have hblock : ∑ x ∈ range q, g ((q * k + x) % q) = ∑ r ∈ range q, g r := by
      refine sum_congr rfl fun x hx => ?_
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.1 hx)]
    rw [hblock]
    push_cast
    ring

/-- Elementary geometric-sum bound for the incomplete period in Lemma.
-/
theorem sum_range_pow_le (hB : 2 ≤ B) :
    ∀ N : ℕ, ∑ n ∈ range (N + 1), (B : ℝ) ^ n ≤ 2 * (B : ℝ) ^ N
  | 0 => by norm_num
  | N + 1 => by
    rw [sum_range_succ]
    have ih := sum_range_pow_le hB N
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
    have hpow : 2 * (B : ℝ) ^ N ≤ (B : ℝ) ^ (N + 1) := by
      rw [pow_succ]
      nlinarith [pow_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B) N]
    linarith

/-- `∑_{n=1}^{N} B^{n mod q}/(B^q - 1) ≤ 4N/q`. -/
theorem sum_orbRem_le (hB : 2 ≤ B) {q : ℕ} (hq : 1 ≤ q) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, orbRem B q n ≤ 4 * N / q := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hD := pow_sub_one_pos hB hq
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  rcases le_or_gt q N with hqN | hNq
  · 
    set k := N / q + 1 with hk
    have hsub : Icc 1 N ⊆ range (q * k) := by
      intro n hn
      rw [mem_Icc] at hn
      rw [mem_range, hk, mul_add, mul_one]
      have h1 := Nat.div_add_mod N q
      have h2 := Nat.mod_lt N (by omega : q > 0)
      linarith [hn.2]
    have hperiod : ∑ r ∈ range q, (B : ℝ) ^ r / ((B : ℝ) ^ q - 1) ≤ 1 := by
      rw [← sum_div, div_le_one₀ hD]
      have hsum : 0 ≤ ∑ r ∈ range q, (B : ℝ) ^ r :=
        sum_nonneg fun r _ => pow_nonneg (Nat.cast_nonneg B) r
      nlinarith [geom_sum_mul (B : ℝ) q]
    have hfull : ∑ n ∈ range (q * k), orbRem B q n ≤ k := by
      have := sum_range_mul_mod (fun r => (B : ℝ) ^ r / ((B : ℝ) ^ q - 1)) q k
      unfold orbRem
      rw [this]
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hkle : (k : ℝ) ≤ 2 * N / q := by
      rw [hk]
      push_cast
      have h1 : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / q := Nat.cast_div_le
      have h2 : (1 : ℝ) ≤ (N : ℝ) / q := by
        rw [le_div_iff₀ hqpos, one_mul]
        exact_mod_cast hqN
      have : (2 : ℝ) * N / q = N / q + N / q := by ring
      linarith
    calc ∑ n ∈ Icc 1 N, orbRem B q n ≤ ∑ n ∈ range (q * k), orbRem B q n :=
          sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => orbRem_nonneg hB hq n
      _ ≤ k := hfull
      _ ≤ 2 * N / q := hkle
      _ ≤ 4 * N / q := by
          apply div_le_div_of_nonneg_right _ hqpos.le
          have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          linarith
  · 
    have hmod : ∀ n ∈ Icc 1 N, orbRem B q n = (B : ℝ) ^ n / ((B : ℝ) ^ q - 1) := by
      intro n hn
      rw [mem_Icc] at hn
      unfold orbRem
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [sum_congr rfl hmod, ← sum_div]
    have hsub : ∑ n ∈ Icc 1 N, (B : ℝ) ^ n ≤ 2 * (B : ℝ) ^ N := by
      refine le_trans ?_ (sum_range_pow_le hB N)
      refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => by positivity)
      rw [mem_Icc] at hn
      rw [mem_range]
      omega
    have hDbig : (B : ℝ) ^ q / 2 ≤ (B : ℝ) ^ q - 1 := by
      have := two_le_pow_of_two_le hB hq
      linarith
    
    obtain ⟨t, rfl⟩ : ∃ t, q = N + t := ⟨q - N, by omega⟩
    have ht : 1 ≤ t := by omega
    have hcount : ((N + t : ℕ) : ℝ) ≤ (N : ℝ) * (B : ℝ) ^ t := by
      have h1 : t < 2 ^ t := Nat.lt_two_pow_self
      have h2 : 2 ^ t ≤ B ^ t := Nat.pow_le_pow_left hB t
      have h3 : N + t ≤ N * B ^ t := by nlinarith
      exact_mod_cast h3
    have hBNpos : (0 : ℝ) < (B : ℝ) ^ N := by positivity
    have hBt : (B : ℝ) ^ (N + t) = (B : ℝ) ^ N * (B : ℝ) ^ t := pow_add _ _ _
    have hDpos : 0 < (B : ℝ) ^ (N + t) - 1 := hD
    rw [div_le_div_iff₀ hDpos hqpos]
    
    have hstep : (∑ n ∈ Icc 1 N, (B : ℝ) ^ n) * ((N + t : ℕ) : ℝ) ≤
        2 * (B : ℝ) ^ N * ((N : ℝ) * (B : ℝ) ^ t) :=
      mul_le_mul hsub hcount (by positivity) (by positivity)
    have hfinal : 2 * (B : ℝ) ^ N * ((N : ℝ) * (B : ℝ) ^ t) ≤
        4 * N * ((B : ℝ) ^ (N + t) - 1) := by
      rw [hBt] at hDbig ⊢
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    linarith

/-! ### Lemma
-/

/-- Partial sums of the circle distances. -/
theorem sum_circDist_lambert_le (hB : 2 ≤ B) (hc : Summable fun q : ℕ => |(c q : ℝ)| / q)
    {M : ℕ} (hM : 2 ≤ M) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N,
      circDist ((B : ℝ) ^ n * lambert B c) ((B : ℝ) ^ n * lambertTrunc B c M) ≤
        lambertDelta c M * N := by
  have hsumm : ∀ n ∈ Icc 1 N,
      Summable fun q : ℕ => if M < q then |(c q : ℝ)| * orbRem B q n else 0 :=
    fun n _ => summable_tail_orbRem hB hc M n
  calc ∑ n ∈ Icc 1 N,
        circDist ((B : ℝ) ^ n * lambert B c) ((B : ℝ) ^ n * lambertTrunc B c M)
      ≤ ∑ n ∈ Icc 1 N, ∑' q : ℕ, if M < q then |(c q : ℝ)| * orbRem B q n else 0 :=
        sum_le_sum fun n _ => circDist_lambert_le hB hc hM n
    _ = ∑' q : ℕ, ∑ n ∈ Icc 1 N, if M < q then |(c q : ℝ)| * orbRem B q n else 0 :=
        (Summable.tsum_finsetSum hsumm).symm
    _ ≤ ∑' q : ℕ, (4 * N) * (if M < q then |(c q : ℝ)| / q else 0) := by
        refine Summable.tsum_le_tsum (fun q => ?_) ?_ ?_
        · split_ifs with h
          · have hq : 1 ≤ q := by omega
            rw [← mul_sum]
            calc |(c q : ℝ)| * ∑ n ∈ Icc 1 N, orbRem B q n
                ≤ |(c q : ℝ)| * (4 * N / q) :=
                  mul_le_mul_of_nonneg_left (sum_orbRem_le hB hq hN) (abs_nonneg _)
              _ = 4 * N * (|(c q : ℝ)| / q) := by ring
          · simp
        · exact summable_sum fun n hn => hsumm n hn
        · refine Summable.mul_left _ ?_
          refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) hc
          · split_ifs
            · positivity
            · exact le_rfl
          · split_ifs
            · exact le_rfl
            · positivity
    _ = lambertDelta c M * N := by
        rw [tsum_mul_left, lambertDelta]
        ring

/-- **Lemma, (5.1).**
-/
theorem lemma_5_1_ordinary (hB : 2 ≤ B) (hc : Summable fun q : ℕ => |(c q : ℝ)| / q)
    {M : ℕ} (hM : 2 ≤ M) {N : ℕ} (hN : 1 ≤ N) :
    (1 / (N : ℝ)) * ∑ n ∈ Icc 1 N,
      circDist ((B : ℝ) ^ n * lambert B c) ((B : ℝ) ^ n * lambertTrunc B c M) ≤
        lambertDelta c M := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h := sum_circDist_lambert_le hB hc hM hN
  rw [one_div, inv_mul_le_iff₀ hNpos]
  linarith

/-- **Lemma, (5.2).**
-/
theorem lemma_5_1_log (hB : 2 ≤ B) (hc : Summable fun q : ℕ => |(c q : ℝ)| / q)
    {M : ℕ} (hM : 2 ≤ M) {A C : ℝ} (hA : 2 ≤ A) (hAC : A < C) :
    (1 / Real.log (C / A)) * ∑ n ∈ Ioc ⌊A⌋₊ ⌊C⌋₊, (1 / (n : ℝ)) *
      circDist ((B : ℝ) ^ n * lambert B c) ((B : ℝ) ^ n * lambertTrunc B c M) ≤
        lambertDelta c M * (1 + 1 / Real.log (C / A)) := by
  set d : ℕ → ℝ := fun n =>
    circDist ((B : ℝ) ^ n * lambert B c) ((B : ℝ) ^ n * lambertTrunc B c M) with hd
  have hApos : 0 < A := by linarith
  have hL : 0 < Real.log (C / A) := Real.log_pos (by rw [one_lt_div hApos]; exact hAC)
  have hδ := lambertDelta_nonneg c M
  have hsum_le : ∑ n ∈ Ioc ⌊A⌋₊ ⌊C⌋₊, (1 / (n : ℝ)) * d n ≤
      lambertDelta c M * (1 + Real.log (C / A)) := by
    have hrw : ∑ n ∈ Ioc ⌊A⌋₊ ⌊C⌋₊, (1 / (n : ℝ)) * d n = ∑ n ∈ Ioc ⌊A⌋₊ ⌊C⌋₊, d n / n :=
      sum_congr rfl fun n _ => by ring
    rw [hrw]
    rcases le_or_gt (⌊A⌋₊ + 1) ⌊C⌋₊ with hac | hca
    · have habel := abel_bound d (fun n => circDist_nonneg _ _) (lambertDelta c M)
        (fun N hN => sum_circDist_lambert_le hB hc hM hN)
        ⌊A⌋₊ ⌊C⌋₊ hac
      have htail := sum_Ico_inv_succ_le_log ⌊A⌋₊ ⌊C⌋₊ hac
      have hC1 : ((⌊C⌋₊ : ℕ) : ℝ) ≤ C := Nat.floor_le (by linarith)
      have hA1 : A < (⌊A⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one A
      have hCpos : (0 : ℝ) < ⌊C⌋₊ := by
        have : 1 ≤ ⌊C⌋₊ := by omega
        exact_mod_cast this
      have hlogC : Real.log (⌊C⌋₊ : ℝ) ≤ Real.log C := Real.log_le_log hCpos hC1
      have hlogA : Real.log A ≤ Real.log ((⌊A⌋₊ : ℝ) + 1) :=
        Real.log_le_log hApos hA1.le
      have hlogCA : Real.log (C / A) = Real.log C - Real.log A :=
        Real.log_div (by linarith) hApos.ne'
      have hT : ∑ k ∈ Ico (⌊A⌋₊ + 1) ⌊C⌋₊, (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log (C / A) := by
        rw [hlogCA]
        linarith
      calc ∑ n ∈ Ioc ⌊A⌋₊ ⌊C⌋₊, d n / n
          ≤ lambertDelta c M * (1 + ∑ k ∈ Ico (⌊A⌋₊ + 1) ⌊C⌋₊, (1 : ℝ) / ((k : ℝ) + 1)) :=
            habel
        _ ≤ lambertDelta c M * (1 + Real.log (C / A)) :=
            mul_le_mul_of_nonneg_left (by linarith) hδ
    · have hempty : Ioc ⌊A⌋₊ ⌊C⌋₊ = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
      rw [hempty, sum_empty]
      exact mul_nonneg hδ (by linarith)
  calc (1 / Real.log (C / A)) * ∑ n ∈ Ioc ⌊A⌋₊ ⌊C⌋₊, (1 / (n : ℝ)) * d n
      ≤ (1 / Real.log (C / A)) * (lambertDelta c M * (1 + Real.log (C / A))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = lambertDelta c M * (1 + 1 / Real.log (C / A)) := by
        field_simp
        ring

end LambertDigits.Averages
