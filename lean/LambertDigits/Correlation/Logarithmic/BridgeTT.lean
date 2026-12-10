import LambertDigits.Correlation.Logarithmic.Assumptions
import LambertDigits.Correlation.Logarithmic.FubiniLog
import LambertDigits.Correlation.Logarithmic.PrimeDistanceHalf
import LambertDigits.Foundations.Canonical.PrimeInputs.Reduction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

/-! # Bridge theorems `TaoTeraevainen31ii → hStar` and `hStar → hStarMin`

Proves without `sorry` and without new axioms:
1. `extendMultiplicative`: multiplicative extension of `g₁, g₂` above `2Z`
   by `e(±ϑ)` at primes `p > 2Z` (and `1` at higher prime powers), preserving
   `OneBoundedMultiplicative` and leaving `logCorrelation g₁ g₂ h Z` unchanged.
2. `bridge_tt_to_h_star`: `LambertDigits.PrimeInputs.TaoTeraevainen31ii → primeDistanceFactor → hStar`.
3. `h_star_implies_h_star_min`: `hStar → hStarMin`.
4. `bridge_tt_to_h_star_min`: `LambertDigits.PrimeInputs.TaoTeraevainen31ii → LambertDigits.PrimeInputs.primeDistance → hStarMin`
   (a direct interface to the existing `LambertDigits.PrimeInputs.primeDistance` without changing the prefactor).
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.Correlation.Logarithmic

/-! ## 1. Multiplicative extension above `R` -/

/-- Prime-power value for the multiplicative extension above the threshold `R`. -/
def primePowerValue (g : ℕ → ℂ) (R ϑ : ℝ) (p k : ℕ) : ℂ :=
  if (p : ℝ) ≤ R then g (p ^ k)
  else if k = 1 then LambertDigits.Collision.ePhase ϑ else 1

/-- Multiplicative extension of a function `g` above `R`:
agrees with `g n` for `1 ≤ n ≤ R` and satisfies `g'(p) = e(ϑ)` for all primes `p > R`. -/
def extendMultiplicative (g : ℕ → ℂ) (R ϑ : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then g 0
  else n.factorization.prod (primePowerValue g R ϑ)

/-- Every multiplicative function `g` satisfies
`∏_{p ∈ s} g(p^{k(p)}) = g(∏_{p ∈ s} p^{k(p)})` when `s` contains only primes. -/
theorem prod_prime_pow_eq_of_multiplicative
    {g : ℕ → ℂ} (h1 : g 1 = 1)
    (hmul : ∀ m n : ℕ, Nat.Coprime m n → g (m * n) = g m * g n)
    (k : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, g (p ^ k p)) = g (∏ p ∈ s, p ^ k p) := by
  induction s using Finset.induction with
  | empty =>
    simp [h1]
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hs a (mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih hs_prime]
    have hcop : Nat.Coprime (a ^ k a) (∏ p ∈ s, p ^ k p) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.prod_right
      intro p hp
      apply Nat.Coprime.pow_right
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes ha_prime (hs_prime p hp)).mpr hne
    exact (hmul _ _ hcop).symm

/-- `extendMultiplicative` preserves `OneBoundedMultiplicative`. -/
theorem extend_multiplicative_one_bounded_multiplicative
    {g : ℕ → ℂ} (hg : LambertDigits.Collision.OneBoundedMultiplicative g) (R ϑ : ℝ) :
    LambertDigits.Collision.OneBoundedMultiplicative (extendMultiplicative g R ϑ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold extendMultiplicative
    split_ifs with hn
    · exact hg.1 0
    · rw [Finsupp.prod, norm_prod]
      apply Finset.prod_le_one₀
      · intro p _; exact norm_nonneg _
      · intro p _
        unfold primePowerValue
        split_ifs
        · exact hg.1 _
        · rw [LambertDigits.PrimeInputs.norm_ePhase]
        · simp
  · unfold extendMultiplicative
    simp
  · intro m n hcop
    by_cases hm : m = 0
    · subst hm
      have hn1 : n = 1 := by simpa [Nat.Coprime] using hcop
      subst hn1
      simp [extendMultiplicative]
    · by_cases hn : n = 0
      · subst hn
        have hm1 : m = 1 := by simpa [Nat.Coprime] using hcop
        subst hm1
        simp [extendMultiplicative]
      · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        simp only [extendMultiplicative, hm, hn, hmn, ↓reduceIte]
        rw [Nat.factorization_mul hm hn]
        have hdisj : Disjoint m.factorization.support n.factorization.support := by
          rw [Nat.support_factorization, Nat.support_factorization]
          exact hcop.disjoint_primeFactors
        rw [Finsupp.prod, Finsupp.prod, Finsupp.prod]
        have hsupp : (m.factorization + n.factorization).support =
            m.factorization.support ∪ n.factorization.support := by
          ext p
          simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]
          omega
        rw [hsupp, Finset.prod_union hdisj]
        congr 1
        · apply Finset.prod_congr rfl; intro p hp
          have hp0 : n.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hp)
          simp [hp0]
        · apply Finset.prod_congr rfl; intro p hp
          have hp0 : m.factorization p = 0 :=
            Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hp)
          simp [hp0]

/-- For `n ≤ R`, `extendMultiplicative g R ϑ n` agrees exactly with `g n`. -/
theorem extend_multiplicative_eq_of_le
    {g : ℕ → ℂ} (hg : LambertDigits.Collision.OneBoundedMultiplicative g)
    {R : ℝ} (ϑ : ℝ) {n : ℕ} (hnR : (n : ℝ) ≤ R) :
    extendMultiplicative g R ϑ n = g n := by
  by_cases hn : n = 0
  · simp [extendMultiplicative, hn]
  · simp only [extendMultiplicative, hn, ↓reduceIte, Finsupp.prod]
    have hcongr :
        ∏ p ∈ n.factorization.support, primePowerValue g R ϑ p (n.factorization p) =
        ∏ p ∈ n.factorization.support, g (p ^ n.factorization p) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hdiv : p ∣ n := Nat.dvd_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
      have hple : (p : ℝ) ≤ R := by
        have h1 : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
        exact (Nat.cast_le.mpr h1).trans hnR
      simp [primePowerValue, hple]
    rw [hcongr]
    have hs_prime : ∀ p ∈ n.factorization.support, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
    rw [prod_prime_pow_eq_of_multiplicative hg.2.1 hg.2.2 (fun p => n.factorization p)
      n.factorization.support hs_prime]
    have hfac : ∏ p ∈ n.factorization.support, p ^ n.factorization p = n :=
      Nat.prod_factorization_pow_eq_self hn
    rw [hfac]

/-- For every prime `p > R`, one has `extendMultiplicative g R ϑ p = e(ϑ)`. -/
theorem extend_multiplicative_prime_gt
    (g : ℕ → ℂ) {R ϑ : ℝ} {p : ℕ} (hp : p.Prime) (hpR : R < (p : ℝ)) :
    extendMultiplicative g R ϑ p = LambertDigits.Collision.ePhase ϑ := by
  simp only [extendMultiplicative, hp.ne_zero, ↓reduceIte, hp.factorization]
  rw [Finsupp.prod_single_index]
  · simp [primePowerValue, not_le.mpr hpR]
  · simp [primePowerValue, not_le.mpr hpR]

/-- Logarithmic correlation is unchanged by extension above `2Z`
whenever `⌊Z⌋₊ + h ≤ 2Z`. -/
theorem log_correlation_extend_eq
    {g₁ g₂ : ℕ → ℂ} (hg₁ : LambertDigits.Collision.OneBoundedMultiplicative g₁)
    (hg₂ : LambertDigits.Collision.OneBoundedMultiplicative g₂)
    {h : ℕ} {Z ϑ : ℝ} (hZ : 0 ≤ Z) (hZh : (⌊Z⌋₊ : ℝ) + (h : ℝ) ≤ 2 * Z) :
    logCorrelation (extendMultiplicative g₁ (2 * Z) ϑ)
      (extendMultiplicative g₂ (2 * Z) (-ϑ)) h Z =
    logCorrelation g₁ g₂ h Z := by
  unfold logCorrelation
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have hn_le : (n : ℝ) ≤ (⌊Z⌋₊ : ℝ) := by exact_mod_cast (mem_Icc.mp hn).2
  have hn2Z : (n : ℝ) ≤ 2 * Z := hn_le.trans ((Nat.floor_le hZ).trans (by linarith))
  have hnh2Z : ((n + h : ℕ) : ℝ) ≤ 2 * Z := by
    push_cast
    linarith
  rw [extend_multiplicative_eq_of_le hg₁ ϑ hnh2Z,
      extend_multiplicative_eq_of_le hg₂ (-ϑ) hn2Z]

/-! ## 2. Harmonic bound and square-root dyadic telescoping -/

/-- Elementary upper bound for the harmonic sum: `∑_{1 ≤ n ≤ M} 1/n ≤ 1 + log M`. -/
theorem sum_inv_Icc_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm)]
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
        Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne', inv_div] at hlog
      have hsub : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      linarith
    linarith

/-- For `u ≥ 1`, `W = 1`, `b = 0`, `h₁ = h`, `h₂ = 0`,
`normalizedCorrelation` agrees exactly with `dyadicMean`. -/
theorem normalized_correlation_w1_eq_dyadic_mean
    (g₁ g₂ : ℕ → ℂ) (h : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    LambertDigits.Collision.normalizedCorrelation g₁ g₂ 1 0 (h : ℤ) 0 u =
      dyadicMean (fun n => g₁ (n + h) * g₂ n) u := by
  unfold LambertDigits.Collision.normalizedCorrelation dyadicMean
  simp only [Nat.cast_one]
  congr 1
  have hfilt : (Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊).filter
      (fun n : ℕ => (n : ℤ) % (1 : ℤ) = (0 : ℤ) % (1 : ℤ)) =
      Finset.Ioc ⌊u⌋₊ ⌊2 * u⌋₊ := by
    apply Finset.filter_true_of_mem
    intro n _; simp
  rw [hfilt]
  apply Finset.sum_congr rfl
  intro n hn
  have hnpos : 1 ≤ n := by
    have h1 : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu)
    exact le_trans h1 (Nat.le_of_lt (mem_Ioc.mp hn).1)
  have hn_int : (0 : ℤ) < (n : ℤ) := by omega
  have hnh_int : (0 : ℤ) < (n : ℤ) + (h : ℤ) := by omega
  simp only [LambertDigits.Collision.integerValuedExtension, hn_int, hnh_int, ↓reduceIte, add_zero]
  have htoNat1 : ((n : ℤ) + (h : ℤ)).toNat = n + h := by omega
  have htoNat2 : ((n : ℤ)).toNat = n := by omega
  rw [htoNat1, htoNat2]

/-- Scale sequence `X_k = Z^{(1/2)^k}` for the square-root dyadic decomposition. -/
def rootScale (Z : ℝ) (k : ℕ) : ℝ :=
  Z ^ ((1 / 2 : ℝ) ^ k)

theorem root_scale_zero (Z : ℝ) : rootScale Z 0 = Z := by
  simp [rootScale]

theorem root_scale_succ {Z : ℝ} (hZ : 0 ≤ Z) (k : ℕ) :
    rootScale Z (k + 1) = Real.sqrt (rootScale Z k) := by
  unfold rootScale
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hZ, pow_succ]

theorem log_root_scale {Z : ℝ} (hZ : 0 < Z) (k : ℕ) :
    Real.log (rootScale Z k) = (1 / 2 : ℝ) ^ k * Real.log Z := by
  unfold rootScale
  rw [Real.log_rpow hZ]

theorem one_lt_root_scale {Z : ℝ} (hZ : 1 < Z) (k : ℕ) :
    1 < rootScale Z k := by
  unfold rootScale
  exact Real.one_lt_rpow hZ (by positivity)

theorem root_scale_succ_le {Z : ℝ} (hZ : 1 ≤ Z) (k : ℕ) :
    rootScale Z (k + 1) ≤ rootScale Z k := by
  rw [root_scale_succ (by linarith)]
  have h1 : 1 ≤ rootScale Z k := Real.one_le_rpow hZ (by positivity)
  exact Real.sqrt_le_self_iff.mpr (Or.inr h1)

theorem root_scale_antitone {Z : ℝ} (hZ : 1 ≤ Z) {i j : ℕ} (hij : i ≤ j) :
    rootScale Z j ≤ rootScale Z i := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact (root_scale_succ_le hZ _).trans ih

theorem root_scale_le_self {Z : ℝ} (hZ : 1 ≤ Z) (k : ℕ) :
    rootScale Z k ≤ Z := by
  simpa [root_scale_zero] using root_scale_antitone hZ (Nat.zero_le k)

theorem integrable_on_root_scale_tail
    {F : ℝ → ℝ} {Z : ℝ} (hZ : 1 < Z) (m : ℕ)
    (hInt : ∀ k < m, IntegrableOn F (Set.Icc (rootScale Z (k + 1)) (rootScale Z k))) :
    IntegrableOn F (Set.Icc (rootScale Z m) Z) := by
  induction m with
  | zero =>
    rw [root_scale_zero, Set.Icc_self]
    exact integrableOn_singleton (hx := by simp)
  | succ r ihr =>
    have hr1 : rootScale Z (r + 1) ≤ rootScale Z r := root_scale_succ_le hZ.le r
    have hr2 : rootScale Z r ≤ Z := root_scale_le_self hZ.le r
    have hU : Set.Icc (rootScale Z (r + 1)) Z =
        Set.Icc (rootScale Z (r + 1)) (rootScale Z r) ∪ Set.Icc (rootScale Z r) Z :=
      (Set.Icc_union_Icc_eq_Icc hr1 hr2).symm
    rw [hU]
    exact (hInt r (Nat.lt_succ_self r)).union (ihr (fun k hk => hInt k (Nat.lt_succ_of_lt hk)))

/-- Telescoping the integral over `[X_K, Z]` into `K` square-root dyadic
integrals over `[√(X_k), X_k]`. -/
theorem set_integral_icc_root_scale_split
    {F : ℝ → ℝ} {Z : ℝ} (hZ : 1 < Z) (K : ℕ)
    (hInt : ∀ k < K, IntegrableOn F (Set.Icc (rootScale Z (k + 1)) (rootScale Z k))) :
    ∫ u in Set.Icc (rootScale Z K) Z, F u =
      ∑ k ∈ Finset.range K, ∫ u in Set.Icc (rootScale Z (k + 1)) (rootScale Z k), F u := by
  induction K with
  | zero =>
    rw [root_scale_zero, Finset.sum_range_zero, Set.Icc_self]
    simp
  | succ m ih =>
    have hle1 : rootScale Z (m + 1) ≤ rootScale Z m := root_scale_succ_le hZ.le m
    have hle2 : rootScale Z m ≤ Z := root_scale_le_self hZ.le m
    have hInt_m : IntegrableOn F (Set.Icc (rootScale Z (m + 1)) (rootScale Z m)) :=
      hInt m (Nat.lt_succ_self m)
    have hInt_tail : IntegrableOn F (Set.Icc (rootScale Z m) Z) :=
      integrable_on_root_scale_tail hZ m (fun k hk => hInt k (Nat.lt_succ_of_lt hk))
    have hsplit : ∫ u in Set.Icc (rootScale Z (m + 1)) Z, F u =
        (∫ u in Set.Icc (rootScale Z (m + 1)) (rootScale Z m), F u) +
        (∫ u in Set.Icc (rootScale Z m) Z, F u) := by
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (hle1.trans hle2),
          ← intervalIntegral.integral_of_le hle1,
          ← intervalIntegral.integral_of_le hle2]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hle1).mpr hInt_m)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hle2).mpr hInt_tail)).symm
    rw [hsplit, Finset.sum_range_succ, ih (fun k hk => hInt k (Nat.lt_succ_of_lt hk)), add_comm]

/-- Main reduction lemma for the bridge: if the logarithmic mean of the
normalized correlation is bounded by `δ` at every square-root dyadic scale
`X_k` (`k < K`), then `‖logCorrelation g₁ g₂ h Z‖ ≤ 2 δ + 6 / log Z + (1/2)^K`. -/
theorem norm_log_correlation_le_of_root_scale_bound
    (g₁ g₂ : ℕ → ℂ) (hg₁ : ∀ n, ‖g₁ n‖ ≤ 1) (hg₂ : ∀ n, ‖g₂ n‖ ≤ 1)
    {h K : ℕ} {Z δ : ℝ} (hZ : 1 < Z) (hδ : 0 ≤ δ)
    (hBound : ∀ k < K,
      LambertDigits.Collision.logarithmicMean
        (fun u => ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ 1 0 (h : ℤ) 0 u‖)
        (rootScale Z k) ≤ δ) :
    ‖logCorrelation g₁ g₂ h Z‖ ≤ 2 * δ + 6 / Real.log Z + (1 / 2 : ℝ) ^ K := by
  let a : ℕ → ℂ := fun n => g₁ (n + h) * g₂ n
  have ha : ∀ n, ‖a n‖ ≤ 1 := fun n => by
    dsimp [a]
    rw [norm_mul]
    exact (mul_le_mul (hg₁ (n + h)) (hg₂ n) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let U := rootScale Z K
  have hU1 : 1 ≤ U := (one_lt_root_scale hZ K).le
  have hUZ : U ≤ Z := root_scale_le_self hZ.le K
  have hlogZ : 0 < Real.log Z := Real.log_pos hZ
  have hflU : 1 ≤ ⌊U⌋₊ := Nat.le_floor (by exact_mod_cast hU1)
  have hflUZ : ⌊U⌋₊ ≤ ⌊Z⌋₊ := Nat.floor_mono hUZ
  have hsplit_sum :
      ∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, a n / (n : ℂ) =
      (∑ n ∈ Finset.Icc 1 ⌊U⌋₊, a n / (n : ℂ)) +
      (∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊Z⌋₊, a n / (n : ℂ)) := by
    have hunion : Finset.Icc 1 ⌊U⌋₊ ∪ Finset.Ioc ⌊U⌋₊ ⌊Z⌋₊ = Finset.Icc 1 ⌊Z⌋₊ := by
      ext n
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 ⌊U⌋₊) (Finset.Ioc ⌊U⌋₊ ⌊Z⌋₊) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [mem_Icc] at hn1; rw [mem_Ioc] at hn2; omega
    rw [← hunion, Finset.sum_union hdisj]
  have hhead : ‖∑ n ∈ Finset.Icc 1 ⌊U⌋₊, a n / (n : ℂ)‖ ≤ 1 + Real.log U := by
    calc
      ‖∑ n ∈ Finset.Icc 1 ⌊U⌋₊, a n / (n : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, ‖a n / (n : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊U⌋₊, (1 : ℝ) / (n : ℝ) := by
          apply Finset.sum_le_sum; intro n _
          rw [norm_div, Complex.norm_natCast]
          exact div_le_div_of_nonneg_right (ha n) (Nat.cast_nonneg n)
      _ ≤ 1 + Real.log (⌊U⌋₊ : ℝ) := sum_inv_Icc_le_one_add_log hflU
      _ ≤ 1 + Real.log U := by
          have hfl_pos : (0 : ℝ) < (⌊U⌋₊ : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hflU)
          linarith [Real.log_le_log hfl_pos (Nat.floor_le (by linarith))]
  have hfub := norm_integral_dyadic_mean_sub_log_sum_le a ha hU1 hUZ
  have hInt_norm :
      ‖∫ u in Set.Icc U Z, dyadicMean a u / (u : ℂ)‖ ≤
      ∫ u in Set.Icc U Z, ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ 1 0 (h : ℤ) 0 u‖ / u := by
    calc
      ‖∫ u in Set.Icc U Z, dyadicMean a u / (u : ℂ)‖
        ≤ ∫ u in Set.Icc U Z, ‖dyadicMean a u / (u : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ u in Set.Icc U Z,
            ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ 1 0 (h : ℤ) 0 u‖ / u := by
          apply setIntegral_congr_fun measurableSet_Icc
          intro u hu
          dsimp only
          have hu1 : 1 ≤ u := hU1.trans hu.1
          rw [normalized_correlation_w1_eq_dyadic_mean g₁ g₂ h hu1,
              norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hInt_split :
      ∫ u in Set.Icc U Z,
        ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ 1 0 (h : ℤ) 0 u‖ / u =
      ∑ k ∈ Finset.range K,
        ∫ u in Set.Icc (Real.sqrt (rootScale Z k)) (rootScale Z k),
          ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ 1 0 (h : ℤ) 0 u‖ / u := by
    have hs := set_integral_icc_root_scale_split hZ K (F := fun u =>
      ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ 1 0 (h : ℤ) 0 u‖ / u) (by
        intro k _
        rw [root_scale_succ (by linarith)]
        exact LambertDigits.PrimeInputs.integrable_on_norm_correlation_div g₁ g₂ hg₁ hg₂ le_rfl 0 (h : ℤ) 0
          (one_lt_root_scale hZ k).le)
    rw [show U = rootScale Z K from rfl, hs]
    apply Finset.sum_congr rfl; intro k _
    rw [root_scale_succ (by linarith)]
  have hInt_bound :
      ∫ u in Set.Icc U Z,
        ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ 1 0 (h : ℤ) 0 u‖ / u ≤
      2 * δ * Real.log Z := by
    rw [hInt_split]
    calc
      ∑ k ∈ Finset.range K,
          ∫ u in Set.Icc (Real.sqrt (rootScale Z k)) (rootScale Z k),
            ‖LambertDigits.Collision.normalizedCorrelation g₁ g₂ 1 0 (h : ℤ) 0 u‖ / u
        ≤ ∑ k ∈ Finset.range K, δ * Real.log (rootScale Z k) := by
          apply Finset.sum_le_sum; intro k hk
          have hlk : 0 < Real.log (rootScale Z k) := Real.log_pos (one_lt_root_scale hZ k)
          have hbk := hBound k (mem_range.mp hk)
          unfold LambertDigits.Collision.logarithmicMean at hbk
          exact (div_le_iff₀ hlk).mp hbk
      _ = (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k) * (δ * Real.log Z) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _
          rw [log_root_scale (by linarith)]
          ring
      _ ≤ 2 * (δ * Real.log Z) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hδ hlogZ.le)
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
          have hrew : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
          linarith
      _ = 2 * δ * Real.log Z := by ring
  have htail : ‖∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊Z⌋₊, a n / (n : ℂ)‖ ≤ 2 * δ * Real.log Z + 5 := by
    have htri := norm_sub_le
      (∫ u in Set.Icc U Z, dyadicMean a u / (u : ℂ))
      ((∫ u in Set.Icc U Z, dyadicMean a u / (u : ℂ)) -
        ∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊Z⌋₊, a n / (n : ℂ))
    rw [sub_sub_cancel] at htri
    linarith
  have htot : ‖∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, a n / (n : ℂ)‖ ≤
      2 * δ * Real.log Z + 6 + Real.log U := by
    rw [hsplit_sum]
    have htri := norm_add_le
      (∑ n ∈ Finset.Icc 1 ⌊U⌋₊, a n / (n : ℂ))
      (∑ n ∈ Finset.Ioc ⌊U⌋₊ ⌊Z⌋₊, a n / (n : ℂ))
    linarith
  unfold logCorrelation
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogZ]
  rw [div_le_iff₀ hlogZ]
  have hlogU : Real.log U = (1 / 2 : ℝ) ^ K * Real.log Z := log_root_scale (by linarith) K
  have hmul : (2 * δ + 6 / Real.log Z + (1 / 2 : ℝ) ^ K) * Real.log Z =
      2 * δ * Real.log Z + 6 + (1 / 2 : ℝ) ^ K * Real.log Z := by
    field_simp [hlogZ.ne']
  linarith

/-! ## 3. Asymptotic lemmas for the square-root dyadic scales -/

/-- For `K = Nat.clog 2 ⌈λ_Z^3⌉₊`, one has `(1/2)^K ≤ λ_Z^(-3)`, and for
every `k < K`, `λ(X_k)` lies in `[(1/2) λ_Z, λ_Z]` (eventually for large `Z`). -/
theorem eventually_root_scale_lambda_bounds :
    ∀ᶠ Z : ℝ in atTop,
      1 < Z ∧ 2 ≤ LambertDigits.Collision.lambda Z ∧
      let K := Nat.clog 2 ⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊
      (1 / 2 : ℝ) ^ K ≤ 1 / (LambertDigits.Collision.lambda Z) ^ (3 : ℕ) ∧
      ∀ k < K,
        (1 / 2 : ℝ) * LambertDigits.Collision.lambda Z ≤ LambertDigits.Collision.lambda (rootScale Z k) ∧
        LambertDigits.Collision.lambda (rootScale Z k) ≤ LambertDigits.Collision.lambda Z := by
  have hlog_div : Tendsto (fun l : ℝ => Real.log l / l) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using
      Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (0 : ℝ) 1 one_ne_zero
  have hlim : Tendsto (fun Z : ℝ =>
      Real.log (LambertDigits.Collision.lambda Z) / LambertDigits.Collision.lambda Z) atTop (𝓝 0) :=
    hlog_div.comp LambertDigits.PrimeInputs.lambda_tendsto
  filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 2)),
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 2,
    hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))]
    with Z hZbig hl2 hratio
  have hZ1 : 1 < Z := by
    have h1 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    have h2 : (1 : ℝ) < Real.exp (Real.exp 2) := Real.one_lt_exp_iff.mpr (by positivity)
    exact h2.trans hZbig
  have hlogZ_pos : 0 < Real.log Z := Real.log_pos hZ1
  refine ⟨hZ1, hl2, ?_, ?_⟩
  · set K := Nat.clog 2 ⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊
    have hpow : (LambertDigits.Collision.lambda Z) ^ (3 : ℕ) ≤ (2 : ℝ) ^ K := by
      have h1 : (LambertDigits.Collision.lambda Z) ^ (3 : ℕ) ≤
          (⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊ ≤ 2 ^ K :=
        Nat.le_pow_clog (by norm_num : 1 < 2) _
      have h2r : (⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊ : ℝ) ≤ (2 : ℝ) ^ K := by
        exact_mod_cast h2
      exact h1.trans h2r
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hpow
  · intro k hk
    set K := Nat.clog 2 ⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊
    have h2k_lt : 2 ^ k < ⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊ :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp hk
    have h2k_le : (2 : ℝ) ^ k ≤ (LambertDigits.Collision.lambda Z) ^ (3 : ℕ) := by
      have hlt_nat : 2 ^ k ≤ ⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊ - 1 := Nat.le_pred_of_lt h2k_lt
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have hceil_pos : 1 ≤ ⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊ := le_trans h2k_pos h2k_lt.le
      have hlt_real : ((⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊ : ℝ) - 1) <
          (LambertDigits.Collision.lambda Z) ^ (3 : ℕ) := by
        have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (LambertDigits.Collision.lambda Z) ^ (3 : ℕ))
        linarith
      have hcast : ((2 ^ k : ℕ) : ℝ) ≤ (⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊ : ℝ) - 1 := by
        have := Nat.cast_le (α := ℝ).mpr hlt_nat
        rw [Nat.cast_sub hceil_pos, Nat.cast_one] at this
        exact this
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast.trans hlt_real.le
    have hlog_eq : Real.log (rootScale Z k) = Real.log Z / (2 : ℝ) ^ k := by
      rw [log_root_scale (by linarith), one_div_pow, one_div_mul_eq_div]
    have hlam_eq : LambertDigits.Collision.lambda (rootScale Z k) =
        LambertDigits.Collision.lambda Z - Real.log ((2 : ℝ) ^ k) := by
      unfold LambertDigits.Collision.lambda
      rw [hlog_eq, Real.log_div hlogZ_pos.ne' (by positivity)]
    constructor
    · rw [hlam_eq]
      have hlog2k : Real.log ((2 : ℝ) ^ k) ≤ 3 * Real.log (LambertDigits.Collision.lambda Z) := by
        calc
          Real.log ((2 : ℝ) ^ k)
            ≤ Real.log ((LambertDigits.Collision.lambda Z) ^ (3 : ℕ)) :=
              Real.log_le_log (by positivity) h2k_le
          _ = 3 * Real.log (LambertDigits.Collision.lambda Z) := by rw [Real.log_pow]; ring
      have h3log : 3 * Real.log (LambertDigits.Collision.lambda Z) ≤ (1 / 2 : ℝ) * LambertDigits.Collision.lambda Z := by
        have hmul := (div_le_iff₀ (by linarith : 0 < LambertDigits.Collision.lambda Z)).mp hratio
        linarith
      linarith
    · rw [hlam_eq]
      have hnn : 0 ≤ Real.log ((2 : ℝ) ^ k) := Real.log_nonneg (one_le_pow₀ (by norm_num))
      linarith

/-! ## 4. Bridge theorem `TaoTeraevainen31ii → hStar` -/

/-- **Bridge theorem:** the existing literature contract
`LambertDigits.PrimeInputs.TaoTeraevainen31ii`, together with `primeDistanceFactor` (proved
unconditionally from `LambertDigits.Primes.SiegelWalfisz` + `LambertDigits.Primes.ShortSums`), implies the minimal hypothesis `HStar`.
-/
theorem bridge_tt_to_h_star
    (hTT : LambertDigits.PrimeInputs.TaoTeraevainen31ii)
    (hPrim : primeDistanceFactor) :
    hStar := by
  obtain ⟨c, K_TT, C_E, C_K, H_TT, hc, hK, hCE, hCK, hH, hTT⟩ := hTT
  obtain ⟨c₁, hc₁, hPrim⟩ := hPrim (1 / 4) (by norm_num)
  let a := LambertDigits.PrimeInputs.choiceA c₁ c
  let C := 2 * C_E + C_K / 2
  have ha : 0 < a := LambertDigits.PrimeInputs.choice_a_pos hc₁ hc
  have hC : 0 < C := by dsimp [C]; positivity
  intro A hA ε hε
  obtain ⟨X_P, _hXP, hPrimA⟩ := hPrim (A + 1) (by linarith)
  obtain ⟨X_B, hBounds⟩ :=
    eventually_atTop.mp (LambertDigits.PrimeInputs.eventually_parameter_bounds hc₁ hc hH K_TT)
  let X_min := max (max X_P X_B) 2
  
  have hsqrt_tendsto : Tendsto (fun Z : ℝ => Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))
      atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (LambertDigits.PrimeInputs.lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  
  have hdecay_tendsto : Tendsto (fun Z : ℝ =>
      (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) *
        Real.exp (-a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun t : ℝ => t ^ (4 : ℝ) * Real.exp (-a * t)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 a ha
    have hcomp := (hbase.comp hsqrt_tendsto).const_mul (4 : ℝ)
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 0] with Z hl
    have hl2 : 0 ≤ (1 / 2 : ℝ) * LambertDigits.Collision.lambda Z := by linarith
    have hsq : Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z) ^ (4 : ℝ) =
        ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z) ^ (2 : ℕ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z) ^ (4 : ℕ) =
          (Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      rw [this, Real.sq_sqrt hl2]
    dsimp [Function.comp]
    rw [hsq]
    ring
  
  have hlog_decay : Tendsto (fun Z : ℝ =>
      (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) / Real.log Z) atTop (𝓝 0) := by
    have hbase : Tendsto (fun l : ℝ => l ^ (2 : ℝ) * Real.exp (-(1 : ℝ) * l)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 zero_lt_one
    have hcomp := hbase.comp LambertDigits.PrimeInputs.lambda_tendsto
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with Z hZ
    have hlog1 : 1 < Real.log Z := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hZ
    have hlogpos : 0 < Real.log Z := by linarith
    dsimp [Function.comp]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_one_mul,
        Real.exp_neg, LambertDigits.Collision.lambda, Real.exp_log hlogpos, div_eq_mul_inv]
  
  have hshift_tendsto : Tendsto (fun Z : ℝ =>
      (2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1) *
        Real.exp (-a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))) atTop (𝓝 0) := by
    have h1 := hdecay_tendsto.const_mul (2 : ℝ)
    have h2 : Tendsto (fun Z : ℝ =>
        Real.exp (-a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp (hsqrt_tendsto.const_mul_atTop ha))).congr
        (fun Z => by simp [neg_mul])
    have h3 := h1.add h2
    rw [mul_zero, add_zero] at h3
    refine h3.congr (fun Z => by ring)
  have hevent : ∀ᶠ Z : ℝ in atTop,
      Real.exp (Real.exp 1) ≤ Z ∧
      1 < Z ∧ 2 ≤ LambertDigits.Collision.lambda Z ∧
      (2 : ℝ) ^ A ≤ (1 / 2 : ℝ) * LambertDigits.Collision.lambda Z ∧
      Real.log (max 2 X_min) ≤ Real.exp ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z) ∧
      2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1 ≤ Z ∧
      2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1 ≤
        Real.exp (a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z)) ∧
      2 * C * Real.exp (-a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z)) ≤
        (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) ∧
      6 / Real.log Z ≤ (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) ∧
      1 / (LambertDigits.Collision.lambda Z) ^ (3 : ℕ) ≤ (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) ∧
      let K := Nat.clog 2 ⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊
      (1 / 2 : ℝ) ^ K ≤ 1 / (LambertDigits.Collision.lambda Z) ^ (3 : ℕ) ∧
      ∀ k < K,
        (1 / 2 : ℝ) * LambertDigits.Collision.lambda Z ≤ LambertDigits.Collision.lambda (rootScale Z k) ∧
        LambertDigits.Collision.lambda (rootScale Z k) ≤ LambertDigits.Collision.lambda Z := by
    have hZ_dom : ∀ᶠ Z : ℝ in atTop, 2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1 ≤ Z := by
      filter_upwards [hlog_decay.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        eventually_gt_atTop (Real.exp 2)] with Z hld hZe
      have hlogpos : 0 < Real.log Z := by
        have : 2 < Real.log Z := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hZe
        linarith
      have h1 : (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) ≤ Real.log Z / 4 := by
        have := (div_le_iff₀ hlogpos).mp hld; linarith
      have h2 : Real.log Z ≤ Z := (Real.log_le_sub_one_of_pos (by
        exact lt_trans (Real.exp_pos 2) hZe)).trans (by linarith)
      have h3 : (2 : ℝ) ≤ Z := by
        have : (2 : ℝ) < Real.exp 2 := by
          have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0); linarith
        linarith
      linarith
    filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 1)),
      eventually_root_scale_lambda_bounds,
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (2 * (2 : ℝ) ^ A),
      (Real.tendsto_exp_atTop.comp
        (LambertDigits.PrimeInputs.lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).eventually_ge_atTop
          (Real.log (max 2 X_min)),
      hZ_dom,
      hshift_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hdecay_tendsto.eventually (ge_mem_nhds (by positivity : 0 < ε / (6 * C))),
      hlog_decay.eventually (ge_mem_nhds (by positivity : 0 < ε / 18)),
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (3 / ε)]
      with Z hZee hws h2A hXmin hZdom hsh hdec hld hlε
    obtain ⟨hZ1, hl2, hpowK, hlamK⟩ := hws
    have hlogZ : 0 < Real.log Z := Real.log_pos hZ1
    have hlpos : 0 < LambertDigits.Collision.lambda Z := by linarith
    refine ⟨hZee, hZ1, hl2, by linarith, hXmin, hZdom, ?_, ?_, ?_, ?_, hpowK, hlamK⟩
    · have hexp := Real.exp_pos (a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))
      rw [neg_mul, Real.exp_neg] at hsh
      have := mul_le_mul_of_nonneg_right hsh hexp.le
      rw [mul_assoc, inv_mul_cancel₀ hexp.ne', mul_one, one_mul] at this
      exact this
    · rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hdec (by positivity : 0 ≤ 2 * C)
      have hrew : 2 * C * (ε / (6 * C)) = ε / 3 := by field_simp [hC.ne']; ring
      linarith
    · rw [div_le_div_iff₀ hlogZ (by positivity)]
      have := (div_le_iff₀ hlogZ).mp hld
      linarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 3 ≤ LambertDigits.Collision.lambda Z * ε := (div_le_iff₀ hε).mp hlε
      nlinarith [sq_nonneg (LambertDigits.Collision.lambda Z)]
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp hevent
  refine ⟨max (Real.exp (Real.exp 1)) Z₀, le_max_left _ _, ?_⟩
  intro Z hZ g₁ g₂ ϑ hpair hgap h hh1 hh2
  obtain ⟨_hZee, hZ1, hl2, h2A, hXmin, hZdom, hsh, hdec, hld, hl3, hpowK, hlamK⟩ :=
    hZ₀ Z ((le_max_right _ _).trans hZ)
  let K := Nat.clog 2 ⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊
  let g₁' := extendMultiplicative g₁ (2 * Z) ϑ
  let g₂' := extendMultiplicative g₂ (2 * Z) (-ϑ)
  have hg₁' : LambertDigits.Collision.OneBoundedMultiplicative g₁' :=
    extend_multiplicative_one_bounded_multiplicative hpair.1 (2 * Z) ϑ
  have hg₂' : LambertDigits.Collision.OneBoundedMultiplicative g₂' :=
    extend_multiplicative_one_bounded_multiplicative hpair.2.1 (2 * Z) (-ϑ)
  have hh_real : (h : ℝ) ≤ 2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1 := by
    have h1 : (h : ℝ) ≤ (⌈2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ)⌉₊ : ℝ) := by exact_mod_cast hh2
    have h2 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ))
    linarith
  have hZh : (⌊Z⌋₊ : ℝ) + (h : ℝ) ≤ 2 * Z := by
    have hfl := Nat.floor_le (by linarith : 0 ≤ Z)
    linarith
  rw [← log_correlation_extend_eq hpair.1 hpair.2.1 (by linarith) hZh]
  let δ := C * Real.exp (-a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hscale_bound : ∀ k < K,
      LambertDigits.Collision.logarithmicMean
        (fun u => ‖LambertDigits.Collision.normalizedCorrelation g₁' g₂' 1 0 (h : ℤ) 0 u‖)
        (rootScale Z k) ≤ δ := by
    intro k hk
    set X := rootScale Z k
    obtain ⟨hlam_lo, hlam_hi⟩ := hlamK k hk
    have hX1 : 1 < X := one_lt_root_scale hZ1 k
    have hX_ge : X_min ≤ X := by
      have hlog_ge : Real.log (max 2 X_min) ≤ Real.log X := by
        calc
          Real.log (max 2 X_min)
            ≤ Real.exp ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z) := hXmin
          _ ≤ Real.exp (LambertDigits.Collision.lambda X) := Real.exp_le_exp.mpr hlam_lo
          _ = Real.log X := Real.exp_log (Real.log_pos hX1)
      have hpos : 0 < max 2 X_min := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      exact (le_max_right 2 X_min).trans ((Real.log_le_log_iff hpos (by linarith)).mp hlog_ge)
    have hXPX : X_P ≤ X := (le_max_left X_P X_B).trans ((le_max_left _ _).trans hX_ge)
    have hXBX : X_B ≤ X := (le_max_right X_P X_B).trans ((le_max_left _ _).trans hX_ge)
    have hXTX : 2 ≤ X := (le_max_right _ _).trans hX_ge
    obtain ⟨hX1', _hlX, hL1, hLlog, hKL, hWrange, hShift, hSqrt, hDecay⟩ := hBounds X hXBX
    have hprimeX : ∀ p : ℕ, p.Prime → (LambertDigits.Collision.lambda X) ^ (A + 1) < (p : ℝ) →
        (p : ℝ) ≤ X ^ (2 : ℕ) → g₁' p = LambertDigits.Collision.ePhase ϑ := by
      intro p hp hplo _
      have hlX_pos : 0 < LambertDigits.Collision.lambda X := by linarith
      have hlamZ_le : (LambertDigits.Collision.lambda Z) ^ A ≤ (LambertDigits.Collision.lambda X) ^ (A + 1) := by
        calc
          (LambertDigits.Collision.lambda Z) ^ A
            ≤ (2 * LambertDigits.Collision.lambda X) ^ A :=
              Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
          _ = (2 : ℝ) ^ A * (LambertDigits.Collision.lambda X) ^ A :=
              Real.mul_rpow (by norm_num) hlX_pos.le
          _ ≤ LambertDigits.Collision.lambda X * (LambertDigits.Collision.lambda X) ^ A :=
              mul_le_mul_of_nonneg_right (h2A.trans hlam_lo) (Real.rpow_nonneg hlX_pos.le A)
          _ = (LambertDigits.Collision.lambda X) ^ (A + 1) := by
              rw [Real.rpow_add hlX_pos, Real.rpow_one, mul_comm]
      by_cases hp2Z : (p : ℝ) ≤ 2 * Z
      · dsimp only [g₁']
        rw [extend_multiplicative_eq_of_le hpair.1 ϑ hp2Z]
        exact (hpair.2.2 p hp (hlamZ_le.trans_lt hplo) hp2Z).1
      · exact extend_multiplicative_prime_gt g₁ hp (lt_of_not_ge hp2Z)
    have hgapX : LambertDigits.Collision.distanceOfIntegers
        ((1 / 4 : ℝ) * (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ϑ := by
      intro m
      have h1 := hgap m
      have hlX_pos : 0 < LambertDigits.Collision.lambda X := by linarith
      have hlZ_pos : 0 < LambertDigits.Collision.lambda Z := by linarith
      have h2pow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        have hlt : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        simpa using hlt
      have hrpow : (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ) ≤
          (2 : ℝ) ^ (1 / 4 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ) := by
        calc
          (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)
            ≤ ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlam_lo (by norm_num)
          _ = (1 / 2 : ℝ) ^ (-1 / 4 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ) :=
              Real.mul_rpow (by norm_num) hlZ_pos.le
          _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ) := by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
              norm_num
      have hcmp : (1 / 4 : ℝ) * (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ) ≤
          (1 / 2 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ) := by
        have hnn : 0 ≤ (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ) := Real.rpow_nonneg hlZ_pos.le _
        calc
          (1 / 4 : ℝ) * (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)
            ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ (1 / 4 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hrpow (by norm_num)
          _ ≤ (1 / 4 : ℝ) * (2 * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2pow hnn) (by norm_num)
          _ = (1 / 2 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ) := by ring
      exact hcmp.trans h1
    have hM := hPrimA X hXPX g₁' ϑ hg₁' hprimeX hgapX
    have hNonpret : K_TT * LambertDigits.PrimeInputs.choiceL c₁ X ≤
        Real.exp (LambertDigits.PrimeInputs.M g₁' (X ^ (2 : ℕ)) (LambertDigits.PrimeInputs.modulusBound X)) :=
      hKL.trans (Real.exp_le_exp.mpr hM)
    obtain ⟨E, hE, hEI, hEmass, hGood⟩ :=
      hTT X hXTX g₁' g₂' hg₁' hg₂' (LambertDigits.PrimeInputs.choiceL c₁ X) hL1 hLlog hNonpret
    have hexp_mono : Real.exp (a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z)) ≤
        Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlam_lo) ha.le)
    have h1_le_exp : (1 : ℝ) ≤ Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) :=
      Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _))
    have hh_bound : |((h : ℤ) : ℝ)| ≤ H_TT * LambertDigits.PrimeInputs.choiceL c₁ X ^ c := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg h)]
      exact hh_real.trans (hsh.trans (hexp_mono.trans hShift))
    have h0_bound : |((0 : ℤ) : ℝ)| ≤ H_TT * LambertDigits.PrimeInputs.choiceL c₁ X ^ c := by
      simp only [Int.cast_zero, abs_zero]
      exact (le_trans (by norm_num) h1_le_exp).trans hShift
    have hne : (h : ℤ) ≠ 0 := by omega
    have hOff := hGood 1 0 (h : ℤ) 0 le_rfl (by simpa using h1_le_exp.trans hWrange)
      h0_bound hh_bound h0_bound hne
    have hInt := LambertDigits.PrimeInputs.correlation_integral_le g₁' g₂' hg₁'.1 hg₂'.1 le_rfl 0 (h : ℤ) 0
      hX1' (by simpa using h1_le_exp.trans hSqrt) hCK.le
      (Real.rpow_nonneg (Real.exp_pos _).le _) hE hEI hEmass hOff
    have hdec_mono : Real.exp (-a * Real.sqrt (LambertDigits.Collision.lambda X)) ≤
        Real.exp (-a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlam_lo) ha.le
      linarith
    exact hInt.trans (mul_le_mul_of_nonneg_left (hDecay.trans hdec_mono) hC.le)
  have hmain := norm_log_correlation_le_of_root_scale_bound g₁' g₂' hg₁'.1 hg₂'.1
    hZ1 hδ0 hscale_bound
  dsimp only [δ] at hmain
  have hsum3 : (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) +
      (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) +
      (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) =
      ε / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) := by ring
  linarith

/-! ## 5. Hierarchy `hStar → hStarMin` and direct interface to `LambertDigits.PrimeInputs.primeDistance`
-/

/-- Auxiliary lemma: `(log l)^3 / l^(1/4) → 0` as `l → ∞`. -/
theorem tendsto_log_cube_div_rpow_quarter :
    Tendsto (fun l : ℝ => (Real.log l) ^ (3 : ℕ) / l ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun l : ℝ => Real.log l / l ^ (1 / 12 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).tendsto_div_nhds_zero
  have h3 := h1.pow 3
  rw [zero_pow (by norm_num : 3 ≠ 0)] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
  rw [div_pow, ← Real.rpow_mul_natCast hl.le]
  norm_num

/-- `HStar` implies the sharper minimal threshold `hStarMin`. -/
theorem h_star_implies_h_star_min (hH : hStar) : hStarMin := by
  intro A hA C₁ hC₁ ε hε
  obtain ⟨Z₁, hZ₁, hHZ⟩ := hH A hA ε hε
  have hcomp := tendsto_log_cube_div_rpow_quarter.comp LambertDigits.PrimeInputs.lambda_tendsto
  have hevent : ∀ᶠ Z : ℝ in atTop,
      Real.exp (Real.exp (Real.exp 1)) ≤ Z ∧
      Z₁ ≤ Z ∧
      2 ≤ LambertDigits.Collision.lambda Z ∧
      C₁ ≤ LambertDigits.Collision.lambda Z ∧
      (1 / 2 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ) ≤
        (Real.log (LambertDigits.Collision.lambda Z)) ^ (-3 : ℤ) := by
    filter_upwards [eventually_ge_atTop (Real.exp (Real.exp (Real.exp 1))),
      eventually_ge_atTop Z₁,
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (max 2 C₁),
      hcomp.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 2))] with Z hZe3 hZZ1 hl hlog3
    have hl2 : 2 ≤ LambertDigits.Collision.lambda Z := (le_max_left 2 C₁).trans hl
    have hlC1 : C₁ ≤ LambertDigits.Collision.lambda Z := (le_max_right 2 C₁).trans hl
    have hlpos : 0 < LambertDigits.Collision.lambda Z := by linarith
    have hlogl_pos : 0 < Real.log (LambertDigits.Collision.lambda Z) := Real.log_pos (by linarith)
    refine ⟨hZe3, hZZ1, hl2, hlC1, ?_⟩
    rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast,
        show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.rpow_neg hlpos.le]
    have h1 : (Real.log (LambertDigits.Collision.lambda Z)) ^ (3 : ℕ) ≤
        2 * (LambertDigits.Collision.lambda Z) ^ (1 / 4 : ℝ) :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hlpos _)).mp hlog3
    have h2 : (1 / 2 : ℝ) * ((LambertDigits.Collision.lambda Z) ^ (1 / 4 : ℝ))⁻¹ =
        (2 * (LambertDigits.Collision.lambda Z) ^ (1 / 4 : ℝ))⁻¹ := by
      rw [mul_inv, one_div]
    rw [h2]
    exact inv_anti₀ (by positivity) h1
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp hevent
  refine ⟨max (Real.exp (Real.exp (Real.exp 1))) Z₀, le_max_left _ _, ?_⟩
  intro Z hZ g₁ g₂ ϑ hpair hgap h hh1 hh2
  obtain ⟨_hZe3, hZZ1, hl2, hlC1, hfreq⟩ := hZ₀ Z ((le_max_right _ _).trans hZ)
  have hlpos : 0 < LambertDigits.Collision.lambda Z := by linarith
  have hlogl_le : Real.log (LambertDigits.Collision.lambda Z) ≤ LambertDigits.Collision.lambda Z :=
    (Real.log_le_sub_one_of_pos hlpos).trans (by linarith)
  have hsqrt_le : Real.sqrt (LambertDigits.Collision.lambda Z * Real.log (LambertDigits.Collision.lambda Z)) ≤
      LambertDigits.Collision.lambda Z := by
    rw [Real.sqrt_le_left hlpos.le]
    nlinarith
  have hgap' : LambertDigits.Collision.distanceOfIntegers
      ((1 / 2 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ)) ϑ :=
    fun k => hfreq.trans (hgap k)
  have hh2' : h ≤ ⌈2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ)⌉₊ := by
    refine hh2.trans (Nat.ceil_mono ?_)
    have h1 : C₁ * Real.sqrt (LambertDigits.Collision.lambda Z * Real.log (LambertDigits.Collision.lambda Z)) ≤
        LambertDigits.Collision.lambda Z * LambertDigits.Collision.lambda Z :=
      mul_le_mul hlC1 hsqrt_le (Real.sqrt_nonneg _) hlpos.le
    nlinarith [sq_nonneg (LambertDigits.Collision.lambda Z)]
  have hbound := hHZ Z hZZ1 g₁ g₂ ϑ hpair hgap' h hh1 hh2'
  have hdenom : Real.sqrt (LambertDigits.Collision.lambda Z * Real.log (LambertDigits.Collision.lambda Z)) ≤
      (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) := by
    have : LambertDigits.Collision.lambda Z ≤ (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) := by nlinarith
    exact hsqrt_le.trans this
  have hsqrt_pos : 0 < Real.sqrt (LambertDigits.Collision.lambda Z * Real.log (LambertDigits.Collision.lambda Z)) := by
    apply Real.sqrt_pos.mpr
    exact mul_pos hlpos (Real.log_pos (by linarith))
  exact hbound.trans (div_le_div_of_nonneg_left hε.le hsqrt_pos hdenom)

/-- Direct bridge theorem `TaoTeraevainen31ii → LambertDigits.PrimeInputs.primeDistance → hStarMin`:
the unchanged `LambertDigits.PrimeInputs.primeDistance` suffices for `hStarMin` (without a prefactor
`1/4`), since `(log λ_Z)^(-3) ≥ λ_{X_k}^(-1/4)` at every square-root dyadic scale `X_k`.
-/
theorem bridge_tt_to_h_star_min
    (hTT : LambertDigits.PrimeInputs.TaoTeraevainen31ii)
    (hPrim : LambertDigits.PrimeInputs.primeDistance) :
    hStarMin := by
  obtain ⟨c, K_TT, C_E, C_K, H_TT, hc, hK, hCE, hCK, hH, hTT⟩ := hTT
  obtain ⟨c₁, hc₁, hPrim⟩ := hPrim
  let a := LambertDigits.PrimeInputs.choiceA c₁ c
  let C := 2 * C_E + C_K / 2
  have ha : 0 < a := LambertDigits.PrimeInputs.choice_a_pos hc₁ hc
  have hC : 0 < C := by dsimp [C]; positivity
  intro A hA C₁ hC₁ ε hε
  obtain ⟨X_P, _hXP, hPrimA⟩ := hPrim (A + 1) (by linarith)
  obtain ⟨X_B, hBounds⟩ :=
    eventually_atTop.mp (LambertDigits.PrimeInputs.eventually_parameter_bounds hc₁ hc hH K_TT)
  let X_min := max (max X_P X_B) 2
  have hsqrt_tendsto : Tendsto (fun Z : ℝ => Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))
      atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (LambertDigits.PrimeInputs.lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
  have hdecay_tendsto : Tendsto (fun Z : ℝ =>
      (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) *
        Real.exp (-a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun t : ℝ => t ^ (4 : ℝ) * Real.exp (-a * t)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 a ha
    have hcomp := (hbase.comp hsqrt_tendsto).const_mul (4 : ℝ)
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 0] with Z hl
    have hl2 : 0 ≤ (1 / 2 : ℝ) * LambertDigits.Collision.lambda Z := by linarith
    have hsq : Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z) ^ (4 : ℝ) =
        ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z) ^ (2 : ℕ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z) ^ (4 : ℕ) =
          (Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      rw [this, Real.sq_sqrt hl2]
    dsimp [Function.comp]; rw [hsq]; ring
  have hlog_decay : Tendsto (fun Z : ℝ =>
      (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) / Real.log Z) atTop (𝓝 0) := by
    have hbase : Tendsto (fun l : ℝ => l ^ (2 : ℝ) * Real.exp (-(1 : ℝ) * l)) atTop (𝓝 0) :=
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 zero_lt_one
    refine (hbase.comp LambertDigits.PrimeInputs.lambda_tendsto).congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with Z hZ
    have hlog1 : 1 < Real.log Z := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hZ
    have hlogpos : 0 < Real.log Z := by linarith
    dsimp [Function.comp]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_one_mul,
        Real.exp_neg, LambertDigits.Collision.lambda, Real.exp_log hlogpos, div_eq_mul_inv]
  have hshift_tendsto : Tendsto (fun Z : ℝ =>
      (2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1) *
        Real.exp (-a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))) atTop (𝓝 0) := by
    have h1 := hdecay_tendsto.const_mul (2 : ℝ)
    have h2 : Tendsto (fun Z : ℝ =>
        Real.exp (-a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp (hsqrt_tendsto.const_mul_atTop ha))).congr
        (fun Z => by simp [neg_mul])
    have h3 := h1.add h2
    rw [mul_zero, add_zero] at h3
    exact h3.congr (fun Z => by ring)
  have hevent : ∀ᶠ Z : ℝ in atTop,
      Real.exp (Real.exp (Real.exp 1)) ≤ Z ∧
      1 < Z ∧ 2 ≤ LambertDigits.Collision.lambda Z ∧ C₁ ≤ LambertDigits.Collision.lambda Z ∧
      (2 : ℝ) ^ A ≤ (1 / 2 : ℝ) * LambertDigits.Collision.lambda Z ∧
      Real.log (max 2 X_min) ≤ Real.exp ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z) ∧
      2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1 ≤ Z ∧
      2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1 ≤
        Real.exp (a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z)) ∧
      2 * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ) ≤
        (Real.log (LambertDigits.Collision.lambda Z)) ^ (-3 : ℤ) ∧
      2 * C * Real.exp (-a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z)) ≤
        (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) ∧
      6 / Real.log Z ≤ (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) ∧
      1 / (LambertDigits.Collision.lambda Z) ^ (3 : ℕ) ≤ (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) ∧
      let K := Nat.clog 2 ⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊
      (1 / 2 : ℝ) ^ K ≤ 1 / (LambertDigits.Collision.lambda Z) ^ (3 : ℕ) ∧
      ∀ k < K,
        (1 / 2 : ℝ) * LambertDigits.Collision.lambda Z ≤ LambertDigits.Collision.lambda (rootScale Z k) ∧
        LambertDigits.Collision.lambda (rootScale Z k) ≤ LambertDigits.Collision.lambda Z := by
    have hZ_dom : ∀ᶠ Z : ℝ in atTop, 2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1 ≤ Z := by
      filter_upwards [hlog_decay.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        eventually_gt_atTop (Real.exp 2)] with Z hld hZe
      have hlogpos : 0 < Real.log Z := by
        have : 2 < Real.log Z := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hZe
        linarith
      have h1 : (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) ≤ Real.log Z / 4 := by
        have := (div_le_iff₀ hlogpos).mp hld; linarith
      have h2 : Real.log Z ≤ Z := (Real.log_le_sub_one_of_pos (by
        exact lt_trans (Real.exp_pos 2) hZe)).trans (by linarith)
      have h3 : (2 : ℝ) ≤ Z := by
        have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0); linarith
      linarith
    filter_upwards [eventually_ge_atTop (Real.exp (Real.exp (Real.exp 1))),
      eventually_root_scale_lambda_bounds,
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (max C₁ (2 * (2 : ℝ) ^ A)),
      (Real.tendsto_exp_atTop.comp
        (LambertDigits.PrimeInputs.lambda_tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).eventually_ge_atTop
          (Real.log (max 2 X_min)),
      hZ_dom,
      hshift_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      (tendsto_log_cube_div_rpow_quarter.comp LambertDigits.PrimeInputs.lambda_tendsto).eventually
        (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hdecay_tendsto.eventually (ge_mem_nhds (by positivity : 0 < ε / (6 * C))),
      hlog_decay.eventually (ge_mem_nhds (by positivity : 0 < ε / 18)),
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (3 / ε)]
      with Z hZe3 hws hlmax hXmin hZdom hsh hlog3 hdec hld hlε
    obtain ⟨hZ1, hl2, hpowK, hlamK⟩ := hws
    have hlogZ : 0 < Real.log Z := Real.log_pos hZ1
    have hlpos : 0 < LambertDigits.Collision.lambda Z := by linarith
    have hlC1 : C₁ ≤ LambertDigits.Collision.lambda Z := (le_max_left _ _).trans hlmax
    have h2A : (2 : ℝ) ^ A ≤ (1 / 2 : ℝ) * LambertDigits.Collision.lambda Z := by
      have := (le_max_right C₁ (2 * (2 : ℝ) ^ A)).trans hlmax; linarith
    refine ⟨hZe3, hZ1, hl2, hlC1, h2A, hXmin, hZdom, ?_, ?_, ?_, ?_, ?_, hpowK, hlamK⟩
    · have hexp := Real.exp_pos (a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))
      rw [neg_mul, Real.exp_neg] at hsh
      have := mul_le_mul_of_nonneg_right hsh hexp.le
      rw [mul_assoc, inv_mul_cancel₀ hexp.ne', mul_one, one_mul] at this
      exact this
    · rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast,
          show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.rpow_neg hlpos.le]
      have h1 : (Real.log (LambertDigits.Collision.lambda Z)) ^ (3 : ℕ) ≤
          (1 / 2 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (1 / 4 : ℝ) :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hlpos _)).mp hlog3
      have hlogl_pos : 0 < Real.log (LambertDigits.Collision.lambda Z) := Real.log_pos (by linarith)
      have h2 : 2 * ((LambertDigits.Collision.lambda Z) ^ (1 / 4 : ℝ))⁻¹ =
          ((1 / 2 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (1 / 4 : ℝ))⁻¹ := by
        rw [mul_inv]; norm_num
      rw [h2]
      exact inv_anti₀ (by positivity) h1
    · rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hdec (by positivity : 0 ≤ 2 * C)
      have hrew : 2 * C * (ε / (6 * C)) = ε / 3 := by field_simp [hC.ne']; ring
      linarith
    · rw [div_le_div_iff₀ hlogZ (by positivity)]
      have := (div_le_iff₀ hlogZ).mp hld; linarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 3 ≤ LambertDigits.Collision.lambda Z * ε := (div_le_iff₀ hε).mp hlε
      nlinarith [sq_nonneg (LambertDigits.Collision.lambda Z)]
  obtain ⟨Z₀, hZ₀⟩ := eventually_atTop.mp hevent
  refine ⟨max (Real.exp (Real.exp (Real.exp 1))) Z₀, le_max_left _ _, ?_⟩
  intro Z hZ g₁ g₂ ϑ hpair hgap h hh1 hh2
  obtain ⟨_hZe3, hZ1, hl2, hlC1, h2A, hXmin, hZdom, hsh, hfreq, hdec, hld, hl3, hpowK, hlamK⟩ :=
    hZ₀ Z ((le_max_right _ _).trans hZ)
  have hlpos : 0 < LambertDigits.Collision.lambda Z := by linarith
  have hlogl_le : Real.log (LambertDigits.Collision.lambda Z) ≤ LambertDigits.Collision.lambda Z :=
    (Real.log_le_sub_one_of_pos hlpos).trans (by linarith)
  have hsqrt_le : Real.sqrt (LambertDigits.Collision.lambda Z * Real.log (LambertDigits.Collision.lambda Z)) ≤
      LambertDigits.Collision.lambda Z := by
    rw [Real.sqrt_le_left hlpos.le]; nlinarith
  have hh_real : (h : ℝ) ≤ 2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) + 1 := by
    have h1 : (h : ℝ) ≤ (⌈C₁ * Real.sqrt (LambertDigits.Collision.lambda Z *
        Real.log (LambertDigits.Collision.lambda Z))⌉₊ : ℝ) := by exact_mod_cast hh2
    have h2 := Nat.ceil_lt_add_one (by positivity :
      (0 : ℝ) ≤ C₁ * Real.sqrt (LambertDigits.Collision.lambda Z * Real.log (LambertDigits.Collision.lambda Z)))
    have h3 : C₁ * Real.sqrt (LambertDigits.Collision.lambda Z * Real.log (LambertDigits.Collision.lambda Z)) ≤
        LambertDigits.Collision.lambda Z * LambertDigits.Collision.lambda Z :=
      mul_le_mul hlC1 hsqrt_le (Real.sqrt_nonneg _) hlpos.le
    nlinarith [sq_nonneg (LambertDigits.Collision.lambda Z)]
  let K := Nat.clog 2 ⌈(LambertDigits.Collision.lambda Z) ^ (3 : ℕ)⌉₊
  let g₁' := extendMultiplicative g₁ (2 * Z) ϑ
  let g₂' := extendMultiplicative g₂ (2 * Z) (-ϑ)
  have hg₁' := extend_multiplicative_one_bounded_multiplicative hpair.1 (2 * Z) ϑ
  have hg₂' := extend_multiplicative_one_bounded_multiplicative hpair.2.1 (2 * Z) (-ϑ)
  have hZh : (⌊Z⌋₊ : ℝ) + (h : ℝ) ≤ 2 * Z := by
    have hfl := Nat.floor_le (by linarith : 0 ≤ Z); linarith
  rw [← log_correlation_extend_eq hpair.1 hpair.2.1 (by linarith) hZh]
  let δ := C * Real.exp (-a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z))
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hscale_bound : ∀ k < K,
      LambertDigits.Collision.logarithmicMean
        (fun u => ‖LambertDigits.Collision.normalizedCorrelation g₁' g₂' 1 0 (h : ℤ) 0 u‖)
        (rootScale Z k) ≤ δ := by
    intro k hk
    set X := rootScale Z k
    obtain ⟨hlam_lo, _hlam_hi⟩ := hlamK k hk
    have hX1 : 1 < X := one_lt_root_scale hZ1 k
    have hX_ge : X_min ≤ X := by
      have hlog_ge : Real.log (max 2 X_min) ≤ Real.log X := by
        calc
          Real.log (max 2 X_min)
            ≤ Real.exp ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z) := hXmin
          _ ≤ Real.exp (LambertDigits.Collision.lambda X) := Real.exp_le_exp.mpr hlam_lo
          _ = Real.log X := Real.exp_log (Real.log_pos hX1)
      have hpos : 0 < max 2 X_min := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      exact (le_max_right 2 X_min).trans ((Real.log_le_log_iff hpos (by linarith)).mp hlog_ge)
    have hXPX : X_P ≤ X := (le_max_left X_P X_B).trans ((le_max_left _ _).trans hX_ge)
    have hXBX : X_B ≤ X := (le_max_right X_P X_B).trans ((le_max_left _ _).trans hX_ge)
    have hXTX : 2 ≤ X := (le_max_right _ _).trans hX_ge
    obtain ⟨hX1', _hlX, hL1, hLlog, hKL, hWrange, hShift, hSqrt, hDecay⟩ := hBounds X hXBX
    have hprimeX : ∀ p : ℕ, p.Prime → (LambertDigits.Collision.lambda X) ^ (A + 1) < (p : ℝ) →
        (p : ℝ) ≤ X ^ (2 : ℕ) → g₁' p = LambertDigits.Collision.ePhase ϑ := by
      intro p hp hplo _
      have hlX_pos : 0 < LambertDigits.Collision.lambda X := by linarith
      have hlamZ_le : (LambertDigits.Collision.lambda Z) ^ A ≤ (LambertDigits.Collision.lambda X) ^ (A + 1) := by
        calc
          (LambertDigits.Collision.lambda Z) ^ A
            ≤ (2 * LambertDigits.Collision.lambda X) ^ A :=
              Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
          _ = (2 : ℝ) ^ A * (LambertDigits.Collision.lambda X) ^ A :=
              Real.mul_rpow (by norm_num) hlX_pos.le
          _ ≤ LambertDigits.Collision.lambda X * (LambertDigits.Collision.lambda X) ^ A :=
              mul_le_mul_of_nonneg_right (h2A.trans hlam_lo) (Real.rpow_nonneg hlX_pos.le A)
          _ = (LambertDigits.Collision.lambda X) ^ (A + 1) := by
              rw [Real.rpow_add hlX_pos, Real.rpow_one, mul_comm]
      by_cases hp2Z : (p : ℝ) ≤ 2 * Z
      · dsimp only [g₁']
        rw [extend_multiplicative_eq_of_le hpair.1 ϑ hp2Z]
        exact (hpair.2.2 p hp (hlamZ_le.trans_lt hplo) hp2Z).1
      · exact extend_multiplicative_prime_gt g₁ hp (lt_of_not_ge hp2Z)
    have hgapX : LambertDigits.Collision.distanceOfIntegers
        ((LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ϑ := by
      intro m
      have h1 := hgap m
      have h2pow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1 / 4 : ℝ) ≤ 1))
      have hrpow : (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ) ≤
          2 * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ) := by
        calc
          (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)
            ≤ ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlam_lo (by norm_num)
          _ = (1 / 2 : ℝ) ^ (-1 / 4 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ) :=
              Real.mul_rpow (by norm_num) hlpos.le
          _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ) := by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
              norm_num
          _ ≤ 2 * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hlpos.le _)
      exact (hrpow.trans hfreq).trans h1
    have hM := hPrimA X hXPX g₁' ϑ ⟨hg₁', hprimeX, hgapX⟩
    have hNonpret : K_TT * LambertDigits.PrimeInputs.choiceL c₁ X ≤
        Real.exp (LambertDigits.PrimeInputs.M g₁' (X ^ (2 : ℕ)) (LambertDigits.PrimeInputs.modulusBound X)) :=
      hKL.trans (Real.exp_le_exp.mpr hM)
    obtain ⟨E, hE, hEI, hEmass, hGood⟩ :=
      hTT X hXTX g₁' g₂' hg₁' hg₂' (LambertDigits.PrimeInputs.choiceL c₁ X) hL1 hLlog hNonpret
    have hexp_mono : Real.exp (a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z)) ≤
        Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlam_lo) ha.le)
    have h1_le_exp : (1 : ℝ) ≤ Real.exp (a * Real.sqrt (LambertDigits.Collision.lambda X)) :=
      Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _))
    have hh_bound : |((h : ℤ) : ℝ)| ≤ H_TT * LambertDigits.PrimeInputs.choiceL c₁ X ^ c := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg h)]
      exact hh_real.trans (hsh.trans (hexp_mono.trans hShift))
    have h0_bound : |((0 : ℤ) : ℝ)| ≤ H_TT * LambertDigits.PrimeInputs.choiceL c₁ X ^ c := by
      simp only [Int.cast_zero, abs_zero]
      exact (le_trans (by norm_num) h1_le_exp).trans hShift
    have hne : (h : ℤ) ≠ 0 := by omega
    have hOff := hGood 1 0 (h : ℤ) 0 le_rfl (by simpa using h1_le_exp.trans hWrange)
      h0_bound hh_bound h0_bound hne
    have hInt := LambertDigits.PrimeInputs.correlation_integral_le g₁' g₂' hg₁'.1 hg₂'.1 le_rfl 0 (h : ℤ) 0
      hX1' (by simpa using h1_le_exp.trans hSqrt) hCK.le
      (Real.rpow_nonneg (Real.exp_pos _).le _) hE hEI hEmass hOff
    have hdec_mono : Real.exp (-a * Real.sqrt (LambertDigits.Collision.lambda X)) ≤
        Real.exp (-a * Real.sqrt ((1 / 2 : ℝ) * LambertDigits.Collision.lambda Z)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlam_lo) ha.le
      linarith
    exact hInt.trans (mul_le_mul_of_nonneg_left (hDecay.trans hdec_mono) hC.le)
  have hmain := norm_log_correlation_le_of_root_scale_bound g₁' g₂' hg₁'.1 hg₂'.1
    hZ1 hδ0 hscale_bound
  dsimp only [δ] at hmain
  have hsum3 : (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) +
      (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) +
      (ε / 3) / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) =
      ε / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) := by ring
  have hbound_sq : ‖logCorrelation g₁' g₂' h Z‖ ≤ ε / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) := by
    linarith
  have hdenom : Real.sqrt (LambertDigits.Collision.lambda Z * Real.log (LambertDigits.Collision.lambda Z)) ≤
      (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) := by
    have : LambertDigits.Collision.lambda Z ≤ (LambertDigits.Collision.lambda Z) ^ (2 : ℕ) := by nlinarith
    exact hsqrt_le.trans this
  have hsqrt_pos : 0 < Real.sqrt (LambertDigits.Collision.lambda Z * Real.log (LambertDigits.Collision.lambda Z)) :=
    Real.sqrt_pos.mpr (mul_pos hlpos (Real.log_pos (by linarith)))
  exact hbound_sq.trans (div_le_div_of_nonneg_left hε.le hsqrt_pos hdenom)

#print axioms extend_multiplicative_one_bounded_multiplicative
#print axioms bridge_tt_to_h_star
#print axioms h_star_implies_h_star_min
#print axioms bridge_tt_to_h_star_min

end LambertDigits.Correlation.Logarithmic
