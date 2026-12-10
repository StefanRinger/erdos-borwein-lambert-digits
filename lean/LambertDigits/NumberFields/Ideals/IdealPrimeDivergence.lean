import LambertDigits.NumberFields.Ideals.IdealPrimeValues
import LambertDigits.Applications.Classical.IdealsEulerFactors
import LambertDigits.Applications.Classical.IdealsZetaPole
import LambertDigits.Applications.Classical.AbelMertens
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! # Divergence of the genuine active prime classes in every number field

the first prime moment follows from the actual
Euler factors and the Dedekind zeta pole. Its logarithmic divergence forces
the union of the positive prime-value classes to have divergent reciprocal
sum. This argument requires neither the Galois property nor a Frobenius
density statement.
-/

noncomputable section
open Filter Finset LambertDigits.Applications.Classical
open scoped Topology BigOperators NumberField Classical
universe u

namespace LambertDigits.NumberFields.Ideals

variable (K : Type u) [Field K] [NumberField K]

/-- The first prime moment uses the actual number of ideals of norm `p`. -/
def idealPrimeDirichletTerm (s : ℝ) (p : Nat.Primes) : ℝ :=
  (idealNormCount K p : ℝ) * ((p : ℕ) : ℝ) ^ (-s)

/-- The literal first prime moment of the ideal-counting function. -/
def idealPrimeDirichletSum (s : ℝ) : ℝ :=
  ∑' p : Nat.Primes, idealPrimeDirichletTerm K s p

theorem idealPrimeDirichletTerm_nonneg (s : ℝ) (p : Nat.Primes) :
    0 ≤ idealPrimeDirichletTerm K s p := by
  unfold idealPrimeDirichletTerm
  positivity

theorem idealPrimeDirichletTerm_le (s : ℝ) (p : Nat.Primes) :
    idealPrimeDirichletTerm K s p ≤
      (Module.finrank ℚ K : ℝ) * ((p : ℕ) : ℝ) ^ (-s) := by
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (idealNormCount_prime_le_degree K p.2))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem idealPrimeDirichletTerm_summable {s : ℝ} (hs : 1 < s) :
    Summable (idealPrimeDirichletTerm K s) := by
  have hh := (((Real.summable_nat_rpow).mpr (by linarith : -s < -1)).subtype
    (fun p : ℕ => p.Prime)).mul_left (Module.finrank ℚ K : ℝ)
  exact hh.of_nonneg_of_le (idealPrimeDirichletTerm_nonneg K s)
    (idealPrimeDirichletTerm_le K s)

theorem idealLocalLog_error_prime (p : Nat.Primes) {s : ℝ} (hs : 1 ≤ s) :
    |idealLocalLog K s p - idealPrimeDirichletTerm K s p| ≤
      idealPrimeLogMajorant K p := by
  unfold idealPrimeDirichletTerm
  rw [← idealLocalFirstTerm_eq K p p.2 s]
  apply (idealLocalLog_error K p.2 hs).trans
  calc
    (2 * Module.finrank ℚ K : ℝ) * (((p : ℕ) : ℝ) ^ (-s)) ^ 2 ≤
        (2 * Module.finrank ℚ K : ℝ) * (1 / ((p : ℕ) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (prime_rpow_neg_sq_le p.2 hs) (by positivity)
    _ ≤ idealPrimeLogMajorant K p := by
      unfold idealPrimeLogMajorant
      apply le_add_of_nonneg_right
      split_ifs <;> positivity

theorem idealPrimeLogError_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes =>
      idealLocalLog K s p - idealPrimeDirichletTerm K s p) := by
  apply (idealPrimeLogMajorant_summable K).of_norm_bounded
  intro p
  simpa only [Real.norm_eq_abs] using idealLocalLog_error_prime K p hs.le

/-- Summability of the actual local logarithms for arbitrary number fields. -/
theorem idealLocalLog_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => idealLocalLog K s p) := by
  have hh := (idealPrimeLogError_summable K hs).add
    (idealPrimeDirichletTerm_summable K hs)
  exact hh.congr (fun p => sub_add_cancel _ _)

/-- The real logarithm of the genuine Euler product, without a Galois assumption. -/
theorem idealRealZeta_log_eq_tsum_localLog {s : ℝ} (hs : 1 < s) :
    Real.log (idealRealZeta K s) = ∑' p : Nat.Primes, idealLocalLog K s p := by
  have hsum : HasSum (fun p : Nat.Primes => Real.log (idealEulerFactor K s p))
      (∑' p : Nat.Primes, idealLocalLog K s p) := by
    apply (idealLocalLog_summable K hs).hasSum.congr_fun
    intro p
    exact idealEulerFactor_log_eq_sum K hs p.2
  have hp := Real.hasProd_of_hasSum_log
    (fun p : Nat.Primes => idealEulerFactor_pos K hs p.2) hsum
  have heq := hp.unique (idealRealZeta_eulerProduct K hs)
  rw [← heq, Real.log_exp]

/-- The first-prime Euler-log error is bounded uniformly in every real `s>1`. -/
theorem idealPrimeDirichletSum_log_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 < s →
      |Real.log (idealRealZeta K s) - idealPrimeDirichletSum K s| ≤ C := by
  refine ⟨∑' p : Nat.Primes, idealPrimeLogMajorant K p,
    tsum_nonneg (idealPrimeLogMajorant_nonneg K), ?_⟩
  intro s hs
  have hh := tsum_of_norm_bounded
    (f := fun p : Nat.Primes =>
      idealLocalLog K s p - idealPrimeDirichletTerm K s p)
    (idealPrimeLogMajorant_summable K).hasSum
    (fun p => by simpa only [Real.norm_eq_abs] using
      idealLocalLog_error_prime K p hs.le)
  rw [(idealLocalLog_summable K hs).tsum_sub
    (idealPrimeDirichletTerm_summable K hs), Real.norm_eq_abs,
    ← idealRealZeta_log_eq_tsum_localLog K hs] at hh
  exact hh

/-- the unconditional first prime moment has coefficient one.
-/
theorem idealPrimeDirichletSum_abelBound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in 𝓝[>] 1,
      |idealPrimeDirichletSum K s - Real.log (1 / (s - 1))| ≤ C := by
  obtain ⟨D, hD, hEuler⟩ := idealPrimeDirichletSum_log_error K
  obtain ⟨C, hC, hPole⟩ := dedekindZeta_logNorm_pole_error_bounded K
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  filter_upwards [hPole, self_mem_nhdsWithin] with s hp hs
  rw [idealRealZeta_norm K hs] at hp
  have he := hEuler s hs
  rw [abs_le] at he hp ⊢
  constructor <;> linarith

/-- The fixed contribution of the finite ramified prime set. -/
def ramifiedPrimeBudget : ℝ :=
  ∑' p : Nat.Primes, if (p : ℕ) ∈ idealRamifiedPrimes K
    then (Module.finrank ℚ K : ℝ) else 0

theorem ramifiedPrimeBudget_summable :
    Summable (fun p : Nat.Primes => if (p : ℕ) ∈ idealRamifiedPrimes K
      then (Module.finrank ℚ K : ℝ) else 0) := by
  have hh : Summable (fun n : ℕ => if n ∈ idealRamifiedPrimes K
      then (Module.finrank ℚ K : ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := idealRamifiedPrimes K)
    intro n hn
    simp only [if_neg hn]
  exact hh.subtype _

theorem ramifiedPrimeBudget_nonneg : 0 ≤ ramifiedPrimeBudget K := by
  apply tsum_nonneg
  intro p
  split_ifs <;> positivity

theorem selectedPrimeDirichlet_summable (P : Set ℕ) {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => if (p : ℕ) ∈ P
      then ((p : ℕ) : ℝ) ^ (-s) else 0) := by
  have hh := ((Real.summable_nat_rpow).mpr (by linarith : -s < -1)).subtype
    (fun p : ℕ => p.Prime)
  apply hh.of_nonneg_of_le
  · intro p
    split_ifs <;> positivity
  · intro p
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- The first prime moment is dominated by the active union and a fixed finite budget. -/
theorem idealPrimeDirichletSum_le_active {s : ℝ} (hs : 1 < s) :
    idealPrimeDirichletSum K s ≤ (Module.finrank ℚ K : ℝ) *
      selectedPrimeDirichletSum (idealActivePrimes K) s + ramifiedPrimeBudget K := by
  have hterm (p : Nat.Primes) : idealPrimeDirichletTerm K s p ≤
      (Module.finrank ℚ K : ℝ) *
        (if (p : ℕ) ∈ idealActivePrimes K then ((p : ℕ) : ℝ) ^ (-s) else 0) +
        (if (p : ℕ) ∈ idealRamifiedPrimes K then (Module.finrank ℚ K : ℝ) else 0) := by
    by_cases hr : (p : ℕ) ∈ idealRamifiedPrimes K
    · have hnot : (p : ℕ) ∉ idealActivePrimes K := fun h => h.2.1 hr
      simp only [if_neg hnot, if_pos hr, mul_zero, zero_add]
      apply (idealPrimeDirichletTerm_le K s p).trans
      apply mul_le_of_le_one_right (Nat.cast_nonneg _)
      exact (prime_rpow_neg_pos_le_half p.2 hs.le).2.trans (by norm_num)
    · by_cases ha : (p : ℕ) ∈ idealActivePrimes K
      · simpa only [if_pos ha, if_neg hr, add_zero] using
          idealPrimeDirichletTerm_le K s p
      · have hz : idealNormCount K p = 0 := by
          by_contra hn
          exact ha ⟨p.2, hr, Nat.pos_of_ne_zero hn⟩
        simp only [idealPrimeDirichletTerm, hz, Nat.cast_zero,
          zero_mul, if_neg ha, if_neg hr, mul_zero, add_zero, le_refl]
  have hh := (idealPrimeDirichletTerm_summable K hs).tsum_le_tsum hterm
    (((selectedPrimeDirichlet_summable (idealActivePrimes K) hs).mul_left
      (Module.finrank ℚ K : ℝ)).add (ramifiedPrimeBudget_summable K))
  rw [Summable.tsum_add
      ((selectedPrimeDirichlet_summable (idealActivePrimes K) hs).mul_left
        (Module.finrank ℚ K : ℝ)) (ramifiedPrimeBudget_summable K),
    tsum_mul_left] at hh
  exact hh

/-- the literal union of the active prime classes diverges.
-/
theorem idealActivePrimes_divergence :
    LambertDigits.Normality.Divergence.ActivePrimeDivergence (idealActivePrimes K) := by
  obtain ⟨C, hC, hAbel⟩ := idealPrimeDirichletSum_abelBound K
  obtain ⟨D, X, hD, hX, hcompare⟩ := exists_uniform_primeAbel_comparison
  have hn : (0 : ℝ) < Module.finrank ℚ K :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))
  have hAlong := tendsto_one_add_inv_log_nhdsGT.eventually hAbel
  have hlim : Tendsto (fun x : ℝ =>
      (Real.log (Real.log x) - C - ramifiedPrimeBudget K) /
        (Module.finrank ℚ K : ℝ) - D) atTop atTop := by
    have hlog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have h1 : Tendsto (fun x : ℝ => Real.log (Real.log x) - C) atTop atTop := by
      simpa only [sub_eq_add_neg, Function.comp_apply] using
        tendsto_atTop_add_const_right atTop (-C) hlog
    have h2 : Tendsto (fun x : ℝ => Real.log (Real.log x) - C - ramifiedPrimeBudget K)
        atTop atTop := by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-ramifiedPrimeBudget K) h1
    have h3 := Filter.Tendsto.atTop_div_const hn h2
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-D) h3
  apply tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [hAlong, eventually_ge_atTop X, eventually_gt_atTop (1 : ℝ)]
    with x hax hx hx1
  have hs : 1 < 1 + 1 / Real.log x :=
    lt_add_of_pos_right _ (one_div_pos.mpr (Real.log_pos hx1))
  have hupper := idealPrimeDirichletSum_le_active K hs
  have hcmp := hcompare (idealActivePrimes K) x hx
  have hlow : Real.log (Real.log x) - C ≤
      idealPrimeDirichletSum K (1 + 1 / Real.log x) := by
    simp only [add_sub_cancel_left, one_div_one_div] at hax
    exact sub_le_iff_le_add.mpr (by linarith [(abs_le.mp hax).1])
  have hnum : Real.log (Real.log x) - C - ramifiedPrimeBudget K ≤
      (Module.finrank ℚ K : ℝ) *
        selectedPrimeDirichletSum (idealActivePrimes K) (1 + 1 / Real.log x) := by
    linarith
  have hdiv : (Real.log (Real.log x) - C - ramifiedPrimeBudget K) /
      (Module.finrank ℚ K : ℝ) ≤
        selectedPrimeDirichletSum (idealActivePrimes K) (1 + 1 / Real.log x) :=
    (div_le_iff₀ hn).mpr (by simpa only [mul_comm] using hnum)
  linarith [(abs_le.mp hcmp).1]

end LambertDigits.NumberFields.Ideals
