import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.APAverage
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.LiminfLimsup

/-!
# A dyadic mean deficit gives the full prefix limsup deficit

The argument is an elementary strong induction, including odd endpoints.
It does not pass only to a geometric subsequence. For every epsilon, an
eventual dyadic bound gives S(N) <= (C+epsilon)N + K for all N; division and
the actual limit K/N -> 0 then give the claimed full limsup.
-/

open Finset Filter
open scoped Topology

namespace LambertDigits.Digits.Foundation.Resonant

noncomputable def prefixSumFromOne (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, f n

noncomputable def prefixMeanFromOne (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  prefixSumFromOne f N / N

theorem prefixSumFromOne_le (f : ℕ → ℝ) (hf : ∀ n, f n ≤ 1) (N : ℕ) :
    prefixSumFromOne f N ≤ N := by
  calc
    _ ≤ ∑ _n ∈ Ioc 0 N, (1 : ℝ) := sum_le_sum fun n hn => hf n
    _ = _ := by simp

theorem prefixMeanFromOne_nonneg (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (N : ℕ) :
    0 ≤ prefixMeanFromOne f N :=
  div_nonneg (sum_nonneg fun n _hn => hf n) (Nat.cast_nonneg N)

theorem prefixMeanFromOne_le_one (f : ℕ → ℝ) (hf : ∀ n, f n ≤ 1) (N : ℕ) :
    prefixMeanFromOne f N ≤ 1 := by
  by_cases hN : N = 0
  · simp [prefixMeanFromOne, hN]
  · have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    apply (div_le_iff₀ hNr).mpr
    simpa only [one_mul] using prefixSumFromOne_le f hf N

theorem prefixSumFromOne_increment_le (f : ℕ → ℝ) (hf : ∀ n, f n ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) :
    prefixSumFromOne f n ≤ prefixSumFromOne f m + ((n - m : ℕ) : ℝ) := by
  have hs := sum_Ioc_consecutive f (Nat.zero_le m) hmn
  change prefixSumFromOne f m + (∑ i ∈ Ioc m n, f i) = prefixSumFromOne f n at hs
  rw [← hs]
  apply add_le_add (le_refl _)
  calc
    _ ≤ ∑ _i ∈ Ioc m n, (1 : ℝ) := sum_le_sum fun i hi => hf i
    _ = _ := by simp

theorem prefixSumFromOne_double (f : ℕ → ℝ) (N : ℕ) :
    prefixSumFromOne f (2 * N) = prefixSumFromOne f N + ∑ n ∈ Ioc N (2 * N), f n :=
  (sum_Ioc_consecutive f (Nat.zero_le N) (by omega)).symm

theorem dyadicMean_eq_prefixMeans (f : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    dyadicMean N f = 2 * prefixMeanFromOne f (2 * N) - prefixMeanFromOne f N := by
  have hs := prefixSumFromOne_double f N
  have hblock : (∑ n ∈ Ioc N (2 * N), f n) =
      prefixSumFromOne f (2 * N) - prefixSumFromOne f N := by linarith
  unfold dyadicMean prefixMeanFromOne
  rw [hblock, Nat.cast_mul, Nat.cast_ofNat]
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

/-- In particular a genuine PNT parity mean on prefixes supplies the dyadic
parity input used by the carry-free geometric-sum argument. -/
theorem dyadicMean_tendsto_of_prefixMean (f : ℕ → ℝ) {a : ℝ}
    (h : Tendsto (prefixMeanFromOne f) atTop (𝓝 a)) :
    Tendsto (fun N => dyadicMean N f) atTop (𝓝 a) := by
  have htwo : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    Filter.tendsto_atTop_mono (f := id) (fun N => by dsimp; omega) tendsto_id
  have hh := ((h.comp htwo).const_mul 2).sub h
  have hh' : Tendsto (fun N => 2 * prefixMeanFromOne f (2 * N) - prefixMeanFromOne f N)
      atTop (𝓝 a) := by
    simpa only [Function.comp_apply, two_mul, add_sub_cancel_right] using hh
  apply Filter.Tendsto.congr' _ hh'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (dyadicMean_eq_prefixMeans f hN).symm

/-- The finite all-N estimate underlying the limsup transfer. -/
theorem prefix_sum_bound_from_dyadic (f : ℕ → ℝ) (hf : ∀ n, f n ≤ 1)
    {C epsilon : ℝ} {M : ℕ} (hC : 0 ≤ C) (hepsilon : 0 < epsilon)
    (hM : 0 < M) (hscale : 1 ≤ epsilon * M)
    (hd : ∀ n, M ≤ n → dyadicMean n f ≤ C) :
    ∀ N : ℕ, prefixSumFromOne f N ≤ (C + epsilon) * N + 2 * M := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      by_cases hsmall : N ≤ 2 * M
      · have hNr : (N : ℝ) ≤ 2 * M := by exact_mod_cast hsmall
        have hterm : 0 ≤ (C + epsilon) * (N : ℝ) := by positivity
        linarith [prefixSumFromOne_le f hf N]
      · let n := N / 2
        have hNpos : 0 < N := by omega
        have hnM : M ≤ n := by dsimp [n]; omega
        have hnpos : 0 < n := hM.trans_le hnM
        have hnN : n < N := Nat.div_lt_self hNpos (by decide)
        have htwo : 2 * n ≤ N := by dsimp [n]; omega
        have hgap : N - 2 * n ≤ 1 := by dsimp [n]; omega
        have hgapR : ((N - 2 * n : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hgap
        have hinc := prefixSumFromOne_increment_le f hf htwo
        have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
        have hdy := hd n hnM
        unfold dyadicMean at hdy
        have hblock : (∑ j ∈ Ioc n (2 * n), f j) ≤ C * n :=
          (div_le_iff₀ hnR).mp hdy
        have hind := ih n hnN
        have hMnr : (M : ℝ) ≤ n := by exact_mod_cast hnM
        have hscaled : 1 ≤ epsilon * n :=
          hscale.trans (mul_le_mul_of_nonneg_left hMnr hepsilon.le)
        have htwoR : 2 * (n : ℝ) ≤ N := by exact_mod_cast htwo
        have hNscale := mul_le_mul_of_nonneg_left htwoR (add_nonneg hC hepsilon.le)
        rw [prefixSumFromOne_double f n] at hinc
        nlinarith

theorem prefix_mean_eventually_le_of_dyadic (f : ℕ → ℝ) (hf : ∀ n, f n ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ᶠ N : ℕ in atTop, dyadicMean N f ≤ C)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ N : ℕ in atTop, prefixMeanFromOne f N ≤ C + epsilon := by
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hd
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / (epsilon / 2))
  let M := max N0 (max m 1)
  have hM : 0 < M := by dsimp [M]; omega
  have hN0M : N0 ≤ M := le_max_left _ _
  have hmM : m ≤ M := (le_max_left m 1).trans (le_max_right N0 (max m 1))
  have heps : 0 < epsilon / 2 := by linarith
  have hscale : 1 ≤ (epsilon / 2) * M := by
    have hmR : (m : ℝ) ≤ M := by exact_mod_cast hmM
    have hbound : 1 / (epsilon / 2) ≤ (M : ℝ) := hm.trans hmR
    have h := (div_le_iff₀ heps).mp hbound
    nlinarith
  have hsum := prefix_sum_bound_from_dyadic f hf hC heps hM hscale
    (fun n hn => hN0 n (hN0M.trans hn))
  have hlim : Tendsto (fun N : ℕ => (2 * (M : ℝ)) / N) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv, one_div, one_mul] using
      (tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 * (M : ℝ)))
  have htail : ∀ᶠ N : ℕ in atTop, (2 * (M : ℝ)) / N < epsilon / 2 :=
    hlim.eventually (gt_mem_nhds heps)
  filter_upwards [htail, eventually_gt_atTop (0 : ℕ)] with N htailN hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hbound : prefixMeanFromOne f N ≤ C + epsilon / 2 + (2 * (M : ℝ)) / N := by
    apply (div_le_iff₀ hNr).mpr
    have heq : (C + epsilon / 2 + (2 * (M : ℝ)) / N) * (N : ℝ) =
        (C + epsilon / 2) * N + 2 * M := by
      field_simp
    rw [heq]
    exact hsum N
  linarith

/-- The full prefix limsup, not merely a subsequence, inherits the deficit. -/
theorem prefix_limsup_le_of_dyadic_eventually_le (f : ℕ → ℝ)
    (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ᶠ N : ℕ in atTop, dyadicMean N f ≤ C) :
    Filter.limsup (prefixMeanFromOne f) atTop ≤ C := by
  have hco : IsCoboundedUnder (· ≤ ·) atTop (prefixMeanFromOne f) :=
    isCoboundedUnder_le_of_le atTop (prefixMeanFromOne_nonneg f hf0)
  have hbd : IsBoundedUnder (· ≤ ·) atTop (prefixMeanFromOne f) := by
    refine ⟨1, ?_⟩
    change ∀ᶠ N : ℕ in atTop, prefixMeanFromOne f N ≤ 1
    exact Filter.Eventually.of_forall (prefixMeanFromOne_le_one f hf1)
  apply (Filter.limsup_le_iff' hco hbd).mpr
  intro y hy
  have h := prefix_mean_eventually_le_of_dyadic f hf1 hC hd (sub_pos.mpr hy)
  simpa only [add_sub_cancel] using h

end LambertDigits.Digits.Foundation.Resonant
