import LambertDigits.Rates.Definitions
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Ordinary.DyadicCesaro

/-!
# Quantitative passage from dyadic samples to ordinary prefixes

A finite strong induction splits at the exact half-integer real scale.
It keeps every original start position and produces an explicit boundary
term, uniformly over observables and therefore over all word lengths.
-/

noncomputable section
open scoped BigOperators Classical
open Finset Real LambertDigits.Averages LambertDigits.Foundations.Entropy

namespace LambertDigits.Rates

/-- A finite quantitative version of the dyadic-to-prefix induction. -/
theorem finite_prefix_discrepancy_of_dyadic
    (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1)
    {N : ℕ} {c T ε : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hT : 0 < T) (hε : 0 ≤ ε)
    (hlocal : ∀ n : ℕ, n ≤ N → T ≤ (n : ℝ) / 2 →
      |(∑ m ∈ dyadicSet ((n : ℝ) / 2), a m) /
        (dyadicSet ((n : ℝ) / 2)).card - c| ≤ ε) :
    |(∑ m ∈ Icc 1 N, a m) - c * N| ≤ ε * N + 2 * T := by
  let S : ℕ → ℝ := fun n => ∑ m ∈ Icc 1 n, a m
  have hS (n : ℕ) : 0 ≤ S n ∧ S n ≤ n := by
    refine ⟨sum_nonneg fun m _ => ha0 m, ?_⟩
    calc
      S n ≤ ∑ _m ∈ Icc 1 n, (1 : ℝ) := sum_le_sum fun m _ => ha1 m
      _ = n := by simp
  have hmain : ∀ n : ℕ, n ≤ N → |S n - c * n| ≤ ε * n + 2 * T := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hnN
      by_cases hlarge : T ≤ (n : ℝ) / 2
      · have hnpos : 0 < n := by
          by_contra hn
          have hz : n = 0 := by omega
          simp only [hz, Nat.cast_zero, zero_div] at hlarge
          linarith
        have hm : n / 2 < n := Nat.div_lt_self hnpos (by decide)
        have hq : (0 : ℝ) < (n : ℝ) - (n / 2 : ℕ) := by
          exact sub_pos.mpr (by exact_mod_cast hm)
        have hmean := hlocal n hnN hlarge
        rw [dyadicSet_half_nat, Nat.card_Ioc, Nat.cast_sub hm.le] at hmean
        have hblock :
            |(∑ m ∈ Ioc (n / 2) n, a m) - c * ((n : ℝ) - (n / 2 : ℕ))| ≤
              ε * ((n : ℝ) - (n / 2 : ℕ)) := by
          calc
            _ = |((∑ m ∈ Ioc (n / 2) n, a m) / ((n : ℝ) - (n / 2 : ℕ)) - c) *
                ((n : ℝ) - (n / 2 : ℕ))| := by congr 1; field_simp
            _ = |(∑ m ∈ Ioc (n / 2) n, a m) /
                ((n : ℝ) - (n / 2 : ℕ)) - c| * ((n : ℝ) - (n / 2 : ℕ)) := by
                  rw [abs_mul, abs_of_pos hq]
            _ ≤ _ := mul_le_mul_of_nonneg_right hmean hq.le
        have hu : Icc 1 (n / 2) ∪ Ioc (n / 2) n = Icc 1 n := by
          ext m
          simp only [mem_union, mem_Icc, mem_Ioc]
          omega
        have hd : Disjoint (Icc 1 (n / 2)) (Ioc (n / 2) n) := by
          apply disjoint_left.mpr
          intro m hm1 hm2
          simp only [mem_Icc, mem_Ioc] at hm1 hm2
          omega
        have hsplit : S n = S (n / 2) + ∑ m ∈ Ioc (n / 2) n, a m := by
          dsimp [S]
          rw [← hu, sum_union hd]
        calc
          |S n - c * n| =
              |(S (n / 2) - c * (n / 2 : ℕ)) +
                ((∑ m ∈ Ioc (n / 2) n, a m) - c * ((n : ℝ) - (n / 2 : ℕ)))| := by
                  rw [hsplit]; congr 1; ring
          _ ≤ |S (n / 2) - c * (n / 2 : ℕ)| +
              |(∑ m ∈ Ioc (n / 2) n, a m) - c * ((n : ℝ) - (n / 2 : ℕ))| :=
                abs_add_le _ _
          _ ≤ (ε * (n / 2 : ℕ) + 2 * T) + ε * ((n : ℝ) - (n / 2 : ℕ)) :=
            add_le_add (ih (n / 2) hm (hm.le.trans hnN)) hblock
          _ = ε * n + 2 * T := by ring
      · have hnT : (n : ℝ) < 2 * T := by linarith
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hcn0 : 0 ≤ c * n := mul_nonneg hc0 hn0
        have hcn1 : c * n ≤ n := by nlinarith
        have habs : |S n - c * n| ≤ n := abs_le.mpr
          ⟨by linarith [(hS n).1], by linarith [(hS n).2]⟩
        exact habs.trans (by nlinarith [mul_nonneg hε hn0])
  exact hmain N le_rfl

/-- The exact `range N` convention differs from `Icc 1 N` by two endpoint
terms whose difference has absolute value at most one. -/
theorem finite_range_discrepancy_of_dyadic
    (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1)
    {N : ℕ} (hN : 0 < N) {c T ε : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hT : 0 < T) (hε : 0 ≤ ε)
    (hlocal : ∀ n : ℕ, n ≤ N → T ≤ (n : ℝ) / 2 →
      |(∑ m ∈ dyadicSet ((n : ℝ) / 2), a m) /
        (dyadicSet ((n : ℝ) / 2)).card - c| ≤ ε) :
    |(∑ m ∈ range N, a m) / N - c| ≤ ε + (2 * T + 1) / N := by
  have hprefix := finite_prefix_discrepancy_of_dyadic a ha0 ha1 hc0 hc1 hT hε hlocal
  have hS_eq (n : ℕ) :
      (∑ m ∈ Icc 1 n, a m) = (∑ m ∈ range (n + 1), a m) - a 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega), ih, sum_range_succ (n := n + 1)]
      ring
  have hboundary : |a 0 - a N| ≤ 1 :=
    abs_le.mpr ⟨by linarith [ha0 0, ha1 N], by linarith [ha1 0, ha0 N]⟩
  have hsum : |(∑ m ∈ range N, a m) - c * N| ≤ ε * N + (2 * T + 1) := by
    have hid : (∑ m ∈ range N, a m) - c * N =
        ((∑ m ∈ Icc 1 N, a m) - c * N) + (a 0 - a N) := by
      rw [hS_eq N, sum_range_succ]
      ring
    rw [hid]
    exact (abs_add_le _ _).trans ((add_le_add hprefix hboundary).trans_eq (by ring))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [show (∑ m ∈ range N, a m) / N - c =
    ((∑ m ∈ range N, a m) - c * N) / N by field_simp, abs_div, abs_of_pos hN0]
  exact (div_le_div_of_nonneg_right hsum hN0.le).trans_eq (by field_simp)

/-- The explicit square-root remainder, valid for every
bounded observable with a common local error on `[sqrt N,N]`. -/
theorem finite_range_discrepancy_sqrt
    (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) {c ε : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hε : 0 ≤ ε)
    (hlocal : ∀ Y : ℝ, sqrt N ≤ Y → Y ≤ N →
      |(∑ m ∈ dyadicSet Y, a m) / (dyadicSet Y).card - c| ≤ ε) :
    |(∑ m ∈ range N, a m) / N - c| ≤ ε + 5 / sqrt N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : 0 < sqrt (N : ℝ) := sqrt_pos.mpr hN0
  have hs1 : 1 ≤ sqrt (N : ℝ) := (le_sqrt (by norm_num) (Nat.cast_nonneg N)).2
    (by exact_mod_cast hN)
  have h := finite_range_discrepancy_of_dyadic a ha0 ha1 (N := N) (by omega) hc0 hc1 hs hε
    (fun n hn hy => hlocal ((n : ℝ) / 2) hy
      (by have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
          exact (half_le_self (Nat.cast_nonneg n : (0 : ℝ) ≤ n)).trans hn'))
  apply h.trans (add_le_add le_rfl ?_)
  apply (div_le_div_iff₀ hN0 hs).2
  nlinarith [sq_sqrt hN0.le]

#print axioms finite_prefix_discrepancy_of_dyadic
#print axioms finite_range_discrepancy_of_dyadic
#print axioms finite_range_discrepancy_sqrt

end LambertDigits.Rates
