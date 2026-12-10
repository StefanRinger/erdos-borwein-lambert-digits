import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.EntropyContinuity
import LambertDigits.Resonance.Geometry.IndependentFoundation.Resonant.DyadicTransfer
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Actual empirical means and scale continuity

The means are computed on the literal positive prefix `(0,N]` and dyad
`(N,2N]`. No model law or continuity hypothesis is substituted for them.
Prefix means change by at most `(M-N)/M`; dyadic means by at most three
times that amount. Shifted samples also have explicit boundary errors.
-/

open Finset Real Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.EntropyTransfer

noncomputable section

abbrev positivePrefixMean := Resonant.prefixMeanFromOne
abbrev dyadicMean := Resonant.dyadicMean

/-- Normalizing nested bounded sums costs precisely the added proportion. -/
theorem abs_nested_means_le {a b n m : ℝ} (hn : 0 < n) (hnm : n ≤ m)
    (ha0 : 0 ≤ a) (ha1 : a ≤ n) (hba : a ≤ b) (hinc : b - a ≤ m - n) :
    |b / m - a / n| ≤ (m - n) / m := by
  have hm : 0 < m := hn.trans_le hnm
  have hq0 : 0 ≤ a / n := div_nonneg ha0 hn.le
  have hq1 : a / n ≤ 1 := (div_le_one hn).mpr ha1
  have hprod0 : 0 ≤ (a / n) * (m - n) := mul_nonneg hq0 (sub_nonneg.mpr hnm)
  have hprod1 : (a / n) * (m - n) ≤ m - n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hq1 (sub_nonneg.mpr hnm)
  have heq : b / m - a / n = ((b - a) - (a / n) * (m - n)) / m := by
    field_simp
    ring
  rw [heq, abs_div, abs_of_pos hm]
  apply div_le_div_of_nonneg_right _ hm.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_positivePrefixMean_sub_le (f : ℕ → ℝ)
    (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1)
    {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    |positivePrefixMean f M - positivePrefixMean f N| ≤ ((M : ℝ) - N) / M := by
  have hsN : 0 ≤ Resonant.prefixSumFromOne f N := sum_nonneg fun n _ => hf0 n
  have hsNM : Resonant.prefixSumFromOne f N ≤ Resonant.prefixSumFromOne f M := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2.trans hNM⟩
    · intro i hi _
      exact hf0 i
  have hinc := Resonant.prefixSumFromOne_increment_le f hf1 hNM
  have hrNM : (N : ℝ) ≤ M := by exact_mod_cast hNM
  rw [Nat.cast_sub hNM] at hinc
  exact abs_nested_means_le (by exact_mod_cast hN) hrNM hsN
    (Resonant.prefixSumFromOne_le f hf1 N) hsNM (by linarith)

theorem abs_dyadicMean_sub_le (f : ℕ → ℝ)
    (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1)
    {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    |dyadicMean M f - dyadicMean N f| ≤ 3 * ((M : ℝ) - N) / M := by
  have hM : 0 < M := hN.trans_le hNM
  simp only [dyadicMean]
  rw [Resonant.dyadicMean_eq_prefixMeans f hM, Resonant.dyadicMean_eq_prefixMeans f hN]
  have heq :
      (2 * positivePrefixMean f (2 * M) - positivePrefixMean f M) -
        (2 * positivePrefixMean f (2 * N) - positivePrefixMean f N) =
      2 * (positivePrefixMean f (2 * M) - positivePrefixMean f (2 * N)) -
        (positivePrefixMean f M - positivePrefixMean f N) := by ring
  rw [heq]
  have hlarge := abs_positivePrefixMean_sub_le f hf0 hf1
    (by omega : 0 < 2 * N) (by omega : 2 * N ≤ 2 * M)
  have hsmall := abs_positivePrefixMean_sub_le f hf0 hf1 hN hNM
  calc _ ≤ |2 * (positivePrefixMean f (2 * M) - positivePrefixMean f (2 * N))| +
        |positivePrefixMean f M - positivePrefixMean f N| := abs_sub _ _
    _ ≤ 2 * (((2 * M : ℕ) : ℝ) - (2 * N : ℕ)) / (2 * M : ℕ) +
        ((M : ℝ) - N) / M := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hh := mul_le_mul_of_nonneg_left hlarge (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [mul_div_assoc] using add_le_add hh hsmall
    _ = _ := by
      push_cast
      have hm0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp
      ring

/-- A genuine atom law on the literal dyadic sample. -/
def dyadicLaw {α : Type*} [DecidableEq α] (X : ℕ → α) (N : ℕ) (a : α) : ℝ :=
  (((Ioc N (2 * N)).filter (fun n => X n = a)).card : ℝ) / N

/-- A genuine atom law on the unchanged `range N` prefix convention. -/
def prefixLaw {α : Type*} [DecidableEq α] (X : ℕ → α) (N : ℕ) (a : α) : ℝ :=
  (((range N).filter (fun n => X n = a)).card : ℝ) / N

def dyadicEntropy {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) (N : ℕ) : ℝ := finiteEntropy (dyadicLaw X N)

def prefixEntropy {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) (N : ℕ) : ℝ := finiteEntropy (prefixLaw X N)

def dyadicSample (N : ℕ) (hN : 0 < N) : Sample ℕ where
  s := Ioc N (2 * N)
  w := fun _ => 1 / (N : ℝ)
  w_nonneg := fun _ _ => by positivity
  sum_w := by
    have hc : (Ioc N (2 * N)).card = N := by simp; omega
    have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [sum_const, hc, nsmul_eq_mul]
    field_simp

def prefixSample (N : ℕ) (hN : 0 < N) : Sample ℕ where
  s := range N
  w := fun _ => 1 / (N : ℝ)
  w_nonneg := fun _ _ => by positivity
  sum_w := by
    have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp

theorem dyadicSample_law {α : Type*} [DecidableEq α]
    (X : ℕ → α) {N : ℕ} (hN : 0 < N) (a : α) :
    (dyadicSample N hN).law X a = dyadicLaw X N a := by
  simp only [Sample.law, dyadicSample, sum_const, nsmul_eq_mul, dyadicLaw, mul_one_div]

theorem prefixSample_law {α : Type*} [DecidableEq α]
    (X : ℕ → α) {N : ℕ} (hN : 0 < N) (a : α) :
    (prefixSample N hN).law X a = prefixLaw X N a := by
  simp only [Sample.law, prefixSample, sum_const, nsmul_eq_mul, prefixLaw, mul_one_div]

theorem dyadicSample_H {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) {N : ℕ} (hN : 0 < N) :
    (dyadicSample N hN).H X = dyadicEntropy X N := by
  rw [Sample.H_eq_finiteEntropy]
  unfold dyadicEntropy
  congr 1
  funext a
  exact dyadicSample_law X hN a

theorem prefixSample_H {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) {N : ℕ} (hN : 0 < N) :
    (prefixSample N hN).H X = prefixEntropy X N := by
  rw [Sample.H_eq_finiteEntropy]
  unfold prefixEntropy
  congr 1
  funext a
  exact prefixSample_law X hN a

theorem dyadicLaw_nonneg {α : Type*} [DecidableEq α]
    (X : ℕ → α) (N : ℕ) (a : α) : 0 ≤ dyadicLaw X N a := by
  unfold dyadicLaw
  positivity

theorem prefixLaw_nonneg {α : Type*} [DecidableEq α]
    (X : ℕ → α) (N : ℕ) (a : α) : 0 ≤ prefixLaw X N a := by
  unfold prefixLaw
  positivity

theorem dyadicLaw_mem_Icc {α : Type*} [DecidableEq α]
    (X : ℕ → α) (N : ℕ) (a : α) : dyadicLaw X N a ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hN : N = 0
  · simp [dyadicLaw, hN]
  · rw [← dyadicSample_law X (Nat.pos_of_ne_zero hN)]
    exact ⟨Sample.law_nonneg _ _ _, Sample.law_le_one _ _ _⟩

theorem prefixLaw_mem_Icc {α : Type*} [DecidableEq α]
    (X : ℕ → α) (N : ℕ) (a : α) : prefixLaw X N a ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hN : N = 0
  · simp [prefixLaw, hN]
  · rw [← prefixSample_law X (Nat.pos_of_ne_zero hN)]
    exact ⟨Sample.law_nonneg _ _ _, Sample.law_le_one _ _ _⟩

theorem sum_dyadicLaw {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) {N : ℕ} (hN : 0 < N) : ∑ a, dyadicLaw X N a = 1 := by
  simp_rw [← dyadicSample_law X hN]
  exact Sample.sum_law_univ _ _

theorem sum_prefixLaw {α : Type*} [Fintype α] [DecidableEq α]
    (X : ℕ → α) {N : ℕ} (hN : 0 < N) : ∑ a, prefixLaw X N a = 1 := by
  simp_rw [← prefixSample_law X hN]
  exact Sample.sum_law_univ _ _

theorem dyadicLaw_eq_mean {α : Type*} [DecidableEq α]
    (X : ℕ → α) (N : ℕ) (a : α) :
    dyadicLaw X N a = dyadicMean N (fun n => if X n = a then 1 else 0) := by
  simp only [dyadicLaw, dyadicMean, Resonant.dyadicMean, ← sum_filter,
    sum_const, nsmul_eq_mul, mul_one]

theorem abs_dyadicLaw_sub_le {α : Type*} [DecidableEq α]
    (X : ℕ → α) (a : α) {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    |dyadicLaw X M a - dyadicLaw X N a| ≤ 3 * ((M : ℝ) - N) / M := by
  simp only [dyadicLaw_eq_mean]
  exact abs_dyadicMean_sub_le _ (fun n => by split <;> norm_num)
    (fun n => by split <;> norm_num) hN hNM

/-- Finite sums differ only on their actual symmetric difference. -/
theorem abs_sum_sub_sum_le_sdiff {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (F : ι → ℝ) (hF : ∀ i, |F i| ≤ 1) :
    |∑ i ∈ s, F i - ∑ i ∈ t, F i| ≤ (s \ t).card + ((t \ s).card : ℝ) := by
  rw [← sum_sdiff_sub_sum_sdiff]
  calc _ ≤ |∑ i ∈ s \ t, F i| + |∑ i ∈ t \ s, F i| := abs_sub _ _
    _ ≤ (∑ i ∈ s \ t, |F i|) + ∑ i ∈ t \ s, |F i| :=
      add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)
    _ ≤ (∑ _i ∈ s \ t, (1 : ℝ)) + ∑ _i ∈ t \ s, (1 : ℝ) :=
      add_le_add (sum_le_sum fun i _ => hF i) (sum_le_sum fun i _ => hF i)
    _ = _ := by simp

/-- A shift of a literal positive interval has at most two boundary strips. -/
theorem abs_sum_Ioc_shift_sub_le (F : ℕ → ℝ) (hF : ∀ i, |F i| ≤ 1)
    (a n j : ℕ) :
    |(∑ i ∈ Ioc (a+j) (a+n+j), F i) - ∑ i ∈ Ioc a (a+n), F i| ≤ 2 * j := by
  have hs : Ioc (a+j) (a+n+j) \ Ioc a (a+n) ⊆ Ioc (a+n) (a+n+j) := by
    intro i hi
    simp only [Finset.mem_sdiff, mem_Ioc, not_and] at hi
    exact mem_Ioc.mpr ⟨by omega, hi.1.2⟩
  have ht : Ioc a (a+n) \ Ioc (a+j) (a+n+j) ⊆ Ioc a (a+j) := by
    intro i hi
    simp only [Finset.mem_sdiff, mem_Ioc, not_and] at hi
    exact mem_Ioc.mpr ⟨hi.1.1, by omega⟩
  calc _ ≤ ((Ioc (a+j) (a+n+j) \ Ioc a (a+n)).card : ℝ) +
      (Ioc a (a+n) \ Ioc (a+j) (a+n+j)).card := abs_sum_sub_sum_le_sdiff _ _ F hF
    _ ≤ ((Ioc (a+n) (a+n+j)).card : ℝ) + (Ioc a (a+j)).card := by
      exact_mod_cast add_le_add (card_le_card hs) (card_le_card ht)
    _ = _ := by simp; ring

theorem sum_Ioc_shift (F : ℕ → ℝ) (a n j : ℕ) :
    (∑ i ∈ Ioc a (a+n), F (i+j)) = ∑ i ∈ Ioc (a+j) (a+n+j), F i := by
  apply sum_bij (fun i _ => i+j)
  · intro i hi
    have hh := mem_Ioc.mp hi
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro i hi k hk hik
    omega
  · intro k hk
    have hh := mem_Ioc.mp hk
    refine ⟨k-j, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rfl

theorem abs_dyadicLaw_shift_sub_le {α : Type*} [DecidableEq α]
    (X : ℕ → α) (a : α) (N j : ℕ) :
    |dyadicLaw (fun n => X (n+j)) N a - dyadicLaw X N a| ≤ 2 * j / (N : ℝ) := by
  rw [dyadicLaw_eq_mean, dyadicLaw_eq_mean]
  unfold dyadicMean Resonant.dyadicMean
  have hden : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [← sub_div, abs_div, hden]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  let F : ℕ → ℝ := fun n => if X n = a then 1 else 0
  have hF : ∀ n, |F n| ≤ 1 := by intro n; dsimp [F]; split <;> norm_num
  have heq : 2 * N = N + N := by omega
  rw [heq, sum_Ioc_shift F N N j]
  exact abs_sum_Ioc_shift_sub_le F hF N N j

end
end LambertDigits.Digits.Foundation.EntropyTransfer
