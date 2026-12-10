import LambertDigits.Arithmetic.Model.ModelProgressionNormalization
import Mathlib.Analysis.Complex.Basic

/-!
# Exact source masses when refining a progression

The progression modulo W is partitioned into its actual classes modulo Q.
Errors are weighted by their source cardinalities. Thus the model error
does not acquire an extraneous factor W or Q.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.FixedGap
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

set_option backward.isDefEq.respectTransparency false

/-- Paper: lem:sg-progressions (Lemma C.2), the Q-residue classes inside
the chosen W-progression. -/
def progressionSubclasses (Q W s : ℕ) : Finset (Fin Q) :=
  univ.filter (fun a => Nat.ModEq W a.val s)

/-- Paper: lem:sg-progressions (Lemma C.2), exact finite partition
with the actual real-endpoint source interval. -/
theorem sumProgressionSubclasses {A : Type*} [AddCommMonoid A]
    (u : ℝ) {Q W : ℕ} (hQ : 0 < Q) (hWQ : W ∣ Q) (s : ℕ) (F : ℕ → A) :
    (∑ a ∈ progressionSubclasses Q W s, ∑ n ∈ probe u Q a, F n) =
      ∑ n ∈ initialClass u W s, F n := by
  let residue : ℕ → Fin Q := fun n => ⟨n % Q, Nat.mod_lt n hQ⟩
  have hp (a : Fin Q) : probe u Q a =
      (sample u).filter (fun n => residue n = a) := by
    ext n
    simp only [probe, initialClass, mem_filter, Nat.ModEq,
      Nat.mod_eq_of_lt a.isLt, Fin.ext_iff, residue]
  have hf : (sample u).filter
      (fun n => residue n ∈ progressionSubclasses Q W s) = initialClass u W s := by
    ext n
    simp only [mem_filter, progressionSubclasses, mem_univ, true_and,
      initialClass, Nat.ModEq, residue, Nat.mod_mod_of_dvd n hWQ]
  simp_rw [hp]
  rw [Finset.sum_fiberwise_eq_sum_filter, hf]

/-- Paper: lem:sg-progressions (Lemma C.2), source cardinalities add
exactly to the cardinality of the progression. -/
theorem sumProgressionSubclassCard (u : ℝ) {Q W : ℕ}
    (hQ : 0 < Q) (hWQ : W ∣ Q) (s : ℕ) :
    (∑ a ∈ progressionSubclasses Q W s, ((probe u Q a).card : ℝ)) =
      ((initialClass u W s).card : ℝ) := by
  simpa only [sum_const, nsmul_eq_mul, mul_one] using
    sumProgressionSubclasses u hQ hWQ s (fun _ => (1 : ℝ))

/-- Paper: lem:sg-progressions (Lemma C.2), a Q-periodic weight is
constant on each original arithmetic source class. -/
theorem periodicValueOnProbe {A : Type*} {Q : ℕ} {g : ℕ → A}
    (hperiod : Function.Periodic g Q) (u : ℝ) (a : Fin Q)
    {n : ℕ} (hn : n ∈ probe u Q a) : g n = g a := by
  have hmod : n % Q = (a : ℕ) := by
    have hm := (Finset.mem_filter.mp hn).2
    change n % Q = (a : ℕ) % Q at hm
    simpa only [Nat.mod_eq_of_lt a.isLt] using hm
  rw [← hperiod.map_mod_nat n, hmod]

/-- Paper: lem:sg-progressions (Lemma C.2), exact-mass aggregation of
uniform per-class model errors. The class count is never used as a weight. -/
theorem progressionWeightedClassError (u : ℝ) {Q W : ℕ}
    (hQ : 0 < Q) (hWQ : W ∣ Q) (s : ℕ)
    (g F : ℕ → ℂ) (B : ℂ) {ε : ℝ}
    (hg : ∀ n, ‖g n‖ ≤ 1) (hperiod : Function.Periodic g Q)
    (hclass : ∀ a ∈ progressionSubclasses Q W s,
      ‖(∑ n ∈ probe u Q a, F n) - ((probe u Q a).card : ℂ) * B‖ ≤
        ((probe u Q a).card : ℝ) * ε) :
    ‖(∑ n ∈ initialClass u W s, g n * F n) -
      (∑ n ∈ initialClass u W s, g n) * B‖ ≤
        ((initialClass u W s).card : ℝ) * ε := by
  have he : (∑ n ∈ initialClass u W s, g n * F n) -
      (∑ n ∈ initialClass u W s, g n) * B =
      ∑ a ∈ progressionSubclasses Q W s, g a *
        ((∑ n ∈ probe u Q a, F n) - ((probe u Q a).card : ℂ) * B) := by
    calc
      _ = ∑ n ∈ initialClass u W s, g n * (F n - B) := by
        simp only [mul_sub, sum_sub_distrib, sum_mul]
      _ = ∑ a ∈ progressionSubclasses Q W s,
          ∑ n ∈ probe u Q a, g n * (F n - B) :=
        (sumProgressionSubclasses u hQ hWQ s _).symm
      _ = _ := by
        apply sum_congr rfl
        intro a ha
        calc
          _ = ∑ n ∈ probe u Q a, g a * (F n - B) := by
            apply sum_congr rfl
            intro n hn
            rw [periodicValueOnProbe hperiod u a hn]
          _ = _ := by simp only [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [he]
  calc
    _ ≤ ∑ a ∈ progressionSubclasses Q W s,
        ‖g a * ((∑ n ∈ probe u Q a, F n) - ((probe u Q a).card : ℂ) * B)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a ∈ progressionSubclasses Q W s, ((probe u Q a).card : ℝ) * ε := by
      apply sum_le_sum
      intro a ha
      rw [norm_mul]
      exact ((mul_le_mul_of_nonneg_right (hg a) (norm_nonneg _)).trans_eq
        (one_mul _)).trans (hclass a ha)
    _ = _ := by rw [← sum_mul, sumProgressionSubclassCard u hQ hWQ s]

/-- Paper: lem:sg-progressions (Lemma C.2), the normalized class
aggregation error is at most (1+W/u)ε, uniformly in the refinement Q. -/
theorem normalizedProgressionClassError {u : ℝ} (hu : 0 < u)
    {Q W : ℕ} (hQ : 0 < Q) (hW : 0 < W) (hWQ : W ∣ Q) (s : ℕ)
    (g F : ℕ → ℂ) (B : ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ n, ‖g n‖ ≤ 1) (hperiod : Function.Periodic g Q)
    (hclass : ∀ a ∈ progressionSubclasses Q W s,
      ‖(∑ n ∈ probe u Q a, F n) - ((probe u Q a).card : ℂ) * B‖ ≤
        ((probe u Q a).card : ℝ) * ε) :
    (W : ℝ) / u * ‖(∑ n ∈ initialClass u W s, g n * F n) -
      (∑ n ∈ initialClass u W s, g n) * B‖ ≤ (1 + (W : ℝ) / u) * ε := by
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hc : ((initialClass u W s).card : ℝ) ≤ u / W + 1 := by
    have hh := (abs_lt.mp (initial_class_card_error_sharp u W s hu.le hW)).2
    linarith
  calc
    _ ≤ (W : ℝ) / u * (((initialClass u W s).card : ℝ) * ε) :=
      mul_le_mul_of_nonneg_left
        (progressionWeightedClassError u hQ hWQ s g F B hg hperiod hclass) (by positivity)
    _ ≤ (W : ℝ) / u * ((u / W + 1) * ε) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hε) (by positivity)
    _ = (1 + (W : ℝ) / u) * ε := by field_simp <;> ring

end LambertDigits.Pairs.FixedGap
