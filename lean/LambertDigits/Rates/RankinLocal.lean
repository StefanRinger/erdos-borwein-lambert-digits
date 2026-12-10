import LambertDigits.Foundations.Canonical.Arithmetic_Model.DivisorDensityBasis.MultiplicationTableCRT
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exact local Rankin means

The truncated valuation at the zero residue is retained. Letting the
prime-power period grow yields the complete geometric factor, including
for parameters below one; no squarefree replacement is made.
-/

noncomputable section
open Finset Filter Real LambertDigits.Averages LambertDigits.Averages.Ordinary
open scoped Topology Classical

namespace LambertDigits.Rates

theorem rankinMean_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem rankinMean_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformMean (fun x => f x + g x) = uniformMean f + uniformMean g := by
  simp only [uniformMean, sum_add_distrib, add_div]

theorem rankinMean_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uniformMean (fun x => c * f x) = c * uniformMean f := by
  simp only [uniformMean, ← mul_sum, mul_div_assoc]

/-- The complete local geometric mean for the small-prime multiplicity. -/
def rankinLocalFactor (u : ℝ) (p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) / (1 - u / (p : ℝ))

theorem rankinLocalFactor_pos {u : ℝ} (hu : u < 2) {p : ℕ} (hp : p.Prime) :
    0 < rankinLocalFactor u p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact div_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))
    (sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)))

/-- The exact conditional local moment on one prime-power period. -/
def localRankinMean (p K a : ℕ) (u : ℝ) [NeZero (p ^ K)] : ℝ :=
  uniformMean (fun x : ZMod (p ^ K) =>
    if p ^ a ∣ x.val then u ^ truncatedValuation p K x.val else 0)

theorem conditional_truncated_power_tail {p K a : ℕ} (hp : p.Prime)
    (ha : a ≤ K) (u : ℝ) (n : ℕ) :
    (if p ^ a ∣ n then u ^ truncatedValuation p K n else 0) =
      u ^ a * (if p ^ a ∣ n then 1 else 0) +
        (u - 1) * ∑ j ∈ Ico a K, u ^ j * (if p ^ (j + 1) ∣ n then 1 else 0) := by
  have hvK := truncatedValuation_le hp K n
  by_cases hdiv : p ^ a ∣ n
  · have hav := (le_truncatedValuation_iff hp ha n).mpr hdiv
    have hf : (Ico a K).filter (fun j => p ^ (j + 1) ∣ n) =
        Ico a (truncatedValuation p K n) := by
      ext j
      simp only [mem_filter, mem_Ico]
      constructor
      · rintro ⟨⟨haj, hjK⟩, hd⟩
        have hv := (le_truncatedValuation_iff hp (by omega : j + 1 ≤ K) n).mpr hd
        exact ⟨haj, by omega⟩
      · rintro ⟨haj, hjv⟩
        exact ⟨⟨haj, by omega⟩,
          (le_truncatedValuation_iff hp (by omega : j + 1 ≤ K) n).mp (by omega)⟩
    simp only [if_pos hdiv, mul_one, mul_ite, mul_zero]
    rw [← sum_filter, hf]
    nlinarith [geom_sum_Ico_mul u hav]
  · have hf : (∑ j ∈ Ico a K, u ^ j * (if p ^ (j + 1) ∣ n then 1 else 0)) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hnext : ¬ p ^ (j + 1) ∣ n := fun h => hdiv
        ((Nat.pow_dvd_pow p (by have := (mem_Ico.mp hj).1; omega)).trans h)
      simp [hnext]
    simp only [if_neg hdiv, hf, mul_zero, add_zero]

/-- The exact finite mean is a finite geometric tail, valid on both
sides of the parameter one. -/
theorem localRankinMean_eq_tail {p K a : ℕ} (hp : p.Prime) [NeZero (p ^ K)]
    (ha : a ≤ K) (u : ℝ) :
    localRankinMean p K a u =
      (u / p) ^ a + ((u - 1) / p) * ∑ j ∈ Ico a K, (u / p) ^ j := by
  unfold localRankinMean
  simp_rw [conditional_truncated_power_tail hp ha u]
  rw [rankinMean_add, rankinMean_mul, rankinMean_mul, uniformMean_sum,
    uniformMean_truncated_tail hp ha]
  have hs : (∑ j ∈ Ico a K, uniformMean (fun x : ZMod (p ^ K) =>
      u ^ j * (if p ^ (j + 1) ∣ x.val then 1 else 0))) =
      (1 / (p : ℝ)) * ∑ j ∈ Ico a K, (u / p) ^ j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [rankinMean_mul, uniformMean_truncated_tail hp (by have := (mem_Ico.mp hj).2; omega),
      pow_succ, div_pow]
    ring
  rw [hs, div_pow]
  ring

theorem geometric_mean_algebra {r A T S p : ℝ} (hr : r ≠ 1)
    (hS : S * (1 - r) = A - T) :
    A + (r - 1 / p) * S =
      A * ((1 - 1 / p) / (1 - r)) + T * (1 - (1 - 1 / p) / (1 - r)) := by
  have hden : 1 - r ≠ 0 := by intro h; apply hr; linarith
  apply (mul_right_inj' hden).mp
  field_simp [hden]
  nlinarith [hS, congrArg (fun x : ℝ => (r - 1 / p) * x) hS]

/-- The exact local moment differs from its limiting geometric factor
by one explicitly decaying power. -/
theorem localRankinMean_eq_geometric {p K a : ℕ} (hp : p.Prime)
    [NeZero (p ^ K)] (ha : a ≤ K) {u : ℝ} (hu : u < 2) :
    localRankinMean p K a u =
      (u / p) ^ a * rankinLocalFactor u p +
        (u / p) ^ K * (1 - rankinLocalFactor u p) := by
  rw [localRankinMean_eq_tail hp ha]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr : u / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hg := geometric_mean_algebra (p := (p : ℝ)) (ne_of_lt hr)
    (geom_sum_Ico_mul_neg (u / (p : ℝ)) ha)
  unfold rankinLocalFactor
  convert hg using 1 <;> ring

/-- The complete local mean is obtained as a genuine limit of finite
residue averages. -/
theorem localRankinMean_tendsto {p : ℕ} (hp : p.Prime) (a : ℕ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u < 2) :
    letI : ∀ K : ℕ, NeZero (p ^ K) := fun K => ⟨pow_ne_zero K hp.ne_zero⟩
    Tendsto (fun K : ℕ => localRankinMean p K a u) atTop
      (𝓝 ((u / p) ^ a * rankinLocalFactor u p)) := by
  letI : ∀ K : ℕ, NeZero (p ^ K) := fun K => ⟨pow_ne_zero K hp.ne_zero⟩
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr0 : 0 ≤ u / (p : ℝ) := div_nonneg hu0 (Nat.cast_nonneg p)
  have hr1 : u / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have h := (tendsto_const_nhds (x := (u / p) ^ a * rankinLocalFactor u p)).add
    (ht.mul_const (1 - rankinLocalFactor u p))
  have heq : (fun K : ℕ => localRankinMean p K a u) =ᶠ[atTop]
      (fun K : ℕ => (u / p) ^ a * rankinLocalFactor u p +
        (u / p) ^ K * (1 - rankinLocalFactor u p)) := by
    filter_upwards [eventually_ge_atTop a] with K hK
    exact localRankinMean_eq_geometric hp hK hu2
  have h' : Tendsto (fun K : ℕ => (u / p) ^ a * rankinLocalFactor u p +
      (u / p) ^ K * (1 - rankinLocalFactor u p)) atTop
      (𝓝 ((u / p) ^ a * rankinLocalFactor u p)) := by
    simpa only [zero_mul, add_zero] using h
  exact h'.congr' heq.symm

end LambertDigits.Rates
