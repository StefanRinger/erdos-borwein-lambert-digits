import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

/-! # Algebraic resonance and Euler-product decay

The first part of Lemma is a finite positional-polynomial argument. The second
part uses a general analytic fact: nonnegative nonsummable norm defects force a
product to tend to zero. Establishing the prime-model defect from the paper's phase
coefficients is a separate step, not assumed to be formalized by this module.
-/

open Finset Filter Topology

namespace LambertDigits.Averages

/-- A nonzero integer coefficient vector whose positional polynomial vanishes has a
nonzero coefficient divisible by the base (algebraic core of Lemma).
-/
theorem exists_ne_zero_dvd_of_sum_mul_pow_eq_zero {s : ℤ} (hs : s ≠ 0)
    (n : ℕ) (a : Fin n → ℤ) (ha : ∃ i, a i ≠ 0)
    (hzero : ∑ i, a i * s ^ (i : ℕ) = 0) :
    ∃ i, a i ≠ 0 ∧ s ∣ a i := by
  induction n with
  | zero => obtain ⟨i, _⟩ := ha; exact Fin.elim0 i
  | succ n ih =>
    have hsplit : ∑ i, a i * s ^ (i : ℕ) =
        a 0 + s * ∑ i : Fin n, a i.succ * s ^ (i : ℕ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      ring
    rw [hsplit] at hzero
    by_cases hfirst : a 0 = 0
    · have htail : ∑ i : Fin n, a i.succ * s ^ (i : ℕ) = 0 := by
        rw [hfirst, zero_add, mul_eq_zero] at hzero
        exact hzero.resolve_left hs
      have hne : ∃ i : Fin n, a i.succ ≠ 0 := by
        obtain ⟨i, hi⟩ := ha
        refine Fin.cases ?_ (fun j hj => ⟨j, hj⟩) i hi
        simp [hfirst]
      obtain ⟨i, hi, hdiv⟩ := ih (fun i => a i.succ) hne htail
      exact ⟨i.succ, hi, hdiv⟩
    · refine ⟨0, hfirst, ⟨-(∑ i : Fin n, a i.succ * s ^ (i : ℕ)), ?_⟩⟩
      linarith

/-- A family of resonant positional polynomials annihilates any product of box factors
that vanish at nonzero multiples of the base.
-/
theorem prod_eq_zero_of_resonant {ι : Type*} [Fintype ι] {s : ℤ} (hs : s ≠ 0)
    (length : ι → ℕ) (a : (i : ι) → Fin (length i) → ℤ)
    (ha : ∃ i j, a i j ≠ 0) (hres : ∀ i, ∑ j, a i j * s ^ (j : ℕ) = 0)
    (v : (i : ι) → Fin (length i) → ℂ)
    (hv : ∀ i j, a i j ≠ 0 → s ∣ a i j → v i j = 0) :
    ∏ i, ∏ j, v i j = 0 := by
  classical
  obtain ⟨i, j, hij⟩ := ha
  obtain ⟨k, hk, hdiv⟩ := exists_ne_zero_dvd_of_sum_mul_pow_eq_zero hs
    (length i) (a i) ⟨j, hij⟩ (hres i)
  apply prod_eq_zero (mem_univ i)
  exact prod_eq_zero (mem_univ k) (hv i k hk hdiv)

/-- Exponential norm control turns divergence of nonnegative defects into product decay.
This is the Euler-product step needed in Lemma.
-/
theorem tendsto_prod_range_zero_of_exp_bound (z : ℕ → ℂ) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hdiv : ¬ Summable a)
    (hz : ∀ n, ‖z n‖ ≤ Real.exp (-a n)) :
    Tendsto (fun n => ∏ k ∈ range n, z k) atTop (𝓝 0) := by
  have hsum := (not_summable_iff_tendsto_nat_atTop_of_nonneg ha).mp hdiv
  have hlim : Tendsto (fun n => Real.exp (-(∑ k ∈ range n, a k))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum)
  refine squeeze_zero_norm (fun n => ?_) hlim
  calc ‖∏ k ∈ range n, z k‖ ≤ ∏ k ∈ range n, ‖z k‖ := norm_prod_le _ _
    _ ≤ ∏ k ∈ range n, Real.exp (-a k) :=
      prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hz k)
    _ = Real.exp (-(∑ k ∈ range n, a k)) := by rw [← Real.exp_sum, sum_neg_distrib]

/-- Linear norm defects suffice for the Euler-product step in Lemma.
-/
theorem tendsto_prod_range_zero_of_nonsummable_defect (z : ℕ → ℂ) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hdiv : ¬ Summable a) (hz : ∀ n, ‖z n‖ ≤ 1 - a n) :
    Tendsto (fun n => ∏ k ∈ range n, z k) atTop (𝓝 0) := by
  apply tendsto_prod_range_zero_of_exp_bound z a ha hdiv
  intro n
  exact (hz n).trans (by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-a n))

end LambertDigits.Averages
