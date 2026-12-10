import LambertDigits.Resonance.ZeroBlocks.Definitions
import LambertDigits.Digits.Foundation.Vendored.Prime.MertensPrimeReciprocal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Universal comparison of prime Abel sums and reciprocal prefixes: the head

All sums concern actual primes and an arbitrary selected subset. The head
estimate follows from the already proved ordinary Mertens-I upper bound,
without an analytic assumption about the selected set.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical
namespace LambertDigits.Applications.Classical

/-- Actual prime Dirichlet coefficients, extended by zero to nonprimes. -/
def selectedPrimeDirichletTerm (P : Set ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  if n.Prime ∧ n ∈ P then (n : ℝ) ^ (-s) else 0

/-- The actual Dirichlet sum over the prime subtype, used at s→1+. -/
def selectedPrimeDirichletSum (P : Set ℕ) (s : ℝ) : ℝ :=
  ∑' p : Nat.Primes, if (p : ℕ) ∈ P then ((p : ℕ) : ℝ) ^ (-s) else 0

/-- The exact bounded-error Abel hypothesis supplied by the Euler-product proof. -/
def PrimeAbelBound (P : Set ℕ) (κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in 𝓝[>] 1,
    |selectedPrimeDirichletSum P s - κ * Real.log (1 / (s - 1))| ≤ C

/-- The nonnegative head error in the paper's truncation comparison. -/
def primeAbelHeadError (P : Set ℕ) (x σ : ℝ) : ℝ :=
  ∑ p ∈ (⌊x⌋₊).primesLE.filter (fun p => p ∈ P),
    (1 - (p : ℝ) ^ (-σ)) / p

/-- The actual tail after a real cutoff. -/
def primeAbelTail (P : Set ℕ) (x σ : ℝ) : ℝ :=
  ∑' n : ℕ, if x < (n : ℝ) then selectedPrimeDirichletTerm P (1 + σ) n else 0

theorem selectedPrimeDirichletTerm_nonneg (P : Set ℕ) (s : ℝ) (n : ℕ) :
    0 ≤ selectedPrimeDirichletTerm P s n := by
  unfold selectedPrimeDirichletTerm
  split_ifs <;> positivity

theorem summable_selectedPrimeDirichletTerm (P : Set ℕ) {s : ℝ} (hs : 1 < s) :
    Summable (selectedPrimeDirichletTerm P s) := by
  apply ((Real.summable_nat_rpow).mpr (by linarith : -s < -1)).of_nonneg_of_le
    (selectedPrimeDirichletTerm_nonneg P s)
  intro n
  unfold selectedPrimeDirichletTerm
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (Nat.cast_nonneg n) _

theorem selectedPrimeDirichletSum_eq_tsum (P : Set ℕ) (s : ℝ) :
    selectedPrimeDirichletSum P s = ∑' n : ℕ, selectedPrimeDirichletTerm P s n := by
  unfold selectedPrimeDirichletSum
  change (∑' p : {n : ℕ // n.Prime}, if (p : ℕ) ∈ P then ((p : ℕ) : ℝ)^(-s) else 0) = _
  refine (_root_.tsum_subtype {n : ℕ | n.Prime}
    (fun n : ℕ => if n ∈ P then (n : ℝ)^(-s) else 0)).trans ?_
  apply tsum_congr
  intro n
  by_cases hp : n.Prime <;> by_cases hP : n ∈ P <;>
    simp [selectedPrimeDirichletTerm, Set.indicator, hp, hP]

theorem summable_primeAbelTail_terms (P : Set ℕ) (x : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ =>
      if x < (n : ℝ) then selectedPrimeDirichletTerm P (1 + σ) n else 0) := by
  apply (summable_selectedPrimeDirichletTerm P (by linarith : 1 < 1 + σ)).of_nonneg_of_le
  · intro n
    split_ifs <;> first | exact le_rfl | exact selectedPrimeDirichletTerm_nonneg _ _ _
  · intro n
    split_ifs <;> first | exact le_rfl | exact selectedPrimeDirichletTerm_nonneg _ _ _

theorem one_sub_rpow_neg_le_log_mul {p σ : ℝ} (hp : 0 < p) :
    1 - p ^ (-σ) ≤ σ * Real.log p := by
  rw [Real.rpow_def_of_pos hp]
  have h := Real.add_one_le_exp (Real.log p * -σ)
  nlinarith

theorem primeAbelHeadError_nonneg (P : Set ℕ) {x σ : ℝ} (hσ : 0 ≤ σ) :
    0 ≤ primeAbelHeadError P x σ := by
  apply sum_nonneg
  intro p hp
  have hpprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  apply div_nonneg _ (Nat.cast_nonneg p)
  apply sub_nonneg.mpr
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hpprime.one_lt.le) (by linarith)

/-- A numerical bound uniform in the selected prime set and in x≥e. -/
theorem primeAbelHeadError_le (P : Set ℕ) {x : ℝ} (hx : Real.exp 1 ≤ x) :
    primeAbelHeadError P x (1 / Real.log x) ≤ Real.log 4 + 5 := by
  have hxe : 1 < Real.exp (1 : ℝ) := by simpa using Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num)
  have hx1 : 1 < x := hxe.trans_le hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlog1 : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx
  have hlog : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlog1
  have hσ : 0 < 1 / Real.log x := one_div_pos.mpr hlog
  have hf : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx1.le
  have hflog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hf) (Nat.floor_le hx0.le)
  have hw := PrimeGapNormality.Prime.mertensPrimeLogOverSum_le_log_add hf
  change (∑ p ∈ (⌊x⌋₊).primesLE, Real.log (p : ℝ) / p) ≤
    Real.log (⌊x⌋₊ : ℝ) + Real.log 4 + 4 at hw
  have hc0 : 0 ≤ Real.log 4 + 4 := by positivity
  calc
    primeAbelHeadError P x (1 / Real.log x) ≤
        (1 / Real.log x) *
          ∑ p ∈ (⌊x⌋₊).primesLE.filter (fun p => p ∈ P), Real.log (p : ℝ) / p := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      have hpprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
      simpa only [mul_div_assoc] using
        (div_le_div_of_nonneg_right (one_sub_rpow_neg_le_log_mul hp0)
          (Nat.cast_nonneg p))
    _ ≤ (1 / Real.log x) *
        ∑ p ∈ (⌊x⌋₊).primesLE, Real.log (p : ℝ) / p := by
      apply mul_le_mul_of_nonneg_left _ hσ.le
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p hp _
      have hpprime := (Nat.mem_primesLE.mp hp).2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpprime.one_lt.le))
        (Nat.cast_nonneg p)
    _ ≤ (1 / Real.log x) * (Real.log x + Real.log 4 + 4) := by
      apply mul_le_mul_of_nonneg_left _ hσ.le
      linarith
    _ = 1 + (Real.log 4 + 4) / Real.log x := by field_simp; ring
    _ ≤ Real.log 4 + 5 := by
      have hd := div_le_self hc0 hlog1
      linarith

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.selectedPrimeDirichletSum_eq_tsum
#print axioms LambertDigits.Applications.Classical.primeAbelHeadError_le
