import LambertDigits.Resonance.ZeroBlocks.ResidueClassesMean

/-!
# Residue averages for an arbitrary finite law of the active-prime count

The law is a nonnegative weight `ρ` on a finite set `K` of natural numbers,
with total mass at most one. In particular, it can be the full Bernoulli
law of the number of active middle primes. Unlike the original `coreWeight`
model, no squarefree conditioning or missing mass is built into the law.

The main estimate retains the support proportion in front of the window
length. The support, the small-prime shift and the height may depend on
one another without any independence hypothesis.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Digits.Foundation.Resonant

/-- Probability of a buffered hit under a finite law of the middle-prime count. -/
def finiteHitKernel (K : Finset ℕ) (ρ : ℕ → ℝ) (t r width Δ : ℕ)
    (E h : ℕ → ℕ) (j a : ℕ) : ℝ :=
  ∑ k ∈ K with bufferedHit (t * j) (E a) r k width (h a) Δ, ρ k

/-- A zero coefficient contributes no hit probability. -/
def supportedFiniteHitKernel (K : Finset ℕ) (ρ : ℕ → ℝ) (t r width Δ : ℕ)
    (alive : ℕ → Prop) (E h : ℕ → ℕ) (j a : ℕ) : ℝ :=
  if alive a then finiteHitKernel K ρ t r width Δ E h j a else 0

theorem finiteHitKernel_nonneg
    (K : Finset ℕ) (ρ : ℕ → ℝ) (t r width Δ : ℕ)
    (E h : ℕ → ℕ) (j a : ℕ) (hρ : ∀ k ∈ K, 0 ≤ ρ k) :
    0 ≤ finiteHitKernel K ρ t r width Δ E h j a := by
  exact sum_nonneg fun k hk => hρ k (mem_filter.mp hk).1

theorem finiteHitKernel_le_one
    (K : Finset ℕ) (ρ : ℕ → ℝ) (t r width Δ : ℕ)
    (E h : ℕ → ℕ) (j a : ℕ) (hρ : ∀ k ∈ K, 0 ≤ ρ k)
    (hmass : ∑ k ∈ K, ρ k ≤ 1) :
    finiteHitKernel K ρ t r width Δ E h j a ≤ 1 := by
  apply le_trans _ hmass
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun k hk _ => hρ k hk)

theorem finiteHitKernel_periodic
    (K : Finset ℕ) (ρ : ℕ → ℝ) (t r width Δ Q : ℕ)
    (E h : ℕ → ℕ) (hE : ∀ a, E (a + Q) = E a)
    (hh : ∀ a, h (a + Q) = h a) (j a : ℕ) :
    finiteHitKernel K ρ t r width Δ E h j (a + Q) =
      finiteHitKernel K ρ t r width Δ E h j a := by
  unfold finiteHitKernel
  rw [hE, hh]

/-- For each fixed small-prime residue the translation `E(a)+r k` does
not affect the upper bound for the number of lattice points in the hit window. -/
theorem sum_finiteHitKernel_le
    (K J : Finset ℕ) (ρ : ℕ → ℝ) (t r width Δ : ℕ)
    (E h : ℕ → ℕ) (hρ : ∀ k ∈ K, 0 ≤ ρ k)
    (hmass : ∑ k ∈ K, ρ k ≤ 1) (ht : 0 < t) (a : ℕ) :
    (∑ j ∈ J, finiteHitKernel K ρ t r width Δ E h j a) ≤
      ((width + h a + r * Δ : ℕ) : ℝ) / t + 1 := by
  unfold finiteHitKernel
  simp only [sum_filter]
  rw [sum_comm]
  have hinner (k : ℕ) :
      (∑ j ∈ J, if bufferedHit (t * j) (E a) r k width (h a) Δ
        then ρ k else 0) =
      ((J.filter (fun j => bufferedHit (t * j) (E a) r k width (h a) Δ)).card : ℝ) *
        ρ k := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp_rw [hinner]
  calc
    _ ≤ ∑ k ∈ K, (((width + h a + r * Δ : ℕ) : ℝ) / t + 1) * ρ k := by
      exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
        (bufferedHit_grid_card_le J t (E a) r k width (h a) Δ ht) (hρ k hk)
    _ = (((width + h a + r * Δ : ℕ) : ℝ) / t + 1) * (∑ k ∈ K, ρ k) := by
      rw [mul_sum]
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hmass
        (show 0 ≤ ((width + h a + r * Δ : ℕ) : ℝ) / t + 1 by positivity)

/-- The literal finite-probability form, Step 5(a).
The proportion of surviving small-prime residues multiplies the main window,
and the mean height is left separate.
-/
theorem mean_supportedFiniteHitKernel_le
    (K J : Finset ℕ) (ρ : ℕ → ℝ) (Q t r width Δ : ℕ)
    (alive : ℕ → Prop) (E h : ℕ → ℕ)
    (hρ : ∀ k ∈ K, 0 ≤ ρ k) (hmass : ∑ k ∈ K, ρ k ≤ 1)
    (hQ : 0 < Q) (ht : 0 < t)
    (halive : ∀ a, alive (a + Q) ↔ alive a)
    (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, ∑ j ∈ J,
      supportedFiniteHitKernel K ρ t r width Δ alive E h j (a + j)) ≤
      supportResidueProportion Q alive * (((width : ℝ) + r * Δ) / t) +
        ((1 / (Q : ℝ)) * (∑ a ∈ range Q, (h a : ℝ))) / t + 1 := by
  have hperiod : ∀ j ∈ J, ∀ a,
      supportedFiniteHitKernel K ρ t r width Δ alive E h j (a + Q) =
        supportedFiniteHitKernel K ρ t r width Δ alive E h j a := by
    intro j hj a
    simp only [supportedFiniteHitKernel, halive a,
      finiteHitKernel_periodic K ρ t r width Δ Q E h hE hh j a]
  rw [sum_periodic_shift_kernel Q J
    (supportedFiniteHitKernel K ρ t r width Δ alive E h) hperiod]
  have hpoint (a : ℕ) :
      (∑ j ∈ J, supportedFiniteHitKernel K ρ t r width Δ alive E h j a) ≤
        (if alive a then (((width : ℝ) + r * Δ) / t) else 0) + (h a : ℝ) / t + 1 := by
    by_cases ha : alive a
    · simp only [supportedFiniteHitKernel, if_pos ha]
      have hs := sum_finiteHitKernel_le K J ρ t r width Δ E h hρ hmass ht a
      convert hs using 1 <;> push_cast <;> ring
    · simp only [supportedFiniteHitKernel, if_neg ha, sum_const_zero, zero_add]
      positivity
  have hsum := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := range Q) (fun a _ => hpoint a)) (by positivity : 0 ≤ 1 / (Q : ℝ))
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hid : (1 / (Q : ℝ)) *
      (∑ a ∈ range Q,
        ((if alive a then (((width : ℝ) + r * Δ) / t) else 0) + (h a : ℝ) / t + 1)) =
      supportResidueProportion Q alive * (((width : ℝ) + r * Δ) / t) +
        ((1 / (Q : ℝ)) * (∑ a ∈ range Q, (h a : ℝ))) / t + 1 := by
    simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
      card_range, mul_one, ← sum_div, supportResidueProportion]
    field_simp
    <;> ring
  exact hsum.trans_eq hid

theorem mean_supportedFiniteHitKernel_le_of_height_mean
    (K J : Finset ℕ) (ρ : ℕ → ℝ) (Q t r width Δ : ℕ)
    (alive : ℕ → Prop) (E h : ℕ → ℕ) (H : ℝ)
    (hρ : ∀ k ∈ K, 0 ≤ ρ k) (hmass : ∑ k ∈ K, ρ k ≤ 1)
    (hQ : 0 < Q) (ht : 0 < t)
    (halive : ∀ a, alive (a + Q) ↔ alive a)
    (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a)
    (hH : (1 / (Q : ℝ)) * (∑ a ∈ range Q, (h a : ℝ)) ≤ H) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, ∑ j ∈ J,
      supportedFiniteHitKernel K ρ t r width Δ alive E h j (a + j)) ≤
      supportResidueProportion Q alive * (((width : ℝ) + r * Δ) / t) + H / t + 1 := by
  apply (mean_supportedFiniteHitKernel_le K J ρ Q t r width Δ alive E h
    hρ hmass hQ ht halive hE hh).trans
  have hdiv := div_le_div_of_nonneg_right hH (Nat.cast_nonneg t)
  linarith

/-- The literal positive-exponent tail weight. The indicator is retained;
there is no plateau at exponent zero. -/
def positiveTailWeight (c : ℝ) (t A j : ℕ) : ℝ :=
  if A < t * j then 1 / c ^ (t * j - A) else 0

theorem positiveTailWeight_nonneg
    (c : ℝ) (t A j : ℕ) (hc : 0 ≤ c) : 0 ≤ positiveTailWeight c t A j := by
  unfold positiveTailWeight
  split_ifs <;> positivity

theorem positiveTailWeight_sum_le_one
    (J : Finset ℕ) (c : ℝ) (t A : ℕ) (hc : 2 ≤ c) (ht : 0 < t) :
    (∑ j ∈ J, positiveTailWeight c t A j) ≤ 1 := by
  unfold positiveTailWeight
  rw [← sum_filter]
  exact lattice_positive_tail_sum_le J t A hc ht

/-- The exact finite-law expectation of the paper's `φ_j(K)` before
inserting the zero-support convention. -/
def finiteTailKernel (K : Finset ℕ) (ρ : ℕ → ℝ) (c : ℝ) (t r width Δ : ℕ)
    (E h : ℕ → ℕ) (j a : ℕ) : ℝ :=
  ∑ k ∈ K, positiveTailWeight c t (E a + r * k + width + h a + r * Δ) j * ρ k

/-- Zero coefficients have zero weighted tail. -/
def supportedFiniteTailKernel (K : Finset ℕ) (ρ : ℕ → ℝ) (c : ℝ)
    (t r width Δ : ℕ) (alive : ℕ → Prop) (E h : ℕ → ℕ) (j a : ℕ) : ℝ :=
  if alive a then finiteTailKernel K ρ c t r width Δ E h j a else 0

theorem finiteTailKernel_periodic
    (K : Finset ℕ) (ρ : ℕ → ℝ) (c : ℝ) (t r width Δ Q : ℕ)
    (E h : ℕ → ℕ) (hE : ∀ a, E (a + Q) = E a)
    (hh : ∀ a, h (a + Q) = h a) (j a : ℕ) :
    finiteTailKernel K ρ c t r width Δ E h j (a + Q) =
      finiteTailKernel K ρ c t r width Δ E h j a := by
  unfold finiteTailKernel
  rw [hE, hh]

theorem sum_finiteTailKernel_le_one
    (K J : Finset ℕ) (ρ : ℕ → ℝ) (c : ℝ) (t r width Δ : ℕ)
    (E h : ℕ → ℕ) (hρ : ∀ k ∈ K, 0 ≤ ρ k)
    (hmass : ∑ k ∈ K, ρ k ≤ 1) (hc : 2 ≤ c) (ht : 0 < t) (a : ℕ) :
    (∑ j ∈ J, finiteTailKernel K ρ c t r width Δ E h j a) ≤ 1 := by
  unfold finiteTailKernel
  rw [sum_comm]
  simp_rw [← sum_mul]
  calc
    _ ≤ ∑ k ∈ K, (1 : ℝ) * ρ k := by
      exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
        (positiveTailWeight_sum_le_one J c t (E a + r * k + width + h a + r * Δ) hc ht)
        (hρ k hk)
    _ = ∑ k ∈ K, ρ k := by simp only [one_mul]
    _ ≤ 1 := hmass

/-- The literal Section, Step 5(b): the average tail intensity is at most
one, uniformly in the height, the window length, and the buffer.
-/
theorem mean_supportedFiniteTailKernel_le_one
    (K J : Finset ℕ) (ρ : ℕ → ℝ) (Q t r width Δ : ℕ) (c : ℝ)
    (alive : ℕ → Prop) (E h : ℕ → ℕ)
    (hρ : ∀ k ∈ K, 0 ≤ ρ k) (hmass : ∑ k ∈ K, ρ k ≤ 1)
    (hQ : 0 < Q) (hc : 2 ≤ c) (ht : 0 < t)
    (halive : ∀ a, alive (a + Q) ↔ alive a)
    (hE : ∀ a, E (a + Q) = E a) (hh : ∀ a, h (a + Q) = h a) :
    (1 / (Q : ℝ)) * (∑ a ∈ range Q, ∑ j ∈ J,
      supportedFiniteTailKernel K ρ c t r width Δ alive E h j (a + j)) ≤ 1 := by
  have hperiod : ∀ j ∈ J, ∀ a,
      supportedFiniteTailKernel K ρ c t r width Δ alive E h j (a + Q) =
        supportedFiniteTailKernel K ρ c t r width Δ alive E h j a := by
    intro j hj a
    simp only [supportedFiniteTailKernel, halive a,
      finiteTailKernel_periodic K ρ c t r width Δ Q E h hE hh j a]
  rw [sum_periodic_shift_kernel Q J
    (supportedFiniteTailKernel K ρ c t r width Δ alive E h) hperiod]
  have hpoint (a : ℕ) :
      (∑ j ∈ J, supportedFiniteTailKernel K ρ c t r width Δ alive E h j a) ≤ 1 := by
    by_cases ha : alive a
    · simpa only [supportedFiniteTailKernel, if_pos ha] using
        sum_finiteTailKernel_le_one K J ρ c t r width Δ E h hρ hmass hc ht a
    · simp only [supportedFiniteTailKernel, if_neg ha, sum_const_zero]
      norm_num
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  calc
    _ ≤ (1 / (Q : ℝ)) * (∑ _a ∈ range Q, (1 : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hpoint a) (by positivity)
    _ = 1 := by
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
      field_simp

#print axioms mean_supportedFiniteHitKernel_le
#print axioms mean_supportedFiniteTailKernel_le_one

end LambertDigits.Resonance.ZeroBlocks
