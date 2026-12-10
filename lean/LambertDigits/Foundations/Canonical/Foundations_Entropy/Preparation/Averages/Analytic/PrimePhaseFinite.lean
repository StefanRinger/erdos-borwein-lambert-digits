import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.PrimePhaseSeries

/-! # Finite local phases

Before the modulus reaches the truncation length, the early coefficients may
collide. Once the modulus is at least that length, their residues are distinct.
The local mean then equals one plus the sum of their phase defects divided by
the modulus, which is the finite part of the proof of Lemma.
-/

open Finset

namespace LambertDigits.Averages

/-- An injective finite fiber sum contains at most one nonzero term
(the residue separation step in Lemma).
-/
theorem sum_fiber_eq_of_injOn {ι α R : Type*} [DecidableEq α] [AddCommMonoid R]
    (s : Finset ι) (f : ι → α) (g : ι → R) (hf : Set.InjOn f s)
    {j : ι} (hj : j ∈ s) : (∑ i ∈ s, if f j = f i then g i else 0) = g j := by
  classical
  rw [sum_eq_single j]
  · simp
  · intro i hi hij
    exact if_neg (fun h => hij (hf hi hj h.symm))
  · exact fun h => (h hj).elim

/-- A character applied to a separated fiber sum has the same fiber expansion
in character defects.
-/
theorem phaseChar_sum_fiber {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (f : ι → α) (b : ι → ℝ) (hf : Set.InjOn f s) (c : ℝ) (v : α) :
    phaseChar (c * ∑ i ∈ s, if v = f i then b i else 0) =
      1 + ∑ i ∈ s, if v = f i then phaseChar (c * b i) - 1 else 0 := by
  classical
  by_cases hv : ∃ i ∈ s, f i = v
  · obtain ⟨j, hj, rfl⟩ := hv
    rw [sum_fiber_eq_of_injOn s f b hf hj,
      sum_fiber_eq_of_injOn s f (fun i => phaseChar (c * b i) - 1) hf hj]
    ring
  · have hne : ∀ i ∈ s, v ≠ f i := fun i hi h => hv ⟨i, hi, h.symm⟩
    have hreal : (∑ i ∈ s, if v = f i then b i else 0) = 0 :=
      sum_eq_zero (fun i hi => if_neg (hne i hi))
    have hcomplex : (∑ i ∈ s, if v = f i then phaseChar (c * b i) - 1 else 0) = 0 :=
      sum_eq_zero (fun i hi => if_neg (hne i hi))
    rw [hreal, hcomplex, mul_zero, phaseChar_zero, add_zero]

/-- Distinct early indices have distinct negative residues when the modulus is
at least the cutoff.
-/
theorem neg_natCast_injOn_range (p R : ℕ) (hRp : R ≤ p) :
    Set.InjOn (fun r : ℕ => -(r : ZMod p)) (range R) := by
  intro i hi j hj heq
  have hij : (i : ZMod p) = (j : ZMod p) := neg_injective heq
  have hi' : i < p := (mem_range.mp hi).trans_le hRp
  have hj' : j < p := (mem_range.mp hj).trans_le hRp
  simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using
    congrArg ZMod.val hij

/-- The finite local mean has one defect term per early coefficient, with the
exact denominator `p`.
-/
theorem uniformMean_primePhase_truncate (p R : ℕ) [NeZero p] (hRp : R ≤ p)
    (b : ℕ → ℝ) (c : ℝ) :
    uniformMean (primePhase p (truncatePhaseCoefficients R b) c) =
      1 + (∑ r ∈ range R, (phaseChar (c * b r) - 1)) / (p : ℂ) := by
  classical
  have hpoint (v : ZMod p) : primePhase p (truncatePhaseCoefficients R b) c v =
      1 + ∑ r ∈ range R, if v = -(r : ZMod p) then phaseChar (c * b r) - 1 else 0 := by
    rw [primePhase, residuePhaseSum_truncate]
    exact phaseChar_sum_fiber (range R) (fun r => -(r : ZMod p)) b
      (neg_natCast_injOn_range p R hRp) c v
  simp only [uniformMean, hpoint, sum_add_distrib, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_one]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, if_true]
  rw [add_div, div_self (by exact_mod_cast NeZero.ne p)]

/-- Every phase defect has norm at most two.
-/
theorem norm_phaseChar_sub_one_le_two (x : ℝ) : ‖phaseChar x - 1‖ ≤ 2 := by
  calc
    ‖phaseChar x - 1‖ ≤ ‖phaseChar x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_phaseChar, norm_one]; norm_num

/-- The sum of the first `R` phase defects has norm at most `2R`.
-/
theorem norm_sum_phaseDefect_le (R : ℕ) (b : ℕ → ℝ) (c : ℝ) :
    ‖∑ r ∈ range R, (phaseChar (c * b r) - 1)‖ ≤ 2 * (R : ℝ) := by
  calc
    ‖∑ r ∈ range R, (phaseChar (c * b r) - 1)‖
        ≤ ∑ r ∈ range R, ‖phaseChar (c * b r) - 1‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ range R, (2 : ℝ) :=
      sum_le_sum (fun r _ => norm_phaseChar_sub_one_le_two _)
    _ = 2 * (R : ℝ) := by simp [mul_comm]

/-- One early coefficient with real-part gap `δ` supplies that gap to the whole
defect sum, since every other summand has nonpositive real part.
-/
theorem sum_phaseDefect_re_le (R r₀ : ℕ) (b : ℕ → ℝ) (c δ : ℝ) (hr₀ : r₀ < R)
    (hgap : δ ≤ 1 - (phaseChar (c * b r₀)).re) :
    (∑ r ∈ range R, (phaseChar (c * b r) - 1)).re ≤ -δ := by
  rw [Complex.re_sum]
  have hsum : (∑ r ∈ range R, (phaseChar (c * b r) - 1).re) ≤
      (phaseChar (c * b r₀) - 1).re := by
    have hs := single_le_sum (s := range R)
      (f := fun r => -(phaseChar (c * b r) - 1).re)
      (fun r _ => by
        simp only [neg_nonneg, Complex.sub_re, Complex.one_re, sub_nonpos]
        exact phaseChar_re_le_one (c * b r)) (mem_range.mpr hr₀)
    rw [sum_neg_distrib] at hs
    linarith
  have hlast : (phaseChar (c * b r₀) - 1).re ≤ -δ := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  exact hsum.trans hlast

/-- A separated finite phase mean has a linear norm defect once its quadratic
error is dominated by the selected real-part gap.
-/
theorem norm_uniformMean_primePhase_truncate_le (p R r₀ : ℕ) [NeZero p]
    (hRp : R ≤ p) (b : ℕ → ℝ) (c δ : ℝ) (hr₀ : r₀ < R)
    (hgap : δ ≤ 1 - (phaseChar (c * b r₀)).re)
    (hlarge : (2 * (R : ℝ)) ^ 2 ≤ δ * p) :
    ‖uniformMean (primePhase p (truncatePhaseCoefficients R b) c)‖ ≤
      1 - δ / (2 * p) := by
  rw [uniformMean_primePhase_truncate p R hRp]
  apply norm_one_add_div_le_of_re_le _ δ (2 * R) p (by positivity)
    (by exact_mod_cast NeZero.pos p)
  · exact sum_phaseDefect_re_le R r₀ b c δ hr₀ hgap
  · exact norm_sum_phaseDefect_le R b c
  · exact hlarge

end LambertDigits.Averages
