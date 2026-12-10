import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.PrimePhaseFinite

/-! # Uniform contraction of the local prime factor

For a summable coefficient sequence with one small nonzero coefficient, every
bounded nonzero integer prime value has a common phase gap. A fixed truncation
preserves a fraction of this gap. Lemma therefore gives a norm bound
`1 - c / p`, with `c > 0` independent of the prime.
-/

open Finset Filter Topology

namespace LambertDigits.Averages

/-- Each local factor has unit modulus, without any summability assumption.
-/
@[simp] theorem norm_primePhase (p : ℕ) (b : ℕ → ℝ) (c : ℝ) (v : ZMod p) :
    ‖primePhase p b c v‖ = 1 := norm_phaseChar _

/-- The local phase average always has norm at most one.
-/
theorem norm_uniformMean_primePhase_le_one (p : ℕ) [NeZero p]
    (b : ℕ → ℝ) (c : ℝ) : ‖uniformMean (primePhase p b c)‖ ≤ 1 := by
  apply (norm_uniformMean_le _).trans
  simp only [norm_primePhase, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  rw [div_self (by exact_mod_cast NeZero.ne p)]

/-- A tail whose total phase mass is at most a quarter of the selected gap
preserves a linear norm defect for the infinite local mean.
-/
theorem norm_uniformMean_primePhase_le_of_tail (p R r₀ : ℕ) [NeZero p]
    {b : ℕ → ℝ} (hb : Summable b) (hRp : R ≤ p) (c δ : ℝ) (hr₀ : r₀ < R)
    (hgap : δ ≤ 1 - (phaseChar (c * b r₀)).re)
    (hlarge : (2 * (R : ℝ)) ^ 2 ≤ δ * p)
    (htail : 2 * Real.pi * |c| * (∑' r, |b (r + R)|) ≤ δ / 4) :
    ‖uniformMean (primePhase p b c)‖ ≤ 1 - (δ / 4) / p := by
  have hdiff := norm_uniformMean_primePhase_sub_le p hb
    (summable_truncatePhaseCoefficients R b) c
  rw [tsum_abs_sub_truncatePhaseCoefficients R hb] at hdiff
  have hdiff' : ‖uniformMean (primePhase p b c) -
      uniformMean (primePhase p (truncatePhaseCoefficients R b) c)‖ ≤ δ / (4 * p) := by
    apply hdiff.trans
    calc
      (2 * Real.pi * |c| / p) * (∑' r, |b (r + R)|)
          = (2 * Real.pi * |c| * (∑' r, |b (r + R)|)) / p := by ring
      _ ≤ (δ / 4) / p := div_le_div_of_nonneg_right htail (Nat.cast_nonneg _)
      _ = δ / (4 * p) := by ring
  have hfinite := norm_uniformMean_primePhase_truncate_le p R r₀ hRp b c δ
    hr₀ hgap hlarge
  calc
    ‖uniformMean (primePhase p b c)‖
        = ‖(uniformMean (primePhase p b c) -
          uniformMean (primePhase p (truncatePhaseCoefficients R b) c)) +
          uniformMean (primePhase p (truncatePhaseCoefficients R b) c)‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖uniformMean (primePhase p b c) -
          uniformMean (primePhase p (truncatePhaseCoefficients R b) c)‖ +
          ‖uniformMean (primePhase p (truncatePhaseCoefficients R b) c)‖ := norm_add_le _ _
    _ ≤ δ / (4 * p) + (1 - δ / (2 * p)) := add_le_add hdiff' hfinite
    _ = 1 - (δ / 4) / p := by ring

/-- The local factor contracts uniformly for all sufficiently large moduli and
all bounded nonzero integer values. The input is precisely the summability and
small nonzero coefficient supplied by the subwindow calculation in Lemma.
-/
theorem exists_uniform_primePhase_contraction {b : ℕ → ℝ} (hb : Summable b)
    (M : ℝ) (r₀ : ℕ) (hb₀ : b r₀ ≠ 0) (hsmall : M * |b r₀| < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ P : ℕ, ∀ (p : ℕ) [NeZero p], P ≤ p →
      ∀ m : ℤ, m ≠ 0 → |(m : ℝ)| ≤ M →
        ‖uniformMean (primePhase p b (m : ℝ))‖ ≤ 1 - c / p := by
  obtain ⟨δ, hδ, hgap⟩ := exists_uniform_integer_phase_gap M (b r₀) hb₀ hsmall
  have ht : Tendsto (fun R => 2 * Real.pi * M * (∑' r, |b (r + R)|)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_sum_nat_add (fun r => |b r|)).const_mul (2 * Real.pi * M)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (ht.eventually_lt_const (by positivity : 0 < δ / 4))
  let R := max R₀ (r₀ + 1)
  have hr₀ : r₀ < R := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have htail : 2 * Real.pi * M * (∑' r, |b (r + R)|) ≤ δ / 4 :=
    (hR₀ R (le_max_left _ _)).le
  obtain ⟨P₀, hP₀⟩ := exists_nat_ge ((2 * (R : ℝ)) ^ 2 / δ)
  refine ⟨δ / 4, by positivity, max R P₀, ?_⟩
  intro p _ hp m hm hmM
  have hRp : R ≤ p := (le_max_left _ _).trans hp
  have hPp : (P₀ : ℝ) ≤ p := by exact_mod_cast (le_max_right R P₀).trans hp
  have hlarge : (2 * (R : ℝ)) ^ 2 ≤ δ * p := by
    have h := (div_le_iff₀ hδ).mp (hP₀.trans hPp)
    simpa only [mul_comm] using h
  apply norm_uniformMean_primePhase_le_of_tail p R r₀ hb hRp (m : ℝ) δ hr₀
    (hgap m hm hmM) hlarge
  apply le_trans _ htail
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmM (by positivity)) (tsum_nonneg (fun _ => abs_nonneg _))

end LambertDigits.Averages
