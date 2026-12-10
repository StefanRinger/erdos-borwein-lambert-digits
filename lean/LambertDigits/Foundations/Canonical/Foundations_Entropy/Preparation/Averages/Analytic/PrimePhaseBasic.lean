import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Fourier.Rounding
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.FiniteModel

/-! # Nontrivial local phases and uniform damping

Lemma uses one nonzero small phase coefficient. Integer-valued prime
coefficients range over a finite bounded set, so their nontrivial phases have a
common positive real-part gap. This avoids a separate cosine monotonicity argument.
-/

open Finset

namespace LambertDigits.Averages

/-- The paper's phase character is multiplicative under addition.
-/
theorem phaseChar_add (x y : ℝ) : phaseChar (x + y) = phaseChar x * phaseChar y := by
  simp only [phaseChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The zero phase has character value one.
-/
@[simp] theorem phaseChar_zero : phaseChar 0 = 1 := by simp [phaseChar]

/-- The real part of a unit phase never exceeds one.
-/
theorem phaseChar_re_le_one (x : ℝ) : (phaseChar x).re ≤ 1 :=
  (Complex.re_le_norm _).trans_eq (norm_phaseChar x)

/-- The phase character is one exactly at integer phases.
-/
theorem phaseChar_eq_one_iff (x : ℝ) : phaseChar x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [phaseChar, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have him : 2 * Real.pi * x = (n : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hn
    exact mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
      (him.trans (mul_comm _ _))
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

/-- A nonzero phase of absolute value less than one cannot be an integer phase.
-/
theorem phaseChar_ne_one_of_abs_lt_one {x : ℝ} (hx : x ≠ 0) (hsmall : |x| < 1) :
    phaseChar x ≠ 1 := by
  intro h
  obtain ⟨n, rfl⟩ := (phaseChar_eq_one_iff x).mp h
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast hx
  have habs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  linarith

/-- A unit complex number other than one has a positive real-part gap.
-/
theorem one_sub_re_pos_of_norm_eq_one (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    0 < 1 - z.re := by
  have hre : z.re ≤ 1 := (Complex.re_le_norm z).trans_eq hz
  have hsq := Complex.sq_norm_sub_sq_re z
  rw [hz] at hsq
  by_contra h
  have heq : z.re = 1 := by linarith
  have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
  apply hne
  apply Complex.ext <;> simp [heq, him]

/-- Finitely many positive gaps admit a uniform positive lower bound.
-/
theorem exists_pos_le_finite_gaps {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 < g i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ g i := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨δ, hδ, hδg⟩ := ih (fun i hi => hg i (mem_insert_of_mem hi))
    refine ⟨min δ (g a), lt_min hδ (hg a (mem_insert_self _ _)), ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hδg i hi)

/-- One sufficiently small nonzero coefficient yields a common positive phase
gap for all bounded nonzero integer prime values.
-/
theorem exists_uniform_integer_phase_gap (M b : ℝ) (hb : b ≠ 0) (hsmall : M * |b| < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℤ, m ≠ 0 → |(m : ℝ)| ≤ M →
      δ ≤ 1 - (phaseChar ((m : ℝ) * b)).re := by
  classical
  let K : Finset ℤ := (Icc (-⌈M⌉) ⌈M⌉).filter fun m => m ≠ 0 ∧ |(m : ℝ)| ≤ M
  have hgap : ∀ m ∈ K, 0 < 1 - (phaseChar ((m : ℝ) * b)).re := by
    intro m hm
    have hmk := (mem_filter.mp hm).2
    apply one_sub_re_pos_of_norm_eq_one _ (norm_phaseChar _)
    apply phaseChar_ne_one_of_abs_lt_one
    · exact mul_ne_zero (by exact_mod_cast hmk.1) hb
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hmk.2 (abs_nonneg b)).trans_lt hsmall
  obtain ⟨δ, hδ, hδg⟩ := exists_pos_le_finite_gaps K _ hgap
  refine ⟨δ, hδ, fun m hm hM => hδg m ?_⟩
  have hceil : |(m : ℝ)| ≤ (⌈M⌉ : ℝ) := hM.trans (Int.le_ceil M)
  have hceil' : |m| ≤ ⌈M⌉ := by exact_mod_cast hceil
  exact mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp hceil'), hm, hM⟩

/-- The exact squared-norm expansion used for a finite local phase average.
-/
theorem norm_one_add_sq (z : ℂ) : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im]
  ring

/-- A negative real-part defect dominates the quadratic error when the modulus
is large. This gives the explicit linear damping needed in Lemma.
-/
theorem norm_one_add_div_le_of_re_le (z : ℂ) (δ C p : ℝ)
    (hC : 0 ≤ C) (hp : 0 < p) (hre : z.re ≤ -δ) (hnorm : ‖z‖ ≤ C)
    (hlarge : C ^ 2 ≤ δ * p) : ‖1 + z / (p : ℂ)‖ ≤ 1 - δ / (2 * p) := by
  have hsq : ‖1 + z / (p : ℂ)‖ ^ 2 = 1 + 2 * (z.re / p) + ‖z‖ ^ 2 / p ^ 2 := by
    rw [norm_one_add_sq, Complex.div_ofReal_re, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hp, div_pow]
  have hznorm : ‖z‖ ^ 2 ≤ C ^ 2 := by nlinarith [norm_nonneg z]
  have hquad : ‖z‖ ^ 2 / p ^ 2 ≤ δ / p := by
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    calc
      ‖z‖ ^ 2 ≤ C ^ 2 := hznorm
      _ ≤ δ * p := hlarge
      _ = δ / p * p ^ 2 := by field_simp
  have hreal := div_le_div_of_nonneg_right hre hp.le
  rw [neg_div] at hreal
  have hsmall : ‖1 + z / (p : ℂ)‖ ^ 2 ≤ 1 - δ / p := by linarith
  have hden : δ / (2 * p) = (δ / p) / 2 := by ring
  rw [hden]
  nlinarith [sq_nonneg (‖1 + z / (p : ℂ)‖ - 1)]

end LambertDigits.Averages
