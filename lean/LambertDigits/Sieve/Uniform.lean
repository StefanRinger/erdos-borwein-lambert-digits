import LambertDigits.Sieve.Assumptions
import LambertDigits.Arithmetic.Model.ModelSmallAtomsReduction
import LambertDigits.Arithmetic.Model.ModelUniformTV

/-! # The uniform model conclusion from the small-atom estimate

The existing small-atom total variation reduction, the independent
large-atom rate and the analytic appendix majorant give the unchanged
uniform model interface of LambertDigits.Arithmetic.Model. The adapters in this module are
general implications from the uniform small-atom proposition; its
concrete proof is in the small-atom proof module. The endpoint module
inserts it and exports both agreed model statements without a
mathematical assumption.
-/

noncomputable section
open Real

set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Sieve
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

/-- When the shift set is empty, the entire pattern space consists of a
single value. Hence the two normalized laws agree exactly. -/
theorem small_atom_deviation_empty_shift_set (N : ℝ) (Q : ℕ) (P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty) (hpos : ∀ p : ↥P, 0 < p.val) :
    smallAtomDeviation N Q ∅ P s hS hpos = 0 := by
  unfold smallAtomDeviation
  rw [DiscreteDistribution.eq_of_subsingleton
    (arithmeticPrimePatternsLaw N Q ∅ P s hS) (referencePrimePatternsLaw ∅ P hpos)]
  simp [DiscreteDistribution.partialDeviation]

/-- The uniform modulus budget accounts for exactly the power `N^(-1/8)`
in the appendix. The logarithm exponent is increased using `|T|≤xi³`. -/
theorem small_atoms_remainder_le {N xi : ℝ} {Q R : ℕ}
    (hN : 0 < N) (hlog : 1 ≤ 2 * log N)
    (hQ : (Q : ℝ) ≤ N ^ (1 / 8 : ℝ)) (hR : (R : ℝ) ≤ xi ^ 3) :
    3 * (Q : ℝ) * N ^ (-1 / 4 : ℝ) * (2 * log N) ^ (2 * R + 1) ≤
      3 * N ^ (-1 / 8 : ℝ) * (2 * log N) ^ (2 * xi ^ 3 + 1 : ℝ) := by
  have hmod : (Q : ℝ) * N ^ (-1 / 4 : ℝ) ≤ N ^ (-1 / 8 : ℝ) := by
    calc
      _ ≤ N ^ (1 / 8 : ℝ) * N ^ (-1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hQ (rpow_nonneg hN.le _)
      _ = _ := by
        rw [← rpow_add hN]
        congr 1
        norm_num
  have hexp : (2 * log N) ^ (2 * R + 1) ≤
      (2 * log N) ^ (2 * xi ^ 3 + 1 : ℝ) := by
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le hlog
    push_cast
    linarith
  calc
    _ = 3 * ((Q : ℝ) * N ^ (-1 / 4 : ℝ)) *
        (2 * log N) ^ (2 * R + 1) := by ring
    _ ≤ 3 * N ^ (-1 / 8 : ℝ) * (2 * log N) ^ (2 * R + 1) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmod (by norm_num))
        (pow_nonneg (by linarith) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Finite addition of the established large-atom and Poisson errors.
The small-atom term is not replaced by a new total variation assumption. -/
theorem count_tv_le_model_error_of_small_atoms
    (N xi : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty) (hN : 1 < N) (hxi : 15 ≤ xi)
    (hlog : 1 ≤ 2 * log N) (hQ : (Q : ℝ) ≤ N ^ (1 / 8 : ℝ))
    (hT : (T.card : ℝ) ≤ xi ^ 3)
    (hWindowRange : modelPrimeWeightThreshold ≤ modelWindowEnd N xi)
    (hdiam : ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12)
    (hP : ∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
      (p : ℝ) ≤ modelWindowEnd N xi)
    (hsmall : smallAtomDeviation N Q T P s hS
        (fun p => (hP p.val p.property).1.pos) ≤
      (1 / 2 : ℝ) * exp (-(xi ^ 3)) +
        3 * (Q : ℝ) * N ^ (-1 / 4 : ℝ) * (2 * log N) ^ (2 * T.card + 1)) :
    countTV N Q T P s ≤ modelErrorAppendix N xi := by
  have htv := count_tv_le_small_atom_deviation N xi Q T P s hS hN hxi
    hT hWindowRange hdiam hP
  have hrest := small_atoms_remainder_le (by linarith : 0 < N) hlog hQ hT
  have hexp := exp_pos (-(xi ^ 3))
  unfold modelErrorAppendix
  simp only [Real.rpow_eq_pow]
  linarith only [htv, hsmall, hrest, hexp]

/-- The literal uniform model interface under exactly one visible arithmetic
input. All thresholds remain independent of `Q,T,P,s`. -/
theorem model_lemma26_uniform_of_small_atoms (hSmall : smallAtomsUniform) :
    LambertDigits.Arithmetic.Model.modelLemma26Uniform := by
  obtain ⟨Na, xa, hNa, hxa, hsmall⟩ := hSmall
  obtain ⟨Nf, hNf, hfehler⟩ := model_error_uniform_threshold_four
  obtain ⟨Nc, xc, hNc, hxc, hcore⟩ := model_core_window_threshold_uniform
  apply model_lemma26_uniform_iff_tv.mpr
  refine ⟨max (max 4 (exp 1)) (max Na (max Nf Nc)), max xa xc, ?_, ?_, ?_⟩
  · exact (show (2 : ℝ) ≤ 4 by norm_num).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · exact hxa.trans (le_max_left _ _)
  intro N xi hN hxi hupper Q hQ hQN T P hT hdiam hP s
  have hN4 : 4 ≤ N :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNexp : exp 1 ≤ N :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNlarge : max Na (max Nf Nc) ≤ N := (le_max_right _ _).trans hN
  have hNaN : Na ≤ N := (le_max_left _ _).trans hNlarge
  have hNfc : max Nf Nc ≤ N := (le_max_right _ _).trans hNlarge
  have hNfN : Nf ≤ N := (le_max_left _ _).trans hNfc
  have hNcN : Nc ≤ N := (le_max_right _ _).trans hNfc
  have hxaXi : xa ≤ xi := (le_max_left _ _).trans hxi
  have hxcXi : xc ≤ xi := (le_max_right _ _).trans hxi
  have hxi65 : 65 ≤ xi := hxc.trans hxcXi
  have hNpos : 0 < N := by linarith
  have hlogN : 1 ≤ log N := by
    simpa only [log_exp] using log_le_log (exp_pos 1) hNexp
  have hS : (probe N Q s).Nonempty :=
    initial_class_nonempty hQ (two_mul_modulus_le_of_eighth hN4 hQN)
  have hP' : ∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
      (p : ℝ) ≤ modelWindowEnd N xi := by
    intro p hp
    rw [model_window_end_eq_rpow hNpos]
    exact ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.1⟩
  have hsmall' := hsmall N xi hNaN hxaXi hupper Q hQ hQN T P hT hdiam hP s hS
  exact (count_tv_le_model_error_of_small_atoms N xi Q T P s hS
    (by linarith) (by linarith) (by linarith) hQN hT
    (hcore N xi hNcN hxcXi hupper) hdiam hP' hsmall').trans
    (hfehler N hNfN xi (by linarith) hupper)

/-- The existing specialized model contract follows by the unchanged
adapter; the sole hypothesis is passed on explicitly. -/
theorem model_lemma26_of_small_atoms (hSmall : smallAtomsUniform) :
    LambertDigits.Arithmetic.Model.modelLemma26 :=
  LambertDigits.Arithmetic.Model.model_lemma26_of_uniform (model_lemma26_uniform_of_small_atoms hSmall)

#print axioms small_atom_deviation_empty_shift_set
#print axioms small_atoms_remainder_le
#print axioms count_tv_le_model_error_of_small_atoms
#print axioms model_lemma26_uniform_of_small_atoms
#print axioms model_lemma26_of_small_atoms

end LambertDigits.Sieve
