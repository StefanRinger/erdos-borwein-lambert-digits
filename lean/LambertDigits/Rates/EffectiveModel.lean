import LambertDigits.Rates.EffectiveSmallAtoms
import LambertDigits.Rates.EffectiveModelError
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ModelComparison

/-! The genuine complete prime-count model with explicit finite numeric thresholds. -/
namespace LambertDigits.Rates.EffectiveSieve
noncomputable section
open Finset Real LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- The actual prime-count total variation at fully displayed finite thresholds. -/
theorem count_tv_le_explicit (N xi : ℝ)
    (hN : exp (max 6 modelLogThreshold)≤N)
    (hxi : max 65 (explicitSieveThreshold+1)≤xi)
    (hupper : xi≤2*log (log N))
    (Q : ℕ) (hQ : 0<Q) (hQN : (Q:ℝ)≤N^(1/8:ℝ))
    (T P : Finset ℕ) (hT : (T.card:ℝ)≤xi^3)
    (hWindowRange : modelPrimeWeightThreshold≤N^((xi^4)⁻¹))
    (hdiam : ∀t∈T,∀u∈T,|(t:ℝ)-u|<xi^12)
    (hP : ∀p∈P,p.Prime ∧ xi^12<(p:ℝ) ∧ (p:ℝ)≤N^((xi^4)⁻¹) ∧ p.Coprime Q)
    (s : Fin Q) : countTV N Q T P s≤4/xi^4 := by
  have hN6 : exp (6:ℝ)≤N := (exp_le_exp.mpr (le_max_left _ _)).trans hN
  have hN4 : 4≤N := by linarith [add_one_le_exp (6:ℝ)]
  have hN0 : 0<N := by linarith
  have hlogN : 6≤log N := by simpa only [log_exp] using log_le_log (exp_pos _) hN6
  have hxi65 : 65≤xi := (le_max_left _ _).trans hxi
  have hS : (probe N Q s).Nonempty := initial_class_nonempty hQ
    (two_mul_modulus_le_of_eighth hN4 hQN)
  have hsmall := small_atom_deviation_le_paper_explicit N xi Q T P s hS hQ hN6
    (two_mul_modulus_le_of_eighth hN4 hQN) hxi hT hdiam hP
  have hwindow : modelPrimeWeightThreshold≤modelWindowEnd N xi := by
    rwa [model_window_end_eq_rpow hN0]
  have hP' : ∀p∈P,p.Prime ∧ xi^12<(p:ℝ) ∧ (p:ℝ)≤modelWindowEnd N xi := by
    intro p hp
    rw [model_window_end_eq_rpow hN0]
    exact ⟨(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2.1⟩
  have htv := count_tv_le_model_error_of_small_atoms N xi Q T P s hS (by linarith)
    (by linarith) (by linarith) hQN hT hwindow hdiam hP' hsmall
  have herror := modelErrorAppendix_le_explicit
    ((exp_le_exp.mpr (le_max_right _ _)).trans hN) (by linarith : 2≤xi) hupper
  exact htv.trans (herror.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

/-- The true full Fin-indexed vector, at the same explicit thresholds. -/
theorem fullCounts_model_explicit (N : ℕ) (xi : ℝ)
    (hN : exp (max 6 modelLogThreshold)≤(N:ℝ))
    (hxi : max 65 (explicitSieveThreshold+1)≤xi)
    (hupper : xi≤2*log (log (N:ℝ)))
    (Q : ℕ) (hQ : 0<Q) (hQN : (Q:ℝ)≤(N:ℝ)^(1/8:ℝ))
    (R : ℕ) (P : Finset ℕ) (hR : (R:ℝ)≤xi^3)
    (hWindowRange : modelPrimeWeightThreshold≤(N:ℝ)^((xi^4)⁻¹))
    (hP : ∀p∈P,p.Prime ∧ xi^12<(p:ℝ) ∧
      (p:ℝ)≤(N:ℝ)^((xi^4)⁻¹) ∧ p.Coprime Q) (s : Fin Q) :
    LambertDigits.Digits.Foundation.EntropyTransfer.countableTV
      (LambertDigits.Digits.Foundation.EntropyTransfer.apLaw (LambertDigits.Resonance.Geometry.Converse.ModelComparison.fullCounts R P) N Q s.val)
      (LambertDigits.Digits.Foundation.EntropyTransfer.poissonProductWeight (fun _:Fin R=>∑p∈P,(p:ℝ)⁻¹))≤4/xi^4 := by
  rw [LambertDigits.Resonance.Geometry.Converse.ModelComparison.countableTV_fullCounts_eq_arithmetic_model]
  apply count_tv_le_explicit (N:ℝ) xi hN hxi hupper Q hQ hQN (range R) P
  · simpa only [card_range] using hR
  · exact hWindowRange
  · intro t ht u hu
    have htR : (t:ℝ)<R := by exact_mod_cast mem_range.mp ht
    have huR : (u:ℝ)<R := by exact_mod_cast mem_range.mp hu
    have ht0 := Nat.cast_nonneg t (α:=ℝ)
    have hu0 := Nat.cast_nonneg u (α:=ℝ)
    have hxi65 : 65≤xi := (le_max_left _ _).trans hxi
    have hpow : xi^3<xi^12 := pow_lt_pow_right₀ (by linarith) (by decide)
    exact (abs_lt.mpr ⟨by linarith,by linarith⟩).trans (hR.trans_lt hpow)
  · exact hP

end
end LambertDigits.Rates.EffectiveSieve
