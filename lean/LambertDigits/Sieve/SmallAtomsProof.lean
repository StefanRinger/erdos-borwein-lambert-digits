import LambertDigits.Sieve.SieveHelpersGeometry
import LambertDigits.Sieve.SmallAtoms
import LambertDigits.Sieve.Uniform

/-!
# The small-atom bound of the model lemma without a sieve assumption

The concrete relative sieve theorem is applied to the zero row primes
of an arbitrary valid atom. Its initial modulus is Q times the natural
core. All quantifiers, particularly the initial class, are retained.
Large atoms are not estimated in this module.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Sieve

set_option backward.isDefEq.respectTransparency false
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Arithmetic.Model.ModelLargeAtoms
open RelativeSieve

/-- The concrete sieve counting error for each valid prime atom. The relative
main term uses N/(Q D_c); normalization is performed only afterwards. -/
theorem prime_atom_counting_error (N xi : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (s : Fin Q) (hQ : 0 < Q) (hN : Real.exp 6 ≤ N)
    (hxi : max 65 (sieveThreshold + 1) ≤ xi)
    (hT : 0 < T.card) (hTxi : (T.card : ℝ) ≤ xi ^ 3)
    (hdiam : ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12)
    (hP : ∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
      (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q)
    (v : ↥P → Offset T → ℕ) (hv : ∀ p, admissibleRow (v p)) :
    |(((probe N Q s).filter fun n => primePatterns T P n = v).card : ℝ) -
      (N / ((Q : ℝ) * (patternsCoreNat T P v : ℝ))) *
        zeroProduct (fun p : ↥P => (p.val : ℝ)) v| ≤
      (1 / 2 : ℝ) * Real.exp (-(xi ^ 3)) *
        (N / ((Q : ℝ) * (patternsCoreNat T P v : ℝ))) *
          zeroProduct (fun p : ↥P => (p.val : ℝ)) v +
        N ^ (1 / 4 : ℝ) * Real.log N ^ (T.card + 1) := by
  have hxi65 : 65 ≤ xi := (le_max_left _ _).trans hxi
  have hxi2 : 2 ≤ xi := by linarith
  have hN0 : 0 < N := (Real.exp_pos 6).trans_le hN
  have hN1 : 1 ≤ N := (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 6)).trans hN
  have hlog : 2 ≤ Real.log N := by
    have hh := Real.log_le_log (Real.exp_pos 6) hN
    rw [Real.log_exp] at hh
    linarith
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hcop : ∀ p ∈ P, p.Coprime Q := fun p hp => (hP p hp).2.2.2
  have hdiamP : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ) :=
    fun p hp t ht u hu => (hdiam t ht u hu).trans (hP p hp).2.1
  have hz : 1 ≤ N ^ ((xi ^ 4)⁻¹) :=
    Real.one_le_rpow hN1 (inv_nonneg.mpr (pow_nonneg (by linarith : 0 ≤ xi) 4))
  have hupper : N ^ ((xi ^ 4)⁻¹) ≤ N ^ ((8 * (modelSieveK0 xi : ℝ) + 16)⁻¹) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using model_sieve_z_upper hN1 hxi65
  have hkT : 2 * T.card ≤ modelSieveK0 xi := by
    have hh := model_sieve_k0_ge_eight_mul hTxi
    omega
  have heps : sieveEpsilon T.card (modelSieveK0 xi) ≤ 1 :=
    model_sieve_epsilon_le_one hxi2 hTxi
  have hwin : ∀ p ∈ patternsProhibitionPrime T P v,
      p.Prime ∧ max (2 * (T.card : ℝ)) sieveThreshold < (p : ℝ) ∧
        (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) := by
    intro p hp
    have hpP := patterns_prohibition_prime_subset T P v hp
    refine ⟨(hP p hpP).1, ?_, (hP p hpP).2.2.1⟩
    exact (max_lt_iff.mpr ⟨model_sieve_prime_lower hxi2 hTxi,
      model_sieve_fixed_threshold hxi⟩).trans (hP p hpP).2.1
  have hmod : 0 < Q * patternsCoreNat T P v :=
    Nat.mul_pos hQ (patterns_core_nat_pos T P v hprime)
  have hsieve := sieve_relative N (N ^ ((xi ^ 4)⁻¹)) hN1 hlog hz
    (modelSieveK0 xi) (model_sieve_k0_even xi) T (patternsProhibitionPrime T P v)
    hT hkT heps hupper hwin (Q * patternsCoreNat T P v) hmod
    (fun p hp => patterns_prohibition_prime_coprime_total_modulus T P v hprime Q hcop p hp)
    (fun p hp => hdiamP p (patterns_prohibition_prime_subset T P v hp))
    (patternsClass T P v hprime hv Q hQ hcop s)
  simp only [primeHits, not_exists, not_and] at hsieve
  rw [← patterns_fiber_eq_sieve_sample N T P v hprime hv hdiamP Q hQ hcop s,
    Nat.cast_mul, ← zero_product_eq_prohibited_product T P v] at hsieve
  have heps' : sieveEpsilon T.card (modelSieveK0 xi) / 2 ≤
      (1 / 2 : ℝ) * Real.exp (-(xi ^ 3)) := by
    have hh := model_sieve_epsilon_le hxi2 hTxi
    change sieveEpsilon T.card (modelSieveK0 xi) ≤ _ at hh
    linarith
  have hX0 : 0 ≤ N / ((Q : ℝ) * (patternsCoreNat T P v : ℝ)) := by positivity
  have hV0 := (zero_product_mem_icc T P (fun p => (hprime p.val p.property).pos) hdiamP v).1
  exact hsieve.trans (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right heps' hX0) hV0) le_rfl)

/-- The literal small-atom bound with fixed common thresholds.
It uses neither a model axiom nor an arithmetic large-atom moment. -/
theorem small_atom_deviation_le_paper (N xi : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty) (hQ : 0 < Q)
    (hN : Real.exp 6 ≤ N) (hNQ : 2 * (Q : ℝ) ≤ N)
    (hxi : max 65 (sieveThreshold + 1) ≤ xi)
    (hT : (T.card : ℝ) ≤ xi ^ 3)
    (hdiam : ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12)
    (hP : ∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
      (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q) :
    smallAtomDeviation N Q T P s hS (fun p => (hP p.val p.property).1.pos) ≤
      (1 / 2 : ℝ) * Real.exp (-(xi ^ 3)) +
        3 * (Q : ℝ) * N ^ (-1 / 4 : ℝ) * (2 * Real.log N) ^ (2 * T.card + 1) := by
  by_cases hTempty : T = ∅
  · subst T
    rw [small_atom_deviation_empty_shift_set]
    have hN1 : 1 ≤ N := (Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 6)).trans hN
    have hlog := Real.log_nonneg hN1
    positivity
  · have hTpos : 0 < T.card := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTempty)
    have hxi65 : 65 ≤ xi := (le_max_left _ _).trans hxi
    apply small_atom_deviation_le_paper_of_sieve N xi Q T P s hS hQ hN hNQ
      (by linarith) (fun p hp => (hP p hp).1)
      (fun p hp t ht u hu => (hdiam t ht u hu).trans (hP p hp).2.1)
    intro v hv _hcore
    exact prime_atom_counting_error N xi Q T P s hQ hN hxi hTpos hT hdiam hP v hv

/-- The uniform small-atom contract is satisfied without an assumption.
The bound even holds without the additional upper bound on xi. -/
theorem small_atoms_uniform : smallAtomsUniform := by
  refine ⟨Real.exp 6, max 65 (sieveThreshold + 1), ?_, ?_, ?_⟩
  · linarith [Real.add_one_le_exp (6 : ℝ)]
  · exact (by norm_num : (2 : ℝ) ≤ 65).trans (le_max_left _ _)
  intro N xi hN hxi _hupper Q hQ hQN T P hT hdiam hP s hS
  have hN4 : 4 ≤ N := by linarith [Real.add_one_le_exp (6 : ℝ)]
  exact small_atom_deviation_le_paper N xi Q T P s hS hQ hN
    (two_mul_modulus_le_of_eighth hN4 hQN) hxi hT hdiam hP

#print axioms prime_atom_counting_error
#print axioms small_atom_deviation_le_paper
#print axioms small_atoms_uniform

end LambertDigits.Sieve
