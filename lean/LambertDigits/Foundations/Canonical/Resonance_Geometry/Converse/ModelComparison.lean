import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.Model
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.Framework

/-! # The proved model bound at the actual full count vector

The uniform theorem is already present in the compatible import
collection. The following exact reindexing identifies its arithmetic AP
law and full product-Poisson law with the current Fin-indexed source.
No pattern, coupling or TV estimate is introduced as an assumption.
-/

namespace LambertDigits.Resonance.Geometry.Converse.ModelComparison

open Finset Real LambertDigits.Resonance.ZeroBlocks LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Resonant
open scoped Classical
noncomputable section

def rangeFinEquiv (R : ℕ) : ↥(range R) ≃ Fin R where
  toFun t := ⟨t.val, mem_range.mp t.property⟩
  invFun t := ⟨t.val, mem_range.mpr t.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

def rangeVectorEquiv (R : ℕ) : (↥(range R) → ℕ) ≃ (Fin R → ℕ) where
  toFun v t := v ((rangeFinEquiv R).symm t)
  invFun v t := v (rangeFinEquiv R t)
  left_inv v := by funext t; rfl
  right_inv v := by funext t; rfl

def fullCounts (R : ℕ) (P : Finset ℕ) (n : ℕ) : Fin R → ℕ :=
  fun t => (P.filter fun p => p ∣ n + (t : ℕ)).card

theorem counts_eq_rangeVector (R : ℕ) (P : Finset ℕ) (n : ℕ) :
    fullCounts R P n = rangeVectorEquiv R (LambertDigits.Arithmetic.Model.ModelImport.count (range R) P n) := rfl

theorem probe_eq_apClass (N Q : ℕ) (s : Fin Q) :
    LambertDigits.Arithmetic.Model.ModelImport.probe (N : ℝ) Q s = apClass N Q s.val := by
  unfold LambertDigits.Arithmetic.Model.ModelImport.probe LambertDigits.Arithmetic.Model.initialClass LambertDigits.Arithmetic.Model.sample apClass
  norm_num only [show (2 : ℝ) * N = ((2 * N : ℕ) : ℝ) by norm_cast, Nat.floor_natCast]

theorem apLaw_fullCounts_rangeVector (N Q R : ℕ) (P : Finset ℕ) (s : Fin Q)
    (v : ↥(range R) → ℕ) :
    apLaw (fullCounts R P) N Q s.val (rangeVectorEquiv R v) =
      ((LambertDigits.Arithmetic.Model.ModelImport.countFiber (N : ℝ) Q (range R) P s v).card : ℝ) /
        (LambertDigits.Arithmetic.Model.ModelImport.probe (N : ℝ) Q s).card := by
  unfold apLaw LambertDigits.Arithmetic.Model.ModelImport.countFiber
  rw [probe_eq_apClass]
  congr 2
  apply congrArg Finset.card
  apply filter_congr
  intro n hn
  rw [counts_eq_rangeVector]
  exact (rangeVectorEquiv R).injective.eq_iff

theorem poisson_fullCounts_rangeVector (R : ℕ) (P : Finset ℕ)
    (v : ↥(range R) → ℕ) :
    poissonProductWeight (fun _ : Fin R => ∑ p ∈ P, (p : ℝ)⁻¹) (rangeVectorEquiv R v) =
      ∏ t : ↥(range R), LambertDigits.Arithmetic.Model.PaperParameter.poissonMass (LambertDigits.Arithmetic.Model.ModelImport.mean P) (v t) := by
  change (∏ t : Fin R, LambertDigits.Digits.Foundation.PoissonCells.poissonWeight
    (∑ p ∈ P, (p : ℝ)⁻¹) (v ((rangeFinEquiv R).symm t))) = _
  rw [(rangeFinEquiv R).symm.prod_comp (fun t : ↥(range R) =>
    LambertDigits.Digits.Foundation.PoissonCells.poissonWeight (∑ p ∈ P, (p : ℝ)⁻¹) (v t))]
  simp only [LambertDigits.Digits.Foundation.PoissonCells.poissonWeight, LambertDigits.Arithmetic.Model.PaperParameter.poissonMass,
    LambertDigits.Arithmetic.Model.ModelImport.mean, one_div]

theorem countableTV_fullCounts_eq_arithmetic_model (N Q R : ℕ) (P : Finset ℕ) (s : Fin Q) :
    countableTV (apLaw (fullCounts R P) N Q s.val)
      (poissonProductWeight (fun _ : Fin R => ∑ p ∈ P, (p : ℝ)⁻¹)) =
      LambertDigits.Arithmetic.Model.ModelImport.countTV (N : ℝ) Q (range R) P s := by
  unfold countableTV LambertDigits.Arithmetic.Model.ModelImport.countTV
  congr 1
  rw [← (rangeVectorEquiv R).tsum_eq (fun x =>
    |apLaw (fullCounts R P) N Q s.val x -
      poissonProductWeight (fun _ : Fin R => ∑ p ∈ P, (p : ℝ)⁻¹) x|)]
  apply tsum_congr
  intro v
  rw [apLaw_fullCounts_rangeVector, poisson_fullCounts_rangeVector]

/-- The complete Fin-indexed count law, with a threshold uniform in the
actual active subset, every residue and the growing coordinate count. -/
theorem fullCounts_model_uniform :
    ∃ N₀ xi₀ : ℝ, 2 ≤ N₀ ∧ 2 ≤ xi₀ ∧
      ∀ (N : ℕ) (xi : ℝ), N₀ ≤ N → xi₀ ≤ xi → xi ≤ 2 * log (log (N : ℝ)) →
        ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) →
          ∀ (R : ℕ) (P : Finset ℕ), (R : ℝ) ≤ xi ^ 3 →
            (∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
              (p : ℝ) ≤ (N : ℝ) ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q) →
            ∀ s : Fin Q,
              countableTV (apLaw (fullCounts R P) N Q s.val)
                (poissonProductWeight (fun _ : Fin R => ∑ p ∈ P, (p : ℝ)⁻¹)) ≤ 4 / xi ^ 4 := by
  obtain ⟨N₀, xi₀, hN₀, hxi₀, hmodel⟩ :=
    LambertDigits.Arithmetic.Model.model_lemma26_uniform_iff_tv.mp LambertDigits.Sieve.model_lemma26_uniform
  refine ⟨N₀, xi₀, hN₀, hxi₀, ?_⟩
  intro N xi hN hxi hlog Q hQ hQN R P hR hP s
  rw [countableTV_fullCounts_eq_arithmetic_model]
  apply hmodel (N : ℝ) xi hN hxi hlog Q hQ hQN (range R) P
  · simpa only [card_range] using hR
  · intro t ht u hu
    have htR : (t : ℝ) < R := by exact_mod_cast mem_range.mp ht
    have huR : (u : ℝ) < R := by exact_mod_cast mem_range.mp hu
    have ht0 := Nat.cast_nonneg t (α := ℝ)
    have hu0 := Nat.cast_nonneg u (α := ℝ)
    have hxi2 : 2 ≤ xi := hxi₀.trans hxi
    have hpow : xi ^ 3 < xi ^ 12 := pow_lt_pow_right₀ (by linarith) (by decide)
    exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans (hR.trans_lt hpow)
  · exact hP

#print axioms probe_eq_apClass
#print axioms countableTV_fullCounts_eq_arithmetic_model
#print axioms fullCounts_model_uniform

end
end LambertDigits.Resonance.Geometry.Converse.ModelComparison
