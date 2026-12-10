import LambertDigits.Primes.Shifted.RareShiftedCount
import LambertDigits.Primes.Shifted.LogPowerTails

/-! # The complete rare-small-factor input for shifted primes

A fixed finite initial range is absorbed explicitly into the counting
constant. The final reciprocal estimate is uniform over all finite
tails and has the printed exponent one quarter.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Finset Real
open scoped Classical
namespace LambertDigits.Primes.Shifted

/-- An eventual logarithmic power saving extends to every natural
prefix above two, with an explicit finite-initial-range constant. -/
theorem logarithmic_count_global (S : Set ℕ) {δ : ℝ} (hδ : 0≤δ)
    (hc : ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ X : ℕ, N≤X → 3≤X →
      (((Icc 1 X).filter (fun a=>a∈S)).card : ℝ) ≤ C*X*(Real.log X)^(-(1+δ))) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 3≤X →
      (((Icc 1 X).filter (fun a=>a∈S)).card : ℝ) ≤ C*X*(Real.log X)^(-(1+δ)) := by
  obtain ⟨C,hC,N,hN⟩ := hc
  let M := max 3 N
  let D : ℝ := (Real.log M)^(1+δ)
  have hM : 3≤M := le_max_left _ _
  have hD0 : 0≤D := Real.rpow_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1≤M by omega))) _
  refine ⟨C+D, by linarith,?_⟩
  intro X hX
  have hlX : 0<Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  by_cases hNX : N≤X
  · apply (hN X hNX hX).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : C≤C+D) (Nat.cast_nonneg _))
      (Real.rpow_nonneg hlX.le _)
  · have hXM : X≤M := by dsimp [M]; omega
    have hl := Real.log_le_log (show (0 : ℝ)<X by exact_mod_cast (show 0<X by omega))
      (show (X : ℝ)≤M by exact_mod_cast hXM)
    have hp : (Real.log (X : ℝ))^(1+δ)≤D :=
      Real.rpow_le_rpow hlX.le hl (by linarith)
    have hcard : (((Icc 1 X).filter (fun a=>a∈S)).card : ℝ)≤X := by
      have hh := card_filter_le (s:=Icc 1 X) (p:=fun a=>a∈S)
      have he : (Icc 1 X).card=X := by simp
      rw [he] at hh
      exact_mod_cast hh
    have heq : (Real.log (X : ℝ))^(1+δ)*X*(Real.log (X : ℝ))^(-(1+δ))=(X : ℝ) := by
      rw [mul_right_comm, ← Real.rpow_add hlX]
      simp
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg X))
      (Real.rpow_nonneg hlX.le (-(1+δ)))
    rw [heq] at hb
    apply hcard.trans (hb.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : D≤C+D) (Nat.cast_nonneg _))
      (Real.rpow_nonneg hlX.le _)

/-- `lem:shifted-omega`: the complete printed reciprocal sparsity
condition follows from the actual uniform shifted-prime Rankin bound. -/
theorem shifted_omega_implies_rare_small (s : ℤ) (hOmega : HasShiftedOmegaBound s) :
    HasRareSmallOmega (positiveShiftedPrimes s) (1/4) := by
  have he := rare_shifted_count_eventually s hOmega
  have hc : ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, ∀ X : ℕ, N≤X → 3≤X →
      (((Icc 1 X).filter (fun a=>a∈rareShiftedIndices s (1/4))).card : ℝ) ≤
        C*X*(Real.log X)^(-(1+(1/4 : ℝ))) := by
    norm_num at he ⊢
    exact he
  obtain ⟨C,hC,hcount⟩ := logarithmic_count_global (rareShiftedIndices s (1/4))
    (by norm_num : (0 : ℝ)≤1/4) hc
  have hr : (2 : ℝ)^(-(1/4 : ℝ))<1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine ⟨4*C/(1-(2 : ℝ)^(-(1/4 : ℝ))), div_pos (by positivity) (by linarith),?_⟩
  intro X Y hY
  simpa only [rareShiftedIndices, Set.mem_setOf_eq] using
    reciprocal_mass_log_power_tail (rareShiftedIndices s (1/4)) hC
      (by norm_num : (0 : ℝ)<1/4) hcount X Y hY

#print axioms logarithmic_count_global
#print axioms shifted_omega_implies_rare_small
end LambertDigits.Primes.Shifted
