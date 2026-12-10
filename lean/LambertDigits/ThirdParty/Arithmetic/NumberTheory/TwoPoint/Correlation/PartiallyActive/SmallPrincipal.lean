/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.ActiveWindows
import LambertDigits.PrimeInputs.PrimeSmallHeight

/-! # Small principal twists on the active prime window

Paper: `as:half-cutoff` (Lemma E.13).

Adapted from `LambertDigits.Correlation.Logarithmic.principal_small_distance_lower_factor` in
`LambertDigits.Correlation.Logarithmic/PrimeDistanceHalf.lean`. The prime window is additionally filtered
by the active set. Its mass carries the factor κ, and the original
function is normalized only at zero before invoking the original
nonnegativity lemma. No condition on its value at zero is added.

Both declarations use only propext, Classical.choice and Quot.sound.
-/

noncomputable section

open Finset
open scoped BigOperators Classical

namespace LambertDigits.Correlation.Construction

/-- Paper: as:half-cutoff (Lemma E.13), the small principal twist with an
arbitrary positive frequency prefactor and an explicit active-window mass. -/
theorem partialPrincipalSmallTwist_lower
    {P₀ : Set ℕ} {A X κ ρ : ℝ} {g : ℕ → ℂ} {θ t : ℝ} {q : ℕ}
    (hρ : 0 < ρ)
    (hg : LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g)
    (hprime : LambertDigits.Correlation.Interface.PartialPrimeValues P₀ A X g θ)
    (hgap : LambertDigits.Correlation.Interface.DistanceAtLeast
      (ρ * LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ)
    (hX : 1 < X) (hl : 0 < LambertDigits.Correlation.Interface.lam X) (hq : 1 ≤ q)
    (hqQ : (q : ℝ) ≤ LambertDigits.PrimeInputs.modulusBound X)
    (hAQ : LambertDigits.Correlation.Interface.lam X ^ A ≤ LambertDigits.PrimeInputs.modulusBound X)
    (hupper : LambertDigits.PrimeInputs.smallUpperBound X ≤ X ^ (2 : ℕ))
    (hmass : (κ / 8) * LambertDigits.Correlation.Interface.lam X ≤
      activePrimeWindow P₀ (LambertDigits.PrimeInputs.modulusBound X) (LambertDigits.PrimeInputs.smallUpperBound X))
    (herror : (Real.log X) ^ (-1 / 4 : ℝ) ≤
      4 * (ρ * LambertDigits.Correlation.Interface.lam X ^ (-1 / 4 : ℝ)) ^ (2 : ℕ))
    (ht : |t| ≤ (Real.log X) ^ (-1 / 2 : ℝ)) :
    (κ * ρ ^ (2 : ℕ) / 2) * Real.sqrt (LambertDigits.Correlation.Interface.lam X) ≤
      LambertDigits.Correlation.Interface.distQ g (1 : DirichletCharacter ℂ q) t (X ^ (2 : ℕ)) := by
  let f : ℕ → ℂ := zeroNormalize g
  have hf : ∀ n : ℕ, ‖f n‖ ≤ 1 := by
    intro n
    change ‖zeroNormalize g n‖ ≤ 1
    by_cases hn : n = 0
    · simp [zeroNormalize, hn]
    · rw [zeroNormalize_positive g (Nat.pos_of_ne_zero hn)]
      exact hg.1 n (Nat.pos_of_ne_zero hn)
  let δ : ℝ := ρ * LambertDigits.Correlation.Interface.lam X ^ (-1 / 4 : ℝ)
  have hδ0 : 0 ≤ δ := mul_nonneg hρ.le (Real.rpow_nonneg hl.le _)
  have hgap' : LambertDigits.Collision.distanceOfIntegers δ θ := by
    simpa only [δ, LambertDigits.Correlation.Interface.DistanceAtLeast,
      LambertDigits.Collision.distanceOfIntegers, neg_div] using hgap
  let P := ((⌊LambertDigits.PrimeInputs.smallUpperBound X⌋₊).primesLE.filter
    (fun p : ℕ => LambertDigits.PrimeInputs.modulusBound X < (p : ℝ))).filter
      (fun p : ℕ => p ∈ P₀)
  have hP : P ⊆ (⌊X ^ (2 : ℕ)⌋₊).primesLE := by
    intro p hp
    exact Nat.primesLE_mono (Nat.floor_mono hupper)
      (mem_filter.mp (mem_filter.mp hp).1).1
  have hpoint : ∀ p ∈ P, (4 * δ ^ (2 : ℕ)) / (p : ℝ) ≤
      LambertDigits.PrimeInputs.distanceSummand f (1 : DirichletCharacter ℂ q) t p := by
    intro p hp
    obtain ⟨hp', hpactive⟩ := mem_filter.mp hp
    obtain ⟨hp'', hQp⟩ := mem_filter.mp hp'
    obtain ⟨hpbound, hpp⟩ := Nat.mem_primesLE.mp hp''
    have hpb : (p : ℝ) ≤ LambertDigits.PrimeInputs.smallUpperBound X :=
      (Nat.le_floor_iff' hpp.ne_zero).mp hpbound
    have hpq : q < p := by exact_mod_cast hqQ.trans_lt hQp
    have hgp : f p = LambertDigits.Collision.ePhase θ := by
      change zeroNormalize g p = LambertDigits.Collision.ePhase θ
      rw [zeroNormalize_positive g hpp.pos]
      simpa only [if_pos hpactive, LambertDigits.Correlation.Natural.ePhase_eq_ePhase] using
        hprime p hpp (hAQ.trans_lt hQp) (hpb.trans hupper)
    rw [LambertDigits.PrimeInputs.distanceSummand, hgp, LambertDigits.PrimeInputs.principal_prime_eq_one hq hpp hpq,
      one_mul, LambertDigits.PrimeInputs.star_archPhase]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
    exact LambertDigits.PrimeInputs.phase_re_perturbation_lower hδ0 hgap'
      ((LambertDigits.PrimeInputs.small_height_phase_bound hX hpp ht hpb).trans herror)
  have hsum := Finset.sum_le_sum hpoint
  have hmass' : (4 * δ ^ (2 : ℕ)) *
      activePrimeWindow P₀ (LambertDigits.PrimeInputs.modulusBound X) (LambertDigits.PrimeInputs.smallUpperBound X) ≤
      ∑ p ∈ P, LambertDigits.PrimeInputs.distanceSummand f (1 : DirichletCharacter ℂ q) t p := by
    simpa only [activePrimeWindow, P, div_eq_mul_inv, Finset.mul_sum] using hsum
  have hlower : (κ * ρ ^ (2 : ℕ) / 2) * Real.sqrt (LambertDigits.Correlation.Interface.lam X) ≤
      (4 * δ ^ (2 : ℕ)) *
        activePrimeWindow P₀ (LambertDigits.PrimeInputs.modulusBound X) (LambertDigits.PrimeInputs.smallUpperBound X) := by
    have hh := mul_le_mul_of_nonneg_left hmass
      (by positivity : 0 ≤ 4 * δ ^ (2 : ℕ))
    have h4δ : 4 * δ ^ (2 : ℕ) =
        (4 * ρ ^ (2 : ℕ)) * (LambertDigits.Correlation.Interface.lam X ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) := by
      dsimp [δ]
      ring
    have hident : (LambertDigits.Correlation.Interface.lam X ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) *
        LambertDigits.Correlation.Interface.lam X = Real.sqrt (LambertDigits.Correlation.Interface.lam X) :=
      LambertDigits.PrimeInputs.quarter_power_sq_mul hl
    have hmul : (4 * δ ^ (2 : ℕ)) * ((κ / 8) * LambertDigits.Correlation.Interface.lam X) =
        (κ * ρ ^ (2 : ℕ) / 2) * Real.sqrt (LambertDigits.Correlation.Interface.lam X) := by
      rw [h4δ]
      calc
        4 * ρ ^ (2 : ℕ) * (LambertDigits.Correlation.Interface.lam X ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) *
            ((κ / 8) * LambertDigits.Correlation.Interface.lam X)
            = (κ * ρ ^ (2 : ℕ) / 2) *
              ((LambertDigits.Correlation.Interface.lam X ^ (-1 / 4 : ℝ)) ^ (2 : ℕ) * LambertDigits.Correlation.Interface.lam X) := by ring
        _ = _ := by rw [hident]
    linarith
  calc
    _ ≤ LambertDigits.PrimeInputs.distanceSquare f (1 : DirichletCharacter ℂ q) t (X ^ (2 : ℕ)) :=
      hlower.trans (hmass'.trans
        (LambertDigits.PrimeInputs.sum_distance_summand_le_distance_square hf _ t _ P hP))
    _ = _ :=
      (LambertDigits.Correlation.Natural.dist_q_eq_distance_square f (1 : DirichletCharacter ℂ q) t
        (X ^ (2 : ℕ))).symm.trans
        (distance_zeroNormalize g (1 : DirichletCharacter ℂ q) t (X ^ (2 : ℕ)))

/-- Paper: as:half-cutoff (Lemma E.13), the half-sized frequency cutoff
gives exactly the coefficient `κ / 8` in the small principal case. -/
theorem partialPrincipalSmallTwist_half
    {P₀ : Set ℕ} {A X κ : ℝ} {g : ℕ → ℂ} {θ t : ℝ} {q : ℕ}
    (hg : LambertDigits.Correlation.Interface.PositiveBoundedMultiplicative g)
    (hprime : LambertDigits.Correlation.Interface.PartialPrimeValues P₀ A X g θ)
    (hgap : LambertDigits.Correlation.Interface.DistanceAtLeast
      ((1 / 2 : ℝ) * LambertDigits.Correlation.Interface.lam X ^ (-(1 / 4 : ℝ))) θ)
    (hX : 1 < X) (hl : 0 < LambertDigits.Correlation.Interface.lam X) (hq : 1 ≤ q)
    (hqQ : (q : ℝ) ≤ LambertDigits.PrimeInputs.modulusBound X)
    (hAQ : LambertDigits.Correlation.Interface.lam X ^ A ≤ LambertDigits.PrimeInputs.modulusBound X)
    (hupper : LambertDigits.PrimeInputs.smallUpperBound X ≤ X ^ (2 : ℕ))
    (hmass : (κ / 8) * LambertDigits.Correlation.Interface.lam X ≤
      activePrimeWindow P₀ (LambertDigits.PrimeInputs.modulusBound X) (LambertDigits.PrimeInputs.smallUpperBound X))
    (herror : (Real.log X) ^ (-1 / 4 : ℝ) ≤
      4 * ((1 / 2 : ℝ) * LambertDigits.Correlation.Interface.lam X ^ (-1 / 4 : ℝ)) ^ (2 : ℕ))
    (ht : |t| ≤ (Real.log X) ^ (-1 / 2 : ℝ)) :
    (κ / 8) * Real.sqrt (LambertDigits.Correlation.Interface.lam X) ≤
      LambertDigits.Correlation.Interface.distQ g (1 : DirichletCharacter ℂ q) t (X ^ (2 : ℕ)) := by
  have h := partialPrincipalSmallTwist_lower (ρ := (1 / 2 : ℝ)) (by norm_num)
    hg hprime hgap hX hl hq hqQ hAQ hupper hmass herror ht
  have hcoef : κ * (1 / 2 : ℝ) ^ (2 : ℕ) / 2 = κ / 8 := by ring
  simpa only [hcoef] using h

#check @partialPrincipalSmallTwist_lower
#check @partialPrincipalSmallTwist_half
#print axioms partialPrincipalSmallTwist_lower
#print axioms partialPrincipalSmallTwist_half

end LambertDigits.Correlation.Construction

end
