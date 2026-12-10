import LambertDigits.Resonance.ZeroBlocks.SupportDensityArithmetic
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.IndependentSymmetric

/-!
# Exact CRT product for the finite support approximation

Each prime-power modulus is positive, and the pairwise coprimality is proved
from distinct primes before applying the finite CRT expectation.
No distributional assumption is made about the actual support.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Resonance.ZeroBlocks

/-- The literal local residue average, including its zero residue. -/
def truncatedLocalSupportFactor {a : ℕ} (d : MStarData a) (w p : ℕ) : ℝ :=
  predicateResidueDensity
    (fun n => d.localFactor p (cappedValuation p (supportExponent w p) n) ≠ 0)
    (p ^ supportExponent w p)

/-- Conversion of a finite cyclic mean to its literal natural residue block. -/
theorem support_uniformMean_zmod_eq_range {Q : ℕ} [NeZero Q] (f : ℕ → ℝ) :
    LambertDigits.Averages.uniformMean (fun x : ZMod Q => f x.val) =
      (∑ n ∈ range Q, f n) / Q := by
  rw [LambertDigits.Averages.uniformMean, ZMod.card]
  congr 1
  cases Q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ Q => exact Fin.sum_univ_eq_sum_range f (Q + 1)

theorem support_indicator_eq_prod {a : ℕ} (d : MStarData a) (w n : ℕ) :
    (if truncatedSupport d w n then (1 : ℝ) else 0) =
      ∏ p : ↥w.primesLE,
        if d.localFactor p (cappedValuation p (supportExponent w p) n) ≠ 0
          then (1 : ℝ) else 0 := by
  by_cases h : truncatedSupport d w n
  · rw [if_pos h]
    symm
    apply prod_eq_one
    intro p hp
    exact if_pos (h p p.property)
  · rw [if_neg h]
    have hex : ∃ p ∈ w.primesLE,
        d.localFactor p (cappedValuation p (supportExponent w p) n) = 0 := by
      by_contra hnone
      apply h
      intro p hp hz
      exact hnone ⟨p, hp, hz⟩
    obtain ⟨p, hp, hpzero⟩ := hex
    symm
    exact prod_eq_zero (mem_univ (⟨p, hp⟩ : ↥w.primesLE)) (by simp [hpzero])

/-- The finite support density is the exact product of its local capped means. -/
theorem truncatedSupportDensity_eq_prod {a : ℕ} (d : MStarData a) (w : ℕ) :
    truncatedSupportDensity d w =
      ∏ p ∈ w.primesLE, truncatedLocalSupportFactor d w p := by
  let q : ↥w.primesLE → ℕ := fun p => p.val ^ supportExponent w p.val
  have hqpos : ∀ p : ↥w.primesLE, 0 < q p := by
    intro p
    exact pow_pos (Nat.prime_of_mem_primesLE p.property).pos _
  have hcop : Pairwise (fun p r : ↥w.primesLE => Nat.Coprime (q p) (q r)) := by
    intro p r hne
    have hval : p.val ≠ r.val := fun h => hne (Subtype.ext h)
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primesLE p.property)
      (Nat.prime_of_mem_primesLE r.property)).mpr hval).pow _ _
  have hQ : (∏ p : ↥w.primesLE, q p) = supportModulus w :=
    prod_coe_sort w.primesLE (fun p => p ^ supportExponent w p)
  letI : ∀ p : ↥w.primesLE, NeZero (q p) := fun p => ⟨(hqpos p).ne'⟩
  letI : NeZero (∏ p : ↥w.primesLE, q p) :=
    ⟨(prod_pos (fun p _ => hqpos p)).ne'⟩
  let f : ∀ p : ↥w.primesLE, ZMod (q p) → ℝ := fun p x =>
    if d.localFactor p (cappedValuation p (supportExponent w p) x.val) ≠ 0
      then 1 else 0
  have hcoord (n : ZMod (∏ p : ↥w.primesLE, q p)) (p : ↥w.primesLE) :
      (ZMod.prodEquivPi q hcop n p).val = n.val % q p := by
    have h := congrFun (map_natCast (ZMod.prodEquivPi q hcop) n.val) p
    have hcast : ZMod.prodEquivPi q hcop n p = (n.val : ZMod (q p)) := by
      simpa only [ZMod.natCast_zmod_val, Pi.natCast_apply] using h
    rw [hcast, ZMod.val_natCast]
  have hcap (n : ZMod (∏ p : ↥w.primesLE, q p)) (p : ↥w.primesLE) :
      cappedValuation p (supportExponent w p) (ZMod.prodEquivPi q hcop n p).val =
        cappedValuation p (supportExponent w p) n.val := by
    rw [hcoord]
    apply cappedValuation_eq_of_modEq (dvd_refl (q p))
    simp [Nat.ModEq]
  have hfun : (fun n : ZMod (∏ p : ↥w.primesLE, q p) =>
      if truncatedSupport d w n.val then (1 : ℝ) else 0) =
      (fun n => ∏ p : ↥w.primesLE, f p (ZMod.prodEquivPi q hcop n p)) := by
    funext n
    rw [support_indicator_eq_prod]
    apply prod_congr rfl
    intro p hp
    simp only [f, hcap]
  have hmean : LambertDigits.Averages.uniformMean
      (fun n : ZMod (∏ p : ↥w.primesLE, q p) =>
        if truncatedSupport d w n.val then (1 : ℝ) else 0) =
      truncatedSupportDensity d w := by
    rw [support_uniformMean_zmod_eq_range (Q := ∏ p : ↥w.primesLE, q p)
      (fun n => if truncatedSupport d w n then (1 : ℝ) else 0), hQ]
    unfold truncatedSupportDensity predicateResidueDensity
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← hmean, hfun, LambertDigits.Averages.uniformMean_crt_prod q hcop f]
  rw [← prod_coe_sort w.primesLE (fun p => truncatedLocalSupportFactor d w p)]
  apply prod_congr rfl
  intro p hp
  dsimp only [f]
  rw [support_uniformMean_zmod_eq_range (Q := q p)
    (fun n => if d.localFactor p (cappedValuation p (supportExponent w p) n) ≠ 0
      then (1 : ℝ) else 0)]
  unfold truncatedLocalSupportFactor predicateResidueDensity
  simp only [f, q, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

#print axioms truncatedSupportDensity_eq_prod

end LambertDigits.Resonance.ZeroBlocks
