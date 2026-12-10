/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PhasedFullTerm
import Mathlib.Order.Interval.Finset.Nat

namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations Finset
open scoped Classical

lemma positivePrefix_eq_nat_Ioc (F : ℕ → ℂ) (N : ℕ) :
    positivePrefix F N = ∑ n ∈ Ioc 0 N, F n := by
  unfold positivePrefix
  apply sum_bij (fun n _ => n + 1)
  · intro n hn
    have hn' := mem_range.mp hn
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro n hn m hm he
    omega
  · intro n hn
    have hn' := mem_Ioc.mp hn
    refine ⟨n - 1, mem_range.mpr (by omega), by omega⟩
  · intro n hn
    rfl

theorem pPrefix_eq_positivePrefix (f g : ℕ → ℂ) (h ℓ : ℕ) [NeZero ℓ]
    (b : ℤ) (x : ℝ) :
    pPrefix f g h ℓ b x =
      positivePrefix (phasedBasePair f g ℓ (b : ZMod ℓ) h) ⌊x⌋₊ := by
  unfold pPrefix progressionCorrelationSum
  rw [sum_filter, positivePrefix_eq_nat_Ioc]
  apply sum_congr rfl
  intro n hn
  have hn0 : 0 < n := (mem_Ioc.mp hn).1
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn0
  have hnh : (0 : ℤ) < ((n + h : ℕ) : ℤ) := by
    exact_mod_cast (show 0 < n + h by omega)
  have hmod : (n : ℤ) % (ℓ : ℤ) = b % (ℓ : ℤ) ↔
      (n : ZMod ℓ) = (b : ZMod ℓ) := by
    simpa only [Int.cast_natCast] using
      (ZMod.intCast_eq_intCast_iff' (n : ℤ) b ℓ).symm
  unfold phasedBasePair progressionSequence
  by_cases hb : (n : ZMod ℓ) = (b : ZMod ℓ)
  · have hm := hmod.mpr hb
    simp only [hm, hb, ite_true, extendByZero, add_zero, hnz, ↓reduceIte,
      Int.toNat_natCast, ← Nat.cast_add, hnh]
  · have hm : ¬((n : ℤ) % (ℓ : ℤ) = b % (ℓ : ℤ)) := fun he => hb (hmod.mp he)
    simp only [hm, hb, ite_false, zero_mul]

end LambertDigits.Correlation.Construction
