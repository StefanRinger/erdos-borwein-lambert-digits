import LambertDigits.Additive.PrimeColors
import LambertDigits.Additive.Model.Arithmetic
import LambertDigits.Binary.TypeDensityMoment
import Mathlib.Algebra.BigOperators.ModEq

/-! # Periodic residue approximations for arbitrary additive shifts -/

noncomputable section
open Filter Finset LambertDigits.Additive.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Finite capped prime valuations determine a genuinely periodic residue,
including the residue represented by zero. -/
def periodicShiftResidue (w : ℕ → ℕ) (g P k n : ℕ) : ℕ :=
  (n + ∑ p ∈ P.primesLE,
    w (p ^ LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n)) % g

/-- A source touched by a large prime whose prime value is nonzero modulo g. -/
def exceptionalPrimeSource (w : ℕ → ℕ) (g P n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ P < p ∧ ¬g ∣ w p ∧ p ∣ n

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
capped shift residue is constant on its finite modulus classes. -/
theorem periodicShiftResidueModEq (w : ℕ → ℕ) (g P k m n : ℕ)
    (hmod : Nat.ModEq (LambertDigits.Binary.typeModulus g P k) m n) :
    periodicShiftResidue w g P k m = periodicShiftResidue w g P k n := by
  have hsum : (∑ p ∈ P.primesLE,
      w (p ^ LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) m)) =
      ∑ p ∈ P.primesLE,
        w (p ^ LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n) := by
    apply sum_congr rfl
    intro p hp
    rw [LambertDigits.Resonance.ZeroBlocks.cappedValuation_eq_of_modEq
      (LambertDigits.Binary.prime_power_dvd_typeModulus hp) hmod]
  unfold periodicShiftResidue
  rw [hsum]
  exact (hmod.of_dvd (dvd_mul_right g _)).add_right _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
periodicity used to construct the residue densities. -/
theorem periodicShiftResiduePeriodic (w : ℕ → ℕ) (g P k : ℕ) :
    Function.Periodic (periodicShiftResidue w g P k) (LambertDigits.Binary.typeModulus g P k) := by
  intro n
  exact periodicShiftResidueModEq w g P k _ _ (by simp [Nat.ModEq])

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the
literal shift residue agrees with its periodic cutoff outside the original
prime-power exceptions and the new summable thin-prime exceptions. -/
theorem shiftResidueAgreesOutsideExceptions {w : ℕ → ℕ} (hw : additive w)
    (g P k : ℕ) {n : ℕ} (hn : n ≠ 0)
    (hgood : ¬LambertDigits.Binary.badType P k n)
    (hthin : ¬exceptionalPrimeSource w g P n) :
    (n + w n) % g = periodicShiftResidue w g P k n := by
  let term : ℕ → ℕ := fun p => w (p ^ LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k + 1) n)
  have hsum : (∑ p ∈ n.primeFactors, if p ≤ P then term p else 0) =
      ∑ p ∈ P.primesLE, term p := by
    rw [← sum_filter]
    apply sum_subset
    · intro p hp
      exact Nat.mem_primesLE.mpr
        ⟨(mem_filter.mp hp).2, Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
    · intro p hp hpnot
      have hpp := Nat.prime_of_mem_primesLE hp
      have hpP := (Nat.mem_primesLE.mp hp).1
      have hndiv : ¬p ∣ n := by
        intro hdiv
        exact hpnot (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hdiv, hn⟩, hpP⟩)
      have hv : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndiv
      simp [term, LambertDigits.Resonance.ZeroBlocks.cappedValuation_eq_min hpp hn, hv, hw.map_one]
  have hlocal : ∀ p ∈ n.primeFactors,
      Nat.ModEq g (w (p ^ n.factorization p)) (if p ≤ P then term p else 0) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases hpP : p ≤ P
    · have hnotpow : ¬p ^ (k + 1) ∣ n :=
        fun hdiv => hgood (Or.inr ⟨p, Nat.mem_primesLE.mpr ⟨hpP, hpp⟩, hdiv⟩)
      have hv := LambertDigits.Resonance.ZeroBlocks.cappedValuation_eq_factorization hpp hn
        (by omega : 0 < k + 1) hnotpow
      simp only [hpP, ite_true, term, hv]
      exact Nat.ModEq.rfl
    · have hpos : 0 < n.factorization p :=
        hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
      have hsmall : n.factorization p < 2 := by
        by_contra hnot
        exact hgood (Or.inl ⟨p, hpp, Nat.lt_of_not_ge hpP,
          (hpp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)
      have hv : n.factorization p = 1 := by omega
      have hd : g ∣ w p := by
        by_contra hndiv
        exact hthin ⟨p, hpp, Nat.lt_of_not_ge hpP, hndiv, Nat.dvd_of_mem_primeFactors hp⟩
      simpa only [hpP, ite_false, hv, pow_one] using Nat.modEq_zero_iff_dvd.mpr hd
  have hmod : Nat.ModEq g (w n) (∑ p ∈ P.primesLE, term p) := by
    rw [← hsum, hw.eq_sum_primePowers hn]
    exact Nat.ModEq.sum hlocal
  exact hmod.add_left n

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every
fixed periodic residue approximation has its actual positive-prefix density. -/
theorem periodicShiftResidueDensity (w : ℕ → ℕ) {g : ℕ} (hg : 0 < g)
    (P k b : ℕ) :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion
      (fun n => periodicShiftResidue w g P k n = b)) atTop
      (𝓝 (LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
        (fun n => periodicShiftResidue w g P k n = b) (LambertDigits.Binary.typeModulus g P k))) :=
  LambertDigits.Resonance.ZeroBlocks.predicateProportion_tendsto_of_periodic _
    (LambertDigits.Binary.typeModulus_pos hg P k)
    (fun n => by rw [periodicShiftResiduePeriodic])

end LambertDigits.Additive

#print axioms LambertDigits.Additive.periodicShiftResidueModEq
#print axioms LambertDigits.Additive.periodicShiftResiduePeriodic
#print axioms LambertDigits.Additive.shiftResidueAgreesOutsideExceptions
#print axioms LambertDigits.Additive.periodicShiftResidueDensity
