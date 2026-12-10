import LambertDigits.Additive.PrimePreservingTruncation
import LambertDigits.Additive.ResidueDensities
import LambertDigits.Additive.FourierPairs

/-! # Exact periodic remainder for a truncation with constant prime value

The zero residue is evaluated by divisibility-based capped valuations, not
by the conventional zero factorization. There is no exceptional set in
the decomposition on positive original sources.
-/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the literal finite signed correction to c times the number of distinct prime factors. -/
def constantPrimeRemainder (w : ℕ → ℕ) (c P k n : ℕ) : ℤ :=
  ∑ p ∈ P.primesLE, if p ∣ n then
    (w (p ^ LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k+1) n) : ℤ)-(c : ℤ) else 0

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the signed correction is exactly constant on the complete fixed prime-power modulus, including its zero class. -/
theorem constantPrimeRemainderModEq (w : ℕ → ℕ) (c P k m n : ℕ)
    (hmod : Nat.ModEq (LambertDigits.Binary.typeModulus c P k) m n) :
    constantPrimeRemainder w c P k m=constantPrimeRemainder w c P k n := by
  apply sum_congr rfl
  intro p hp
  have hpow := LambertDigits.Binary.prime_power_dvd_typeModulus (q := c) (k := k) hp
  have hpdvd : p ∣ LambertDigits.Binary.typeModulus c P k :=
    (dvd_pow_self p (by omega : k+1 ≠ 0)).trans hpow
  simp only [hmod.dvd_iff hpdvd,LambertDigits.Resonance.ZeroBlocks.cappedValuation_eq_of_modEq hpow hmod]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the explicit finite correction is genuinely periodic. -/
theorem constantPrimeRemainderPeriodic (w : ℕ → ℕ) (c P k : ℕ) :
    Function.Periodic (constantPrimeRemainder w c P k) (LambertDigits.Binary.typeModulus c P k) := by
  intro n
  exact constantPrimeRemainderModEq w c P k _ _ (by simp [Nat.ModEq])

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every correction is exactly the value on its fixed residue, without a wild-source exception. -/
theorem constantPrimeRemainderMod (w : ℕ → ℕ) (c P k n : ℕ) :
    constantPrimeRemainder w c P k n = constantPrimeRemainder w c P k (n%LambertDigits.Binary.typeModulus c P k) :=
  constantPrimeRemainderModEq w c P k _ _ (by simp [Nat.ModEq])

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual truncated additive value is exactly c omega plus the explicit fixed periodic signed correction on every positive source. -/
theorem constantPrimeTruncationEq {w : ℕ → ℕ} (c P k : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) {n : ℕ} (hn : 0 < n) :
    (primePreservingTruncation w P k n : ℤ)=
      (c : ℤ)*(LambertDigits.Arithmetic.Model.omega n : ℤ)+constantPrimeRemainder w c P k n := by
  let term : ℕ → ℤ := fun p =>
    if p ∣ n then (w (p^LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k+1) n) : ℤ)-(c : ℤ) else 0
  have hsmall : (∑ p ∈ n.primeFactors, if p ≤ P then term p else 0) =
      constantPrimeRemainder w c P k n := by
    rw [←sum_filter]
    apply sum_subset
    · intro p hp
      exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
    · intro p hp hnot
      have hndiv : ¬p ∣ n := by
        intro hpn
        exact hnot (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primesLE hp,hpn,hn.ne'⟩,(Nat.mem_primesLE.mp hp).1⟩)
      simp only [term,hndiv,ite_false]
  calc
    _ = ∑ p ∈ n.primeFactors, ((c : ℤ)+(if p ≤ P then term p else 0)) := by
      rw [primePreservingTruncationSum,Nat.cast_sum]
      apply sum_congr rfl
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpn := Nat.dvd_of_mem_primeFactors hp
      have hv : LambertDigits.Resonance.ZeroBlocks.cappedValuation p (k+1) n=min (n.factorization p) k := by
        simpa only [Nat.add_sub_cancel] using LambertDigits.Resonance.ZeroBlocks.cappedValuation_eq_min (e := k+1) hpp hn.ne'
      by_cases hpP : p ≤ P
      · simp only [hpP,ite_true,term,hpn,hv]
        ring
      · simp only [hpP,ite_false,hprime p hpp,add_zero]
    _ = _ := by
      rw [sum_add_distrib,hsmall,array_omega_eq_card]
      simp only [sum_const,nsmul_eq_mul]
      ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact source decomposition stated directly through its residue representative. -/
theorem constantPrimeTruncationEqMod {w : ℕ → ℕ} (c P k : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) {n : ℕ} (hn : 0 < n) :
    (primePreservingTruncation w P k n : ℤ)= (c : ℤ)*(LambertDigits.Arithmetic.Model.omega n : ℤ)+
      constantPrimeRemainder w c P k (n%LambertDigits.Binary.typeModulus c P k) := by
  rw [constantPrimeTruncationEq c P k hprime hn,←constantPrimeRemainderMod]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), an explicit finite bound on the actual signed periodic correction. -/
def constantPrimeRemainderBound (w : ℕ → ℕ) (c P k : ℕ) : ℕ :=
  (range (LambertDigits.Binary.typeModulus c P k)).sup (fun a => (constantPrimeRemainder w c P k a).natAbs)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the correction is bounded uniformly on all natural inputs by its actual finite period maximum. -/
theorem constantPrimeRemainderNatAbsLe (w : ℕ → ℕ) {c : ℕ} (hc : 0 < c) (P k n : ℕ) :
    (constantPrimeRemainder w c P k n).natAbs ≤ constantPrimeRemainderBound w c P k := by
  rw [constantPrimeRemainderMod w c P k n]
  exact Finset.le_sup (f := fun a => (constantPrimeRemainder w c P k a).natAbs)
    (mem_range.mpr (Nat.mod_lt n (LambertDigits.Binary.typeModulus_pos hc P k)))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact natural phase of n plus the fixed signed correction. -/
def constantPrimeResidue (w : ℕ → ℕ) (c P k n : ℕ) : ℕ :=
  (((n : ℤ)+constantPrimeRemainder w c P k n)%(c : ℤ)).toNat

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the explicit correction phase belongs to its literal c-element residue alphabet. -/
theorem constantPrimeResidueLt (w : ℕ → ℕ) {c : ℕ} (hc : 0 < c) (P k n : ℕ) :
    constantPrimeResidue w c P k n < c := by
  have hcZ : (0 : ℤ) < c := by exact_mod_cast hc
  have hnonneg := Int.emod_nonneg ((n : ℤ)+constantPrimeRemainder w c P k n) hcZ.ne'
  have hlt := Int.emod_lt_of_pos ((n : ℤ)+constantPrimeRemainder w c P k n) hcZ
  have he : (((((n : ℤ)+constantPrimeRemainder w c P k n)%(c : ℤ)).toNat : ℕ) : ℤ)=
      ((n : ℤ)+constantPrimeRemainder w c P k n)%(c : ℤ) := Int.toNat_of_nonneg hnonneg
  unfold constantPrimeResidue
  exact_mod_cast (show (((((n : ℤ)+constantPrimeRemainder w c P k n)%(c : ℤ)).toNat : ℕ) : ℤ)<c by rw [he]; exact hlt)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual finite phase is constant on every class of the full fixed modulus. -/
theorem constantPrimeResidueModEq (w : ℕ → ℕ) (c P k m n : ℕ)
    (hmod : Nat.ModEq (LambertDigits.Binary.typeModulus c P k) m n) :
    constantPrimeResidue w c P k m=constantPrimeResidue w c P k n := by
  have hc : Nat.ModEq c m n := hmod.of_dvd (dvd_mul_right c _)
  have hcZ : Int.ModEq (c : ℤ) (m : ℤ) (n : ℤ) := Int.natCast_modEq_iff.mpr hc
  unfold constantPrimeResidue
  rw [constantPrimeRemainderModEq w c P k m n hmod]
  exact congrArg Int.toNat (hcZ.add_right _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the exact phase is periodic on the original complete finite modulus. -/
theorem constantPrimeResiduePeriodic (w : ℕ → ℕ) (c P k : ℕ) :
    Function.Periodic (constantPrimeResidue w c P k) (LambertDigits.Binary.typeModulus c P k) := by
  intro n
  exact constantPrimeResidueModEq w c P k _ _ (by simp [Nat.ModEq])

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every positive original source has exactly the explicit periodic shift phase, including capped high powers. -/
theorem constantPrimeShiftResidueEq {w : ℕ → ℕ} (c P k : ℕ)
    (hprime : ∀ p : ℕ, p.Prime → w p=c) {n : ℕ} (hn : 0 < n) :
    (n+primePreservingTruncation w P k n)%c = constantPrimeResidue w c P k n := by
  have he : ((n+primePreservingTruncation w P k n : ℕ) : ℤ)%(c : ℤ) =
      ((n : ℤ)+constantPrimeRemainder w c P k n)%(c : ℤ) := by
    rw [Int.natCast_add,constantPrimeTruncationEq c P k hprime hn]
    simp [Int.add_emod,Int.mul_emod,add_assoc,add_comm,add_left_comm]
  have he' := congrArg Int.toNat he
  simpa only [←Int.natCast_mod,Int.toNat_natCast,constantPrimeResidue] using he'

end LambertDigits.Additive
#print axioms LambertDigits.Additive.constantPrimeTruncationEqMod
#print axioms LambertDigits.Additive.constantPrimeShiftResidueEq
