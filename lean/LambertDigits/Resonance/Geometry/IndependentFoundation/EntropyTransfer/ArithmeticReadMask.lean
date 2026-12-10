import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CeilingAPOffsets
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallProfileMean

/-!
# Exact arithmetic read-mask density before any entropy estimate

The full count source uses fixed offsets 0,...,T. For a fixed residue a,
only offsets for which a+t has a divisor in (D/2,D] can be read by a
ceiling dilation. The mask is therefore known before sampling n.

Translation on the full residue system and a finite sum interchange
prove its exact average cardinality. No density estimate is assumed:
the density in the conclusion is the literal finite divisor-union
density. A multiplication-table estimate, when used, is a separate
analytic input about this explicit quantity.
-/

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Finset LambertDigits.Digits.Foundation.Resonant
open scoped Classical
noncomputable section

def hasOctaveDivisor (D n : ℕ) : Prop := ∃ d ∈ Ioc (D/2) D, d ∣ n

def arithmeticReadMask (D T residue : ℕ) : Finset ℕ :=
  (range (T+1)).filter fun t => hasOctaveDivisor D (residue+t)

def octaveDivisorDensity (D Q : ℕ) : ℝ :=
  (((range Q).filter (hasOctaveDivisor D)).card : ℝ)/(Q : ℝ)

theorem hasOctaveDivisor_periodic {D Q : ℕ}
    (hQ : ∀ d ∈ Ioc (D/2) D, d ∣ Q) (n : ℕ) :
    hasOctaveDivisor D (n+Q) ↔ hasOctaveDivisor D n := by
  have hm : Nat.ModEq Q (n+Q) n := by simp [Nat.ModEq]
  constructor
  · rintro ⟨d,hd,hdiv⟩
    exact ⟨d,hd,(hm.dvd_iff (hQ d hd)).mp hdiv⟩
  · rintro ⟨d,hd,hdiv⟩
    exact ⟨d,hd,(hm.dvd_iff (hQ d hd)).mpr hdiv⟩

/-- An actual ceiling read offset belongs to the known arithmetic mask.
The offset array may be larger than the union of true read coordinates. -/
theorem ceilingSourceOffset_mem_arithmeticReadMask {D T d j : ℕ}
    (hd : d ∈ Ioc (D/2) D) (residue : ℕ)
    (hT : ceilingSourceOffset d residue j ≤ T) :
    ceilingSourceOffset d residue j ∈ arithmeticReadMask D T residue := by
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega),d,hd,?_⟩
  have hdpos : 0 < d := by have h := (mem_Ioc.mp hd).1; omega
  have hbase := dvd_add_ceilingResidueOffset hdpos (Nat.ModEq.refl residue)
  have hmul : d ∣ d*j := dvd_mul_right d j
  simpa only [ceilingSourceOffset,Nat.add_assoc] using dvd_add hbase hmul

theorem sum_octaveDivisor_shift {D Q : ℕ}
    (hQ : ∀ d ∈ Ioc (D/2) D, d ∣ Q) (t : ℕ) :
    (∑ a ∈ range Q, if hasOctaveDivisor D (a+t) then (1 : ℝ) else 0) =
      (((range Q).filter (hasOctaveDivisor D)).card : ℝ) := by
  have hp : ∀ n, (if hasOctaveDivisor D (n+Q) then (1 : ℝ) else 0) =
      if hasOctaveDivisor D n then 1 else 0 := by
    intro n
    rw [hasOctaveDivisor_periodic hQ n]
  rw [sum_periodic_block Q (fun n => if hasOctaveDivisor D n then (1 : ℝ) else 0) hp t,
    sum_boole]

/-- Exact finite Fubini identity. The residue-dependent mask is counted
before taking entropy, retaining its real sparsity factor. -/
theorem sum_arithmeticReadMask_card {D T Q : ℕ}
    (hQ : ∀ d ∈ Ioc (D/2) D, d ∣ Q) :
    (∑ a ∈ range Q, ((arithmeticReadMask D T a).card : ℝ)) =
      (T+1 : ℕ)*(((range Q).filter (hasOctaveDivisor D)).card : ℝ) := by
  have hc : ∀ a, ((arithmeticReadMask D T a).card : ℝ) =
      ∑ t ∈ range (T+1), if hasOctaveDivisor D (a+t) then (1 : ℝ) else 0 := by
    intro a
    rw [sum_boole]
    rfl
  simp_rw [hc]
  rw [sum_comm]
  simp_rw [sum_octaveDivisor_shift hQ]
  simp only [sum_const,card_range,nsmul_eq_mul]

theorem mean_arithmeticReadMask_card {D T Q : ℕ}
    (hQ : ∀ d ∈ Ioc (D/2) D, d ∣ Q) :
    (∑ a ∈ range Q, ((arithmeticReadMask D T a).card : ℝ))/(Q : ℝ) =
      (T+1 : ℕ)*octaveDivisorDensity D Q := by
  rw [sum_arithmeticReadMask_card hQ]
  unfold octaveDivisorDensity
  ring

/-- Pulling the known offset mask back along an injective ambient labeling
cannot increase its cardinality. No prime-count coordinate is discarded. -/
theorem card_preimage_arithmeticReadMask_le {R : Type*} [Fintype R] [DecidableEq R]
    (offset : R → ℕ) (hinj : Function.Injective offset) (D T a : ℕ) :
    ((univ : Finset R).filter fun r => offset r ∈ arithmeticReadMask D T a).card ≤
      (arithmeticReadMask D T a).card := by
  apply card_le_card_of_injOn offset
  · intro r hr
    exact (mem_filter.mp hr).2
  · intro r hr s hs h
    exact hinj h

end
end LambertDigits.Digits.Foundation.EntropyTransfer
