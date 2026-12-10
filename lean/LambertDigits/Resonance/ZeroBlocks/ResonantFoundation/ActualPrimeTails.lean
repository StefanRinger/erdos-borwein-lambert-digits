import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallHeightWeights

/-!
# Weighted tails of the actual far-prime count and actual core product

Every prime divisor of a positive m<=X lies below X.  Thus the finite
divisibility bounds apply to the literal arithmetic functions, with no
model coupling and no omitted exceptional integers.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem farFactors_eq_filter_of_le {m X z : ℕ} (hm : 0 < m) (hmX : m ≤ X) :
    farFactors m z = (middleWindow z X).filter (fun p => p ∣ m) := by
  ext p
  simp only [farFactors, middleWindow, mem_filter, mem_Ioc,
    Nat.mem_primeFactors_of_ne_zero hm.ne']
  constructor
  · rintro ⟨⟨hp, hdiv⟩, hz⟩
    exact ⟨⟨⟨hz, (Nat.le_of_dvd hm hdiv).trans hmX⟩, hp⟩, hdiv⟩
  · rintro ⟨⟨⟨hz, hX⟩, hp⟩, hdiv⟩
    exact ⟨⟨hp, hdiv⟩, hz⟩

noncomputable def primeReciprocalSum (T z : ℕ) : ℝ :=
  ∑ p ∈ middleWindow T z, (1 : ℝ) / p

noncomputable def primeRankinExponent (T z : ℕ) (η cut : ℝ) : ℝ :=
  (∑ p ∈ middleWindow T z, ((p : ℝ) ^ (η - 1) - (p : ℝ)⁻¹)) - η * Real.log cut

theorem primeReciprocalSum_nonneg (T z : ℕ) : 0 ≤ primeReciprocalSum T z :=
  sum_nonneg fun p hp => by positivity

theorem weighted_farFactors_tail_le {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hd : ∀ i ∈ I, 0 < d i) (z X Δ : ℕ)
    (hcop : ∀ p ∈ middleWindow z X, ∀ i ∈ I, Nat.Coprime p (d i)) :
    (∑ m ∈ (Ioc 0 X).filter (fun m => Δ < (farFactors m z).card),
      (1 + divisorWeight I d w m)) ≤
        (X : ℝ) * (1 + divisorWeightMass I d w) *
          (primeReciprocalSum z X) ^ (Δ + 1) / ((Δ + 1).factorial : ℝ) := by
  have heq : (Ioc 0 X).filter (fun m => Δ < (farFactors m z).card) =
      (Ioc 0 X).filter (fun m => Δ + 1 ≤
        ((middleWindow z X).filter (fun p => p ∣ m)).card) := by
    apply filter_congr
    intro m hm
    rw [farFactors_eq_filter_of_le (mem_Ioc.mp hm).1 (mem_Ioc.mp hm).2]
    omega
  rw [heq]
  exact weighted_prime_overflow_le I d w hw hd (middleWindow z X)
    (fun p hp => middleWindow_prime hp) hcop X (Δ + 1)

theorem weighted_middleFactors_tail_le {ι : Type*} (I : Finset ι)
    (d : ι → ℕ) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hd : ∀ i ∈ I, 0 < d i) (T z : ℕ) {X : ℕ} (hX : 0 < X)
    (hcop : ∀ p ∈ middleWindow T z, ∀ i ∈ I, Nat.Coprime p (d i))
    {η cut : ℝ} (hη : 0 ≤ η) (hcut : 0 < cut) :
    (∑ m ∈ (Ioc 0 X).filter
      (fun m => cut < (primeProduct (middleFactors m T z) : ℝ)),
        (1 + divisorWeight I d w m)) ≤
      (X : ℝ) * (1 + divisorWeightMass I d w) *
        Real.exp (primeRankinExponent T z η cut) := by
  have heq : (Ioc 0 X).filter
      (fun m => cut < (primeProduct (middleFactors m T z) : ℝ)) =
      (Ioc 0 X).filter (fun m => cut <
        (primeProduct ((middleWindow T z).filter (fun p => p ∣ m)) : ℝ)) := by
    apply filter_congr
    intro m hm
    rw [middleFactors_eq_filter (Nat.ne_of_gt (mem_Ioc.mp hm).1)]
  rw [heq]
  have hh := weighted_core_tail_fraction_le_exp I d w hw hd (middleWindow T z)
    (fun p hp => middleWindow_prime hp) hcop hη hcut hX
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hh' := (div_le_iff₀ hXr).mp hh
  simpa only [primeRankinExponent, mul_assoc, mul_comm, mul_left_comm] using hh'

theorem farFactors_tail_count_le (z X Δ : ℕ) :
    (((Ioc 0 X).filter (fun m => Δ < (farFactors m z).card)).card : ℝ) ≤
      (X : ℝ) * (primeReciprocalSum z X) ^ (Δ + 1) /
        ((Δ + 1).factorial : ℝ) := by
  have hh := weighted_farFactors_tail_le (∅ : Finset ℕ) (fun _ => 1) (fun _ => 0)
    (fun i hi => by simp at hi)
    (fun i hi => by simp at hi) z X Δ
    (fun p hp i hi => by simp at hi)
  simpa [divisorWeight, divisorWeightMass] using hh

theorem middleFactors_tail_count_le (T z : ℕ) {X : ℕ} (hX : 0 < X)
    {η cut : ℝ} (hη : 0 ≤ η) (hcut : 0 < cut) :
    (((Ioc 0 X).filter (fun m => cut <
      (primeProduct (middleFactors m T z) : ℝ))).card : ℝ) ≤
        (X : ℝ) * Real.exp (primeRankinExponent T z η cut) := by
  have hh := weighted_middleFactors_tail_le (∅ : Finset ℕ) (fun _ => 1) (fun _ => 0)
    (fun i hi => by simp at hi)
    (fun i hi => by simp at hi) T z hX
    (fun p hp i hi => by simp at hi) hη hcut
  simpa [divisorWeight, divisorWeightMass] using hh

end LambertDigits.Digits.Foundation.Resonant
