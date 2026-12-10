import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.BandCRTCore
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.BandParameters
import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Analytic.PrimeBands
import Mathlib.Algebra.Ring.Periodic

/-! # Lemma: the complete bandwise CRT estimate

The geometric prime bands and the explicit degree schedule discharge every
hypothesis of the finite comparison. The absolute Mertens constants are chosen
before all arithmetic progression, cutoff and frequency parameters. The modulus
`L` occurs only in the rounding term, exactly as required by the paper.
-/

open Finset

namespace LambertDigits.Averages

open Classical in
/-- Lemma for any injectively indexed finite subfamily of primes below the
cutoff. All geometric band and degree conditions are proved here. This more
general helper is specialized to the paper's complete prime set by `bandCRT`.
-/
theorem norm_bandCRT_primeFamily_le {γ : Type*} [Fintype γ]
    (B₀ C : ℝ) (hB₀ : 2 ≤ B₀)
    (hband : ∀ t : ℝ, 2 ≤ t →
      primeReciprocalMass (t ^ 2) - primeReciprocalMass t ≤ B₀)
    (hM : ∀ t : ℝ, 3 ≤ t → primeReciprocalMass t ≤ Real.log (Real.log t) + C)
    (L : ℕ) (s : ℤ) (G K u N : ℝ) (hL : 0 < L) (hG : 1 ≤ G) (hK : 1 ≤ K)
    (hu : 48 * (bandScale B₀ : ℝ) * (G + K + 1) ≤ u)
    (hN : 2 * (L : ℝ) ≤ N) (hy : 4 ≤ N ^ (1 / u))
    (q : γ → ℕ) [∀ p, NeZero (q p)] (hq : Function.Injective q)
    (hprime : ∀ p, (q p).Prime) (hcut : ∀ p, (q p : ℝ) ≤ N ^ (1 / u))
    (hnotdvd : ∀ p, ¬q p ∣ L) (F : ∀ p, ZMod (q p) → ℂ)
    (hunit : ∀ p v, ‖F p v‖ = 1) (hbudget : ∀ p, ∑ v, ‖F p v - 1‖ ≤ G) :
    ‖(progressionSample N L s hL hN).complexMean (fun n => ∏ p, F p (n : ZMod (q p))) -
      ∏ p, uniformMean (F p)‖ ≤
      2 * (4 : ℝ) ^ (-(G + K)) + (24 * L / N ^ (7 / 8 : ℝ)) *
        Real.exp (C * G) * (Real.log (6 * N ^ (1 / 8 : ℝ))) ^ G := by
  let Y : ℝ := N ^ (1 / u)
  let J := bandStop Y
  let I : Fin (J + 1) → Finset γ := fun j => geometricBand q Y J j
  let m : Fin (J + 1) → ℕ := fun j => bandDegree (bandScale B₀) (G + K) j
  let Q : ℝ := 6 * N ^ (1 / 8 : ℝ)
  have hA := one_le_bandScale hB₀
  have hX : 0 ≤ G + K := by linarith
  have hN1 : 1 ≤ N := by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hY1 : 1 ≤ Y := by dsimp only [Y]; linarith
  have hu8 := eight_le_bandParameter hA hX hu
  have hpow : 1 ≤ N ^ (1 / 8 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hQ3 : 3 ≤ Q := by dsimp only [Q]; linarith
  have hYQ : Y ≤ Q := (rpow_one_div_le_eighth hN1 hu8).trans (by dsimp only [Q]; linarith)
  have hpair : Pairwise (fun p r => Nat.Coprime (q p) (q r)) := by
    intro p r hpr
    exact (Nat.coprime_primes (hprime p) (hprime r)).mpr (fun h => hpr (hq h))
  have hLcop : ∀ p, Nat.Coprime L (q p) :=
    fun p => ((hprime p).coprime_iff_not_dvd.mpr (hnotdvd p)).symm
  have hmass : (∑ p, (1 : ℝ) / q p) ≤ Real.log (Real.log Q) + C :=
    (sum_indexed_prime_reciprocal_le_mass univ q hq (fun p _ => hprime p)
      (fun p _ => (hcut p).trans hYQ)).trans (hM Q hQ3)
  have hprod : (∏ j : Fin (J + 1), bandHeight Y j ^ m j) ≤ Q :=
    (prod_bandCutoffs_le_eighth hA hN1 hX hu (J + 1)).trans (by dsimp only [Q]; linarith)
  have hidentity (p : γ) (v : ZMod (q p)) : 1 + (F p v - 1) = F p v := by ring
  have hcore := norm_bandCRT_of_decomposition q hpair
    (progressionStart N L s) (progressionStop N L s) (progressionStart_lt_stop hL hN s)
    L s hLcop (fun p v => F p v - 1) G B₀ Q C ((4 : ℝ) ^ (-(G + K)))
    (by linarith) (by linarith)
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
    (fun p v => by rw [hidentity]; exact (hunit p v).le) hbudget
    I m (fun j => bandHeight Y j)
    (geometricBand_pairwiseDisjoint q hY1 J)
    (geometricBand_cover q (by linarith : 0 < Y) J hcut)
    (fun j => bandDegree_pos hA hX j) (fun j => one_le_bandHeight hY1 j)
    (fun j p hp => ((mem_geometricBand q Y J j p).mp hp).1) hprod
    (fun j => sum_reciprocal_geometricBand_le q hq hprime hB₀ hband j)
    (fun j => moment_le_bandDegree (le_bandScale B₀) (by linarith) (by linarith) j)
    (sum_four_inv_bandDegree_le hA (G + K) (J + 1)) hmass
  simp only [hidentity] at hcore
  rw [progressionSample_complexMean_eq]
  exact hcore.trans (add_le_add (le_refl _) (band_rounding_le hL hN s C G))

/-- The absolute Mertens band constant chosen for the final form of Lemma.
-/
noncomputable def bandMertensConstant : ℝ := Classical.choose exists_mertensConstants

/-- The absolute reciprocal-prime error constant paired with `bandMertensConstant`
in the final form of Lemma.
-/
noncomputable def logMertensConstant : ℝ :=
  Classical.choose (Classical.choose_spec exists_mertensConstants)

/-- The chosen constants satisfy all Mertens estimates required by Lemma.
Their definitions contain no progression or frequency parameter.
-/
theorem bandMertensConstants_spec :
    2 ≤ bandMertensConstant ∧ 1 ≤ logMertensConstant ∧
      (∀ t : ℝ, 2 ≤ t → primeReciprocalMass (t ^ 2) - primeReciprocalMass t ≤
        bandMertensConstant) ∧
      (∀ t : ℝ, 3 ≤ t → primeReciprocalMass t ≤ Real.log (Real.log t) +
        logMertensConstant) :=
  Classical.choose_spec (Classical.choose_spec exists_mertensConstants)

/-- The complete finite prime set in Lemma: `p≤y` and `p∤L`.
-/
noncomputable def bandPrimes (y : ℝ) (L : ℕ) : Finset ℕ :=
  (⌊y⌋₊).primesLE.filter fun p => ¬p ∣ L

/-- Every coordinate in the paper's band-CRT prime set is prime.
-/
theorem prime_of_mem_bandPrimes {y : ℝ} {L p : ℕ} (hp : p ∈ bandPrimes y L) : p.Prime :=
  Nat.prime_of_mem_primesLE (mem_filter.mp hp).1

/-- All band-CRT coordinate moduli are nonzero.
-/
instance bandPrimes_neZero (y : ℝ) (L : ℕ) (p : bandPrimes y L) : NeZero (p : ℕ) :=
  ⟨(prime_of_mem_bandPrimes p.property).ne_zero⟩

/-- Lemma, with the exact constants and cutoff dependence stated in the paper.
A `p`-periodic integer function is represented by its function on `ZMod p`, an
equivalent finite formulation. The sampled set is exactly `N<n≤2N`, `n≡s mod L`.
The absolute degree scale is `bandScale bandMertensConstant`; `L` occurs only in
the rounding term, and the complete set of primes `p≤N^(1/u)`, `p∤L` is used.
-/
theorem bandCRT (L : ℕ) (s : Fin L) (G K u N : ℝ) (hL : 0 < L)
    (hG : 1 ≤ G) (hK : 1 ≤ K)
    (hu : 48 * (bandScale bandMertensConstant : ℝ) * (G + K + 1) ≤ u)
    (hN : 2 * (L : ℝ) ≤ N) (hy : 4 ≤ N ^ (1 / u))
    (F : ∀ p : bandPrimes (N ^ (1 / u)) L, ZMod (p : ℕ) → ℂ)
    (hunit : ∀ p v, ‖F p v‖ = 1) (hbudget : ∀ p, ∑ v, ‖F p v - 1‖ ≤ G) :
    ‖(progressionSample N L (s : ℕ) hL hN).complexMean
        (fun n => ∏ p : bandPrimes (N ^ (1 / u)) L, F p (n : ZMod (p : ℕ))) -
      ∏ p : bandPrimes (N ^ (1 / u)) L, uniformMean (F p)‖ ≤
      2 * (4 : ℝ) ^ (-(G + K)) + (24 * L / N ^ (7 / 8 : ℝ)) *
        Real.exp (logMertensConstant * G) * (Real.log (6 * N ^ (1 / 8 : ℝ))) ^ G := by
  have hc := bandMertensConstants_spec
  apply norm_bandCRT_primeFamily_le (γ := bandPrimes (N ^ (1 / u)) L)
    bandMertensConstant logMertensConstant hc.1 hc.2.2.1
    hc.2.2.2 L (s : ℕ) G K u N hL hG hK hu hN hy (fun p => (p : ℕ))
    Subtype.val_injective (fun p => prime_of_mem_bandPrimes p.property) _ _ F hunit hbudget
  · intro p
    exact (by exact_mod_cast Nat.le_of_mem_primesLE (mem_filter.mp p.property).1 :
      (p : ℝ) ≤ ⌊N ^ (1 / u)⌋₊).trans (Nat.floor_le (by linarith))
  · intro p
    exact (mem_filter.mp p.property).2

/-- Evaluating a periodic integer function at the canonical residue representative
recovers its value at every integer (the formulation bridge in Lemma).
-/
theorem periodic_residue_intCast {α : Type*} (p : ℕ) [NeZero p] (f : ℤ → α)
    (hf : Function.Periodic f (p : ℤ)) (n : ℤ) :
    f (((n : ZMod p).val : ℕ) : ℤ) = f n := by
  rw [ZMod.val_intCast, Int.emod_def]
  simpa only [Int.cast_id, mul_comm] using hf.sub_int_mul_eq (x := n) (n / (p : ℤ))

/-- Functions on `ZMod p` and `p`-periodic integer functions are equivalent; thus
the finite formulation of Lemma does not weaken its conclusion.
-/
theorem periodic_iff_exists_zmod_function {α : Type*} (p : ℕ) [NeZero p] (f : ℤ → α) :
    Function.Periodic f (p : ℤ) ↔ ∃ g : ZMod p → α, ∀ n : ℤ, g (n : ZMod p) = f n := by
  constructor
  · intro hf
    exact ⟨fun v => f (v.val : ℤ), periodic_residue_intCast p f hf⟩
  · rintro ⟨g, hg⟩ n
    rw [← hg (n + p), ← hg n, Int.cast_add]
    simp

/-- Lemma in the paper's original periodic-function formulation. The residue
sums use the canonical representatives of `ZMod p`, and the expectation is on the
exact progression set `I_{N,s}`. No extra band, degree or independence hypotheses
remain. The only dependence on `L` is the explicit rounding coefficient `24L`.
-/
theorem bandCRT_periodic (L : ℕ) (s : Fin L) (G K u N : ℝ) (hL : 0 < L)
    (hG : 1 ≤ G) (hK : 1 ≤ K)
    (hu : 48 * (bandScale bandMertensConstant : ℝ) * (G + K + 1) ≤ u)
    (hN : 2 * (L : ℝ) ≤ N) (hy : 4 ≤ N ^ (1 / u))
    (F : bandPrimes (N ^ (1 / u)) L → ℤ → ℂ)
    (hperiod : ∀ p, Function.Periodic (F p) (p : ℤ))
    (hunit : ∀ p n, ‖F p n‖ = 1)
    (hbudget : ∀ p : bandPrimes (N ^ (1 / u)) L,
      ∑ v : ZMod (p : ℕ), ‖F p (v.val : ℤ) - 1‖ ≤ G) :
    ‖(progressionSample N L (s : ℕ) hL hN).complexMean
        (fun n => ∏ p : bandPrimes (N ^ (1 / u)) L, F p n) -
      ∏ p : bandPrimes (N ^ (1 / u)) L, uniformMean (fun v : ZMod (p : ℕ) => F p v.val)‖ ≤
      2 * (4 : ℝ) ^ (-(G + K)) + (24 * L / N ^ (7 / 8 : ℝ)) *
        Real.exp (logMertensConstant * G) * (Real.log (6 * N ^ (1 / 8 : ℝ))) ^ G := by
  have h := bandCRT L s G K u N hL hG hK hu hN hy (fun p v => F p (v.val : ℤ))
    (fun p v => hunit p v.val) hbudget
  simpa only [periodic_residue_intCast _ _ (hperiod _)] using h

end LambertDigits.Averages
