import LambertDigits.Foundations.Analytic.ProgressionPrimeModel

/-! Positive residue cost comparison with a free independent progression coordinate. -/
noncomputable section
open Finset Filter LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic
set_option maxHeartbeats 800000

/-- Paper: as:deletion, the complete positive cost may
use the progression residue in its arbitrary supplied circuit.
-/
theorem progressionPositivePrimeCostSampling :
    ∃ A : ℕ, 1000 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (h J M B : ℕ) (data : ProhibitedPrimeFamily h J M)
        (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B),
      ∀ (ℓ : ℕ) [NeZero ℓ] (hℓ : ∀ p ∈ data.P ∪ data.Q, ℓ.Coprime p),
      (ℓ : ℝ) ≤ Real.exp L →
      (data.P ∪ data.Q).Nonempty → (B : ℝ) ≤ Real.exp L →
      ∀ (S : Finset ℕ), S ⊆ data.P ∪ data.Q → (S.card : ℝ) ≤ L ^ 2 →
      ∀ (r ninput : ℕ), (r : ℝ) ≤ 100 * Real.log L →
      ∀ (literal : Fin ninput → Fin (Fintype.card ↥(data.P ∪ data.Q)+1) × ℤ)
        (index : Fin (Fintype.card S) → Fin ninput) (site : ℤ),
      (∀ i, progressionPrimeModuli data ℓ (literal (index i)).1 =
        ((Fintype.equivFin S).symm i).val ∧ (literal (index i)).2 = site) →
      ∀ (c : AC0Circuit ninput), c.depth ≤ 19 → (c.size : ℝ) ≤ Real.exp (L ^ 4) →
      ∀ (bad : ℤ → Prop),
      (∀ n, c.eval (fun i => decide ((progressionPrimeModuli data ℓ (literal i).1 : ℤ) ∣
        n + (literal i).2)) = true ↔ bad n) →
      ∀ (a : ℤ) (N : ℕ), Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let F := fun n : ℤ => (4 : ℝ) ^ r * positivePrimeWeight S (n + site) *
        if bad n then 1 else 0
      |uniformAverage (fun x : Fin N => F (a + x.val)) -
        (progressionPrimeLaw data hB ℓ).average
          (fun x => F (progressionPrimeOrigin data ℓ hℓ x))| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hb⟩ := freeDeletionPositiveWeightSampling
  refine ⟨A, hA, ?_⟩
  filter_upwards [hb] with L hb
  intro h J M B data hB ℓ _ hℓ hℓL hpool hBL S hS hSL r ninput hr
    literal index site hindex c hc hsize bad hbad a N hN
  let primes := data.P ∪ data.Q
  let modulus := progressionPrimeModuli data ℓ
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let p : Fin (Fintype.card S) → ℕ := fun i => (e i).val
  let coord := fun i => (literal i).1
  let test := fun i (z : ZMod (modulus (coord i))) => decide (z = -(literal i).2)
  let F := fun z : ∀ i, ZMod (modulus i) =>
    let bits := residueCircuitInputs modulus coord test z
    positivePrimeTable p r (fun i => bits (index i)) * c.indicator bits
  let cost := fun n : ℤ => (4 : ℝ) ^ r * positivePrimeWeight S (n + site) *
    if bad n then 1 else 0
  have hp (i : Fin (Fintype.card S)) : 1 ≤ p i :=
    (data.prime ⟨p i, hS (e i).property⟩).one_lt.le
  have hcard : (Fintype.card primes : ℝ) ≤ Real.exp L := by
    have hh := primePool_card_bound primes (fun p hp => data.prime ⟨p,hp⟩) B hB
    have hh' : (primes.card : ℝ) ≤ B := by exact_mod_cast hh
    simpa only [Fintype.card_coe] using hh'.trans hBL
  have hmext : ((Fintype.card primes+1 : ℕ) : ℝ) ≤ Real.exp L+1 := by
    simpa only [Nat.cast_add, Nat.cast_one, add_comm] using add_le_add_right hcard 1
  have hmod : ∀ i, (modulus i : ℝ) ≤ Real.exp L :=
    progressionResidueModuliBound _ ℓ _
      (primeResidueModuli_bound primes (Real.exp L)
        (fun p hp => (show (p : ℝ) ≤ B by exact_mod_cast hB p hp).trans hBL)) hℓL
  have hh := hb (Fintype.card primes+1) modulus hmext
    (progressionPrimeCoprime data ℓ hℓ) hmod
    (Fintype.card S) r ninput p hp (by simpa only [Fintype.card_coe] using hSL) hr
    coord test index c hc hsize a N hN
  change |uniformAverage (fun x : Fin N => F
    (fun i => ((a + (x.val : ℤ) : ℤ) : ZMod (modulus i)))) -
      uniformAverage F| ≤ Real.exp (-(L ^ 9)) at hh
  have hF (n : ℤ) : F (fun i => (n : ZMod (modulus i))) = cost n := by
    let bits := residueCircuitInputs modulus coord test (fun i => (n : ZMod (modulus i)))
    have hall : bits = fun i => decide ((modulus (literal i).1 : ℤ) ∣ n+(literal i).2) := by
      funext i
      apply Bool.decide_congr
      exact (residue_offset_divisibility (n : ZMod (modulus (literal i).1)) n
        (literal i).2 rfl).symm
    have hbits (i : Fin (Fintype.card S)) : bits (index i) =
        decide ((p i : ℤ) ∣ n + site) := by
      rw [hall]
      simp only [modulus, (hindex i).1, (hindex i).2, p, e]
    have hgate : c.indicator bits = if bad n then 1 else 0 := by
      have heval : c.eval bits = true ↔ bad n := by simpa only [hall] using hbad n
      simp only [AC0Circuit.indicator, heval]
    change positivePrimeTable p r (fun i => bits (index i)) * c.indicator bits = cost n
    simp only [hbits, hgate]
    rw [positivePrimeTable_actual S e r (n+site)]
  have hmodel : (progressionPrimeLaw data hB ℓ).average
      (fun x => cost (progressionPrimeOrigin data ℓ hℓ x)) = uniformAverage F := by
    rw [← progressionPrimeAverageCanonical data hB ℓ F]
    apply congrArg (progressionPrimeLaw data hB ℓ).average
    funext x
    rw [← hF]
    have he : (fun i => (progressionPrimeOrigin data ℓ hℓ x : ZMod (modulus i))) =
        progressionPrimeCoordinates data ℓ x := by
      funext i
      exact fullResidueOriginSpec modulus (progressionPrimeCoprime data ℓ hℓ)
        (progressionPrimeCoordinates data ℓ x) i
    rw [he]
  dsimp only
  rw [hmodel]
  have hsample : (fun x : Fin N => cost (a+x.val)) =
      (fun x : Fin N => F (fun i => ((a+(x.val : ℤ) : ℤ) : ZMod (modulus i)))) := by
    funext x
    exact (hF (a+x.val)).symm
  rw [hsample]
  exact hh

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.progressionPositivePrimeCostSampling
