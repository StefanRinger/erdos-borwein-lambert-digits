import LambertDigits.Foundations.Analytic.ProgressionResidueCoordinates
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.PrimeCoordinates
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.UniformResidueTranslation

/-! The exact prime product law with one independent progression residue. -/
noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

instance primeFamilyCoordinateNeZero {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (i : Fin (Fintype.card ↥(data.P ∪ data.Q))) :
    NeZero (primeResidueModuli (data.P ∪ data.Q) i) :=
  ⟨(primeResidueModuli_prime _ (fun p hp => data.prime ⟨p,hp⟩) i).ne_zero⟩

abbrev progressionPrimeModuli {h J M : ℕ} (data : ProhibitedPrimeFamily h J M) (ℓ : ℕ) :=
  progressionResidueModuli (primeResidueModuli (data.P ∪ data.Q)) ℓ

/-- Paper: as:deletion, CRT independence of the progression
residue and every selected prime coordinate.
-/
theorem progressionPrimeCoprime {h J M : ℕ} (data : ProhibitedPrimeFamily h J M)
    (ℓ : ℕ) (hℓ : ∀ p ∈ data.P ∪ data.Q, ℓ.Coprime p) :
    Pairwise (fun i j => (progressionPrimeModuli data ℓ i).Coprime
      (progressionPrimeModuli data ℓ j)) :=
  progressionResidueModuliCoprime _ ℓ
    (primeResidueModuli_coprime _ (fun p hp => data.prime ⟨p,hp⟩))
    (fun i => hℓ _ ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i).property)

def progressionPrimeCoordinates {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (ℓ : ℕ) (x : (↥(data.P ∪ data.Q) → Fin B) × ZMod ℓ) :
    ∀ i, ZMod (progressionPrimeModuli data ℓ i) :=
  progressionResidueState _ ℓ x.2
    (fun i => ((x.1 ((Fintype.equivFin ↥(data.P ∪ data.Q)).symm i)).val :
      ZMod (primeResidueModuli (data.P ∪ data.Q) i)))

/-- The actual product law used by free residue deletions. -/
def progressionPrimeLaw {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (ℓ : ℕ) [NeZero ℓ] :
    FiniteLaw ((↥(data.P ∪ data.Q) → Fin B) × ZMod ℓ) :=
  (data.residueLaw B hB).product (uniformFiniteLaw (ZMod ℓ))

def progressionPrimeOrigin {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ∀ p ∈ data.P ∪ data.Q, ℓ.Coprime p)
    (x : (↥(data.P ∪ data.Q) → Fin B) × ZMod ℓ) : ℤ :=
  fullResidueOrigin (progressionPrimeModuli data ℓ) (progressionPrimeCoprime data ℓ hℓ)
    (progressionPrimeCoordinates data ℓ x)

/-- Paper: as:deletion, the same integer realizes each
prime coordinate in the extended product sample.
-/
theorem progressionPrimeOriginSpec {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ∀ p ∈ data.P ∪ data.Q, ℓ.Coprime p)
    (x : (↥(data.P ∪ data.Q) → Fin B) × ZMod ℓ) (p : ↥(data.P ∪ data.Q)) :
    (progressionPrimeOrigin data ℓ hℓ x : ZMod p.val) = ((x.1 p).val : ZMod p.val) := by
  obtain ⟨i, rfl⟩ := (Fintype.equivFin ↥(data.P ∪ data.Q)).symm.surjective p
  exact fullResidueOriginSpec (progressionPrimeModuli data ℓ)
    (progressionPrimeCoprime data ℓ hℓ) (progressionPrimeCoordinates data ℓ x) i.succ

/-- Paper: as:deletion, the same integer also realizes
the independent progression coordinate.
-/
theorem progressionPrimeOriginProgression {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ∀ p ∈ data.P ∪ data.Q, ℓ.Coprime p)
    (x : (↥(data.P ∪ data.Q) → Fin B) × ZMod ℓ) :
    (progressionPrimeOrigin data ℓ hℓ x : ZMod ℓ) = x.2 :=
  fullResidueOriginSpec (progressionPrimeModuli data ℓ)
    (progressionPrimeCoprime data ℓ hℓ) (progressionPrimeCoordinates data ℓ x) 0

/-- Paper: as:deletion, the concrete extended product
law is exactly uniform in canonical coordinate order.
-/
theorem progressionPrimeAverageCanonical {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (ℓ : ℕ) [NeZero ℓ]
    (F : (∀ i, ZMod (progressionPrimeModuli data ℓ i)) → ℝ) :
    (progressionPrimeLaw data hB ℓ).average
      (fun x => F (progressionPrimeCoordinates data ℓ x)) = uniformAverage F := by
  rw [progressionPrimeLaw, FiniteLaw.average_product]
  simp_rw [uniformFiniteLaw_average]
  have hh := data.residue_average_canonical hB (fun z =>
    uniformAverage (fun r : ZMod ℓ => F (progressionResidueState _ ℓ r z)))
  exact hh.trans (progressionResidueAverageSplit _ ℓ F).symm

/-- Paper: as:deletion, equality of all extended
coordinates is sufficient for every translated residue cost.
-/
theorem progressionPrimeAverageTranslate {h J M B : ℕ} (data : ProhibitedPrimeFamily h J M)
    (hB : ∀ p ∈ data.P ∪ data.Q, p ≤ B) (ℓ : ℕ) [NeZero ℓ]
    (hℓ : ∀ p ∈ data.P ∪ data.Q, ℓ.Coprime p)
    (f : ℤ → ℝ)
    (hf : ∀ n m, (∀ i, (n : ZMod (progressionPrimeModuli data ℓ i)) =
      (m : ZMod (progressionPrimeModuli data ℓ i))) → f n = f m) (site : ℤ) :
    (progressionPrimeLaw data hB ℓ).average
      (fun x => f (progressionPrimeOrigin data ℓ hℓ x + site)) =
    (progressionPrimeLaw data hB ℓ).average
      (fun x => f (progressionPrimeOrigin data ℓ hℓ x)) := by
  let s := progressionPrimeModuli data ℓ
  let hc := progressionPrimeCoprime data ℓ hℓ
  let F := fun z : ∀ i, ZMod (s i) => f (fullResidueOrigin s hc z)
  let Fs := fun z : ∀ i, ZMod (s i) => f (fullResidueOrigin s hc z + site)
  change (progressionPrimeLaw data hB ℓ).average
      (fun x => Fs (progressionPrimeCoordinates data ℓ x)) =
    (progressionPrimeLaw data hB ℓ).average
      (fun x => F (progressionPrimeCoordinates data ℓ x))
  rw [progressionPrimeAverageCanonical, progressionPrimeAverageCanonical]
  let e : (∀ i, ZMod (s i)) ≃ (∀ i, ZMod (s i)) :=
    Equiv.piCongrRight fun i => Equiv.addRight (site : ZMod (s i))
  have he (z : ∀ i, ZMod (s i)) : Fs z = F (e z) := by
    apply hf
    intro i
    rw [Int.cast_add, fullResidueOriginSpec, fullResidueOriginSpec]
    rfl
  rw [show Fs = (fun z => F (e z)) from funext he]
  exact uniformAverage_equiv e F

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.progressionPrimeCoprime
#print axioms LambertDigits.Foundations.Analytic.progressionPrimeOriginSpec
#print axioms LambertDigits.Foundations.Analytic.progressionPrimeOriginProgression
#print axioms LambertDigits.Foundations.Analytic.progressionPrimeAverageCanonical
#print axioms LambertDigits.Foundations.Analytic.progressionPrimeAverageTranslate
