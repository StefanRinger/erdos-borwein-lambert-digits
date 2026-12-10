import LambertDigits.Foundations.Analytic.FreeDeletionPositiveWeight
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.CommonResidueLift
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Bounds.ResidueSampling

/-! One additional independent progression coordinate in the literal residue law. -/
noncomputable section
open Finset LambertDigits.ThirdParty.Arithmetic.TwoPointCorrelations
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: as:deletion, the selected residue coordinates
with the independent progression modulus adjoined.
-/
def progressionResidueModuli {m : ℕ} (p : Fin m → ℕ) (ℓ : ℕ) : Fin (m+1) → ℕ :=
  Fin.cases ℓ p

instance progressionResidueModuliNeZero {m : ℕ} (p : Fin m → ℕ)
    [∀ i, NeZero (p i)] (ℓ : ℕ) [NeZero ℓ] (i : Fin (m+1)) :
    NeZero (progressionResidueModuli p ℓ i) := by
  cases i using Fin.cases with
  | zero => exact inferInstanceAs (NeZero ℓ)
  | succ i => exact inferInstanceAs (NeZero (p i))

/-- Paper: as:deletion, coprimality including the
independent progression coordinate.
-/
theorem progressionResidueModuliCoprime {m : ℕ} (p : Fin m → ℕ) (ℓ : ℕ)
    (hp : Pairwise (fun i j => (p i).Coprime (p j)))
    (hℓ : ∀ i, ℓ.Coprime (p i)) :
    Pairwise (fun i j => (progressionResidueModuli p ℓ i).Coprime
      (progressionResidueModuli p ℓ j)) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j => exact hℓ j
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (hℓ i).symm
    | succ j => exact hp (fun he => hij (congrArg Fin.succ he))

/-- Paper: as:deletion, all extended moduli satisfy
the same literal sampling bound.
-/
theorem progressionResidueModuliBound {m : ℕ} (p : Fin m → ℕ) (ℓ : ℕ) (B : ℝ)
    (hp : ∀ i, (p i : ℝ) ≤ B) (hℓ : (ℓ : ℝ) ≤ B) :
    ∀ i, (progressionResidueModuli p ℓ i : ℝ) ≤ B := by
  intro i
  cases i using Fin.cases with
  | zero => exact hℓ
  | succ i => exact hp i

def progressionResidueState {m : ℕ} (p : Fin m → ℕ) (ℓ : ℕ)
    (r : ZMod ℓ) (z : ∀ i, ZMod (p i)) :
    ∀ i, ZMod (progressionResidueModuli p ℓ i) := Fin.cases r z

def progressionResidueSplit {m : ℕ} (p : Fin m → ℕ) (ℓ : ℕ) :
    (∀ i, ZMod (progressionResidueModuli p ℓ i)) ≃
      (∀ i, ZMod (p i)) × ZMod ℓ where
  toFun z := (fun i => z i.succ, z 0)
  invFun x := progressionResidueState p ℓ x.2 x.1
  left_inv z := by funext i; cases i using Fin.cases <;> rfl
  right_inv x := by cases x; rfl

/-- Paper: as:deletion, the adjoined coordinate is
exactly independent and uniform, with no density loss.
-/
theorem progressionResidueAverageSplit {m : ℕ} (p : Fin m → ℕ)
    [∀ i, NeZero (p i)] (ℓ : ℕ) [NeZero ℓ]
    (F : (∀ i, ZMod (progressionResidueModuli p ℓ i)) → ℝ) :
    uniformAverage F = uniformAverage (fun z : ∀ i, ZMod (p i) =>
      uniformAverage (fun r : ZMod ℓ => F (progressionResidueState p ℓ r z))) := by
  have hh := uniformAverage_equiv (progressionResidueSplit p ℓ).symm F
  change uniformAverage (fun x : (∀ i, ZMod (p i)) × ZMod ℓ =>
    F (progressionResidueState p ℓ x.2 x.1)) = uniformAverage F at hh
  rw [uniformAverage_prod (fun (z : ∀ i, ZMod (p i)) (r : ZMod ℓ) =>
    F (progressionResidueState p ℓ r z))] at hh
  exact hh.symm

/-- A common integer realizes every extended coordinate simultaneously. -/
def fullResidueOrigin {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (z : ∀ i, ZMod (s i)) : ℤ :=
  (exists_common_integer_residue s hcop z).choose

/-- Paper: as:deletion, the common origin represents
both the selected primes and the progression residue literally.
-/
theorem fullResidueOriginSpec {m : ℕ} (s : Fin m → ℕ) [∀ i, NeZero (s i)]
    (hcop : Pairwise (fun i j => (s i).Coprime (s j)))
    (z : ∀ i, ZMod (s i)) (i : Fin m) :
    (fullResidueOrigin s hcop z : ZMod (s i)) = z i :=
  (exists_common_integer_residue s hcop z).choose_spec i

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.progressionResidueModuliCoprime
#print axioms LambertDigits.Foundations.Analytic.progressionResidueModuliBound
#print axioms LambertDigits.Foundations.Analytic.progressionResidueAverageSplit
#print axioms LambertDigits.Foundations.Analytic.fullResidueOriginSpec
