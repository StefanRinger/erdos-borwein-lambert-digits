import LambertDigits.Pisot.Transfer.Basis
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Nonsingular integer images of actual Haar-generic torus sequences

Surjectivity is proved by lifting to the real vector space and using the
existing real matrix equivalence. Haar preservation is Mathlib's theorem
for continuous surjective additive homomorphisms. No invertibility on the
integer lattice or on the torus is required.
-/

noncomputable section
open Filter MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Averages.MatrixCore
open scoped Classical Matrix Topology

namespace LambertDigits.Pisot.Transfer

theorem torusQuotient_surjective {q : ℕ} :
    Function.Surjective (@LambertDigits.Pisot.Geometry.torusQuotient q) := by
  intro y
  have h (i : Fin q) : ∃ x : ℝ, (x : UnitAddCircle) = y i :=
    QuotientAddGroup.mk_surjective (y i)
  choose x hx using h
  exact ⟨x, funext hx⟩

/-- A nonsingular integer matrix is surjective on the quotient torus,
even when its determinant is not a unit in the integers. -/
theorem integerTorusEndomorphism_surjective {q : ℕ}
    (S : Matrix (Fin q) (Fin q) ℤ) (hS : S.det ≠ 0) :
    Function.Surjective (LambertDigits.Pisot.Geometry.integerTorusEndomorphism S) := by
  intro x
  obtain ⟨y, hy⟩ := torusQuotient_surjective x
  refine ⟨LambertDigits.Pisot.Geometry.torusQuotient ((integerMatrixEquiv S hS).symm y), ?_⟩
  rw [LambertDigits.Pisot.Geometry.integerTorusEndomorphism_torusQuotient,
    ← integerMatrixEquiv_apply S hS, LinearEquiv.apply_symm_apply]
  exact hy

/-- Preservation of the actual normalized product Haar measure. -/
theorem integerTorusEndomorphism_measurePreserving {q : ℕ}
    (S : Matrix (Fin q) (Fin q) ℤ) (hS : S.det ≠ 0) :
    MeasurePreserving (LambertDigits.Pisot.Geometry.integerTorusEndomorphism S)
      (LambertDigits.Averages.jointTorusHaar (Fin q))
      (LambertDigits.Averages.jointTorusHaar (Fin q)) := by
  letI : Measure.IsAddHaarMeasure (LambertDigits.Averages.jointTorusHaar (Fin q)) := by
    dsimp [LambertDigits.Averages.jointTorusHaar]
    infer_instance
  exact (LambertDigits.Pisot.Geometry.integerTorusEndomorphism S).measurePreserving
    (LambertDigits.Pisot.Geometry.integerTorusEndomorphism_continuous S)
    (integerTorusEndomorphism_surjective S hS) rfl

/-- Composition of actual continuous test functions proves the image
statement for any continuous Haar-preserving torus map. -/
theorem haarGeneric_of_continuous_measurePreserving {q : ℕ}
    (T : UnitAddTorus (Fin q) → UnitAddTorus (Fin q))
    (hT : Continuous T)
    (hμ : MeasurePreserving T (LambertDigits.Averages.jointTorusHaar (Fin q))
      (LambertDigits.Averages.jointTorusHaar (Fin q)))
    {x : ℕ → UnitAddTorus (Fin q)} (hx : LambertDigits.Pisot.Geometry.HaarGeneric x) :
    LambertDigits.Pisot.Geometry.HaarGeneric (fun n => T (x n)) := by
  intro F
  have hI : (∫ z, F (T z) ∂LambertDigits.Averages.jointTorusHaar (Fin q)) =
      ∫ z, F z ∂LambertDigits.Averages.jointTorusHaar (Fin q) := by
    calc
      _ = ∫ z, F z ∂(LambertDigits.Averages.jointTorusHaar (Fin q)).map T :=
        (integral_map hμ.measurable.aemeasurable F.continuous.aestronglyMeasurable).symm
      _ = _ := by rw [hμ.map_eq]
  have hh := hx (F.comp ⟨T, hT⟩)
  change Tendsto
    (fun N => LambertDigits.Averages.jointTorusCesaro (fun n => T (x n)) F N)
    atTop (𝓝 (∫ z, F (T z) ∂LambertDigits.Averages.jointTorusHaar (Fin q))) at hh
  rwa [hI] at hh

/-- Every nonsingular integer image of a genuine Haar-generic sequence
is again Haar-generic. This theorem has no additional standard input. -/
theorem haarGeneric_integerTorusEndomorphism {q : ℕ}
    (S : Matrix (Fin q) (Fin q) ℤ) (hS : S.det ≠ 0)
    {x : ℕ → UnitAddTorus (Fin q)} (hx : LambertDigits.Pisot.Geometry.HaarGeneric x) :
    LambertDigits.Pisot.Geometry.HaarGeneric (fun n => LambertDigits.Pisot.Geometry.integerTorusEndomorphism S (x n)) :=
  haarGeneric_of_continuous_measurePreserving _
    (LambertDigits.Pisot.Geometry.integerTorusEndomorphism_continuous S)
    (integerTorusEndomorphism_measurePreserving S hS) hx

theorem powerPoint_eq_torusQuotient (β t : ℝ) :
    powerPoint β t =
      LambertDigits.Pisot.Geometry.torusQuotient (t • LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β) := by
  ext i
  change ((β ^ i.val * t : ℝ) : UnitAddCircle) =
    ((t * β ^ i.val : ℝ) : UnitAddCircle)
  rw [mul_comm]

theorem torusPowerOrbit_eq_torusQuotient (β t : ℝ) (q n : ℕ) :
    LambertDigits.Pisot.Geometry.torusPowerOrbit β t q n =
      LambertDigits.Pisot.Geometry.torusQuotient ((β ^ n * t) • LambertDigits.Pisot.Geometry.powerVector q β) := by
  ext i
  change ((β ^ (n + i.val) * t : ℝ) : UnitAddCircle) =
    (((β ^ n * t) * β ^ i.val : ℝ) : UnitAddCircle)
  apply congrArg (fun r : ℝ => (r : UnitAddCircle))
  rw [pow_add]
  ring

/-- An eigenvector relation for the real power vector is exactly the
corresponding scalar action on the full torus power point. -/
theorem integerTorusEndomorphism_powerPoint (β c t : ℝ)
    (S : Matrix (Fin (LambertDigits.Pisot.Geometry.pisotDegree β)) (Fin (LambertDigits.Pisot.Geometry.pisotDegree β)) ℤ)
    (hSc : S.map (Int.castRingHom ℝ) *ᵥ LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β =
      c • LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β) :
    LambertDigits.Pisot.Geometry.integerTorusEndomorphism S (powerPoint β t) = powerPoint β (c * t) := by
  simp only [powerPoint_eq_torusQuotient,
    LambertDigits.Pisot.Geometry.integerTorusEndomorphism_torusQuotient, Matrix.mulVec_smul, hSc, smul_smul]
  rw [mul_comm t c]

/-- The same scalar relation holds at every coordinate of every time,
with no power or coordinate shift. -/
theorem integerTorusEndomorphism_torusPowerOrbit {q : ℕ}
    (S : Matrix (Fin q) (Fin q) ℤ) (β c : ℝ)
    (hSc : S.map (Int.castRingHom ℝ) *ᵥ LambertDigits.Pisot.Geometry.powerVector q β =
      c • LambertDigits.Pisot.Geometry.powerVector q β) (t : ℝ) (n : ℕ) :
    LambertDigits.Pisot.Geometry.integerTorusEndomorphism S (LambertDigits.Pisot.Geometry.torusPowerOrbit β t q n) =
      LambertDigits.Pisot.Geometry.torusPowerOrbit β (c * t) q n := by
  rw [torusPowerOrbit_eq_torusQuotient, torusPowerOrbit_eq_torusQuotient,
    LambertDigits.Pisot.Geometry.integerTorusEndomorphism_torusQuotient, Matrix.mulVec_smul, hSc, smul_smul]
  rw [show (β ^ n * t) * c = β ^ n * (c * t) by ring]

/-- Literal scalar transport of the complete q-coordinate power orbit. -/
theorem haarGeneric_torusPowerOrbit_mul {q : ℕ}
    (S : Matrix (Fin q) (Fin q) ℤ) (hS : S.det ≠ 0) (β c : ℝ)
    (hSc : S.map (Int.castRingHom ℝ) *ᵥ LambertDigits.Pisot.Geometry.powerVector q β =
      c • LambertDigits.Pisot.Geometry.powerVector q β) (t : ℝ)
    (ht : LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β t q)) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β (c * t) q) := by
  have hh := haarGeneric_integerTorusEndomorphism S hS ht
  simpa only [integerTorusEndomorphism_torusPowerOrbit S β c hSc] using hh

theorem haarGeneric_matrixOrbit_powerPoint_mul {β : ℝ} (hβ : IsIntegral ℤ β)
    (S : Matrix (Fin (LambertDigits.Pisot.Geometry.pisotDegree β)) (Fin (LambertDigits.Pisot.Geometry.pisotDegree β)) ℤ)
    (hS : S.det ≠ 0) (c : ℝ)
    (hSc : S.map (Int.castRingHom ℝ) *ᵥ LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β =
      c • LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β) (t : ℝ)
    (ht : LambertDigits.Pisot.Geometry.HaarGeneric
      (matrixOrbit (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)) (powerPoint β t))) :
    LambertDigits.Pisot.Geometry.HaarGeneric
      (matrixOrbit (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)) (powerPoint β (c * t))) := by
  rw [matrixOrbit_powerPoint hβ] at ht ⊢
  exact haarGeneric_torusPowerOrbit_mul S hS β c hSc t ht

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.integerTorusEndomorphism_surjective
#print axioms LambertDigits.Pisot.Transfer.integerTorusEndomorphism_measurePreserving
#print axioms LambertDigits.Pisot.Transfer.haarGeneric_integerTorusEndomorphism
#print axioms LambertDigits.Pisot.Transfer.integerTorusEndomorphism_powerPoint
#print axioms LambertDigits.Pisot.Transfer.integerTorusEndomorphism_torusPowerOrbit
#print axioms LambertDigits.Pisot.Transfer.haarGeneric_torusPowerOrbit_mul
#print axioms LambertDigits.Pisot.Transfer.haarGeneric_matrixOrbit_powerPoint_mul
