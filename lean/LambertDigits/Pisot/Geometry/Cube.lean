import LambertDigits.Pisot.Geometry.TorusAssembly
import LambertDigits.Digits.Laws.Reflection
import Mathlib.MeasureTheory.Function.Floor

/-! # The actual shifted half-open cube itineraries

Paper the relevant section and Appendix A.11, `lem:cubes`. A coordinate is labelled by
`floor (J * circleRep (x - theta))`. Thus the left endpoint is included
and the right endpoint excluded, including across the quotient cut.
The shift parameter is the actual real box `[0,1/J)^q`.

This file supplies exact coding and measurability, including a lossless
natural-number alphabet for `LambertDigits.Foundations.Entropy.FrameworkData.a`. It does not assert
the entropy-rate alphabet bound (M2) or the perturbation estimate (M3).
-/

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace LambertDigits.Pisot.Geometry

/-- Mathlib's coordinatewise measurability, with all function types explicit. -/
private theorem measurable_finite_pi_fibers
    {Ω ι γ : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] [Countable γ]
    (f : Ω → ι → γ) (hf : ∀ i, Measurable (fun ω => f ω i)) : Measurable f := by
  exact measurable_pi_lambda (X := fun _ : ι => γ) hf

/-- The paper's real parameter box, before passage to its subtype. -/
def cubeShiftBox (q J : ℕ) : Set (Fin q → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) (1 / (J : ℝ)))

/-- The literal translation parameter space `[0,1/J)^q`. -/
abbrev CubeTheta (q J : ℕ) := ↥(cubeShiftBox q J)

theorem measurableSet_cubeShiftBox (q J : ℕ) :
    MeasurableSet (cubeShiftBox q J) := by
  exact MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico)

/-- One coordinate of the shifted half-open partition. -/
def cubeCoordinate (J : ℕ) (hJ : 0 < J) (θ : ℝ) (x : UnitAddCircle) : Fin J :=
  ⟨⌊(J : ℝ) * LambertDigits.Digits.Laws.circleRep (x - (θ : UnitAddCircle))⌋₊, by
    have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
    have hx := LambertDigits.Digits.Laws.circleRep_mem (x - (θ : UnitAddCircle))
    apply (Nat.floor_lt (mul_nonneg hJr.le hx.1)).mpr
    simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 hJr⟩

/-- The definition is exactly membership in the canonical half-open interval. -/
theorem cubeCoordinate_eq_iff (J : ℕ) (hJ : 0 < J)
    (θ : ℝ) (x : UnitAddCircle) (a : Fin J) :
    cubeCoordinate J hJ θ x = a ↔
      LambertDigits.Digits.Laws.circleRep (x - (θ : UnitAddCircle)) ∈
        Set.Ico ((a.val : ℝ) / J) (((a.val : ℝ) + 1) / J) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hx := LambertDigits.Digits.Laws.circleRep_mem (x - (θ : UnitAddCircle))
  rw [Fin.ext_iff]
  change ⌊(J : ℝ) * LambertDigits.Digits.Laws.circleRep (x - (θ : UnitAddCircle))⌋₊ = a.val ↔ _
  rw [Nat.floor_eq_iff (mul_nonneg hJr.le hx.1)]
  simp only [Set.mem_Ico, div_le_iff₀ hJr, lt_div_iff₀ hJr, mul_comm]

/-- Coordinate labels vary measurably in the translation and the circle point jointly. -/
theorem measurable_cubeCoordinate (J : ℕ) (hJ : 0 < J) :
    Measurable (fun p : ℝ × UnitAddCircle => cubeCoordinate J hJ p.1 p.2) := by
  have hrep : Measurable (fun p : ℝ × UnitAddCircle =>
      LambertDigits.Digits.Laws.circleRep (p.2 - (p.1 : UnitAddCircle))) :=
    LambertDigits.Digits.Laws.measurable_circleRep.comp
      (measurable_snd.sub (AddCircle.measurable_mk'.comp measurable_fst))
  have hfloor : Measurable (fun p : ℝ × UnitAddCircle =>
      ⌊(J : ℝ) * LambertDigits.Digits.Laws.circleRep (p.2 - (p.1 : UnitAddCircle))⌋₊) :=
    (measurable_const.mul hrep).nat_floor
  apply measurable_to_countable'
  intro a
  change MeasurableSet {p : ℝ × UnitAddCircle | cubeCoordinate J hJ p.1 p.2 = a}
  have hset : {p : ℝ × UnitAddCircle | cubeCoordinate J hJ p.1 p.2 = a} =
      {p | ⌊(J : ℝ) * LambertDigits.Digits.Laws.circleRep (p.2 - (p.1 : UnitAddCircle))⌋₊ = a.val} := by
    ext p
    exact Fin.ext_iff
  rw [hset]
  exact measurableSet_eq_fun hfloor measurable_const

/-- The actual alphabet consists of one `Fin J` label in each torus coordinate. -/
def cubeLabel {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (θ : Fin q → ℝ) (x : UnitAddTorus (Fin q)) : Fin q → Fin J :=
  fun i => cubeCoordinate J hJ (θ i) (x i)

theorem measurable_cubeLabel {q : ℕ} (J : ℕ) (hJ : 0 < J) :
    Measurable (fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) =>
      cubeLabel J hJ p.1 p.2) := by
  refine measurable_finite_pi_fibers
    (Ω := (Fin q → ℝ) × UnitAddTorus (Fin q)) (ι := Fin q) (γ := Fin J)
    (fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) => cubeLabel J hJ p.1 p.2) ?_
  intro i
  change Measurable (fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) =>
    cubeCoordinate J hJ (p.1 i) (p.2 i))
  have hθ : Measurable (fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hx : Measurable (fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hp : Measurable (fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) =>
      (p.1 i, p.2 i)) := hθ.prodMk hx
  exact Measurable.comp
    (g := fun z : ℝ × UnitAddCircle => cubeCoordinate J hJ z.1 z.2)
    (f := fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) => (p.1 i, p.2 i))
    (measurable_cubeCoordinate J hJ) hp

theorem measurable_cubeLabel_theta {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (x : UnitAddTorus (Fin q)) :
    Measurable (fun θ : Fin q → ℝ => cubeLabel J hJ θ x) := by
  refine measurable_finite_pi_fibers
    (Ω := Fin q → ℝ) (ι := Fin q) (γ := Fin J)
    (fun θ : Fin q → ℝ => cubeLabel J hJ θ x) ?_
  intro i
  change Measurable (fun θ : Fin q → ℝ => cubeCoordinate J hJ (θ i) (x i))
  have hp : Measurable (fun θ : Fin q → ℝ => (θ i, x i)) :=
    (measurable_pi_apply i).prodMk measurable_const
  exact Measurable.comp
    (g := fun z : ℝ × UnitAddCircle => cubeCoordinate J hJ z.1 z.2)
    (f := fun θ : Fin q → ℝ => (θ i, x i))
    (measurable_cubeCoordinate J hJ) hp

theorem measurable_cubeLabel_point {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (θ : Fin q → ℝ) :
    Measurable (fun x : UnitAddTorus (Fin q) => cubeLabel J hJ θ x) := by
  refine measurable_finite_pi_fibers
    (Ω := UnitAddTorus (Fin q)) (ι := Fin q) (γ := Fin J)
    (fun x : UnitAddTorus (Fin q) => cubeLabel J hJ θ x) ?_
  intro i
  change Measurable (fun x : UnitAddTorus (Fin q) => cubeCoordinate J hJ (θ i) (x i))
  have hp : Measurable (fun x : UnitAddTorus (Fin q) => (θ i, x i)) :=
    measurable_const.prodMk (measurable_pi_apply i)
  exact Measurable.comp
    (g := fun z : ℝ × UnitAddCircle => cubeCoordinate J hJ z.1 z.2)
    (f := fun x : UnitAddTorus (Fin q) => (θ i, x i))
    (measurable_cubeCoordinate J hJ) hp

/-- A translated half-open cube is an actual label fibre. -/
def cubeAtom {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (θ : Fin q → ℝ) (a : Fin q → Fin J) : Set (UnitAddTorus (Fin q)) :=
  {x | cubeLabel J hJ θ x = a}

theorem mem_cubeAtom_iff {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (θ : Fin q → ℝ) (a : Fin q → Fin J) (x : UnitAddTorus (Fin q)) :
    x ∈ cubeAtom J hJ θ a ↔
      ∀ i, LambertDigits.Digits.Laws.circleRep (x i - (θ i : UnitAddCircle)) ∈
        Set.Ico (((a i).val : ℝ) / J) ((((a i).val : ℝ) + 1) / J) := by
  constructor
  · intro hx i
    exact (cubeCoordinate_eq_iff J hJ (θ i) (x i) (a i)).mp (congrFun hx i)
  · intro hx
    funext i
    exact (cubeCoordinate_eq_iff J hJ (θ i) (x i) (a i)).mpr (hx i)

theorem existsUnique_cubeAtom {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (θ : Fin q → ℝ) (x : UnitAddTorus (Fin q)) :
    ∃! a : Fin q → Fin J, x ∈ cubeAtom J hJ θ a := by
  refine ⟨cubeLabel J hJ θ x, rfl, ?_⟩
  intro a ha
  exact ha.symm

theorem measurableSet_cubeAtom {q : ℕ} (J : ℕ) (hJ : 0 < J)
    (θ : Fin q → ℝ) (a : Fin q → Fin J) :
    MeasurableSet (cubeAtom J hJ θ a) := by
  exact measurable_cubeLabel_point J hJ θ (measurableSet_singleton a)

/-- The word records the actual integer-matrix orbit at times `m,...,m+r-1`. -/
def cubeItinerary {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (θ : Fin q → ℝ)
    (x : UnitAddTorus (Fin q)) (r m : ℕ) : Fin r → (Fin q → Fin J) :=
  fun k => cubeLabel J hJ θ ((integerTorusEndomorphism A)^[m + k.val] x)

theorem measurable_cubeItinerary {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (r m : ℕ) :
    Measurable (fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) =>
      cubeItinerary A J hJ p.1 p.2 r m) := by
  letI : MeasurableSingletonClass (Fin q → Fin J) := Pi.instMeasurableSingletonClass
  refine measurable_finite_pi_fibers
    (Ω := (Fin q → ℝ) × UnitAddTorus (Fin q)) (ι := Fin r) (γ := Fin q → Fin J)
    (fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) => cubeItinerary A J hJ p.1 p.2 r m) ?_
  intro k
  refine measurable_finite_pi_fibers
    (Ω := (Fin q → ℝ) × UnitAddTorus (Fin q)) (ι := Fin q) (γ := Fin J)
    (fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) =>
      cubeItinerary A J hJ p.1 p.2 r m k) ?_
  intro i
  change Measurable (fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) =>
    cubeCoordinate J hJ (p.1 i) (((integerTorusEndomorphism A)^[m + k.val] p.2) i))
  have hT : Measurable ((integerTorusEndomorphism A)^[m + k.val] :
      UnitAddTorus (Fin q) → UnitAddTorus (Fin q)) :=
    (integerTorusEndomorphism_continuous A).measurable.iterate (m + k.val)
  have hθ : Measurable (fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hx : Measurable (fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) =>
      ((integerTorusEndomorphism A)^[m + k.val] p.2) i) :=
    ((measurable_pi_apply i).comp hT).comp measurable_snd
  have hp : Measurable (fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) =>
      (p.1 i, ((integerTorusEndomorphism A)^[m + k.val] p.2) i)) := hθ.prodMk hx
  exact Measurable.comp
    (g := fun z : ℝ × UnitAddCircle => cubeCoordinate J hJ z.1 z.2)
    (f := fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) =>
      (p.1 i, ((integerTorusEndomorphism A)^[m + k.val] p.2) i))
    (measurable_cubeCoordinate J hJ) hp

theorem measurable_cubeItinerary_theta {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (x : UnitAddTorus (Fin q)) (r m : ℕ) :
    Measurable (fun θ : CubeTheta q J => cubeItinerary A J hJ θ.val x r m) := by
  letI : MeasurableSingletonClass (Fin q → Fin J) := Pi.instMeasurableSingletonClass
  refine measurable_finite_pi_fibers
    (Ω := CubeTheta q J) (ι := Fin r) (γ := Fin q → Fin J)
    (fun θ : CubeTheta q J => cubeItinerary A J hJ θ.val x r m) ?_
  intro k
  refine measurable_finite_pi_fibers
    (Ω := CubeTheta q J) (ι := Fin q) (γ := Fin J)
    (fun θ : CubeTheta q J => cubeItinerary A J hJ θ.val x r m k) ?_
  intro i
  change Measurable (fun θ : CubeTheta q J =>
    cubeCoordinate J hJ (θ.val i) (((integerTorusEndomorphism A)^[m + k.val] x) i))
  have hθ : Measurable (fun θ : CubeTheta q J => θ.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  have hp : Measurable (fun θ : CubeTheta q J =>
      (θ.val i, ((integerTorusEndomorphism A)^[m + k.val] x) i)) :=
    hθ.prodMk measurable_const
  exact Measurable.comp
    (g := fun z : ℝ × UnitAddCircle => cubeCoordinate J hJ z.1 z.2)
    (f := fun θ : CubeTheta q J =>
      (θ.val i, ((integerTorusEndomorphism A)^[m + k.val] x) i))
    (measurable_cubeCoordinate J hJ) hp

/-- An atom of the joined itinerary partition, including all boundary words. -/
def cubeItineraryAtom {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (θ : Fin q → ℝ)
    (r : ℕ) (w : Fin r → (Fin q → Fin J)) : Set (UnitAddTorus (Fin q)) :=
  {x | cubeItinerary A J hJ θ x r 0 = w}

theorem mem_cubeItineraryAtom_iff {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (θ : Fin q → ℝ)
    (r : ℕ) (w : Fin r → (Fin q → Fin J)) (x : UnitAddTorus (Fin q)) :
    x ∈ cubeItineraryAtom A J hJ θ r w ↔
      ∀ k : Fin r, (integerTorusEndomorphism A)^[k.val] x ∈ cubeAtom J hJ θ (w k) := by
  change cubeItinerary A J hJ θ x r 0 = w ↔
    ∀ k : Fin r, cubeLabel J hJ θ ((integerTorusEndomorphism A)^[k.val] x) = w k
  constructor
  · intro hx k
    simpa only [cubeItinerary, Nat.zero_add] using congrFun hx k
  · intro hx
    funext k
    simpa only [cubeItinerary, Nat.zero_add] using hx k

theorem measurableSet_cubeItineraryAtom {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (θ : Fin q → ℝ) (r : ℕ) (w : Fin r → (Fin q → Fin J)) :
    MeasurableSet (cubeItineraryAtom A J hJ θ r w) := by
  have hs : cubeItineraryAtom A J hJ θ r w =
      ⋂ k : Fin r, ((integerTorusEndomorphism A)^[k.val]) ⁻¹' cubeAtom J hJ θ (w k) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact mem_cubeItineraryAtom_iff A J hJ θ r w x
  rw [hs]
  apply MeasurableSet.iInter
  intro k
  exact ((integerTorusEndomorphism_continuous A).measurable.iterate k.val)
    (measurableSet_cubeAtom J hJ θ (w k))

/-- Lossless relabelling into the frame's natural-number alphabet. -/
def cubeSymbolCode {q J : ℕ} (a : Fin q → Fin J) : ℕ :=
  (Fintype.equivFin (Fin q → Fin J) a).val

theorem cubeSymbolCode_injective {q J : ℕ} :
    Function.Injective (cubeSymbolCode (q := q) (J := J)) := by
  intro a b hab
  apply (Fintype.equivFin (Fin q → Fin J)).injective
  exact Fin.ext hab

/-- Literal input for the `a: Θ → ℕ → ℕ` field of `LambertDigits.Foundations.Entropy.FrameworkData`.
-/
def cubeFrameSymbols {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (x : UnitAddTorus (Fin q)) : CubeTheta q J → ℕ → ℕ :=
  fun θ m => cubeSymbolCode (cubeLabel J hJ θ.val ((integerTorusEndomorphism A)^[m] x))

theorem measurable_cubeFrameSymbols {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (x : UnitAddTorus (Fin q)) (m : ℕ) :
    Measurable (fun θ => cubeFrameSymbols A J hJ x θ m) := by
  have hθ : Measurable (fun θ : CubeTheta q J =>
      cubeLabel J hJ θ.val ((integerTorusEndomorphism A)^[m] x)) :=
    Measurable.comp
      (g := fun θ : Fin q → ℝ => cubeLabel J hJ θ ((integerTorusEndomorphism A)^[m] x))
      (f := ((↑) : CubeTheta q J → (Fin q → ℝ)))
      (measurable_cubeLabel_theta (q := q) J hJ ((integerTorusEndomorphism A)^[m] x))
      (measurable_subtype_coe : Measurable ((↑) : CubeTheta q J → (Fin q → ℝ)))
  have hcode : Measurable (cubeSymbolCode (q := q) (J := J)) := measurable_of_finite _
  exact Measurable.comp
    (g := cubeSymbolCode (q := q) (J := J))
    (f := fun θ : CubeTheta q J => cubeLabel J hJ θ.val ((integerTorusEndomorphism A)^[m] x))
    hcode hθ

/-- The frame's consecutive-name convention agrees exactly with the coded itinerary. -/
theorem cubeFrameSymbols_word {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (x : UnitAddTorus (Fin q)) (θ : CubeTheta q J)
    (r m : ℕ) :
    (fun k : Fin r => cubeFrameSymbols A J hJ x θ (m + k.val)) =
      fun k => cubeSymbolCode (cubeItinerary A J hJ θ.val x r m k) := rfl

end LambertDigits.Pisot.Geometry

#print axioms LambertDigits.Pisot.Geometry.cubeCoordinate_eq_iff
#print axioms LambertDigits.Pisot.Geometry.measurable_cubeCoordinate
#print axioms LambertDigits.Pisot.Geometry.mem_cubeAtom_iff
#print axioms LambertDigits.Pisot.Geometry.existsUnique_cubeAtom
#print axioms LambertDigits.Pisot.Geometry.measurable_cubeItinerary
#print axioms LambertDigits.Pisot.Geometry.mem_cubeItineraryAtom_iff
#print axioms LambertDigits.Pisot.Geometry.measurableSet_cubeItineraryAtom
#print axioms LambertDigits.Pisot.Geometry.cubeSymbolCode_injective
#print axioms LambertDigits.Pisot.Geometry.measurable_cubeFrameSymbols
