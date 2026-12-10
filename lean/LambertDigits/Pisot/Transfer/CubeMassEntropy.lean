import LambertDigits.Pisot.Geometry.CubeMass
import LambertDigits.Foundations.Canonical.Foundations_Entropy.FrameworkAssembly
import LambertDigits.Foundations.Canonical.Foundations_Entropy.ConditionalEntropyContinuity
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.Subadditive

/-!
# Actual finite block entropy of a probability measure on the torus

Every mass below is the measure of a literal half-open cube-itinerary fibre.
The finite sample is the exact pushforward of the given probability measure,
not an independence model. Entropy is in bits throughout.
-/

noncomputable section
open Finset Real Set Filter MeasureTheory
open scoped Classical Topology ENNReal

namespace LambertDigits.Pisot.Transfer

def probabilityObservationEntropy {X α : Type*} [MeasurableSpace X] [Fintype α]
    (ν : ProbabilityMeasure X) (F : X → α) : ℝ :=
  LambertDigits.Averages.finiteEntropy (fun a => (ν : Measure X).real (F ⁻¹' {a}))

/-- Exact finite law of a measurable finite observation of an arbitrary probability. -/
def probabilityObservationSample {X α : Type*} [MeasurableSpace X] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : ProbabilityMeasure X) (F : X → α) (hF : Measurable F) :
    LambertDigits.Averages.Sample α where
  s := Finset.univ
  w := fun a => (ν : Measure X).real (F ⁻¹' {a})
  w_nonneg := fun _ _ => measureReal_nonneg
  sum_w := by
    have h := sum_measureReal_preimage_singleton (μ := (ν : Measure X))
      (Finset.univ : Finset α) (fun a _ => hF (measurableSet_singleton a))
    simpa using h

theorem probabilityObservationSample_law {X α β : Type*}
    [MeasurableSpace X] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [DecidableEq β]
    (ν : ProbabilityMeasure X) (F : X → α) (hF : Measurable F) (G : α → β) (b : β) :
    (probabilityObservationSample ν F hF).law G b =
      (ν : Measure X).real {x | G (F x) = b} := by
  change (∑ a ∈ Finset.univ.filter (fun a => G a = b),
    (ν : Measure X).real (F ⁻¹' {a})) = _
  rw [sum_measureReal_preimage_singleton _ (fun a _ => hF (measurableSet_singleton a))]
  congr 1
  ext x
  simp

theorem probabilityObservationSample_H {X α β : Type*}
    [MeasurableSpace X] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [DecidableEq β] (ν : ProbabilityMeasure X) (F : X → α) (hF : Measurable F)
    (G : α → β) :
    (probabilityObservationSample ν F hF).H G =
      probabilityObservationEntropy ν (fun x => G (F x)) := by
  rw [LambertDigits.Averages.Sample.H_eq_finiteEntropy]
  unfold probabilityObservationEntropy
  congr 1
  funext b
  exact probabilityObservationSample_law ν F hF G b

theorem probabilityObservationEntropy_nonneg {X α : Type*}
    [MeasurableSpace X] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : ProbabilityMeasure X) (F : X → α) (hF : Measurable F) :
    0 ≤ probabilityObservationEntropy ν F := by
  simpa only [probabilityObservationSample_H, id_eq] using
    (probabilityObservationSample ν F hF).H_nonneg id

theorem probabilityObservationEntropy_le_log_card {X α : Type*}
    [MeasurableSpace X] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : ProbabilityMeasure X) (F : X → α) (hF : Measurable F) :
    probabilityObservationEntropy ν F ≤ Real.logb 2 (Fintype.card α) := by
  let S := probabilityObservationSample ν F hF
  have h := LambertDigits.Foundations.Entropy.discrete_entropy_bit_le_log_card
    (LambertDigits.Foundations.Entropy.samples_mass_nonneg S) (LambertDigits.Foundations.Entropy.samples_mass_has_sum S)
    id Finset.univ (fun _ => Finset.mem_univ _)
  simpa only [LambertDigits.Foundations.Entropy.discrete_entropy_bit_sample, S, probabilityObservationSample_H,
    Finset.card_univ, id_eq] using h

theorem probabilityObservationEntropy_pair_le {X α β : Type*}
    [MeasurableSpace X] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (ν : ProbabilityMeasure X) (F : X → α) (G : X → β)
    (hF : Measurable F) (hG : Measurable G) :
    probabilityObservationEntropy ν (fun x => (F x, G x)) ≤
      probabilityObservationEntropy ν F + probabilityObservationEntropy ν G := by
  let S := probabilityObservationSample ν (fun x => (F x, G x)) (hF.prodMk hG)
  have h := (LambertDigits.Foundations.Entropy.probeInNat S).H_pair_le Prod.fst Prod.snd
  simp only [LambertDigits.Foundations.Entropy.probeInNat_H] at h
  have hp : S.H (fun p => (p.1, p.2)) =
      probabilityObservationEntropy ν (fun x => (F x, G x)) :=
    probabilityObservationSample_H ν _ (hF.prodMk hG) (fun p : α × β => (p.1, p.2))
  have hf : S.H Prod.fst = probabilityObservationEntropy ν F :=
    probabilityObservationSample_H ν _ (hF.prodMk hG) Prod.fst
  have hg : S.H Prod.snd = probabilityObservationEntropy ν G :=
    probabilityObservationSample_H ν _ (hF.prodMk hG) Prod.snd
  rw [hp, hf, hg] at h
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

theorem probabilityObservationEntropy_comp_injective {X α β : Type*}
    [MeasurableSpace X] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : ProbabilityMeasure X) (F : X → α) (hF : Measurable F)
    (G : α → β) (hG : Function.Injective G) :
    probabilityObservationEntropy ν (fun x => G (F x)) = probabilityObservationEntropy ν F := by
  let S := probabilityObservationSample ν F hF
  have h : S.H G = S.H id := by
    apply le_antisymm
    · apply S.H_le_of_determined
      intro i hi j hj he
      exact congrArg G he
    · apply S.H_le_of_determined
      intro i hi j hj he
      exact hG he
  simpa only [S, probabilityObservationSample_H, id_eq] using h

theorem probabilityObservationEntropy_comp_measurePreserving {X α : Type*}
    [MeasurableSpace X] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : ProbabilityMeasure X) (F : X → α) (hF : Measurable F)
    (T : X → X) (hT : MeasurePreserving T (ν : Measure X) (ν : Measure X)) :
    probabilityObservationEntropy ν (fun x => F (T x)) = probabilityObservationEntropy ν F := by
  unfold probabilityObservationEntropy
  congr 1
  funext a
  exact hT.measureReal_preimage (hF (measurableSet_singleton a)).nullMeasurableSet

def splitFiniteWord {α : Type*} (r s : ℕ) (w : Fin (r + s) → α) :
    (Fin r → α) × (Fin s → α) :=
  (fun k => w (k.castAdd s), fun k => w (k.natAdd r))

theorem splitFiniteWord_injective {α : Type*} (r s : ℕ) :
    Function.Injective (splitFiniteWord (α := α) r s) := by
  intro x y h
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro j
    exact congrFun (congrArg Prod.fst h) j
  · intro j
    exact congrFun (congrArg Prod.snd h) j

def cubeBlockMass {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) (r : ℕ) (w : Fin r → Fin q → Fin J) : ℝ :=
  (ν : Measure (UnitAddTorus (Fin q))).real
    (LambertDigits.Pisot.Geometry.cubeItineraryAtom A J hJ θ.val r w)

def cubeBlockEntropy {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) (r : ℕ) : ℝ :=
  LambertDigits.Averages.finiteEntropy (cubeBlockMass A J hJ ν θ r)

def averagedCubeBlockEntropy {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (ν : ProbabilityMeasure (UnitAddTorus (Fin q))) (r : ℕ) : ℝ :=
  ∫ θ, cubeBlockEntropy A J hJ ν θ r ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J

theorem measurable_cubeItinerary_point {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) (r : ℕ) :
    Measurable (fun x : UnitAddTorus (Fin q) => LambertDigits.Pisot.Geometry.cubeItinerary A J hJ θ.val x r 0) := by
  exact Measurable.comp
    (g := fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) =>
      LambertDigits.Pisot.Geometry.cubeItinerary A J hJ p.1 p.2 r 0)
    (f := fun x : UnitAddTorus (Fin q) => (θ.val, x))
    (LambertDigits.Pisot.Geometry.measurable_cubeItinerary A J hJ r 0) (measurable_const.prodMk measurable_id)

theorem cubeBlockEntropy_eq_observationEntropy {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (ν : ProbabilityMeasure (UnitAddTorus (Fin q))) (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) (r : ℕ) :
    cubeBlockEntropy A J hJ ν θ r = probabilityObservationEntropy ν
      (fun x => LambertDigits.Pisot.Geometry.cubeItinerary A J hJ θ.val x r 0) := rfl

theorem measurable_cubeBlockMass {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (r : ℕ) (w : Fin r → Fin q → Fin J) :
    Measurable (fun θ => cubeBlockMass A J hJ ν θ r w) := by
  have hm : Measurable (fun p : LambertDigits.Pisot.Geometry.CubeTheta q J × UnitAddTorus (Fin q) =>
      LambertDigits.Pisot.Geometry.cubeItinerary A J hJ p.1.val p.2 r 0) :=
    Measurable.comp
      (g := fun p : (Fin q → ℝ) × UnitAddTorus (Fin q) =>
        LambertDigits.Pisot.Geometry.cubeItinerary A J hJ p.1 p.2 r 0)
      (f := fun p : LambertDigits.Pisot.Geometry.CubeTheta q J × UnitAddTorus (Fin q) => (p.1.val, p.2))
      (LambertDigits.Pisot.Geometry.measurable_cubeItinerary A J hJ r 0)
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hs := hm (measurableSet_singleton w)
  exact (measurable_measure_prodMk_left (ν := (ν : Measure _)) hs).ennreal_toReal

theorem measurable_cubeBlockEntropy {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (ν : ProbabilityMeasure (UnitAddTorus (Fin q))) (r : ℕ) :
    Measurable (fun θ => cubeBlockEntropy A J hJ ν θ r) := by
  exact LambertDigits.Averages.continuous_finiteEntropy.measurable.comp
    (Measurable.of_eval (fun w => measurable_cubeBlockMass A J hJ ν r w))

theorem cubeBlockEntropy_nonneg {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) (r : ℕ) : 0 ≤ cubeBlockEntropy A J hJ ν θ r := by
  exact probabilityObservationEntropy_nonneg ν _ (measurable_cubeItinerary_point A J hJ θ r)

theorem cubeBlockEntropy_le {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) (r : ℕ) :
    cubeBlockEntropy A J hJ ν θ r ≤ (r : ℝ) * ((q : ℝ) * Real.logb 2 J) := by
  have h := probabilityObservationEntropy_le_log_card ν _
    (measurable_cubeItinerary_point A J hJ θ r)
  rw [cubeBlockEntropy_eq_observationEntropy]
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow] using h

theorem integrable_cubeBlockEntropy {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (ν : ProbabilityMeasure (UnitAddTorus (Fin q))) (r : ℕ) :
    Integrable (fun θ => cubeBlockEntropy A J hJ ν θ r) (LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) := by
  letI := LambertDigits.Pisot.Geometry.cubeThetaMeasure_isProbabilityMeasure q hJ
  exact LambertDigits.Foundations.Entropy.integrable_of_measurable_nonneg_le_const _ _
    (measurable_cubeBlockEntropy A J hJ ν r) _
    (fun θ => cubeBlockEntropy_nonneg A J hJ ν θ r)
    (fun θ => cubeBlockEntropy_le A J hJ ν θ r)

theorem splitFiniteWord_cubeItinerary {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (J : ℕ) (hJ : 0 < J)
    (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) (x : UnitAddTorus (Fin q)) (r s : ℕ) :
    splitFiniteWord r s (LambertDigits.Pisot.Geometry.cubeItinerary A J hJ θ.val x (r + s) 0) =
      (LambertDigits.Pisot.Geometry.cubeItinerary A J hJ θ.val x r 0,
       LambertDigits.Pisot.Geometry.cubeItinerary A J hJ θ.val ((LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[r] x) s 0) := by
  apply Prod.ext
  · funext k
    rfl
  · funext k
    simp only [splitFiniteWord, LambertDigits.Pisot.Geometry.cubeItinerary, Fin.val_natAdd, Nat.zero_add]
    change LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val ((LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[r + k.val] x) =
      LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val
        ((LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[k.val]
          ((LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[r] x))
    rw [Nat.add_comm r k.val, Function.iterate_add_apply]

/-- Genuine block subadditivity for an invariant probability measure. -/
theorem cubeBlockEntropy_subadditive {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (J : ℕ) (hJ : 0 < J) (ν : ProbabilityMeasure (UnitAddTorus (Fin q)))
    (hν : MeasurePreserving (LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)
      (ν : Measure (UnitAddTorus (Fin q))) (ν : Measure (UnitAddTorus (Fin q))))
    (θ : LambertDigits.Pisot.Geometry.CubeTheta q J) : Subadditive (cubeBlockEntropy A J hJ ν θ) := by
  intro r s
  let F := fun x => LambertDigits.Pisot.Geometry.cubeItinerary A J hJ θ.val x r 0
  let G := fun x => LambertDigits.Pisot.Geometry.cubeItinerary A J hJ θ.val
    ((LambertDigits.Pisot.Geometry.integerTorusEndomorphism A)^[r] x) s 0
  let L := fun x => LambertDigits.Pisot.Geometry.cubeItinerary A J hJ θ.val x (r + s) 0
  have hF : Measurable F := measurable_cubeItinerary_point A J hJ θ r
  have hG : Measurable G := (measurable_cubeItinerary_point A J hJ θ s).comp
    (hν.measurable.iterate r)
  have hL : Measurable L := measurable_cubeItinerary_point A J hJ θ (r + s)
  have hsplit : (fun x => splitFiniteWord r s (L x)) = fun x => (F x, G x) := by
    funext x
    exact splitFiniteWord_cubeItinerary A J hJ θ x r s
  have he := probabilityObservationEntropy_comp_injective ν L hL
    (splitFiniteWord r s) (splitFiniteWord_injective r s)
  rw [hsplit] at he
  have hg : probabilityObservationEntropy ν G = cubeBlockEntropy A J hJ ν θ s :=
    probabilityObservationEntropy_comp_measurePreserving ν _
      (measurable_cubeItinerary_point A J hJ θ s) _ (hν.iterate r)
  calc
    cubeBlockEntropy A J hJ ν θ (r + s) =
        probabilityObservationEntropy ν (fun x => (F x, G x)) := he.symm
    _ ≤ probabilityObservationEntropy ν F + probabilityObservationEntropy ν G :=
      probabilityObservationEntropy_pair_le ν F G hF hG
    _ = cubeBlockEntropy A J hJ ν θ r + cubeBlockEntropy A J hJ ν θ s := by rw [hg]; rfl

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.probabilityObservationEntropy_pair_le
#print axioms LambertDigits.Pisot.Transfer.measurable_cubeBlockEntropy
#print axioms LambertDigits.Pisot.Transfer.cubeBlockEntropy_le
#print axioms LambertDigits.Pisot.Transfer.cubeBlockEntropy_subadditive
