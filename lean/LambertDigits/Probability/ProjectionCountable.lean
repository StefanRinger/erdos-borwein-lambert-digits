import LambertDigits.Probability.ProjectionMass
import LambertDigits.Probability.MassBridge
import LambertDigits.Probability.ConditionalMassBridge

/-!
# Countable site alphabets without truncation

The whole countable field is mapped exactly to its finite target lists.
The result is the required reading-field structure. Input KL is the
measure-theoretic Mathlib notion; output KL is exactly the real KL of the core.
-/

noncomputable section
open scoped BigOperators Classical ENNReal
open Finset MeasureTheory
namespace LambertDigits.Probability

/-- Countable source data with a fixed finite site set and finite initial
mixture. Alphabet types may depend on s and on the site. -/
structure MassSourceField (S : Type*) [Fintype S] (J k : ℕ)
    (E : S → Fin k → Type*)
    [∀ s i, MeasurableSpace (E s i)] [∀ s i, Countable (E s i)]
    [∀ s i, MeasurableSingletonClass (E s i)] where
  pi : S → ℝ
  pi_nonneg : ∀ s, 0 ≤ pi s
  pi_sum : ∑ s, pi s = 1
  P : ∀ s, Measure (∀ i, E s i)
  q : ∀ s i, Measure (E s i)
  A : ∀ s i, E s i → targetList J
  P_prob : ∀ s, IsProbabilityMeasure (P s)
  q_prob : ∀ s i, IsProbabilityMeasure (q s i)
  P_ac : ∀ s, P s ≪ Measure.pi (q s)

namespace MassSourceField
variable {S : Type*} [Fintype S] {J k : ℕ} {E : S → Fin k → Type*}
    [∀ s i, MeasurableSpace (E s i)] [∀ s i, Countable (E s i)]
    [∀ s i, MeasurableSingletonClass (E s i)] (Q : MassSourceField S J k E)

instance pProbability (s : S) : IsProbabilityMeasure (Q.P s) := Q.P_prob s
instance qProbability (s : S) (i : Fin k) : IsProbabilityMeasure (Q.q s i) := Q.q_prob s i

def pathImage (s : S) (x : ∀ i, E s i) : path J k := fun i => Q.A s i (x i)
def imageMass (s : S) : Measure (path J k) := (Q.P s).map (Q.pathImage s)
def imageReference (s : S) (i : Fin k) : Measure (targetList J) := (Q.q s i).map (Q.A s i)
def imageAdmissible (s : S) (i : Fin k) : Finset (targetList J) :=
  univ.filter fun B => ∃ z, Q.A s i z = B

theorem path_image_measurable (s : S) : Measurable (Q.pathImage s) := measurable_of_countable _
theorem a_measurable (s : S) (i : Fin k) : Measurable (Q.A s i) := measurable_of_countable _

instance imageMassProbability (s : S) : IsProbabilityMeasure (Q.imageMass s) :=
  (Measure.isProbabilityMeasure_map_iff (Q.path_image_measurable s).aemeasurable).mpr inferInstance
instance imageReferenceProbability (s : S) (i : Fin k) :
    IsProbabilityMeasure (Q.imageReference s i) :=
  (Measure.isProbabilityMeasure_map_iff (Q.a_measurable s i).aemeasurable).mpr inferInstance

theorem image_reference_admissible (s : S) (i : Fin k) (B : targetList J)
    (hB : B ∉ Q.imageAdmissible s i) : (Q.imageReference s i).real {B} = 0 := by
  have hb : ¬ ∃ z, Q.A s i z = B := by simpa [imageAdmissible] using hB
  have he : (Q.A s i) ⁻¹' ({B} : Set (targetList J)) = ∅ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    exact fun hz => hb ⟨z, hz⟩
  rw [measureReal_def, imageReference, Measure.map_apply (Q.a_measurable s i) (measurableSet_singleton B), he]
  simp

theorem image_reference_sum (s : S) (i : Fin k) :
    ∑ B ∈ Q.imageAdmissible s i, (Q.imageReference s i).real {B} = 1 := by
  calc
    _ = ∑ B, (Q.imageReference s i).real {B} :=
      Finset.sum_subset (Finset.subset_univ _) (fun B _ hB => Q.image_reference_admissible s i B hB)
    _ = 1 := (lawOfMass (Q.imageReference s i)).sum_eq_one

theorem image_mass_admissible (s : S) (y : path J k) (hy : (Q.imageMass s).real {y} ≠ 0)
    (i : Fin k) : y i ∈ Q.imageAdmissible s i := by
  have hm : Q.imageMass s {y} ≠ 0 := by
    intro h
    apply hy
    simp [measureReal_def, h]
  rw [imageMass, Measure.map_apply (Q.path_image_measurable s) (measurableSet_singleton y)] at hm
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hm
  have he : Q.pathImage s x = y := hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x i, congrFun he i⟩⟩

theorem image_mass_ac (s : S) : Q.imageMass s ≪ Measure.pi (Q.imageReference s) := by
  have h := (Q.P_ac s).map (Q.path_image_measurable s)
  have hr := projection_product_mass (Q.q s) (Q.A s) (Q.a_measurable s)
  change (Q.P s).map (Q.pathImage s) ≪ (Measure.pi (Q.q s)).map (Q.pathImage s) at h
  change (Measure.pi (Q.q s)).map (Q.pathImage s) = Measure.pi (Q.imageReference s) at hr
  rwa [hr] at h

theorem image_mass_ll_q (s : S) (y : path J k) (hy : (Q.imageMass s).real {y} ≠ 0)
    (i : Fin k) : (Q.imageReference s i).real {y i} ≠ 0 := by
  have hm : Q.imageMass s {y} ≠ 0 := by
    intro h
    apply hy
    simp [measureReal_def, h]
  have hr : Measure.pi (Q.imageReference s) {y} ≠ 0 := fun h => hm (Q.image_mass_ac s h)
  rw [Measure.pi_singleton] at hr
  have hi := Finset.prod_ne_zero_iff.mp hr i (Finset.mem_univ i)
  exact ENNReal.toReal_ne_zero.mpr ⟨hi, measure_ne_top _ _⟩

/-- The unchanged finite core receives the exact image of the countable field. -/
def projection : ReadField S J k where
  π := Q.pi
  admissible := Q.imageAdmissible
  P s y := (Q.imageMass s).real {y}
  q s i B := (Q.imageReference s i).real {B}
  π_nonneg := Q.pi_nonneg
  π_sum := Q.pi_sum
  P_nonneg := fun _ _ => ENNReal.toReal_nonneg
  P_sum := fun s => (lawOfMass (Q.imageMass s)).sum_eq_one
  pAdmissible := Q.image_mass_admissible
  q_nonneg := fun _ _ _ => ENNReal.toReal_nonneg
  q_sum := Q.image_reference_sum
  qAdmissible := Q.image_reference_admissible
  P_ll_q := Q.image_mass_ll_q

@[simp] theorem projection_law_mass (s : S) :
    massOfLaw (Q.projection.law s) = Q.imageMass s := by
  exact mass_of_law_law_of_mass (Q.imageMass s)

/-- Every count is transferred exactly pathwise. -/
@[simp] theorem projection_n (s : S) (x : ∀ i, E s i) (a : Fin J) :
    N (Q.pathImage s x) a = ∑ i, if a ∈ Q.A s i (x i) then 1 else 0 := rfl

/-- No reference hit mass is lost in the countable projection. -/
theorem projection_reference_hits (s : S) (i : Fin k) (a : Fin J) :
    Q.projection.referenceHits s i a = (Q.q s i).real {z | a ∈ Q.A s i z} := by
  rw [ReadField.reference_hits_eq]
  change (∑ B : targetList J, if a ∈ B then (Q.imageReference s i).real {B} else 0) = _
  rw [← Finset.sum_filter, sum_measureReal_singleton]
  have he : ((univ.filter fun B : targetList J => a ∈ B) : Set (targetList J)) = {B | a ∈ B} := by
    ext B
    simp
  rw [he, measureReal_def]
  rw [imageReference, projection_mass_hit_mass (Q.q s i) (Q.A s i) (Q.a_measurable s i) a]
  rfl

/-- Identification of the finite product reference with its measure-theoretic image. -/
theorem reference_mass (s : S) (y : path J k) :
    (lawOfMass (Measure.pi (Q.imageReference s))).mass y = Q.projection.reference s y := by
  simp only [law_of_mass_mass, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  rfl

/-- The exact KL bridge for the projected field. -/
theorem projection_k_mass (s : S) :
    ENNReal.ofReal (Q.projection.K s) =
      InformationTheory.klDiv (Q.imageMass s) (Measure.pi (Q.imageReference s)) := by
  let p := lawOfMass (Q.imageMass s)
  let q := lawOfMass (Measure.pi (Q.imageReference s))
  have hpq : absoluteContinuous p.mass q.mass := by
    intro y hy
    rw [Q.reference_mass]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => Q.image_mass_ll_q s y hy i)
  have h := kl_div_mass_of_law p q hpq
  simp only [p, q, mass_of_law_law_of_mass] at h
  rw [h]
  congr 1
  unfold ReadField.K kl
  apply Finset.sum_congr rfl
  intro y _
  rw [Q.reference_mass]
  rfl

/-- S-P in exactly the real KL of the output core, with extended KL at the input. -/
theorem projection_k_le (s : S) :
    ENNReal.ofReal (Q.projection.K s) ≤ InformationTheory.klDiv (Q.P s) (Measure.pi (Q.q s)) := by
  rw [Q.projection_k_mass]
  exact projection_kl_div_countable (Q.P s) (Q.q s) (Q.A s)

/-- For finite input KL, the real formulation of the projection contract. -/
theorem projection_k_le_to_real (s : S)
    (hK : InformationTheory.klDiv (Q.P s) (Measure.pi (Q.q s)) ≠ ∞) :
    Q.projection.K s ≤ (InformationTheory.klDiv (Q.P s) (Measure.pi (Q.q s))).toReal := by
  have h := ENNReal.toReal_mono hK (Q.projection_k_le s)
  simpa only [ENNReal.toReal_ofReal (Q.projection.K_nonneg s)] using h

/-- Hypothetical geometry transfers through actual preimages of every image list. -/
theorem projection_geometry {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (hliste : ∀ s i z, (Q.A s i z).card ≤ m s i)
    (hsumme : ∀ s, ∑ i, m s i ≤ I) (heinzel : ∀ s i, m s i ≤ mStar)
    (hkograd : ∀ s i j, i ≠ j → ∀ z z', (Q.A s i z ∩ Q.A s j z').card ≤ c)
    (hc : 1 ≤ c) : Geometry Q.projection I c mStar m where
  list := by
    intro s i B hB
    obtain ⟨z, rfl⟩ := (Finset.mem_filter.mp hB).2
    exact hliste s i z
  sum := hsumme
  single := heinzel
  codegree := by
    intro s i j hij B hB B' hB'
    obtain ⟨z, rfl⟩ := (Finset.mem_filter.mp hB).2
    obtain ⟨z', rfl⟩ := (Finset.mem_filter.mp hB').2
    exact hkograd s i j hij z z'
  c_pos := hc

/-- The original prefix map in the countable unprojected alphabet. -/
def sourcePrefix (_Q : MassSourceField S J k E) (s : S) (n : ℕ) (x : ∀ i, E s i) :
    ∀ i : {i : Fin k // i.val < n}, E s i.1 := fun i => x i.1

def sourcePrefixSigma (s : S) (n : ℕ) : MeasurableSpace (∀ i, E s i) :=
  MeasurableSpace.comap (Q.sourcePrefix s n) inferInstance

theorem source_prefix_sigma_le (s : S) (n : ℕ) :
    Q.sourcePrefixSigma s n ≤ (inferInstance : MeasurableSpace (∀ i, E s i)) :=
  (measurable_of_countable (Q.sourcePrefix s n)).comap_le

/-- Initial information stays fixed; only the prefix alphabet is coarsened. -/
theorem prefix_sigma_le_source_prefix_sigma (s : S) (n : ℕ) :
    prefixSigma (Q.pathImage s) n ≤ Q.sourcePrefixSigma s n := by
  let T : (∀ i : {i : Fin k // i.val < n}, E s i.1) → finitePrefix (targetList J) k n :=
    fun z i => Q.A s i.1 (z i)
  have hT : Measurable T := measurable_of_countable T
  have he : (fun x => prefixMap n (Q.pathImage s x)) = T ∘ Q.sourcePrefix s n := rfl
  unfold prefixSigma sourcePrefixSigma
  rw [he, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hT.comap_le

/-- The conditional square sum before projection, including the fixed s. -/
def sourceS2At (s : S) : ℝ :=
  massS2 (Q.P s) (Q.pathImage s) (fun i => Q.sourcePrefixSigma s i.val)

/-- The countable version of the S₂ part of Lemma, without truncating the source.
-/
theorem projection_s2_at_le (s : S) : Q.projection.s2At s ≤ Q.sourceS2At s := by
  rw [ReadField.s2_at_eq_raw_s2]
  exact raw_s2_image_le_mass_s2 (Q.P s) (Q.pathImage s) (Q.path_image_measurable s)
    (Q.projection.law s) (Q.projection_law_mass s)
    (fun i => Q.sourcePrefixSigma s i.val)
    (fun i => Q.source_prefix_sigma_le s i.val)
    (fun i => Q.prefix_sigma_le_source_prefix_sigma s i.val)

/-- Both projection terms are averaged under the same initial weights. -/
theorem projection_s2_mean_le : Q.projection.S2 ≤ ∑ s, Q.pi s * Q.sourceS2At s := by
  exact Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (Q.projection_s2_at_le s) (Q.pi_nonneg s)

theorem projection_kbar_le
    (hK : ∀ s, InformationTheory.klDiv (Q.P s) (Measure.pi (Q.q s)) ≠ ∞) :
    Q.projection.Kbar ≤
      ∑ s, Q.pi s * (InformationTheory.klDiv (Q.P s) (Measure.pi (Q.q s))).toReal := by
  exact Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (Q.projection_k_le_to_real s (hK s)) (Q.pi_nonneg s)

/-- A window scheme fixed in advance transfers unchanged to the target maps. -/
def projectionWindowScheme {r : ℕ} {kap bw : ℝ}
    (W : S → Finset (Fin r → Fin J))
    (hinj : ∀ s w, w ∈ W s → Function.Injective w)
    (hdichte : ∀ s, kap * J ≤ ((W s).card : ℝ))
    (hueber : ∀ s a, (((W s).filter fun w => ∃ j, w j = a).card : ℝ) ≤ bw)
    (heinzel : ∀ s i z, ∀ w ∈ W s,
      (univ.filter fun j => w j ∈ Q.A s i z).card ≤ 1) :
    WindowScheme Q.projection r kap bw where
  window := W
  distinct := hinj
  density := hdichte
  overlap := hueber
  singleHits := by
    intro s i B hB w hw
    obtain ⟨z, rfl⟩ := (Finset.mem_filter.mp hB).2
    exact heinzel s i z w hw

#print axioms projection_s2_at_le
#print axioms projection_s2_mean_le
#print axioms projection_kbar_le
#print axioms projectionWindowScheme

#print axioms projection
#print axioms projection_k_le
#print axioms projection_k_le_to_real
#print axioms projection_reference_hits
#print axioms projection_geometry

end MassSourceField
end LambertDigits.Probability
