import LambertDigits.Pisot.Parry.Assumptions
import LambertDigits.Pisot.Parry.ParryLimitMass
import LambertDigits.Pisot.Parry.TorusEmpirical
import LambertDigits.Pisot.Parry.ParryUniqueness
import LambertDigits.Pisot.Parry.StableSpace
import LambertDigits.Pisot.Parry.RadixTorus

/-! # Haar genericity to actual greedy genericity

The first theorem isolates a compact torus cover whose Haar mass is bounded by
interval length. The all-real-base ACIP uniqueness proposition is proved in
`LambertDigits.Pisot.Parry.ParryUniqueness`; the subsequent theorems supply the Pisot geometry and
the full-expansion radix convention, leaving no mathematical input assumption.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace LambertDigits.Pisot.Parry

theorem greedyGeneric_of_haarGeneric_compact_cover
    {β x : ℝ} (hβ : 1 < β)
    (hx : x ∈ Ico (0 : ℝ) 1) {q : ℕ}
    (z : ℕ → UnitAddTorus (Fin q)) (hz : LambertDigits.Pisot.Geometry.HaarGeneric z)
    (C : ℝ≥0∞) (hC : C < ⊤)
    (hcover : ∀ a b : ℝ, ∃ K : Set (UnitAddTorus (Fin q)),
      IsCompact K ∧ LambertDigits.Averages.jointTorusHaar (Fin q) K ≤
        C * ENNReal.ofReal (b - a) ∧
      ∀ n, (LambertDigits.Pisot.Geometry.betaMap β)^[n] x ∈ Icc a b → z n ∈ K) :
    LambertDigits.Pisot.Geometry.GreedyGeneric β x := by
  apply greedyGeneric_of_interval_bound_and_acip_unique hβ hx C.toNNReal
  · simpa only [ENNReal.coe_toNNReal hC.ne] using
      limsup_empiricalInterval_le_of_compact_cover
        (fun n => (LambertDigits.Pisot.Geometry.betaMap β)^[n] x) z hz C hcover
  · intro ν hνac hνinv
    apply ProbabilityMeasure.toMeasure_injective
    exact parry_unique_acip β hβ (ν : Measure ℝ) inferInstance hνac hνinv

/-- Haar genericity of the consecutive powers gives the actual greedy
    genericity on the unit interval, with no transformation-theory input. -/
theorem greedyGeneric_of_haarGeneric_unit {β x : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hx : x ∈ Ico (0 : ℝ) 1)
    (hhaar : LambertDigits.Pisot.Geometry.HaarGeneric
      (LambertDigits.Pisot.Geometry.torusPowerOrbit β x (LambertDigits.Pisot.Geometry.pisotDegree β))) :
    LambertDigits.Pisot.Geometry.GreedyGeneric β x := by
  obtain ⟨C, hC, hcover⟩ := exists_greedyOrbit_interval_compact_cover hβ ⟨hx.1, hx.2.le⟩
  exact greedyGeneric_of_haarGeneric_compact_cover hβ.1 hx
    (LambertDigits.Pisot.Geometry.torusPowerOrbit β x (LambertDigits.Pisot.Geometry.pisotDegree β)) hhaar C hC hcover

/-- The full-expansion convention, including zero and negative inputs, follows
    by the existing normalization and the proved Haar radix/sign adapters. -/
theorem isBetaNormal_of_haarGeneric {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (t : ℝ)
    (hhaar : LambertDigits.Pisot.Geometry.HaarGeneric
      (LambertDigits.Pisot.Geometry.torusPowerOrbit β t (LambertDigits.Pisot.Geometry.pisotDegree β))) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β t := by
  refine ⟨hβ.1, greedyGeneric_of_haarGeneric_unit hβ
    (LambertDigits.Pisot.Geometry.normalizedValue_mem_Ico hβ.1 t) ?_⟩
  exact (haarGeneric_normalizedValue_iff hβ.1 t (LambertDigits.Pisot.Geometry.pisotDegree β)).mpr hhaar

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.greedyGeneric_of_haarGeneric_compact_cover
#print axioms LambertDigits.Pisot.Parry.greedyGeneric_of_haarGeneric_unit
#print axioms LambertDigits.Pisot.Parry.isBetaNormal_of_haarGeneric
