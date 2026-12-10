import LambertDigits.Pisot.Parry.StableSeparation
import LambertDigits.Pisot.Parry.Decomposition
import LambertDigits.Pisot.Parry.Strip

/-! # The actual stable hyperplane for the Pisot digit decomposition

The proved normalized-nullspace separation supplies a real linear functional
which is one on the actual power vector and zero on every existing stable
conjugate sum. The strip argument combines this genuine hyperplane property
with the already proved uniform stable-past bound and torus Haar geometry.
No general-matrix spectral library or spectral hypothesis is imported.
-/

noncomputable section

open Filter Finset MeasureTheory LambertDigits.Pisot.Geometry
open scoped Topology Matrix ENNReal

namespace LambertDigits.Pisot.Parry

set_option backward.isDefEq.respectTransparency false

/-- A genuine real hyperplane separates the expanding power vector from
all the existing stable kernel vectors. The direct proof uses only 
matrix recurrence and Mathlib's algebraic submodule separation.
-/
theorem exists_pisot_stable_linearForm {β : ℝ} (hβ : IsPisot β) :
    ∃ ℓ : (Fin (pisotDegree β) → ℝ) →ₗ[ℝ] ℝ,
      ℓ (powerVector (pisotDegree β) β) = 1 ∧
      ∀ m : ℕ, ℓ (pisotStableSums hβ m) = 0 :=
  exists_pisot_stable_linearForm_direct hβ

/-- The complementary hyperplane decomposition requires only ℓ(u) = 1. -/
theorem linearForm_complement_decomposition {q : ℕ}
    (ℓ : (Fin q → ℝ) →ₗ[ℝ] ℝ) (u x : Fin q → ℝ) (hu : ℓ u = 1) :
    ℓ (x - ℓ x • u) = 0 ∧ x = ℓ x • u + (x - ℓ x • u) := by
  constructor
  · simp only [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self]
  · abel

/-- All interval visits of the greedy orbit are contained in compact torus
sets with uniformly linear Haar bounds. This is the complete geometric
input for the reverse Bertrand--Mathis direction, before applying Haar
genericity or a weak-limit theorem. -/
theorem exists_greedyOrbit_interval_compact_cover {β x : ℝ} (hβ : IsPisot β)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ a b : ℝ,
      ∃ K : Set (UnitAddTorus (Fin (pisotDegree β))), IsCompact K ∧
        LambertDigits.Averages.jointTorusHaar (Fin (pisotDegree β)) K ≤
          C * ENNReal.ofReal (b - a) ∧
        ∀ n : ℕ, (betaMap β)^[n] x ∈ Set.Icc a b →
          torusPowerOrbit β x (pisotDegree β) n ∈ K := by
  obtain ⟨ℓ, hℓu, hℓs⟩ := exists_pisot_stable_linearForm hβ
  let R : ℝ := (⌊β⌋₊ : ℝ) * ∑' j : ℕ, ‖pisotStableSums hβ j‖
  let S : ℝ := ‖powerVector (pisotDegree β) β‖ + R
  obtain ⟨C, hC, hbound⟩ := exists_stableSlab_haar_bound ℓ
    (powerVector (pisotDegree β) β) hℓu S
  refine ⟨C, hC, ?_⟩
  intro a b
  refine ⟨torusQuotient '' stableSlab ℓ S a b,
    (isCompact_stableSlab ℓ S a b).image (continuous_torusQuotient _), hbound a b, ?_⟩
  intro n hn
  refine ⟨((betaMap β)^[n] x) • powerVector (pisotDegree β) β +
    greedyStablePast hβ x n, ?_, (torusPowerOrbit_eq_greedyStablePast hβ hx n).symm⟩
  exact mem_stableSlab_of_split ℓ _ _ hℓu
    (linearForm_greedyStablePast_eq_zero hβ ℓ hℓs x n)
    (norm_greedyStablePast_le hβ hx n) (betaMap_iterate_mem_Icc β hx n) hn

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.exists_pisot_stable_linearForm
#print axioms LambertDigits.Pisot.Parry.exists_greedyOrbit_interval_compact_cover
