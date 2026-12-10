import LambertDigits.Profiles.Adaptive.ExponentialProfileExtension
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Exact local stabilization of the changing integer profiles -/
noncomputable section
open Filter Set MeasureTheory
open scoped Classical Topology ENNReal
namespace LambertDigits.Profiles.Adaptive

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem constantIntervalAtContinuousPoint {g : ℝ → ℤ} {x : ℝ}
    (hx : ContinuousAt g x) :
    ∃ a b : ℝ, a < x ∧ x < b ∧ a < b ∧
      ContinuousAt g a ∧ ContinuousAt g b ∧ g a = g b := by
  have heq : ∀ᶠ y in 𝓝 x, g y = g x := by
    simpa only [Set.mem_singleton_iff] using
      (hx.eventually_mem (s := {g x}) (by simp [mem_nhds_discrete]))
  obtain ⟨d,hd,hball⟩ := Metric.eventually_nhds_iff.mp heq
  have hconst : ∀ y ∈ Ioo (x-d) (x+d), g y = g x := by
    intro y hy
    apply hball
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1,hy.2]
  have hcont : ∀ y ∈ Ioo (x-d) (x+d), ContinuousAt g y := by
    intro y hy
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    exact hconst z hz
  have ha : x-d/2 ∈ Ioo (x-d) (x+d) := by constructor <;> linarith
  have hb : x+d/2 ∈ Ioo (x-d) (x+d) := by constructor <;> linarith
  refine ⟨x-d/2,x+d/2,by linarith,by linarith,?_⟩
  exact ⟨by linarith,hcont _ ha,hcont _ hb,(hconst _ ha).trans (hconst _ hb).symm⟩

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem profileLocallyUniform {F : ℕ → ℝ → ℤ} {σ : ℕ → ℕ} {g : ℝ → ℤ}
    (hg : Monotone g) (hstab : StabilizesOnConstantIntervals F σ g) {x : ℝ}
    (hx : ContinuousAt g x) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      ∀ᶠ i : ℕ in atTop, ∀ y ∈ U, F (σ i) y = g x := by
  obtain ⟨a,b,hax,hxb,hab,ha,hb,heq⟩ := constantIntervalAtContinuousPoint hx
  refine ⟨Ioo a b,isOpen_Ioo,⟨hax,hxb⟩,?_⟩
  filter_upwards [hstab a b hab.le ha hb heq] with i hi
  intro y hy
  rw [hi y ⟨hy.1.le,hy.2.le⟩]
  have hya : g y = g a := le_antisymm ((hg hy.2.le).trans_eq heq.symm) (hg hy.1.le)
  have hxa : g x = g a := le_antisymm ((hg hxb.le).trans_eq heq.symm) (hg hax.le)
  exact hya.trans hxa.symm

/-- Paper: prop:bounded (Proposition F.33), Step 2.
-/
theorem profileVectorLocallyUniform {r : ℕ} {F : ℕ → ℝ → ℤ}
    {σ : ℕ → ℕ} {g : ℝ → ℤ} (hg : Monotone g) (hstab : StabilizesOnConstantIntervals F σ g)
    {x : Fin r → ℝ} (hx : ∀ j, ContinuousAt g (x j)) :
    ∃ U : Set (Fin r → ℝ), IsOpen U ∧ x ∈ U ∧
      ∀ᶠ i : ℕ in atTop, ∀ y ∈ U,
        (fun j => F (σ i) (y j)) = (fun j => g (x j)) := by
  choose U hU hxU hst using fun j => profileLocallyUniform hg hstab (hx j)
  refine ⟨Set.pi Set.univ U,isOpen_set_pi Set.finite_univ (fun j _ => hU j),?_,?_⟩
  · intro j _
    exact hxU j
  · filter_upwards [Filter.eventually_all.mpr hst] with i hi
    intro y hy
    funext j
    exact hi j (y j) (hy j (Set.mem_univ j))

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.constantIntervalAtContinuousPoint
#print axioms LambertDigits.Profiles.Adaptive.profileLocallyUniform
#print axioms LambertDigits.Profiles.Adaptive.profileVectorLocallyUniform
