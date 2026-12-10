import LambertDigits.Entropy.Assumptions
import LambertDigits.Pisot.Transfer.NatScales

/-! # The two applications under the narrower contract -/

noncomputable section
open Filter MeasureTheory LambertDigits.Pisot.Transfer
open scoped Topology

namespace LambertDigits.Entropy

/-- Lemma with only the input actually used.
-/
theorem lemma92_i_torus_direct (hMME : mmeFlat)
    {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : LambertDigits.Pisot.Transfer.IsPisotMatrix A β) (x : UnitAddTorus (Fin q))
    (J : ℕ) (hJ : 0 < J) (hfull : LambertDigits.Pisot.Transfer.CubeFullEntropy A β x J hJ) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Transfer.matrixOrbit A x) := by
  apply LambertDigits.Pisot.Transfer.haarGeneric_of_dyadic_cluster_laws (LambertDigits.Pisot.Transfer.matrixOrbit A x)
  intro ν hν
  exact hMME q A β hA J hJ ν
    (LambertDigits.Pisot.Transfer.torus_cluster_law_invariant A x hν)
    (LambertDigits.Pisot.Transfer.cluster_cube_entropy_lower_bound A β x J hJ hfull hν)

/-- The natural-scale adapter with the same narrower input. The existing
framework proof and limiting-measure proof remain literally unchanged. -/
theorem haar_generic_of_cube_frame_on_nat_direct (hMME : mmeFlat)
    {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : LambertDigits.Pisot.Transfer.IsPisotMatrix A β) {x : UnitAddTorus (Fin q)}
    (hframe : LambertDigits.Pisot.Transfer.HasCubeFrameOnNat A β x) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Transfer.matrixOrbit A x) := by
  obtain ⟨J,hJ,_hgrid,F,ha,_hAl,hh,hF⟩ := hframe
  letI := LambertDigits.Pisot.Geometry.cubeThetaMeasure_isProbabilityMeasure q hJ
  letI : (atTop ⊓ 𝓟 LambertDigits.Pisot.Transfer.natScales).NeBot := hF.unbounded
  have hfull := LambertDigits.Foundations.Entropy.prop_frame_measurable (LambertDigits.Pisot.Geometry.CubeTheta q J)
    (LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) F LambertDigits.Pisot.Transfer.natScales hF
  apply LambertDigits.Pisot.Transfer.haarGeneric_of_nat_dyadicOrbitLaw_tendsto (LambertDigits.Pisot.Transfer.matrixOrbit A x)
  apply tendsto_nhds_of_unique_mapClusterPt
  intro ν hν
  have hνE : MapClusterPt ν (atTop ⊓ 𝓟 LambertDigits.Pisot.Transfer.natScales)
      (LambertDigits.Pisot.Transfer.dyadicOrbitLaw (LambertDigits.Pisot.Transfer.matrixOrbit A x)) :=
    MapClusterPt.of_comp LambertDigits.Pisot.Transfer.tendsto_natCast_natScales hν
  have hνR : MapClusterPt ν atTop (LambertDigits.Pisot.Transfer.dyadicOrbitLaw (LambertDigits.Pisot.Transfer.matrixOrbit A x)) :=
    MapClusterPt.of_comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop) hν
  apply hMME q A β hA J hJ ν (LambertDigits.Pisot.Transfer.torus_cluster_law_invariant A x hνR)
  intro r hr
  let G : ProbabilityMeasure (UnitAddTorus (Fin q)) → ℝ :=
    fun ρ => LambertDigits.Pisot.Transfer.averagedCubeBlockEntropy A J hJ ρ r / (r : ℝ)
  have hG : Continuous G :=
    (LambertDigits.Pisot.Transfer.continuous_averagedCubeBlockEntropy A J hJ r).div_const _
  have hc := hνE.continuousAt_comp hG.continuousAt
  have hb : IsBoundedUnder (· ≥ ·) (atTop ⊓ 𝓟 LambertDigits.Pisot.Transfer.natScales)
      (G ∘ LambertDigits.Pisot.Transfer.dyadicOrbitLaw (LambertDigits.Pisot.Transfer.matrixOrbit A x)) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall (fun Y =>
      div_nonneg (integral_nonneg (fun θ =>
        LambertDigits.Pisot.Transfer.cubeBlockEntropy_nonneg A J hJ _ θ r)) (Nat.cast_nonneg r)))
  have heq : (fun Y : ℝ => F.H (LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) r Y / (r : ℝ))
      =ᶠ[atTop ⊓ 𝓟 LambertDigits.Pisot.Transfer.natScales]
      G ∘ LambertDigits.Pisot.Transfer.dyadicOrbitLaw (LambertDigits.Pisot.Transfer.matrixOrbit A x) := by
    filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono inf_le_left] with Y hY
    dsimp [G, LambertDigits.Foundations.Entropy.FrameworkData.H, Function.comp_def]
    rw [ha]
    exact congrArg (fun t : ℝ => t / (r : ℝ))
      (LambertDigits.Pisot.Transfer.averagedCubeBlockEntropy_dyadicOrbitLaw A J hJ x r hY).symm
  have hl := hfull r hr
  rw [hh] at hl
  exact hl.trans ((Filter.liminf_congr heq).trans_le (hc.liminf_le hb))

/-- The deficit form implies the stated contract. -/
theorem mme_flat_of_with_deficit (h : mmeFlatWithDeficit) : mmeFlat := by
  intro q A β hA J hJ ν hν hfull
  apply h q A β hA J hJ ν hν
  refine ⟨0, ?_⟩
  intro r hr
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hh := (le_div_iff₀ hrpos).mp (hfull r hr)
  simpa only [sub_zero, mul_comm] using hh

end LambertDigits.Entropy
