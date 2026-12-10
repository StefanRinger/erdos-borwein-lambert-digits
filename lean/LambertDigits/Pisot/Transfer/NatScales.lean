import LambertDigits.Pisot.Transfer.TorusEntropyConclusion

/-! # A proved natural-scale adapter for the existing measurable frame -/

noncomputable section
open Finset Filter MeasureTheory
open scoped Topology

namespace LambertDigits.Pisot.Transfer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def natScales : Set ℝ := Set.range (fun n : ℕ => (n : ℝ))

theorem natScales_filter_eq :
    (atTop ⊓ 𝓟 natScales : Filter ℝ) = Filter.map (fun n : ℕ => (n : ℝ)) atTop := by
  have h := Filter.map_comap (atTop : Filter ℝ) (fun n : ℕ => (n : ℝ))
  rw [Nat.comap_cast_atTop] at h
  exact h.symm

theorem eventually_natScales_iff (p : ℝ → Prop) :
    (∀ᶠ Y in atTop ⊓ 𝓟 natScales, p Y) ↔ ∀ᶠ n : ℕ in atTop, p (n : ℝ) := by
  rw [natScales_filter_eq]
  rfl

theorem tendsto_natScales_iff {α : Type*} {l : Filter α} {f : ℝ → α} :
    Tendsto f (atTop ⊓ 𝓟 natScales) l ↔
      Tendsto (fun n : ℕ => f (n : ℝ)) atTop l := by
  rw [natScales_filter_eq]
  exact tendsto_map'_iff

instance natScales_filter_neBot : (atTop ⊓ 𝓟 natScales : Filter ℝ).NeBot := by
  rw [natScales_filter_eq]
  infer_instance

theorem tendsto_natCast_natScales :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop (atTop ⊓ 𝓟 natScales) := by
  apply tendsto_inf.2
  exact ⟨tendsto_natCast_atTop_atTop,
    tendsto_principal.2 (Eventually.of_forall (fun n => ⟨n,rfl⟩))⟩

theorem complexFiniteMean_norm_le (a : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ n, ‖a n‖ ≤ M) (s : Finset ℕ) :
    ‖complexFiniteMean s a‖ ≤ M := by
  by_cases hs : s.Nonempty
  · have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    rw [complexFiniteMean, norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ hc).mpr
    calc
      ‖∑ n ∈ s, a n‖ ≤ ∑ n ∈ s, ‖a n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ s, M := sum_le_sum (fun n _ => ha n)
      _ = M * s.card := by simp [mul_comm]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs, complexFiniteMean, hM]

theorem complexFiniteMean_Ioc_succ {a : ℕ → ℂ} {n : ℕ} (hn : 0 < n) :
    complexFiniteMean (Ioc n (2*n+1)) a - complexFiniteMean (Ioc n (2*n)) a =
      (a (2*n+1) - complexFiniteMean (Ioc n (2*n)) a) / ((n : ℂ)+1) := by
  have hnn : n ≤ 2*n := by omega
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1 : (n : ℂ)+1 ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have hc : (Ioc n (2*n)).card = n := by simp; omega
  have hc1 : (Ioc n (2*n+1)).card = n+1 := by simp; omega
  simp only [complexFiniteMean, hc, hc1, sum_Ioc_succ_top hnn, Nat.cast_add,
    Nat.cast_one]
  field_simp
  <;> ring

theorem dyadic_floor_mean_difference_tendsto (a : ℕ → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (ha : ∀ n, ‖a n‖ ≤ M) :
    Tendsto (fun Y : ℝ => complexFiniteMean (LambertDigits.Foundations.Entropy.positions Y) a -
      complexFiniteMean (LambertDigits.Foundations.Entropy.positions (⌊Y⌋₊ : ℝ)) a) atTop (𝓝 0) := by
  have hn : Tendsto (fun Y : ℝ => (⌊Y⌋₊ : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop)
  have hlim : Tendsto (fun Y : ℝ => 2*M / ((⌊Y⌋₊ : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  let n : ℕ := ⌊Y⌋₊
  have hnpos : 0 < n := by
    have : 1 ≤ n := Nat.le_floor (by simpa only [Nat.cast_one] using hY)
    omega
  have hlo : 2*n ≤ ⌊2*Y⌋₊ := by
    apply Nat.le_floor
    have hnY := Nat.floor_le (by linarith : 0 ≤ Y)
    dsimp [n]
    push_cast
    linarith
  have hhi : ⌊2*Y⌋₊ < 2*n+2 := by
    apply (Nat.floor_lt (by linarith : 0 ≤ 2*Y)).mpr
    have hnY := Nat.lt_floor_add_one Y
    dsimp [n]
    push_cast
    linarith
  have hnat : LambertDigits.Foundations.Entropy.positions (n : ℝ) = Ioc n (2*n) := by
    change Ioc ⌊(n : ℝ)⌋₊ ⌊2*(n : ℝ)⌋₊ = _
    rw [show 2*(n : ℝ) = ((2*n : ℕ) : ℝ) by norm_cast]
    simp only [Nat.floor_natCast]
  change ‖complexFiniteMean (Ioc n ⌊2*Y⌋₊) a -
    complexFiniteMean (LambertDigits.Foundations.Entropy.positions (n : ℝ)) a‖ ≤ _
  rw [hnat]
  have hh : ⌊2*Y⌋₊ = 2*n ∨ ⌊2*Y⌋₊ = 2*n+1 := by omega
  rcases hh with hh | hh
  · rw [hh, sub_self, norm_zero]
    positivity
  · rw [hh, complexFiniteMean_Ioc_succ hnpos, norm_div]
    have hnorm : ‖((n : ℂ)+1)‖ = (n : ℝ)+1 := by
      rw [show ((n : ℂ)+1) = ((n+1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    rw [hnorm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (norm_sub_le _ _).trans (by
      linarith [ha (2*n+1), complexFiniteMean_norm_le a hM ha (Ioc n (2*n))])

theorem haarGeneric_of_nat_dyadicOrbitLaw_tendsto {q : ℕ}
    (x : ℕ → UnitAddTorus (Fin q))
    (h : Tendsto (fun n : ℕ => dyadicOrbitLaw x (n : ℝ)) atTop (𝓝 (haarLaw q))) :
    LambertDigits.Pisot.Geometry.HaarGeneric x := by
  apply haarGeneric_of_dyadic_tests x
  intro F
  have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h
    (BoundedContinuousFunction.mkOfCompact F)
  have hnat : Tendsto (fun n : ℕ =>
      complexFiniteMean (LambertDigits.Foundations.Entropy.positions (n : ℝ)) (fun k => F (x k))) atTop
      (𝓝 (∫ z, F z ∂LambertDigits.Averages.jointTorusHaar (Fin q))) := by
    apply hf.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [dyadicOrbitLaw_coe x (by exact_mod_cast hn), finiteOrbitMeasure_integral]
    rfl
  have hd := dyadic_floor_mean_difference_tendsto (fun n => F (x n)) (norm_nonneg F)
    (fun n => F.norm_coe_le_norm (x n))
  have hh := hd.add (hnat.comp tendsto_nat_floor_atTop)
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using hh

def HasCubeFrameOnNat {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (β : ℝ) (x : UnitAddTorus (Fin q)) : Prop :=
  ∃ (J : ℕ) (hJ : 0 < J), admissibleGrid A J ∧
    ∃ F : LambertDigits.Foundations.Entropy.FrameworkData (LambertDigits.Pisot.Geometry.CubeTheta q J),
      F.a = LambertDigits.Pisot.Geometry.cubeFrameSymbols A J hJ x ∧
      F.alphabet = LambertDigits.Pisot.Geometry.cubeFrameAlphabet A J hJ ∧
      F.h = Real.logb 2 β ∧
      F.MeasurableAssumptions (LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) natScales

theorem haarGeneric_of_cubeFrameOnNat (hStandard : standardTorusMaximalEntropy)
    {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) {x : UnitAddTorus (Fin q)}
    (hframe : HasCubeFrameOnNat A β x) : LambertDigits.Pisot.Geometry.HaarGeneric (matrixOrbit A x) := by
  obtain ⟨J,hJ,_hgrid,F,ha,_hAl,hh,hF⟩ := hframe
  letI := LambertDigits.Pisot.Geometry.cubeThetaMeasure_isProbabilityMeasure q hJ
  letI : (atTop ⊓ 𝓟 natScales).NeBot := hF.unbounded
  have hfull := LambertDigits.Foundations.Entropy.prop_frame_measurable (LambertDigits.Pisot.Geometry.CubeTheta q J)
    (LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) F natScales hF
  apply haarGeneric_of_nat_dyadicOrbitLaw_tendsto (matrixOrbit A x)
  apply tendsto_nhds_of_unique_mapClusterPt
  intro ν hν
  have hνE : MapClusterPt ν (atTop ⊓ 𝓟 natScales)
      (dyadicOrbitLaw (matrixOrbit A x)) :=
    MapClusterPt.of_comp tendsto_natCast_natScales hν
  have hνR : MapClusterPt ν atTop (dyadicOrbitLaw (matrixOrbit A x)) :=
    MapClusterPt.of_comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop) hν
  have hinv := torus_cluster_law_invariant A x hνR
  obtain ⟨κ,hκ,hHaar,hrate⟩ := hStandard q A β hA ν hinv
  apply hHaar
  apply invariant_cube_entropy_bound_eq A J hJ ν hinv _ hκ (hrate J hJ)
  intro r hr
  let G : ProbabilityMeasure (UnitAddTorus (Fin q)) → ℝ :=
    fun ρ => averagedCubeBlockEntropy A J hJ ρ r / (r : ℝ)
  have hG : Continuous G := (continuous_averagedCubeBlockEntropy A J hJ r).div_const _
  have hc := hνE.continuousAt_comp hG.continuousAt
  have hb : IsBoundedUnder (· ≥ ·) (atTop ⊓ 𝓟 natScales)
      (G ∘ dyadicOrbitLaw (matrixOrbit A x)) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall (fun Y =>
      div_nonneg (integral_nonneg (fun θ => cubeBlockEntropy_nonneg A J hJ _ θ r))
        (Nat.cast_nonneg r)))
  have heq : (fun Y : ℝ => F.H (LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) r Y / (r : ℝ)) =ᶠ[atTop ⊓ 𝓟 natScales]
      G ∘ dyadicOrbitLaw (matrixOrbit A x) := by
    filter_upwards [(eventually_ge_atTop (1 : ℝ)).filter_mono inf_le_left] with Y hY
    dsimp [G, LambertDigits.Foundations.Entropy.FrameworkData.H, Function.comp_def]
    rw [ha]
    exact congrArg (fun t : ℝ => t / (r : ℝ))
      (averagedCubeBlockEntropy_dyadicOrbitLaw A J hJ x r hY).symm
  have hl := hfull r hr
  rw [hh] at hl
  exact hl.trans ((Filter.liminf_congr heq).trans_le (hc.liminf_le hb))

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.dyadic_floor_mean_difference_tendsto
#print axioms LambertDigits.Pisot.Transfer.haarGeneric_of_cubeFrameOnNat
