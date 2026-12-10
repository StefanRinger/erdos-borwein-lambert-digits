import LambertDigits.Pisot.Parry.Decomposition
import LambertDigits.Pisot.Parry.CesaroWindow
import LambertDigits.Pisot.Parry.GreedyTests
import LambertDigits.Pisot.Parry.ParryFourier

/-!
# Actual greedy normality implies Haar genericity of consecutive powers

For each nonzero integer torus frequency, the existing power pairing is
nonzero. A long but fixed shift replaces the power orbit by a continuous
phase of the genuine greedy orbit, with exponentially small error. Greedy
word genericity supplies the fixed-frequency mean and the elementary Parry
Fourier estimate makes its limit small. No entropy statement is used.
-/

noncomputable section
open Filter Finset MeasureTheory Set
open scoped Topology

namespace LambertDigits.Pisot.Parry

theorem haarGeneric_of_greedyGeneric_unit {β x : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β)
    (hx : x ∈ Ico (0 : ℝ) 1) (hg : LambertDigits.Pisot.Geometry.GreedyGeneric β x) :
    LambertDigits.Pisot.Geometry.HaarGeneric
      (LambertDigits.Pisot.Geometry.torusPowerOrbit β x (LambertDigits.Pisot.Geometry.pisotDegree β)) := by
  apply (LambertDigits.Pisot.Geometry.haarGeneric_iff_fourier _).2
  intro a ha
  let γ : ℝ := LambertDigits.Pisot.Geometry.integerPowerPairing β (LambertDigits.Pisot.Geometry.pisotDegree β) a
  have hγ : γ ≠ 0 := by
    intro hz
    exact ha ((LambertDigits.Pisot.Geometry.integerPowerPairing_eq_zero_iff hβ.2.1 a).mp hz)
  have hFourier := tendsto_integral_phaseChar_parryMeasure_pow hβ.1 γ hγ
  have hnorm : ∀ n : ℕ,
      ‖UnitAddTorus.mFourier a
        (LambertDigits.Pisot.Geometry.torusPowerOrbit β x (LambertDigits.Pisot.Geometry.pisotDegree β) n)‖ ≤ 1 := by
    intro n
    simpa only [UnitAddTorus.mFourier_norm] using
      (UnitAddTorus.mFourier a).norm_coe_le_norm
        (LambertDigits.Pisot.Geometry.torusPowerOrbit β x (LambertDigits.Pisot.Geometry.pisotDegree β) n)
  apply tendsto_cesaro_zero_of_shifted_tests _ hnorm
  intro ε hε
  obtain ⟨A, hA, htest⟩ := LambertDigits.Pisot.Geometry.exists_torusTest_distance_bound
    (UnitAddTorus.mFourier a) (show 0 < ε / 2 by positivity)
  obtain ⟨C, hC, ρ, hρ, hρ₁, hwindow⟩ := exists_greedyPower_window_approx hβ
  have hdecay : Tendsto (fun L : ℕ => A * (C * ρ ^ L)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := A)).mul
      ((tendsto_const_nhds (x := C)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ₁))
  have herr := (tendsto_order.mp hdecay).2 (ε / 2) (by positivity)
  have hint := Metric.tendsto_nhds.mp hFourier ε hε
  obtain ⟨L, hLerr, hLint⟩ := (herr.and hint).exists
  let ξ : ℝ := β ^ L * γ
  let b : ℕ → ℂ := fun n => LambertDigits.Digits.Laws.phaseChar (ξ * ((LambertDigits.Pisot.Geometry.betaMap β)^[n] x))
  let z : ℂ := ∫ y, LambertDigits.Digits.Laws.phaseChar (ξ * y) ∂LambertDigits.Pisot.Geometry.parryMeasure β
  refine ⟨L, b, z, ?_, ?_, ?_⟩
  · simpa only [z, ξ, dist_zero_right] using hLint
  · exact tendsto_phaseChar_betaMap_of_greedyGeneric hβ.1 hx hg ξ
  · intro n
    have hb : UnitAddTorus.mFourier a
        (LambertDigits.Pisot.Geometry.torusPowerOrbit β ((LambertDigits.Pisot.Geometry.betaMap β)^[n] x)
          (LambertDigits.Pisot.Geometry.pisotDegree β) L) = b n := by
      rw [LambertDigits.Pisot.Geometry.mFourier_powerOrbit_eq_phase]
      dsimp only [b, ξ, γ]
      congr 1
      ring
    rw [← hb]
    have hdist : dist
        (LambertDigits.Pisot.Geometry.torusPowerOrbit β x (LambertDigits.Pisot.Geometry.pisotDegree β) (n + L))
        (LambertDigits.Pisot.Geometry.torusPowerOrbit β ((LambertDigits.Pisot.Geometry.betaMap β)^[n] x)
          (LambertDigits.Pisot.Geometry.pisotDegree β) L) ≤ C * ρ ^ L := by
      simpa only [Nat.add_sub_cancel] using
        hwindow x ⟨hx.1, hx.2.le⟩ (n + L) L (by omega)
    calc
      _ ≤ ε / 2 + A * dist
          (LambertDigits.Pisot.Geometry.torusPowerOrbit β x (LambertDigits.Pisot.Geometry.pisotDegree β) (n + L))
          (LambertDigits.Pisot.Geometry.torusPowerOrbit β ((LambertDigits.Pisot.Geometry.betaMap β)^[n] x)
            (LambertDigits.Pisot.Geometry.pisotDegree β) L) := htest _ _
      _ ≤ ε / 2 + A * (C * ρ ^ L) :=
        by linarith [mul_le_mul_of_nonneg_left hdist hA.le]
      _ ≤ ε := by linarith

/-- The original full-expansion normality convention gives the original torus
    orbit for every real input, through the already proved radix/sign adapter. -/
theorem haarGeneric_of_isBetaNormal {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (t : ℝ)
    (ht : LambertDigits.Pisot.Geometry.IsBetaNormal β t) :
    LambertDigits.Pisot.Geometry.HaarGeneric
      (LambertDigits.Pisot.Geometry.torusPowerOrbit β t (LambertDigits.Pisot.Geometry.pisotDegree β)) := by
  apply (haarGeneric_normalizedValue_iff hβ.1 t (LambertDigits.Pisot.Geometry.pisotDegree β)).mp
  exact haarGeneric_of_greedyGeneric_unit hβ
    (LambertDigits.Pisot.Geometry.normalizedValue_mem_Ico hβ.1 t) ht.2

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.haarGeneric_of_greedyGeneric_unit
#print axioms LambertDigits.Pisot.Parry.haarGeneric_of_isBetaNormal
