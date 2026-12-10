import LambertDigits.Normality.Divergence.Converse.MatrixFourierPeriods

/-! General matrix time classes, using the existing
finite translation and complete-prefix identities. -/
noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical Topology
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:normal-transfers (Lemma A.3), Fourier averages on every
actual time class of an arbitrary integral Pisot matrix orbit. -/
theorem matrixOrbitProgressionFourier {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) {x : UnitAddTorus (Fin q)}
    (hHaar : HaarGeneric (matrixOrbit A x))
    (a : Fin q → ℤ) (ha : a ≠ 0)
    {h : ℕ} (hh : 0 < h) (r : ℕ) :
    Tendsto (fun N : ℕ => LambertDigits.Averages.jointTorusCesaro
      (fun n => matrixOrbit A x (h * n + r))
      (UnitAddTorus.mFourier a) N) atTop (𝓝 0) := by
  let w (n : ℕ) : ℂ := if n % h = 0 then 1 else 0
  have hw : ∀ n, ‖w n‖ ≤ 1 := by
    intro n
    dsimp [w]
    split_ifs <;> simp
  have hp : ∀ n j, w (n + h * j) = w n := by
    intro n j
    simp [w, Nat.add_mod]
  have hmul : Tendsto (fun N : ℕ => h * N) atTop atTop := by
    apply tendsto_atTop.2
    intro K
    filter_upwards [eventually_ge_atTop K] with N hN
    exact hN.trans (by nlinarith : N ≤ h * N)
  have ht := (LambertDigits.Normality.Divergence.Converse.tendsto_matrixOrbit_periodic_weighted_mFourier_zero
    hA hHaar a ha hh r w hw hp).comp hmul
  have ht' : Tendsto (fun N : ℕ =>
      (h : ℂ) * ((∑ n ∈ Finset.range (h * N), w n * UnitAddTorus.mFourier a
        (matrixOrbit A x (n + r))) / (h * N : ℕ)))
        atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using ht.const_mul (h : ℂ)
  have heq (N : ℕ) :
      (h : ℂ) * ((∑ n ∈ Finset.range (h * N), w n * UnitAddTorus.mFourier a
        (matrixOrbit A x (n + r))) / (h * N : ℕ)) =
      LambertDigits.Averages.jointTorusCesaro
        (fun n => matrixOrbit A x (h * n + r))
        (UnitAddTorus.mFourier a) N := by
    simp only [w, ite_mul, one_mul, zero_mul, LambertDigits.Averages.jointTorusCesaro]
    rw [sum_range_period_indicator hh, Nat.cast_mul]
    by_cases hN : N = 0
    · subst N
      simp
    · have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      field_simp [hhC]
  simpa only [heq] using ht'

/-- Paper: lem:normal-transfers (Lemma A.3), every positive-step time class
of an arbitrary actual integral Pisot matrix orbit is Haar-generic. -/
theorem matrixOrbitProgression {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) {x : UnitAddTorus (Fin q)}
    (hHaar : HaarGeneric (matrixOrbit A x))
    {h : ℕ} (hh : 0 < h) (r : ℕ) :
    HaarGeneric (fun n => matrixOrbit A x (h * n + r)) := by
  apply (haarGeneric_iff_fourier _).mpr
  intro a ha
  exact matrixOrbitProgressionFourier hA hHaar a ha hh r

end LambertDigits.Foundations.Analytic
#print axioms LambertDigits.Foundations.Analytic.matrixOrbitProgressionFourier
#print axioms LambertDigits.Foundations.Analytic.matrixOrbitProgression
