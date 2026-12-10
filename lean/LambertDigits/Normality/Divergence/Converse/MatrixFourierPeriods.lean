import LambertDigits.Entropy.Fourier
import LambertDigits.Foundations.Canonical.Pisot_Geometry.ApproximationAssembly

/-! Periodic Fourier weights for every irreducible integral Pisot matrix. -/
noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Topology Matrix ComplexConjugate
namespace LambertDigits.Normality.Divergence.Converse

/-- Paper: transfer:periodic-approximation (Lemma A.10), the exact frequency action of a matrix-orbit time shift. -/
theorem mFourier_matrixOrbit_shift {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (x : UnitAddTorus (Fin q)) (a : Fin q → ℤ) (n k : ℕ) :
    UnitAddTorus.mFourier a (matrixOrbit A x (n+k)) =
      UnitAddTorus.mFourier (LambertDigits.Entropy.fourierFrequency A a k) (matrixOrbit A x n) := by
  change UnitAddTorus.mFourier a ((integerTorusEndomorphism A)^[n+k] x) = _
  rw [Nat.add_comm n k,Function.iterate_add_apply,
    LambertDigits.Entropy.mFourier_iterate_integerTorusEndomorphism]
  rfl

/-- Paper: transfer:periodic-approximation (Lemma A.10), distinct translations of a nonzero character are orthogonal on a Haar-generic matrix orbit. -/
theorem tendsto_matrixOrbit_translation_correlation {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    {x : UnitAddTorus (Fin q)} (hHaar : HaarGeneric (matrixOrbit A x))
    (a : Fin q → ℤ) (ha : a ≠ 0) (r s : ℕ) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ range N, UnitAddTorus.mFourier a (matrixOrbit A x (n+r)) *
        conj (UnitAddTorus.mFourier a (matrixOrbit A x (n+s)))) / (N : ℂ))
      atTop (𝓝 (if r=s then 1 else 0)) := by
  let frequency := LambertDigits.Entropy.fourierFrequency A a
  have hinj : Function.Injective frequency := LambertDigits.Entropy.fourierFrequency_injective hA a ha
  have hfreq : frequency r-frequency s=0 ↔ r=s := sub_eq_zero.trans hinj.eq_iff
  have heq (n : ℕ) :
      UnitAddTorus.mFourier a (matrixOrbit A x (n+r)) *
        conj (UnitAddTorus.mFourier a (matrixOrbit A x (n+s))) =
      UnitAddTorus.mFourier (frequency r-frequency s) (matrixOrbit A x n) := by
    rw [mFourier_matrixOrbit_shift,mFourier_matrixOrbit_shift]
    rw [sub_eq_add_neg,UnitAddTorus.mFourier_add,UnitAddTorus.mFourier_neg]
  have ht := hHaar (UnitAddTorus.mFourier (frequency r-frequency s))
  rw [LambertDigits.Averages.jointTorusHaar_integral_mFourier] at ht
  simp only [hfreq] at ht
  simpa only [LambertDigits.Averages.jointTorusCesaro,← heq] using ht

/-- Paper: transfer:periodic-approximation (Lemma A.10), every bounded periodic numerical weight has zero correlation with a nonzero matrix-orbit character. -/
theorem tendsto_matrixOrbit_periodic_weighted_mFourier_zero {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    {x : UnitAddTorus (Fin q)} (hHaar : HaarGeneric (matrixOrbit A x))
    (a : Fin q → ℤ) (ha : a ≠ 0) {h : ℕ} (hh : 0 < h)
    (r : ℕ) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1)
    (hperiod : ∀ n j, w (n+h*j)=w n) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ range N, w n * UnitAddTorus.mFourier a (matrixOrbit A x (n+r))) / (N : ℂ))
      atTop (𝓝 0) := by
  refine LambertDigits.Averages.tendsto_periodic_weighted_mean_zero
    (fun n => UnitAddTorus.mFourier a (matrixOrbit A x (n+r))) w ?_ hw h hperiod ?_
  · intro n
    exact (LambertDigits.Entropy.mFourier_apply_norm a _).le
  · intro j k
    have hiff : h*j+r=h*k+r ↔ j=k := by
      constructor
      · intro he
        exact mul_left_cancel₀ hh.ne' (Nat.add_right_cancel he)
      · intro he
        rw [he]
    simpa only [Nat.add_assoc,hiff] using
      tendsto_matrixOrbit_translation_correlation hA hHaar a ha (h*j+r) (h*k+r)

#print axioms mFourier_matrixOrbit_shift
#print axioms tendsto_matrixOrbit_translation_correlation
#print axioms tendsto_matrixOrbit_periodic_weighted_mFourier_zero
end LambertDigits.Normality.Divergence.Converse
