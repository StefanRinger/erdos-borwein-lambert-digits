import LambertDigits.Normality.Divergence.Converse.MatrixFourierPeriods

/-! Periodic approximation, reversible Haar transport and the obstruction,
    for arbitrary integral Pisot matrices rather than companion matrices only. -/
noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Topology
namespace LambertDigits.Normality.Divergence.Converse

/-- Paper: transfer:periodic-approximation (Lemma A.10), adding a fixed periodic torus sequence preserves a Haar-generic matrix orbit. -/
theorem haarGeneric_matrixOrbit_add_periodic {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    {x : UnitAddTorus (Fin q)} (hHaar : HaarGeneric (matrixOrbit A x))
    {h : ℕ} (hh : 0 < h) (p : ℕ → UnitAddTorus (Fin q))
    (hp : Function.Periodic p h) :
    HaarGeneric (fun n => matrixOrbit A x n+p n) := by
  apply (haarGeneric_iff_fourier _).mpr
  intro a ha
  let w : ℕ → ℂ := fun n => UnitAddTorus.mFourier a (p n)
  have hw : ∀ n, ‖w n‖ ≤ 1 := fun n => (LambertDigits.Entropy.mFourier_apply_norm a _).le
  have hwperiod : ∀ n j, w (n+h*j)=w n := by
    intro n j
    have hpj : p (n+h*j)=p n := by
      simpa only [Nat.cast_id,Nat.mul_comm] using hp.nat_mul j n
    exact congrArg (UnitAddTorus.mFourier a) hpj
  have ht := tendsto_matrixOrbit_periodic_weighted_mFourier_zero
    hA hHaar a ha hh 0 w hw hwperiod
  simpa only [LambertDigits.Averages.jointTorusCesaro,mFourier_point_add,
    Nat.add_zero,w,mul_comm] using ht

/-- Paper: transfer:periodic-approximation (Lemma A.10), the forward Haar transport under an actual mean-periodic perturbation. -/
theorem haarGeneric_matrixOrbit_add_meanPeriodic {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    {x : UnitAddTorus (Fin q)} (hHaar : HaarGeneric (matrixOrbit A x))
    (e : ℕ → UnitAddTorus (Fin q)) (he : MeanPeriodicApproximation e) :
    HaarGeneric (fun n => matrixOrbit A x n+e n) := by
  apply haarGeneric_of_mean_approximation
  intro ε hε
  obtain ⟨h,hh,p,hp,hnear⟩ := he ε hε
  refine ⟨fun n => matrixOrbit A x n+p n,
    haarGeneric_matrixOrbit_add_periodic hA hHaar hh p hp,?_⟩
  simpa only [torusMeanDistance_add_left] using hnear

/-- Paper: transfer:periodic-approximation (Lemma A.10), an actual matrix orbit with mean-periodic approximants cannot be Haar generic in positive dimension. -/
theorem not_haarGeneric_matrixOrbit_of_meanPeriodic {q : ℕ} (hq : 0 < q)
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    {x : UnitAddTorus (Fin q)} (he : MeanPeriodicApproximation (matrixOrbit A x)) :
    ¬ HaarGeneric (matrixOrbit A x) := by
  intro hHaar
  have hcancel := haarGeneric_matrixOrbit_add_meanPeriodic hA hHaar
    (fun n => -matrixOrbit A x n) he.neg
  have hzero : (fun n => matrixOrbit A x n + -matrixOrbit A x n) =
      torusPowerOrbit 2 0 q := by
    funext n i
    simp [torusPowerOrbit]
  rw [hzero] at hcancel
  exact not_haarGeneric_zero_powerOrbit 2 q hq hcancel

/-- Paper: transfer:periodic-approximation (Lemma A.10), the actual torus matrix orbit is additive in its initial point. -/
theorem matrixOrbit_add {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (x y : UnitAddTorus (Fin q)) (n : ℕ) :
    matrixOrbit A (x+y) n=matrixOrbit A x n+matrixOrbit A y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [matrixOrbit,Function.iterate_succ_apply'] at ih ⊢
      rw [ih,map_add]

/-- Paper: transfer:periodic-approximation (Lemma A.10), addition of a mean-periodic actual matrix orbit preserves Haar genericity in both directions. -/
theorem matrixOrbit_haarGeneric_add_iff {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ} (hA : IsPisotMatrix A β)
    (x y : UnitAddTorus (Fin q)) (he : MeanPeriodicApproximation (matrixOrbit A y)) :
    HaarGeneric (matrixOrbit A (x+y)) ↔ HaarGeneric (matrixOrbit A x) := by
  constructor
  · intro hsum
    have hh := haarGeneric_matrixOrbit_add_meanPeriodic hA hsum
      (fun n => -matrixOrbit A y n) he.neg
    simpa only [matrixOrbit_add,add_neg_cancel_right] using hh
  · intro hx
    have hh := haarGeneric_matrixOrbit_add_meanPeriodic hA hx (matrixOrbit A y) he
    change HaarGeneric (fun n => matrixOrbit A (x+y) n)
    simpa only [matrixOrbit_add] using hh

#print axioms haarGeneric_matrixOrbit_add_periodic
#print axioms haarGeneric_matrixOrbit_add_meanPeriodic
#print axioms not_haarGeneric_matrixOrbit_of_meanPeriodic
#print axioms matrixOrbit_add
#print axioms matrixOrbit_haarGeneric_add_iff
end LambertDigits.Normality.Divergence.Converse
