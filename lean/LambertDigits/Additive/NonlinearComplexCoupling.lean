import LambertDigits.Additive.ColoredComplexSource
import LambertDigits.Additive.NonlinearSourceWindowGeometry
import LambertDigits.Additive.NonlinearFieldLaw

/-! # Genuine nonlinear coupling transfer for arbitrary bounded complex tests -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses LambertDigits.Poisson.Hits
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
every bounded complex nonlinear path test transfers to the true masked
arithmetic source, paying the one original full-vector mismatch only once. -/
theorem nonlinearComplexTestCoupling (transform : ℕ→ℕ)
    (cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀p∈primes,omega p≤1) (x₀ ell L : ℕ) (hQ : 0<Q)
    (a : Fin Q) (read : ℕ→Prop) {N ξ : ℝ}
    (K : ColorModelCoupling N ξ Q T primes (valueColor omega 1 primes hC) a)
    (E : ℕ→Prop) (hpos : ∀d∈ds,0<d) (hdQ : ∀d∈ds,d∣Q)
    (honly : ∀p : ℕ,p.Prime→p∣Q→p≤cutoff)
    (hupper : (cutoff : ℝ)≤upper)
    (hwindow : ∀p : ℕ,p∈primes↔p.Prime ∧ cutoff<p ∧ (p : ℝ)≤upper)
    (hgood : ∀n : ℕ,Nat.ModEq Q n a.val→¬E n→∀t : Offset T,read t.val→
      coloredArithmeticGood omega 1 cap Q cutoff upper n t.val)
    (test : (Fin T.card→Finset (Fin (ds.card*(ell-x₀))))→ℂ)
    (htest : ∀x,‖test x‖≤1) :
    ‖meanC K.law (fun nz => test (nonlinearModelPath transform cap upper ds T x₀ ell L Q a.val read nz))-
      meanFinC (probe N Q a) (fun n => test
        (nonlinearSourcePath (fun m => transform (omega m)) ds T x₀ ell L a.val n read))‖≤
      2*(classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0)+4/ξ^4) := by
  rw [←coloredSourceMeanC K _ 1 (fun n => htest _)]
  have hcoupling := mean_c_global_error K.law
    (fun nz => test (nonlinearModelPath transform cap upper ds T x₀ ell L Q a.val read nz))
    (fun nz => test (nonlinearSourcePath (fun m => transform (omega m)) ds T x₀ ell L a.val nz.1 read))
    (fun nz => E nz.1 ∨ weightedPrimeCounts omega T primes nz.1≠collapseColors 1 T nz.2)
    1 (fun _ => htest _) (fun _ => htest _) (by
      intro nz hnz hbad
      have hna : Nat.ModEq Q nz.1 a.val := (mem_filter.mp (coloredSourceSupport K nz hnz)).2
      exact congrArg test (nonlinearModelPathEqSource transform cap Q cutoff upper ds T primes
        x₀ ell L a.val read nz hQ.ne' hpos hdQ hna honly hupper hwindow
        (hgood nz.1 hna (fun h => hbad (Or.inl h)))
        (not_not.mp (fun h => hbad (Or.inr h)))))
  have herror := (K.law.event_mass_or_le (fun nz => E nz.1)
    (fun nz => weightedPrimeCounts omega T primes nz.1≠collapseColors 1 T nz.2)).trans
      (add_le_add le_rfl (weightedColorCouplingError omega 1 T primes hC K))
  have hE : K.law.eventMass (fun nz => E nz.1)=
      classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0) := by
    rw [DiscreteDistribution.event_mass_eq_mean]
    exact coloredSourceMean K (fun n => if E n then (1 : ℝ) else 0) 1
      (fun n => by split_ifs <;> norm_num) (fun n => by split_ifs <;> norm_num)
  rw [hE] at herror
  simpa only [mul_one] using hcoupling.trans (mul_le_mul_of_nonneg_left herror (by norm_num))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual field's joint characteristic function is exactly the bounded
test mean of its one complete nonlinear model path. -/
theorem nonlinearFieldWindowChar (transform : ℕ→ℕ) (cap : ℕ) (upper : ℝ)
    (ds T primes : Finset ℕ) (hC : ∀p∈primes,omega p≤1)
    (x₀ ell L Q : ℕ) (hQ : 0<Q) {N ξ : ℝ}
    (K : ∀a : Fin Q,ColorModelCoupling N ξ Q T primes (valueColor omega 1 primes hC) a)
    (read : Fin Q→ℕ→Prop) (a : Fin Q) {R : ℕ}
    (v : Fin R→Fin (ds.card*(ell-x₀))) (theta : Fin R→ℝ) :
    (arithToKernel (nonlinearOmegaField transform cap upper ds T primes hC x₀ ell L Q hQ K read)).windowChar a v theta=
      meanC (K a).law (fun nz => windowVectorTest theta
        (fun j => ReadField.hits
          (nonlinearModelPath transform cap upper ds T x₀ ell L Q a.val (read a) nz) (v j))) := by
  rw [kernel_window_char_eq_vector_test]
  change (∑x,((nonlinearOmegaField transform cap upper ds T primes hC x₀ ell L Q hQ K read).P a x : ℂ)*
    windowVectorTest theta (fun j => ReadField.hits x (v j)))=_
  simp_rw [nonlinearFieldActualLaw]
  exact mean_c_image_fintype _ _ _

end LambertDigits.Additive
#print axioms LambertDigits.Additive.nonlinearComplexTestCoupling
#print axioms LambertDigits.Additive.nonlinearFieldWindowChar
