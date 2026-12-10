import LambertDigits.Additive.NonlinearComplexCoupling

/-! # Conditional genuine nonlinear window restoration -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses LambertDigits.Poisson.Hits
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

private theorem sourceClassMeanMul {N : ℝ} {Q a : ℕ} (C : ℝ) (f : ℕ→ℝ) :
    classesMean N Q a (fun n => C*f n)=C*classesMean N Q a f := by
  unfold classesMean
  rw [←mul_sum]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual conditional joint-window error pays exactly one coupling
error and the original source-averaged deletion and exterior-cell costs. -/
theorem nonlinearClassWindowRestoration (transform : ℕ→ℕ)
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
    (hcover : ∀d∈ds,∀j∈Icc 1 L,sourceShift d a.val j∈T)
    (R : ℕ) (hR : 0<R) (hV : 0<(windowFamily ds x₀ ell R).card)
    (theta : Fin R→ℝ) :
    (∑v∈windowFamily ds x₀ ell R,
      ‖meanC K.law (fun nz => windowVectorTest theta (fun j =>
        ReadField.hits (nonlinearModelPath transform cap upper ds T x₀ ell L Q a.val read nz) (v j)))-
        meanFinC (probe N Q a) (fun n => windowVectorTest theta (fun j =>
          nonlinearFullCount (fun m => transform (omega m)) ds x₀ ell n (v j)))‖)/
      (windowFamily ds x₀ ell R).card≤
      2*(classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0)+4/ξ^4)+
      (2*R/(windowFamily ds x₀ ell R).card)*
        ((∑t∈T,if read t then (0 : ℝ) else (shiftIncidences ds L a.val t).card)+
          classesMean N Q a.val (fun n =>
            ((nonlinearExteriorCells (fun m => transform (omega m)) ds x₀ ell L n).card : ℝ))) := by
  let V := windowFamily ds x₀ ell R
  let w := fun m => transform (omega m)
  let F : (Fin R→Fin (ds.card*(ell-x₀)))→ℂ := fun v => meanC K.law (fun nz => windowVectorTest theta (fun j =>
    ReadField.hits (nonlinearModelPath transform cap upper ds T x₀ ell L Q a.val read nz) (v j)))
  let G : ℕ→(Fin R→Fin (ds.card*(ell-x₀)))→ℂ := fun n v => windowVectorTest theta (fun j =>
    ReadField.hits (nonlinearSourcePath w ds T x₀ ell L a.val n read) (v j))
  let H : ℕ→(Fin R→Fin (ds.card*(ell-x₀)))→ℂ := fun n v => windowVectorTest theta (fun j => nonlinearFullCount w ds x₀ ell n (v j))
  let D : ℝ := ∑t∈T,if read t then (0 : ℝ) else (shiftIncidences ds L a.val t).card
  let B : ℝ := 2*(classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0)+4/ξ^4)
  have hD : 0≤D := sum_nonneg fun t _ => by split_ifs <;> positivity
  have hpoint (v : Fin R→Fin (ds.card*(ell-x₀))) :
      ‖F v-meanFinC (probe N Q a) (fun n => H n v)‖≤B+
        classesMean N Q a.val (fun n => ‖G n v-H n v‖) := by
    have hcoupling := nonlinearComplexTestCoupling transform cap Q cutoff upper ds T primes hC
      x₀ ell L hQ a read K E hpos hdQ honly hupper hwindow hgood
      (fun path => windowVectorTest theta (fun j => ReadField.hits path (v j)))
      (fun path => (norm_window_vector_test _ _).le)
    have hdiff := complexSourceMeanDifferenceLe (N := N) a (fun n => G n v) (fun n => H n v)
    exact (norm_sub_le_norm_sub_add_norm_sub (F v)
      (meanFinC (probe N Q a) (fun n => G n v))
      (meanFinC (probe N Q a) (fun n => H n v))).trans (add_le_add hcoupling hdiff)
  have hVne : (V.card : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  have hs : (∑v∈V,‖F v-meanFinC (probe N Q a) (fun n => H n v)‖)/V.card≤
      B+classesMean N Q a.val (fun n => (∑v∈V,‖G n v-H n v‖)/V.card) := by
    have hh := div_le_div_of_nonneg_right (sum_le_sum fun v (_ : v∈V) => hpoint v)
      (Nat.cast_nonneg V.card)
    simpa only [sum_add_distrib,add_div,sum_const,nsmul_eq_mul,
      mul_div_cancel_left₀ _ hVne,sourceWindowAverageCommute] using hh
  have hrest := sourceClassMeanMono (N := N) (Q := Q) (a := a.val) (fun n => nonlinearSourceWindowRestoration w ds T
    x₀ ell L a.val n read hpos hcover R hR (windowVectorTest theta)
    (fun v => (norm_window_vector_test _ _).le))
  have he : classesMean N Q a.val (fun n =>
      2*R*(D+((nonlinearExteriorCells w ds x₀ ell L n).card : ℝ))/V.card)=
      (2*R/V.card)*(D+classesMean N Q a.val (fun n =>
        ((nonlinearExteriorCells w ds x₀ ell L n).card : ℝ))) := by
    calc
      _ = classesMean N Q a.val (fun n => (2*R/V.card)*
          (D+((nonlinearExteriorCells w ds x₀ ell L n).card : ℝ))) := by
        apply congrArg (classesMean N Q a.val)
        funext n
        ring
      _ = _ := by
        rw [sourceClassMeanMul,sourceClassMeanAdd,coloredSourceClassMeanConst K D hD]
  exact hs.trans (add_le_add le_rfl (hrest.trans_eq he))

end LambertDigits.Additive
#print axioms LambertDigits.Additive.nonlinearClassWindowRestoration
