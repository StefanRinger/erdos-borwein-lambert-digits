import LambertDigits.Additive.NonlinearReadingField
import LambertDigits.Additive.NonlinearSourceIdentity
import LambertDigits.Additive.ColoredSourceMeans

/-! # Actual nonlinear model paths under the original complete coupling -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the literal
nonlinear raw model list retains its own actual dependent capped rest. -/
def nonlinearModelTargets (transform : ℕ → ℕ) (cap : ℕ) (upper : ℝ)
    (ds T : Finset ℕ) (x₀ ell L Q a : ℕ) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin 2 → ℕ)) (t : Offset T) : Finset (ℕ×ℕ) :=
  nonlinearRawTargets transform ds x₀ ell L a
    (fun d v => omega (coloredSmallPart Q a v/d)) read t.val
    (collapseColors 1 T nz.2 t+cappedWeightedPrimeRest omega 1 cap upper nz.1 t.val)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
nonlinear model path uses the original cell coding without changing heights. -/
def nonlinearModelPath (transform : ℕ → ℕ) (cap : ℕ) (upper : ℝ)
    (ds T : Finset ℕ) (x₀ ell L Q a : ℕ) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin 2 → ℕ)) (i : Fin T.card) :
    Finset (Fin (ds.card*(ell-x₀))) :=
  encodeList ds x₀ ell
    (nonlinearModelTargets transform cap upper ds T x₀ ell L Q a read nz (coloredOffsetEquiv T i))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
arithmetic source path uses the same original unphased cell coding. -/
def nonlinearSourcePath (w : ℕ → ℕ) (ds T : Finset ℕ) (x₀ ell L a n : ℕ)
    (read : ℕ → Prop) (i : Fin T.card) : Finset (Fin (ds.card*(ell-x₀))) :=
  encodeList ds x₀ ell (nonlinearSourceTargets w ds x₀ ell L a n read (coloredOffsetEquiv T i).val)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), masking an
unread dependent rest does not alter any genuine nonlinear target list. -/
theorem nonlinearListAtCoupling (transform : ℕ → ℕ) (cap : ℕ) (upper : ℝ)
    (ds T : Finset ℕ) (x₀ ell L Q a : ℕ) (read : ℕ → Prop)
    (nz : ℕ × (Offset T × Fin 2 → ℕ)) (i : Fin T.card) :
    nonlinearList transform ds x₀ ell L a
      (fun d v => omega (coloredSmallPart Q a v/d)) read (coloredOffsetEquiv T i).val
      (weightedColorPath 1 T nz.2 i+
        coloredRestPath omega 1 cap upper T (fun t => read t.val) nz.1 i)=
      nonlinearModelPath transform cap upper ds T x₀ ell L Q a read nz i := by
  by_cases ht : read (coloredOffsetEquiv T i).val
  · simp only [nonlinearList,nonlinearModelPath,nonlinearModelTargets,
      weightedColorPath,coloredRestPath,ht,ite_true]
  · simp only [nonlinearList,nonlinearModelPath,nonlinearModelTargets,
      nonlinearRawTargets,rawTargetList,ht,ite_false]

section Field
variable (transform : ℕ → ℕ) (cap : ℕ) (upper : ℝ) (ds T P : Finset ℕ)
    (hC : ∀ p∈P, omega p≤1) (x₀ ell L Q : ℕ) (hQ : 0 < Q) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor omega 1 P hC) a)
    (read : Fin Q → ℕ → Prop)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
actual nonlinear field law is the pushforward of its one complete coupling. -/
theorem nonlinearFieldActualLaw (a : Fin Q)
    (x : Fin T.card → Finset (Fin (ds.card*(ell-x₀)))) :
    (nonlinearOmegaField transform cap upper ds T P hC x₀ ell L Q hQ K read).P a x=
      ((K a).law.image (nonlinearModelPath transform cap upper ds T x₀ ell L Q a.val (read a))).mass x := by
  change (((coloredBudgetData omega 1 cap upper T P hC (K a)
    (fun t => read a t.val)).X).image (fun y i =>
      nonlinearList transform ds x₀ ell L a.val
        (fun d v => omega (coloredSmallPart Q a.val v/d)) (read a)
        (coloredOffsetEquiv T i).val (y i))).mass x = _
  have hX : (coloredBudgetData omega 1 cap upper T P hC (K a) (fun t => read a t.val)).X=
      (K a).law.image (fun nz i => weightedColorPath 1 T nz.2 i+
        coloredRestPath omega 1 cap upper T (fun t => read a t.val) nz.1 i) := by
    apply ext_mass
    exact coloredBudgetActualLaw omega 1 cap upper T P hC (K a) (fun t => read a t.val)
  rw [hX,image_composition]
  apply congrArg (fun f => ((K a).law.image f).mass x)
  funext nz i
  exact nonlinearListAtCoupling transform cap upper ds T x₀ ell L Q a.val (read a) nz i

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every true
nonlinear path statistic is averaged under the original complete coupling. -/
theorem nonlinearFieldExpectation (a : Fin Q)
    (f : (Fin T.card → Finset (Fin (ds.card*(ell-x₀)))) → ℝ) :
    (nonlinearOmegaField transform cap upper ds T P hC x₀ ell L Q hQ K read).expectation a f=
      (K a).law.mean (fun nz => f
        (nonlinearModelPath transform cap upper ds T x₀ ell L Q a.val (read a) nz)) := by
  unfold ReadField.expectation
  simp_rw [nonlinearFieldActualLaw]
  exact mean_image_fintype _ _ _

end Field

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
nonlinear model path agrees exactly with its original source path on the
real arithmetic good event and the one full-vector coupling event. -/
theorem nonlinearModelPathEqSource (transform : ℕ → ℕ)
    (cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (x₀ ell L a : ℕ) (read : ℕ → Prop) (nz : ℕ × (Offset T × Fin 2 → ℕ))
    (hQ : Q ≠ 0) (hpos : ∀ d∈ds, 0 < d) (hdQ : ∀ d∈ds, d∣Q)
    (hna : Nat.ModEq Q nz.1 a)
    (honly : ∀ p : ℕ, p.Prime → p∣Q → p≤cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p∈primes ↔ p.Prime ∧ cutoff<p ∧ (p : ℝ)≤upper)
    (hgood : ∀ t : Offset T, read t.val → coloredArithmeticGood omega 1 cap Q cutoff upper nz.1 t.val)
    (hmodel : weightedPrimeCounts omega T primes nz.1=collapseColors 1 T nz.2) :
    nonlinearModelPath transform cap upper ds T x₀ ell L Q a read nz=
      nonlinearSourcePath (fun n => transform (omega n)) ds T x₀ ell L a nz.1 read := by
  funext i
  unfold nonlinearModelPath nonlinearSourcePath
  apply congrArg (encodeList ds x₀ ell)
  by_cases hr : read (coloredOffsetEquiv T i).val
  · apply nonlinearTargetsEqSource (fun n => transform (omega n)) transform ds hpos
    intro d hd j hj hjL ht
    have hg := hgood (coloredOffsetEquiv T i) hr
    have hv := nonlinearOmegaSourceValue transform cap Q cutoff nz.1 a d j upper T primes
      (coloredOffsetEquiv T i) hQ (hpos d hd) hj (hdQ d hd) hna ht honly hg.1 hg.2.1
      hupper hwindow (by simpa only [one_mul] using hg.2.2)
    simpa only [hmodel,nonlinearModelTargets,coloredSmallPart,Nat.add_assoc] using hv
  · simp only [nonlinearModelTargets,nonlinearRawTargets,nonlinearSourceTargets,
      rawTargetList,hr,ite_false]

end LambertDigits.Additive
