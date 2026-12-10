import LambertDigits.Additive.ColoredPhaseRestorationMean

/-! # The complete finite coloured void restoration inequality -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal original uniform class mean of normalized deleted incidences. -/
def phaseReadDeletionMean (ds T : Finset ℕ) (x₀ ell L Q g : ℕ)
    (read : Fin Q → ℕ → Prop) : ℝ :=
  (1 / (Q : ℝ)) * ∑ a : Fin Q, phaseReadDeletionCost ds T x₀ ell L a.val g (read a)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The phase-field void is bounded by the actual arithmetic inner void under
the unchanged AP source, plus genuine deleted incidences, the common
arithmetic failure, and one error for the full coloured coupling. -/
theorem coloredPhaseVoidRestoration {w : ℕ → ℕ} (hw : additive w)
    (C cap Q cutoff : ℕ) (upper : ℝ) (ds T primes : Finset ℕ)
    (hC : ∀ p ∈ primes, w p ≤ C) (x₀ ell L : ℕ) (hQ : 0 < Q)
    {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (b : Fin g) (read : Fin Q → ℕ → Prop) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (E : ℕ → Prop) (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hgQ : ∀ d ∈ ds, g ∣ Q/d)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ cutoff)
    (hupper : (cutoff : ℝ) ≤ upper)
    (hwindow : ∀ p : ℕ, p ∈ primes ↔ p.Prime ∧ cutoff < p ∧ (p : ℝ) ≤ upper ∧ w p ≠ 0)
    (hgood : ∀ n : ℕ, ¬E n → ∀ t : Offset T, coloredArithmeticGood w C cap Q cutoff upper n t.val)
    (hcover : ∀ a : Fin Q, ∀ d ∈ ds, ∀ j ∈ Icc 1 L, sourceShift d a.val j ∈ T) :
    (coloredPhaseField w C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read).empty ≤
      samplesMean N Q (fun n => arithmeticPhaseInnerMean w ds x₀ ell L n n g b) +
        phaseReadDeletionMean ds T x₀ ell L Q g read +
        samplesMean N Q (fun n => if E n then (1 : ℝ) else 0) + 4/ξ^4 := by
  have hclass (a : Fin Q) := coloredPhaseVoidClassRestoration hw C cap Q cutoff upper ds T primes
    hC x₀ ell L hQ hg hx hphase a b (read a) (K a) E hpos hdQ hgQ honly hupper hwindow hgood (hcover a)
  have havg (f : ℕ → ℝ) :
      (1 / (Q : ℝ)) * ∑ a : Fin Q, classesMean N Q a.val f = samplesMean N Q f := by
    rw [Fin.sum_univ_eq_sum_range (fun a => classesMean N Q a f)]
    rfl
  have hconst : (1 / (Q : ℝ)) * ∑ _a : Fin Q, (4 / ξ^4) = 4/ξ^4 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    field_simp
  rw [coloredPhaseFieldVoidMean]
  calc
    _ ≤ (1 / (Q : ℝ)) * ∑ a : Fin Q,
        (classesMean N Q a.val (fun n => arithmeticPhaseInnerMean w ds x₀ ell L n n g b) +
          phaseReadDeletionCost ds T x₀ ell L a.val g (read a) +
          classesMean N Q a.val (fun n => if E n then (1 : ℝ) else 0) + 4/ξ^4) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => hclass a)) (by positivity)
    _ = _ := by
      simp only [sum_add_distrib,mul_add]
      rw [havg,havg,hconst]
      rfl

end LambertDigits.Additive
