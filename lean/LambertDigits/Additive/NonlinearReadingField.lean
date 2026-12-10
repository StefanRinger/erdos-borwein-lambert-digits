import LambertDigits.Additive.NonlinearReadingGeometry
import LambertDigits.Additive.ColoredPhaseBudget
import LambertDigits.Additive.PowerShiftDefinitions

/-! # The genuine nonlinear Omega field and its unchanged budget

The random read value is the actual coupled Poisson count plus its own
dependent capped arithmetic remainder.  Nonlinearity enters only at the
finite target-list projection; the full common law is retained.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

section Field

variable (transform : ℕ → ℕ) (cap : ℕ) (upper : ℝ) (ds T P : Finset ℕ)
  (hC : ∀ p ∈ P, omega p ≤ 1) (x₀ ell L Q : ℕ) (hQ : 0 < Q) {N ξ : ℝ}
  (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor omega 1 P hC) a)
  (read : Fin Q → ℕ → Prop)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
The genuine nonlinear reading field has the original full target type
and the unchanged uniform initial-class distribution. -/
def nonlinearOmegaField : ReadField (Fin Q) (ds.card*(ell-x₀)) T.card :=
  readFieldFromDiscreteLaws (ModelOnePrime.uniformResidueClass Q hQ)
    (fun a => (coloredBudgetData omega 1 cap upper T P hC (K a) (fun t => read a t.val)).X)
    (fun a => (coloredBudgetData omega 1 cap upper T P hC (K a) (fun t => read a t.val)).q)
    (fun a i => nonlinearList transform ds x₀ ell L a.val
      (fun d v => omega (coloredSmallPart Q a.val v/d)) (read a)
      (coloredOffsetEquiv T i).val)
    (fun a i => nonlinearAlphabet transform ds x₀ ell L a.val
      (fun d v => omega (coloredSmallPart Q a.val v/d)) (read a)
      (coloredOffsetEquiv T i).val)
    (fun a i => nonlinearListAdmissible transform ds x₀ ell L a.val
      (fun d v => omega (coloredSmallPart Q a.val v/d)) (read a)
      (coloredOffsetEquiv T i).val)
    (fun a => coloredBudgetRawAC omega 1 cap upper T P hC (K a) (fun t => read a t.val))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
The nonlinear field is an exact list projection of the true joint budget. -/
theorem nonlinearOmegaFieldProjection :
    isListProjection
      (nonlinearOmegaField transform cap upper ds T P hC x₀ ell L Q hQ K read)
      (fun a => (coloredBudgetData omega 1 cap upper T P hC (K a) (fun t => read a t.val)).X)
      (fun a => (coloredBudgetData omega 1 cap upper T P hC (K a) (fun t => read a t.val)).q)
      (fun a i => nonlinearList transform ds x₀ ell L a.val
        (fun d v => omega (coloredSmallPart Q a.val v/d)) (read a)
        (coloredOffsetEquiv T i).val) :=
  read_field_from_discrete_laws_is_list_projection _ _ _ _ _ _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
Every initial class retains exactly its original weight 1/Q. -/
theorem nonlinearOmegaFieldInitialWeight (a : Fin Q) :
    (nonlinearOmegaField transform cap upper ds T P hC x₀ ell L Q hQ K read).π a=
      (Q : ℝ)⁻¹ := rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
The actual raw law is absolutely continuous against its true reference
marginals before projecting by the nonlinear read lists. -/
theorem nonlinearOmegaFieldRawAC (a : Fin Q) (x : Fin T.card → ℕ)
    (hx : (coloredBudgetData omega 1 cap upper T P hC (K a) (fun t => read a t.val)).X.mass x ≠ 0)
    (i : Fin T.card) :
    ((coloredBudgetData omega 1 cap upper T P hC (K a) (fun t => read a t.val)).q i).mass (x i) ≠ 0 :=
  coloredBudgetRawAC omega 1 cap upper T P hC (K a) (fun t => read a t.val) x hx i

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
The actual power-Omega field applies floor-power after adding the
Poisson count, its dependent remainder, and the genuine small part. -/
def powerOmegaField (alpha : ℝ) : ReadField (Fin Q) (ds.card*(ell-x₀)) T.card :=
  nonlinearOmegaField (powerValue alpha) cap upper ds T P hC x₀ ell L Q hQ K read

end Field

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
The genuine nonlinear field satisfies the full deterministic geometry,
including the square co-degree, under the original deletion rules. -/
theorem nonlinearOmegaFieldGeometry (transform : ℕ → ℕ) (cap : ℕ) (upper : ℝ)
    (ds full T P : Finset ℕ) (hC : ∀ p ∈ P, omega p ≤ 1)
    (D x₀ ell L Q mStar B₁ : ℕ) (hQ : 0 < Q)
    (hpos : ∀ d ∈ ds, 0 < d) (hbound : ∀ d ∈ ds, d ≤ D)
    (hsub : ds ⊆ full) (hdQ : ∀ d ∈ ds, d ∣ Q) (good : Fin Q → Prop)
    {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor omega 1 P hC) a) :
    Geometry
      (nonlinearOmegaField transform cap upper ds T P hC x₀ ell L Q hQ K
        (fun a => coloredPhaseRead (good a) ds full D L a.val mStar B₁ Q))
      (ds.card*L) ((B₁+1)^2) mStar
      (coloredPhaseMultiplicity ds full T D L Q mStar B₁ good) :=
  nonlinearOmegaGeometry transform ds full T D x₀ ell L Q mStar B₁ hQ hpos hbound
    hsub hdQ good _ (fun _ _ => rfl)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
Only actually read offsets pay the entropy of their own arithmetic
remainder; the nonlinear list projection does not increase this cost. -/
theorem nonlinearOmegaFieldBudget (transform : ℕ → ℕ) (cap : ℕ) (upper : ℝ)
    (ds full T P : Finset ℕ) (hC : ∀ p ∈ P, omega p ≤ 1)
    (D x₀ ell L Q mStar B₁ : ℕ) (hQ : 0 < Q)
    (hpos : ∀ d ∈ ds, 0 < d) (hhalf : ds ⊆ Ioc (D/2) D)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D → d ∣ Q) (good : Fin Q → Prop)
    {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor omega 1 P hC) a) :
    (nonlinearOmegaField transform cap upper ds T P hC x₀ ell L Q hQ K
      (fun a => coloredPhaseRead (good a) ds full D L a.val mStar B₁ Q)).Kbar ≤
      2*(T.card : ℝ)*divisorDensity D*Real.log ((cap : ℕ)+1) := by
  let read : Fin Q → ℕ → Prop :=
    fun a => coloredPhaseRead (good a) ds full D L a.val mStar B₁ Q
  have h := budget_le_read_density LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    (nonlinearOmegaField transform cap upper ds T P hC x₀ ell L Q hQ K read)
    (fun a => coloredBudgetData omega 1 cap upper T P hC (K a) (fun t => read a t.val))
    (fun a i => nonlinearList transform ds x₀ ell L a.val
      (fun d v => omega (coloredSmallPart Q a.val v/d)) (read a)
      (coloredOffsetEquiv T i).val)
    (nonlinearOmegaFieldProjection transform cap upper ds T P hC x₀ ell L Q hQ K read)
    (fun a => coloredBudgetRawAC omega 1 cap upper T P hC (K a) (fun t => read a t.val))
    (fun a i => read a (coloredOffsetEquiv T i).val)
    (fun a i => ∃ d ∈ Ioc (D/2) D, d ∣ a.val+(coloredOffsetEquiv T i).val)
    (fun a i hi => by
      obtain ⟨d,hd,hdv⟩ :=
        coloredPhaseReadHasDivisor (good a) ds full D L a.val mStar B₁ Q hpos hi
      exact ⟨d,hhalf hd,hdv⟩) (1*cap)
    (fun a => coloredBudgetRestSupport omega 1 cap upper T P hC (K a) (fun t => read a t.val))
    (fun a => coloredBudgetUnreadRest omega 1 cap upper T P hC (K a) (fun t => read a t.val))
    (divisorDensity D) (fun i => by
      have hperiod : divisorModulus D ∣ Q := divisor_modulus_dvd fun d hd =>
        hdQ d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
      convert (fin_mean_divisor_support hQ hperiod (coloredOffsetEquiv T i).val).le using 1
      apply sum_congr rfl
      intro a _
      simp only [nonlinearOmegaFieldInitialWeight]
      split_ifs <;> rfl)
  simpa only [one_mul] using h

end LambertDigits.Additive
