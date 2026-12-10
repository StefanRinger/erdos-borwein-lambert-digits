import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CountableObservables
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ModelTransfer
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.FiniteArithmeticPoissonCoupling
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RowsCoupling

/-! for F.17.  These are free marginal
adapters for any coupling; they neither choose the maximal coupling nor
assume independence between the remainder and the Poisson field.
-/
noncomputable section
open Finset LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped Classical
namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:coverage (Lemma F.18), a remainder event has exactly
its arithmetic-source probability under every coupling with that marginal.
-/
theorem arbitraryCouplingRemainderEvent {Ω R : Type*} [DecidableEq R]
    (S : Sample ℕ) (W₀ : ℕ → R) (p : Ω → ℝ) (hp : HasSum p 1)
    (W : Ω → R) (hW : ∀ w, weightedPushforward p W w = S.law W₀ w)
    (E : R → Prop) :
    weightedEventMass p {ω | E (W ω)} =
      S.expectation (fun n => if E (W₀ n) then (1 : ℝ) else 0) := by
  have hpush : weightedPushforward p W = S.law W₀ := funext hW
  have he := weightedEventMass_pushforward hp.summable W {w | E w}
  have he₀ := weightedEventMass_pushforward S.countableWeight_hasSum.summable W₀
    {w | E w}
  rw [hpush] at he
  rw [funext (S.weightedPushforward_countableWeight W₀)] at he₀
  change weightedEventMass (S.law W₀) {w | E w} =
    weightedEventMass p {ω | E (W ω)} at he
  change weightedEventMass (S.law W₀) {w | E w} =
    weightedEventMass S.countableWeight {n | E (W₀ n)} at he₀
  rw [← he, he₀]
  unfold weightedEventMass Sample.expectation
  rw [tsum_eq_sum (s := S.s) (fun n hn => by
    simp [Set.indicator, Sample.countableWeight, hn])]
  apply sum_congr rfl
  intro n hn
  simp [Set.indicator, Sample.countableWeight, hn]

/-- Paper: lem:coverage (Lemma F.18), every coordinate or decoder
of the genuine remainder retains its original marginal under any coupling.
-/
theorem arbitraryCouplingRemainderObservable {Ω R T : Type*}
    [DecidableEq R] [DecidableEq T] (S : Sample ℕ) (W₀ : ℕ → R)
    (p : Ω → ℝ) (hp : HasSum p 1) (W : Ω → R)
    (hW : ∀ w, weightedPushforward p W w = S.law W₀ w)
    (F : R → T) (v : T) :
    weightedPushforward p (fun ω => F (W ω)) v = S.law (fun n => F (W₀ n)) v := by
  rw [S.law_eq_expectation_indicator]
  change weightedEventMass p {ω | F (W ω) = v} = _
  apply (arbitraryCouplingRemainderEvent S W₀ p hp W hW (fun w => F w = v)).trans
  apply congrArg S.expectation
  funext n
  by_cases hn : F (W₀ n) = v <;> simp only [if_pos, if_neg, hn]

/-- Paper: lem:coverage (Lemma F.18), a row selected injectively
from the full model still has the full product-Poisson marginal under any
coupling, whatever dependence its remainder has on the field.
-/
theorem arbitraryCouplingPoissonRow {Ω T I : Type*} [Fintype T] [Fintype I]
    [DecidableEq T] [DecidableEq I]
    {μ : ℝ} (hμ : 0 ≤ μ) (p : Ω → ℝ) (hp : HasSum p 1)
    (Z : Ω → (T → ℕ))
    (hZ : ∀ x, weightedPushforward p Z x = poissonProductWeight (fun _ : T => μ) x)
    (site : I → T) (hsite : Function.Injective site) (y : I → ℕ) :
    weightedPushforward p (fun ω i => Z ω (site i)) y =
      poissonProductWeight (fun _ : I => μ) y := by
  have hpush : weightedPushforward p Z = poissonProductWeight (fun _ : T => μ) :=
    funext hZ
  have he := weightedEventMass_pushforward hp.summable Z
    {x : T → ℕ | (fun i => x (site i)) = y}
  rw [hpush] at he
  change weightedPushforward (poissonProductWeight (fun _ : T => μ))
      (fun x i => x (site i)) y =
    weightedPushforward p (fun ω i => Z ω (site i)) y at he
  exact he.symm.trans (poisson_injective_projection hμ site hsite y)

end LambertDigits.Foundations.Analytic
