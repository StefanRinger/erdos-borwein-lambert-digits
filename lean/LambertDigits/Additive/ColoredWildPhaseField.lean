import LambertDigits.Additive.ColoredWildPhaseLists
import LambertDigits.Arithmetic.Model.CollisionTransfer

/-! # The real incidence-filtered field with unchanged raw colour laws

Only the deterministic list projection changes. Initial classes, raw
joint laws, reference marginals and the complete target-cell set remain
the actual ones from the original coloured phase field.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

section Field

variable (w : ℕ → ℕ) (P₁ k₁ C cap : ℕ) (upper : ℝ) (ds T P : Finset ℕ)
  (hC : ∀ p ∈ P, w p ≤ C) (x₀ ell L Q : ℕ) (hQ : 0 < Q) {g : ℕ}
  (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (b : Fin g)
  {N ξ : ℝ}
  (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
  (read : Fin Q → ℕ → Prop)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The phase field is the literal projection of the coupled weighted budget;
its initial classes retain their original uniform weights. -/
def coloredWildPhaseField : ReadField (Fin Q) (phaseCellCount ds x₀ ell g) T.card :=
  readFieldFromDiscreteLaws (ModelOnePrime.uniformResidueClass Q hQ)
    (fun a => (coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).X)
    (fun a => (coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).q)
    (fun a i => coloredWildPhaseList w P₁ k₁ ds x₀ ell L Q hg hx hphase a.val b (read a)
      (coloredOffsetEquiv T i).val)
    (fun a i => coloredWildPhaseAlphabet w P₁ k₁ ds x₀ ell L Q hg hx hphase a.val b (read a)
      (coloredOffsetEquiv T i).val)
    (fun a i => coloredWildPhaseListAdmissible w P₁ k₁ ds x₀ ell L Q hg hx hphase a.val b (read a)
      (coloredOffsetEquiv T i).val)
    (fun a => coloredBudgetRawAC w C cap upper T P hC (K a) (fun t => read a t.val))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The field satisfies the exact list-projection contract, with its true laws. -/
theorem coloredWildPhaseFieldProjection :
    isListProjection
      (coloredWildPhaseField w P₁ k₁ C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read)
      (fun a => (coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).X)
      (fun a => (coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).q)
      (fun a i => coloredWildPhaseList w P₁ k₁ ds x₀ ell L Q hg hx hphase a.val b (read a)
        (coloredOffsetEquiv T i).val) :=
  read_field_from_discrete_laws_is_list_projection _ _ _ _ _ _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
No initial residue class is discarded or renormalized by the phase field. -/
theorem coloredWildPhaseFieldInitialWeight (a : Fin Q) :
    (coloredWildPhaseField w P₁ k₁ C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).π a =
      (Q : ℝ)⁻¹ := rfl

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The raw joint path law is absolutely continuous against every true reference
marginal before taking the finite list projection. -/
theorem coloredWildPhaseFieldRawAC (a : Fin Q) (x : Fin T.card → ℕ)
    (hx : (coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).X.mass x ≠ 0)
    (i : Fin T.card) :
    ((coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).q i).mass (x i) ≠ 0 :=
  coloredBudgetRawAC w C cap upper T P hC (K a) (fun t => read a t.val) x hx i

end Field

section Field

variable (w : ℕ → ℕ) (P₁ k₁ C cap : ℕ) (upper : ℝ) (ds T P : Finset ℕ)
  (hC : ∀ p ∈ P, w p ≤ C) (x₀ ell L Q : ℕ) (hQ : 0 < Q) {g : ℕ}
  (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (b : Fin g)
  {N ξ : ℝ}
  (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
  (read : Fin Q → ℕ → Prop)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual finite path mass is the pushforward of the same original full
colour coupling used in all arithmetic and phase-loss comparisons. -/
theorem coloredWildPhaseFieldActualLaw (a : Fin Q)
    (x : Fin T.card → Finset (Fin (phaseCellCount ds x₀ ell g))) :
    (coloredWildPhaseField w P₁ k₁ C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).P a x =
      ((K a).law.image (fun nz i => encodePhaseCells ds x₀ ell hg hx hphase a.val b
        (coloredWildModelPhaseTargets w P₁ k₁ C cap upper ds T x₀ ell L Q a.val g b (read a) nz
          (coloredOffsetEquiv T i)))).mass x := by
  change (((coloredBudgetData w C cap upper T P hC (K a)
    (fun t => read a t.val)).X).image (fun y i =>
      coloredWildPhaseList w P₁ k₁ ds x₀ ell L Q hg hx hphase a.val b (read a)
        (coloredOffsetEquiv T i).val (y i))).mass x = _
  have hX : (coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).X =
      (K a).law.image (fun nz i => weightedColorPath C T nz.2 i +
        coloredRestPath w C cap upper T (fun t => read a t.val) nz.1 i) := by
    apply ext_mass
    exact coloredBudgetActualLaw w C cap upper T P hC (K a) (fun t => read a t.val)
  rw [hX, image_composition]
  apply congrArg (fun f => ((K a).law.image f).mass x)
  funext nz i
  exact coloredWildPhaseListAtCoupling w P₁ k₁ C cap upper ds T x₀ ell L Q hg hx hphase
    a.val b (read a) nz i

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every finite phase-path expectation is the literal expectation under the
original full coupling; no intermediate independent model is introduced. -/
theorem coloredWildPhaseFieldExpectation (a : Fin Q)
    (f : (Fin T.card → Finset (Fin (phaseCellCount ds x₀ ell g))) → ℝ) :
    (coloredWildPhaseField w P₁ k₁ C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).expectation a f =
      (K a).law.mean (fun nz => f (fun i =>
        encodePhaseCells ds x₀ ell hg hx hphase a.val b
          (coloredWildModelPhaseTargets w P₁ k₁ C cap upper ds T x₀ ell L Q a.val g b (read a) nz
            (coloredOffsetEquiv T i)))) := by
  unfold ReadField.expectation
  simp_rw [coloredWildPhaseFieldActualLaw]
  exact mean_image_fintype _ _ _

end Field

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Coding the actual phase lists preserves their complete incidence sum. -/
theorem coloredWildPhasePathTotal (w : ℕ → ℕ) (P₁ k₁ C cap : ℕ) (upper : ℝ)
    (ds T : Finset ℕ) (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g)
    (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (a : ℕ) (b : Fin g)
    (read : ℕ → Prop) (nz : ℕ × (Offset T × Fin (C + 1) → ℕ)) :
    (∑ c : Fin (phaseCellCount ds x₀ ell g), ReadField.hits
      (fun i : Fin T.card => encodePhaseCells ds x₀ ell hg hx hphase a b
        (coloredWildModelPhaseTargets w P₁ k₁ C cap upper ds T x₀ ell L Q a g b read nz
          (coloredOffsetEquiv T i))) c) =
      ∑ t : Offset T,
        (coloredWildModelPhaseTargets w P₁ k₁ C cap upper ds T x₀ ell L Q a g b read nz t).card := by
  rw [ReadField.sum_hits_eq_sum_card]
  calc
    _ = ∑ i : Fin T.card,
        (coloredWildModelPhaseTargets w P₁ k₁ C cap upper ds T x₀ ell L Q a g b read nz
          (coloredOffsetEquiv T i)).card := by
      apply sum_congr rfl
      intro i _
      exact encodePhaseCellsCard ds x₀ ell hg hx hphase a b _
        (coloredWildPhaseTargetsSubset w P₁ k₁ ds x₀ ell L Q a g b read (coloredOffsetEquiv T i).val _)
    _ = _ := Fintype.sum_equiv (coloredOffsetEquiv T) _ _ (fun _ => rfl)

section Field

variable (w : ℕ → ℕ) (P₁ k₁ C cap : ℕ) (upper : ℝ) (ds T P : Finset ℕ)
  (hC : ∀ p ∈ P, w p ≤ C) (x₀ ell L Q : ℕ) (hQ : 0 < Q) {g : ℕ}
  (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (b : Fin g)
  {N ξ : ℝ}
  (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
  (read : Fin Q → ℕ → Prop)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The total actual target-cell expectation in one initial class equals the
literal original coupling mean of all genuine phase-target incidences. -/
theorem coloredWildPhaseFieldTotalExpectation (a : Fin Q) :
    (∑ c : Fin (phaseCellCount ds x₀ ell g),
      (coloredWildPhaseField w P₁ k₁ C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).expectation
        a (fun x => (ReadField.hits x c : ℝ))) =
      (K a).law.mean (fun nz =>
        ((∑ t : Offset T,
          (coloredWildModelPhaseTargets w P₁ k₁ C cap upper ds T x₀ ell L Q a.val g b (read a) nz t).card) : ℝ)) := by
  calc
    _ = (coloredWildPhaseField w P₁ k₁ C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).expectation
        a (fun x => ((∑ c, ReadField.hits x c) : ℝ)) := by
      unfold ReadField.expectation
      simp only [Nat.cast_sum, mul_sum]
      rw [sum_comm]
    _ = _ := by
      rw [coloredWildPhaseFieldExpectation]
      congr 1
      funext nz
      exact_mod_cast coloredWildPhasePathTotal w P₁ k₁ C cap upper ds T x₀ ell L Q hg hx hphase
        a.val b (read a) nz

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The true phase-field intensity is the original uniform class mean of its
actual coupled target count divided by the exact original cell count. -/
theorem coloredWildPhaseIntensityEq :
    (coloredWildPhaseField w P₁ k₁ C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).b =
      ((1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean (fun nz =>
        ((∑ t : Offset T,
          (coloredWildModelPhaseTargets w P₁ k₁ C cap upper ds T x₀ ell L Q a.val g b (read a) nz t).card) : ℝ))) /
        (phaseCellCount ds x₀ ell g : ℝ) := by
  unfold ReadField.b
  simp_rw [coloredWildPhaseFieldTotalExpectation, coloredWildPhaseFieldInitialWeight]
  rw [← mul_sum, one_div]

end Field

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The filtered field's factorial pair statistic is exactly the original
uniform class mean on the same true coupled model paths. -/
theorem coloredWildPhaseFieldPairMean (w : ℕ → ℕ) (P₁ k₁ C cap : ℕ) (upper : ℝ)
    (ds T primes : Finset ℕ) (hC : ∀ p ∈ primes, w p ≤ C)
    (x₀ ell L Q : ℕ) (hQ : 0 < Q) {g : ℕ} (hg : 0 < g)
    (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀) (b : Fin g) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T primes (valueColor w C primes hC) a)
    (read : Fin Q → ℕ → Prop) :
    (coloredWildPhaseField w P₁ k₁ C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read).Ptwo =
      (1 / (Q : ℝ)) * ∑ a : Fin Q, (K a).law.mean (fun nz =>
        pairStatistic (coloredWildModelPhasePath w P₁ k₁ C cap upper ds T x₀ ell L Q hg hx hphase a.val b (read a) nz)) := by
  rw [ReadField.ptwo_eq_weighted,mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [coloredWildPhaseFieldInitialWeight,one_div]
  congr 1
  change (coloredWildPhaseField w P₁ k₁ C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read).expectation a pairStatistic = _
  exact coloredWildPhaseFieldExpectation w P₁ k₁ C cap upper ds T primes hC x₀ ell L Q hQ hg hx hphase b K read a pairStatistic

end LambertDigits.Additive
