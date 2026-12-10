import LambertDigits.Additive.ColoredWildPhaseField
import LambertDigits.Additive.ColoredPhaseGeometry
import LambertDigits.Additive.ColoredPhaseFieldAtoms
import LambertDigits.Additive.ColoredPhaseBudget

/-! # Proved geometry, atoms and raw reading budget after the wild filter -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Separately shortening every admissible list preserves the proved geometry. -/
theorem geometryOfListSubsets {S : Type} [Fintype S] {J k I c mStar : ℕ}
    (F F' : ReadField S J k) (m : S → Fin k → ℕ) (hF : Geometry F I c mStar m)
    (hsub : ∀ s i z, z ∈ F'.admissible s i → ∃ z' ∈ F.admissible s i, z ⊆ z') :
    Geometry F' I c mStar m := by
  refine ⟨?_,hF.sum,hF.single,?_,hF.c_pos⟩
  · intro s i z hz
    obtain ⟨z',hz',hzz'⟩ := hsub s i z hz
    exact (card_le_card hzz').trans (hF.list s i z' hz')
  · intro s i j hij z hz z' hz'
    obtain ⟨v,hv,hzv⟩ := hsub s i z hz
    obtain ⟨v',hv',hzv'⟩ := hsub s j z' hz'
    apply (card_le_card (show z ∩ z' ⊆ v ∩ v' from ?_)).trans
      (hF.codegree s i j hij v hv v' hv')
    intro a ha
    exact mem_inter.mpr ⟨hzv (mem_inter.mp ha).1,hzv' (mem_inter.mp ha).2⟩

section Field
variable (w : ℕ → ℕ) (P₁ k₁ C cap : ℕ) (upper : ℝ) (ds T P : Finset ℕ)
  (hC : ∀ p ∈ P, w p ≤ C) (x₀ ell L Q : ℕ) (hQ : 0 < Q) {g : ℕ}
  (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀) (b : Fin g) {N ξ : ℝ}
  (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
  (read : Fin Q → ℕ → Prop)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal wild-filtered field inherits every genuine original geometry bound,
without changing the common target-cell or offset count. -/
theorem coloredWildPhaseGeometry (I c mStar : ℕ) (m : Fin Q → Fin T.card → ℕ)
    (hgeo : Geometry (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read)
      I c mStar m) :
    Geometry (coloredWildPhaseField w P₁ k₁ C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read)
      I c mStar m := by
  apply geometryOfListSubsets _ _ m hgeo
  intro a i z hz
  change z ∈ coloredWildPhaseAlphabet w P₁ k₁ ds x₀ ell L Q hg hx hphase a.val b (read a)
    (coloredOffsetEquiv T i).val at hz
  obtain ⟨z',hz',rfl⟩ := mem_image.mp hz
  exact ⟨z',hz',filter_subset _ _⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
A fixed pre-read cell filter can only decrease each true reference hit mass. -/
theorem coloredWildPhaseReferenceHitLe (a : Fin Q) (i : Fin T.card)
    (c : Fin (phaseCellCount ds x₀ ell g)) :
    (coloredWildPhaseField w P₁ k₁ C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).referenceHitMass a i c ≤
      (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).referenceHitMass a i c := by
  have hwild :
      (coloredWildPhaseField w P₁ k₁ C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).referenceHitMass a i c =
        ((coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).q i).eventMass
          (fun y => c ∈ coloredWildPhaseList w P₁ k₁ ds x₀ ell L Q hg hx hphase a.val b (read a)
            (coloredOffsetEquiv T i).val y) :=
    finiteProjectedHitMass _ _ _
      (coloredWildPhaseListAdmissible w P₁ k₁ ds x₀ ell L Q hg hx hphase a.val b (read a)
        (coloredOffsetEquiv T i).val) c
  rw [hwild,coloredPhaseReferenceHit]
  apply DiscreteDistribution.event_mass_mono
  intro y hy
  exact (mem_filter.mp hy).1

end Field

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The KL cost of the actual finite phase field is bounded by the entropies of
its true rest marginals, using the proved universal budget and projection. -/
theorem coloredWildPhaseFieldBudgetEntropy (w : ℕ → ℕ) (P₁ k₁ C cap : ℕ) (upper : ℝ)
    (ds T P : Finset ℕ) (hC : ∀ p ∈ P, w p ≤ C)
    (x₀ ell L Q : ℕ) (hQ : 0 < Q) {g : ℕ} (hg : 0 < g)
    (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (b : Fin g) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor w C P hC) a)
    (read : Fin Q → ℕ → Prop) :
    (coloredWildPhaseField w P₁ k₁ C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read).Kbar ≤
      2 * ∑ a : Fin Q, (Q : ℝ)⁻¹ * ∑ i : Fin T.card,
        discreteEntropy
          ((coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val)).W i) :=
  budget_to_list_projection LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    (coloredWildPhaseField w P₁ k₁ C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read)
    (fun a => coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val))
    (fun a i => coloredWildPhaseList w P₁ k₁ ds x₀ ell L Q hg hx hphase a.val b (read a)
      (coloredOffsetEquiv T i).val)
    (coloredWildPhaseFieldProjection w P₁ k₁ C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read)
    (fun a => coloredBudgetRawAC w C cap upper T P hC (K a) (fun t => read a t.val))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual retained phase field pays the weighted rest cap only on the
original divisor support. Its cost is uniform in the chosen height phase. -/
theorem coloredWildPhaseFieldBudget (w : ℕ → ℕ) (P₁ k₁ C cap : ℕ) (upper : ℝ)
    (ds full T P : Finset ℕ) (hC : ∀ p ∈ P, w p ≤ C)
    (D x₀ ell L Q mStar B₁ : ℕ) (hQ : 0 < Q) {g : ℕ} (hg : 0 < g)
    (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (b : Fin g)
    (hpos : ∀ d ∈ ds, 0 < d) (hhalf : ds ⊆ Ioc (D / 2) D)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D → d ∣ Q)
    (good : Fin Q → Prop) {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor w C P hC) a) :
    (coloredWildPhaseField w P₁ k₁ C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K
      (fun a => coloredPhaseRead (good a) ds full D L a.val mStar B₁ Q)).Kbar ≤
      2 * (T.card : ℝ) * divisorDensity D * Real.log ((C * cap : ℕ) + 1) := by
  let read : Fin Q → ℕ → Prop :=
    fun a => coloredPhaseRead (good a) ds full D L a.val mStar B₁ Q
  refine budget_le_read_density LambertDigits.Probability.Coupling.core_budget_contract LambertDigits.Probability.Coupling.core_projection_contract
    (coloredWildPhaseField w P₁ k₁ C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read)
    (fun a => coloredBudgetData w C cap upper T P hC (K a) (fun t => read a t.val))
    (fun a i => coloredWildPhaseList w P₁ k₁ ds x₀ ell L Q hg hx hphase a.val b (read a)
      (coloredOffsetEquiv T i).val)
    (coloredWildPhaseFieldProjection w P₁ k₁ C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K read)
    (fun a => coloredBudgetRawAC w C cap upper T P hC (K a) (fun t => read a t.val))
    (fun a i => read a (coloredOffsetEquiv T i).val)
    (fun a i => ∃ d ∈ Ioc (D / 2) D, d ∣ a.val + (coloredOffsetEquiv T i).val)
    ?_ (C * cap)
    (fun a => coloredBudgetRestSupport w C cap upper T P hC (K a) (fun t => read a t.val))
    (fun a => coloredBudgetUnreadRest w C cap upper T P hC (K a) (fun t => read a t.val))
    (divisorDensity D) ?_
  · intro a i hi
    obtain ⟨d, hd, hdv⟩ :=
      coloredPhaseReadHasDivisor (good a) ds full D L a.val mStar B₁ Q hpos hi
    exact ⟨d, hhalf hd, hdv⟩
  · intro i
    have hperiod : divisorModulus D ∣ Q := divisor_modulus_dvd fun d hd =>
      hdQ d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
    convert (fin_mean_divisor_support hQ hperiod (coloredOffsetEquiv T i).val).le using 1
    apply sum_congr rfl
    intro a _
    simp only [coloredWildPhaseFieldInitialWeight]
    split_ifs <;> rfl

end LambertDigits.Additive
