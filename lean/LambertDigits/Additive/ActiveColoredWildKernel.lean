import LambertDigits.Additive.ActiveColoredWildField
import LambertDigits.Additive.ActiveCollisionCriterion

/-! # The complete proved active collision kernel after the incidence filter -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
All kernel conditions hold uniformly for the genuine active phase fields,
with one proved finite constant and their actual weighted-colour atom law. -/
theorem coloredWildFieldKernelBoundsEventually {w : ℕ → ℕ} (hw : additive w)
    (P₁ k₁ C Csmall : ℕ) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hCpos : 0 < C) (hCs : 1 ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop,
      0 < phaseFieldCellCount w Csmall g η Y ∧
      (phaseIncidenceCount w Csmall g η Y : ℝ) / phaseFieldCellCount w Csmall g η Y ≤ 2 * g ∧
      ((2 * (Csmall * readSmallFactorCap w Y) + 1 : ℕ) : ℝ) ≤
        (Csmall : ℝ) * (2 * PaperParameter.B1 (parameterIndex w Y) + 1) ∧
      (readMultiplicityCap w Y : ℝ) ≤ PaperParameter.m1 (parameterIndex w Y) ∧
      ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ good : Fin (modulus w Y) → Prop, ∀ b : Fin g,
      Geometry (coloredWildField w P₁ k₁ C Csmall hC hg η Y K good b)
        (phaseIncidenceCount w Csmall g η Y)
        (2 * (Csmall * readSmallFactorCap w Y) + 1) (readMultiplicityCap w Y)
        (coloredFieldMultiplicity w Csmall g η Y good) ∧
      (coloredWildField w P₁ k₁ C Csmall hC hg η Y K good b).Kbar / phaseFieldCellCount w Csmall g η Y ≤
        A * PaperParameter.rhoMajorant (parameterIndex w Y) *
          Real.log (C * cap w Y + 1 : ℝ) ∧
      ∀ a i c, (coloredWildField w P₁ k₁ C Csmall hC hg η Y K good b).referenceHitMass a i c ≤
        activePoissonAtomEnvelope w C Y := by
  obtain ⟨A, hA, hbudget⟩ := coloredWildFieldNormalizedBudgetEventually w P₁ k₁ C Csmall hC hdiv hg hη hηhalf
  refine ⟨12 * (g : ℝ) * A / η, by positivity, ?_⟩
  have hη1 : η ≤ 1 := by linarith
  filter_upwards [hbudget, phaseFieldCellCountPositiveEventually hdiv (Csmall : ℝ) hg hη hη1,
    phaseIncidencesPerCellEventually hdiv (show 0 ≤ (Csmall : ℝ) from Nat.cast_nonneg _) hg hη hη1,
    coloredWildFieldGeometryEventually hw P₁ k₁ C Csmall hC hpow hdiv hg hηhalf,
    coloredWildFieldAtomsEventually w P₁ k₁ C Csmall hC hCpos hdiv hg η,
    (logScaleTendsto hdiv).eventually_ge_atTop 0]
      with Y hK hJ hI hgeo hatom hν
  have hcuts := coloredFieldCutoffBounds w Csmall hCs hν
  refine ⟨hJ, hI, hcuts.2, hcuts.1, ?_⟩
  intro K good b
  exact ⟨hgeo K good b, by simpa only [Nat.cast_mul] using hK K good b, hatom K good b⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual active phase field has the required squared-intensity collision
lower bound, uniformly in its genuine coupling and retention mask. -/
theorem coloredWildFieldCollisionEventually {w : ℕ → ℕ} (hw : additive w)
    (P₁ k₁ C Csmall : ℕ) (hC : ∀ p : ℕ, p.Prime → w p ≤ C)
    (hCpos : 0 < C) (hCs : 1 ≤ Csmall)
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) {η : ℝ} (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (β : ℝ) (hβ : 0 ≤ β) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ K : ColoredFieldCouplings w C Csmall g hC Y,
      ∀ good : Fin (modulus w Y) → Prop, ∀ b : Fin g,
      β - δ ≤ (coloredWildField w P₁ k₁ C Csmall hC hg η Y K good b).b →
        β ^ 2 - ε ≤ (coloredWildField w P₁ k₁ C Csmall hC hg η Y K good b).Ptwo /
          phaseFieldCellCount w Csmall g η Y := by
  obtain ⟨A, hA, hready⟩ :=
    coloredWildFieldKernelBoundsEventually hw P₁ k₁ C Csmall hC hCpos hCs hpow hdiv hg hη hηhalf
  obtain ⟨δ, hδ, Y₀, hkernel⟩ := activeCollisionCriterion hdiv hCpos A Csmall (2 * g) β
    hA.le (Nat.cast_nonneg _) (by positivity) hβ ε hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hready, eventually_ge_atTop Y₀] with Y hready hY K good b hb
  obtain ⟨hJ, hI, hc, hm, hfields⟩ := hready
  obtain ⟨hgeo, hK, hq⟩ := hfields K good b
  exact hkernel Y hY (coloredWildField w P₁ k₁ C Csmall hC hg η Y K good b)
    (phaseIncidenceCount w Csmall g η Y) (2 * (Csmall * readSmallFactorCap w Y) + 1)
    (readMultiplicityCap w Y) (coloredFieldMultiplicity w Csmall g η Y good)
    hgeo hJ hI hc hm hK hq hb

end LambertDigits.Additive.Active
