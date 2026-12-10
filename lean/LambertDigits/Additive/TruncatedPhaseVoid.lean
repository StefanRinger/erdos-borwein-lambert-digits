import LambertDigits.Additive.ActiveInnerVoidLower
import LambertDigits.Additive.PhaseVoidExteriorMean
import LambertDigits.Additive.PhaseNonvalueCounts
import LambertDigits.Additive.TruncationResidueDensity

/-! # Actual all-scale phase nonvalue bounds for the fixed genuine truncation -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
For each fixed prime-preserving truncation the actual nonvalue count in
every real dyadic interval has the claimed phase lower bound. The real
source field, all errors, outside sources and position transfer are proved
inputs; no density or void conclusion is assumed. -/
theorem truncatedPhaseVoidDyadicLower (w : ℕ → ℕ) (C P k : ℕ)
    (hC : ∀ p : ℕ, p.Prime → w p ≤ C) (hCpos : 0 < C) (hk : 1 ≤ k)
    (hdiv : LambertDigits.Normality.Divergence.ActivePrimeDivergence (primeSet w))
    {g : ℕ} (hg : 0 < g) (hs : Summable (primeResidueErrorWeight w g))
    (b : Fin g) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      Real.exp (-((g : ℝ)*shiftResidueDensity (primePreservingTruncation w P k) g b)) /
          (g : ℝ) - ε ≤
        (phaseDyadicVoidCount (primePreservingTruncation w P k) g b Y : ℝ) / Y := by
  let f := primePreservingTruncation w P k
  let Csmall := primePreservingBound w C P k
  have hprime : ∀ p : ℕ, p.Prime → f p = w p :=
    fun p hp => primePreservingTruncationPrime w P hk hp
  have hf : additive f := primePreservingTruncationAdditive w P k
  have hfC : ∀ p : ℕ, p.Prime → f p ≤ C := fun p hp => by rw [hprime p hp]; exact hC p hp
  have hsf : Summable (primeResidueErrorWeight f g) := by
    rw [primePreservingResidueError hprime g]
    exact hs
  have hdivf := primePreservingDivergence hprime hdiv
  have hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p^v) ≤ Csmall*v :=
    primePreservingTruncationLinearBound w C P k hC
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  let η : ℝ := min (1/4) (ε/32)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηhalf : η ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  have hηeps : η ≤ ε/32 := min_le_right _ _
  let δ : ℝ := (g : ℝ)*ε/4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [innerVoidLowerEventually hf C Csmall hfC hCpos
      (primePreservingBoundLower w C P k).1 hpow hdivf hg hsf hη hηhalf b δ hδ,
    truncatedInnerVoidLeOutputEventually hdiv C P k hC hk hg hη hηhalf δ hδ,
    phaseOutputSampleUpperEventually hdiv (Nat.cast_nonneg Csmall) hg (ε/4) (by positivity)]
    with Y hinner houter hpositions
  have hout := houter b
  have hpos := hpositions η hη (by linarith) (LambertDigits.Additive.Model.TameModel.emptyIndicator f)
    (LambertDigits.Additive.Model.TameModel.empty_indicator_nonneg f)
    (LambertDigits.Additive.Model.TameModel.empty_indicator_le_one f) b
  rw [phaseVoidDyadicMean] at hpos
  have he : Real.exp (-((g : ℝ)*shiftResidueDensity f g b)) - (g : ℝ)*ε ≤
      (g : ℝ) * ((phaseDyadicVoidCount f g b Y : ℝ)/Y) := by
    dsimp only [δ] at hinner hout
    change innerVoidSampleMean f Csmall g η b Y ≤ _ at hout
    change phaseOutputSampleMean (LambertDigits.Additive.Model.TameModel.emptyIndicator f)
      (sampleScale w Y) (modulus w Y) (phaseWordSet w η Y)
      (margin w Csmall Y) (wordLength w Csmall g Y) g b ≤ _ at hpos
    have hmargin := mul_le_mul_of_nonneg_left hηeps hgR.le
    nlinarith
  calc
    _ = (Real.exp (-((g : ℝ)*shiftResidueDensity f g b)) - (g : ℝ)*ε) / (g : ℝ) := by
      dsimp only [f]
      field_simp
    _ ≤ ((g : ℝ)*((phaseDyadicVoidCount f g b Y : ℝ)/Y)) / (g : ℝ) :=
      div_le_div_of_nonneg_right he hgR.le
    _ = _ := by field_simp; rfl

end LambertDigits.Additive.Active
