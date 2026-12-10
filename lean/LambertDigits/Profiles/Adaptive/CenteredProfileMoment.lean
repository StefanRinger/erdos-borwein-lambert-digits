import LambertDigits.Profiles.Adaptive.CenteredProfileGeometry
import LambertDigits.Profiles.Adaptive.GoodEventMoment
import LambertDigits.Profiles.Adaptive.TruncatedCounterMomentLimit
import LambertDigits.Profiles.Adaptive.WindowSmallExponentLimit
import LambertDigits.Profiles.Adaptive.CommonWindow

/-! # The uniform centered profile moment on the genuine common event -/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive
set_option backward.isDefEq.respectTransparency false
open LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Averages
open LambertDigits.Arithmetic.Model.PaperParameter (lambda nu)

/-- Paper: prop:bounded (Proposition F.33), Step 3.
The true factor count splits into its counter and the dependent remainder.
-/
theorem factorCountCenteredDistance {f : ℕ → ℕ} (hf : IsFactorCount f)
    (B : ℕ) (Y : ℝ) (n v : ℕ) (j : Offset (Window.offsets B Y)) :
    |(f (n + j.val) : ℝ) - (v : ℝ)| ≤
      |(count (Window.offsets B Y) (Window.primeWindow Y) n j : ℝ) - Window.mu Y| +
        |Window.mu Y - (v : ℝ)| + (Window.remainder f B Y n j : ℝ) := by
  have hread : (f (n + j.val) : ℝ) =
      (count (Window.offsets B Y) (Window.primeWindow Y) n j : ℝ) +
        (Window.remainder f B Y n j : ℝ) := by
    exact_mod_cast (Window.counterAddRemainder hf B Y n j).symm
  rw [hread]
  have he : (count (Window.offsets B Y) (Window.primeWindow Y) n j : ℝ) +
      (Window.remainder f B Y n j : ℝ) - (v : ℝ) =
      ((count (Window.offsets B Y) (Window.primeWindow Y) n j : ℝ) - Window.mu Y) +
        (Window.mu Y - (v : ℝ)) + (Window.remainder f B Y n j : ℝ) := by ring
  rw [he]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _)
      (by rw [abs_of_nonneg (Nat.cast_nonneg _)]))

/-- Paper: prop:bounded (Proposition F.33), Step 3.
A real positive width is selected internally. At the actual shifted
scales every centered profile coefficient has a uniform first absolute
moment on the literal common counter-and-remainder event.
-/
theorem ProfileClass.centeredProfileMomentEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {B : ℕ} (hB : 2 ≤ B)
    {f : ℕ → ℕ} (hf : IsFactorCount f)
    (v : ℕ → ℕ) (hv : Tendsto v atTop atTop) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hspread : ∀ i, s (v i) * sqrt (v i : ℝ) ≤ C₀) (t : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, 0 < M ∧
      ∀ᶠ i : ℕ in atTop, ∃ hY : 2 ≤ shiftedScale (v i) t,
        ∀ j : Offset (Window.offsets B (shiftedScale (v i) t)),
          (Window.sourceSample (shiftedScale (v i) t) hY).mean (fun n =>
            if Window.commonEvent B f ε (shiftedScale (v i) t) n then
              |(ψ (f (n + j.val)) : ℝ) - (ψ (v i) : ℝ)| else 0) ≤ M := by
  obtain ⟨C₁, hC₁, henv⟩ := hK.centeredValueExponentialBoundEventually C₀ hC₀
  let M₀ := windowGrowthBase c Γ
  have hM₀ : 1 < M₀ := hK.windowGrowthBaseGtOne
  have hlog : 0 < log M₀ := log_pos hM₀
  let A := 2 * log M₀
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let ε := 1 / (2 * (A + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hbudget : 2 * A * ε ≤ 3 := by
    have hden : 0 < A + 1 := by linarith
    have hle : A / (A + 1) ≤ 1 := (div_le_one hden).mpr (by linarith)
    have he : 2 * A * ε = A / (A + 1) := by dsimp [ε]; field_simp [hden.ne'] <;> ring
    rw [he]
    linarith
  let M := (C₁ * exp (log M₀ * (|t| + 1)) / 2) *
    (2 * exp (A ^ 2 + 1) + 1 + exp 1)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨ε, hε, M, hM, ?_⟩
  have hYtop := shiftedScaleTendsto hv t
  have hcenter := (shiftedPoissonCenterTendsto hv t).abs.eventually
    (ge_mem_nhds (show |t| < |t| + 1 by linarith))
  filter_upwards [hv.eventually henv, hv.eventually_ge_atTop 1,
    shiftedBandCentralEventually hv t,
    hYtop.eventually (Window.commonEventInclusions hf hε),
    Window.remainderSmallExponentialMomentEventually hB hf hv A t hA,
    Window.truncatedCounterMomentEventually hB hv A t ε hA hε.le hbudget,
    hcenter] with i henv hvi hband hinc hrest hcounter hcenter
  obtain ⟨hY, hrest⟩ := hrest
  obtain ⟨_, hcounter⟩ := hcounter
  refine ⟨hY, fun j => ?_⟩
  have hvpos : 0 < v i := by omega
  have hsqrt : 0 < sqrt (v i : ℝ) := sqrt_pos.2 (by exact_mod_cast hvpos)
  have hcenter' : |Window.mu (shiftedScale (v i) t) - (v i : ℝ)| ≤
      (|t| + 1) * sqrt (v i : ℝ) := by
    rw [abs_div, abs_of_pos hsqrt] at hcenter
    exact (div_le_iff₀ hsqrt).mp hcenter
  let S := Window.sourceSample (shiftedScale (v i) t) hY
  let Z := fun n => count (Window.offsets B (shiftedScale (v i) t))
    (Window.primeWindow (shiftedScale (v i) t)) n j
  let R := fun n => Window.remainder f B (shiftedScale (v i) t) n j
  let Φ := fun n => |(ψ (f (n + j.val)) : ℝ) - (ψ (v i) : ℝ)|
  let q := log M₀ / sqrt (v i : ℝ)
  let d := (|t| + 1) * sqrt (v i : ℝ)
  have hq : 0 ≤ q := div_nonneg hlog.le hsqrt.le
  have hpoint : ∀ n ∈ S.s, Window.commonEvent B f ε (shiftedScale (v i) t) n →
      Φ n ≤ C₁ * exp (q * (|(Z n : ℝ) - Window.mu (shiftedScale (v i) t)| + d + (R n : ℝ))) := by
    intro n hn hgood
    have hbandn := (hinc n hgood).2 j
    rw [shiftedScaleLambda] at hbandn
    have henvn := henv (f (n + j.val)) (hspread i) (hband _ hbandn)
    apply henvn.trans
    apply mul_le_mul_of_nonneg_left _ hC₁.le
    apply exp_le_exp.mpr
    have hdist := factorCountCenteredDistance hf B (shiftedScale (v i) t) n (v i) j
    have hdist' : |(f (n + j.val) : ℝ) - (v i : ℝ)| ≤
        |(Z n : ℝ) - Window.mu (shiftedScale (v i) t)| + d + (R n : ℝ) := by
      dsimp only [Z, R, d]
      linarith
    exact mul_le_mul_of_nonneg_left hdist' hq
  have hmean := sampleGoodExponentialMoment S
    (Window.commonEvent B f ε (shiftedScale (v i) t)) Z R Φ hC₁.le
    (fun n _ hgood => hgood.1 j) hpoint
  have hq2 : 2 * q = A / sqrt (v i : ℝ) := by dsimp [q, A]; ring
  have hqd : q * d = log M₀ * (|t| + 1) := by
    dsimp [q, d]
    field_simp [hsqrt.ne']
  rw [hq2, hqd] at hmean
  exact hmean.trans (mul_le_mul_of_nonneg_left (add_le_add (hcounter j) (hrest j)) (by positivity))

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.factorCountCenteredDistance
#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.centeredProfileMomentEventually
