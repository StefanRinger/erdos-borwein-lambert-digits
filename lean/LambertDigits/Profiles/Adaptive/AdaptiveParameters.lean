import LambertDigits.Profiles.Adaptive.Definitions
import LambertDigits.Arithmetic.Model.Parameter
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The adaptive parameter order of Proposition

The profile is read at floor(lambda), then its available spread determines
chi, u, and finally D. The remaining arithmetic frame is chosen only after D.
No original two-thirds-width profile class is used.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Profiles.Adaptive.Adaptive

abbrev lambda := LambertDigits.Arithmetic.Model.PaperParameter.lambda
abbrev nu := LambertDigits.Arithmetic.Model.PaperParameter.nu
abbrev ell := LambertDigits.Arithmetic.Model.PaperParameter.ell

/-- Paper: prop:positive (Proposition F.32), the actual central index.
-/
def profileIndex (Y : ℝ) : ℕ := ⌊lambda Y⌋₊

/-- Paper: prop:positive (Proposition F.32), the slope chosen before D.
-/
def initialSlope (s : ℕ → ℝ) (Y : ℝ) : ℝ := s (profileIndex Y)

/-- Paper: prop:positive (Proposition F.32), the capped available spread A₀.
-/
def availableSpread (s : ℕ → ℝ) (Y : ℝ) : ℝ :=
  sqrt (lambda Y) * min (initialSlope s Y) 1

/-- Paper: prop:positive (Proposition F.32), chi=log(A₀).
-/
def chi (s : ℕ → ℝ) (Y : ℝ) : ℝ := log (availableSpread s Y)

/-- Paper: prop:positive (Proposition F.32), u=sqrt(chi).
-/
def radius (s : ℕ → ℝ) (Y : ℝ) : ℝ := sqrt (chi s Y)

/-- Paper: prop:positive (Proposition F.32), D=floor(exp(sqrt(u))).
-/
def dilation (s : ℕ → ℝ) (Y : ℝ) : ℕ := ⌊exp (sqrt (radius s Y))⌋₊

/-- Paper: prop:positive (Proposition F.32), the sample scale after D.
-/
def sampleScale (s : ℕ → ℝ) (Y : ℝ) : ℝ := (dilation s Y : ℝ) * Y

/-- Paper: prop:positive (Proposition F.32), L₀=ceil(u^(9/10)).
-/
def blockMargin (s : ℕ → ℝ) (Y : ℝ) : ℕ :=
  ⌈(radius s Y) ^ (9 / 10 : ℝ)⌉₊

/-- Paper: prop:positive (Proposition F.32), H₀ is also the initial cutoff.
-/
def initialCutoff (B : ℕ) (Y : ℝ) : ℕ := ⌈4 * lambda Y / log (B : ℝ)⌉₊

/-- Paper: prop:positive (Proposition F.32), the extended word length.
-/
def extendedLength (B : ℕ) (Y : ℝ) : ℕ := ell Y + initialCutoff B Y

/-- Paper: prop:positive (Proposition F.32), the central integer tends to infinity.
-/
theorem profileIndexTendsto : Tendsto profileIndex atTop atTop :=
  tendsto_nat_floor_atTop.comp LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto

/-- Paper: prop:positive (Proposition F.32), eventual nonnegative central slope.
-/
theorem initialSlopeNonneg {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) :
    ∀ᶠ Y : ℝ in atTop, 0 ≤ initialSlope s Y := by
  filter_upwards [profileIndexTendsto.eventually_ge_atTop N] with Y hY
  exact hK.slopeNonneg _ hY

/-- Paper: prop:positive (Proposition F.32), capping the slope preserves
divergence of the available spread through every real scale.
-/
theorem availableSpreadTendsto {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (availableSpread s) atTop atTop := by
  have hspread : Tendsto (fun Y : ℝ => initialSlope s Y * sqrt (lambda Y))
      atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ (hs.comp profileIndexTendsto)
    filter_upwards [initialSlopeNonneg hK,
      LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_ge_atTop 0] with Y hsY hY
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.floor_le hY)) hsY
  have hsqrt := Real.tendsto_sqrt_atTop.comp LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto
  refine Filter.tendsto_atTop.mpr ?_
  intro b
  filter_upwards [hspread.eventually_ge_atTop b, hsqrt.eventually_ge_atTop b]
    with Y hsp hsq
  dsimp only [availableSpread]
  rw [mul_min_of_nonneg _ _ (sqrt_nonneg _), mul_one]
  exact le_min (by simpa only [mul_comm] using hsp) hsq

/-- Paper: prop:positive (Proposition F.32), the cap controls the logarithmic scale.
-/
theorem availableSpreadLeSqrt (s : ℕ → ℝ) (Y : ℝ) :
    availableSpread s Y ≤ sqrt (lambda Y) := by
  simpa only [availableSpread, mul_one] using
    mul_le_mul_of_nonneg_left (min_le_right (initialSlope s Y) 1) (sqrt_nonneg _)

/-- Paper: prop:positive (Proposition F.32), chi diverges.
-/
theorem chiTendsto {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (chi s) atTop atTop :=
  Real.tendsto_log_atTop.comp (availableSpreadTendsto hK hs)

/-- Paper: prop:positive (Proposition F.32), chi ≤ nu/2 eventually.
-/
theorem chiLeHalfNu {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, chi s Y ≤ nu Y / 2 := by
  filter_upwards [(availableSpreadTendsto hK hs).eventually_gt_atTop 0,
    LambertDigits.Arithmetic.Model.PaperParameter.lambda_tendsto.eventually_gt_atTop 0] with Y hA hlam
  have h := Real.log_le_log hA (availableSpreadLeSqrt s Y)
  simpa only [chi, Real.log_sqrt hlam.le, nu, LambertDigits.Arithmetic.Model.PaperParameter.nu] using h

/-- Paper: prop:positive (Proposition F.32), the central radius diverges.
-/
theorem radiusTendsto {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (radius s) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (chiTendsto hK hs)

/-- Paper: prop:positive (Proposition F.32), the dilation is always positive.
-/
theorem dilationPos (s : ℕ → ℝ) (Y : ℝ) : 0 < dilation s Y := by
  apply Nat.floor_pos.mpr
  exact Real.one_le_exp_iff.mpr (sqrt_nonneg _)

/-- Paper: prop:positive (Proposition F.32), D tends to infinity.
-/
theorem dilationTendsto {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (dilation s) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (radiusTendsto hK hs)))

/-- Paper: prop:positive (Proposition F.32), the sample scale diverges.
-/
theorem sampleScaleTendsto {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (sampleScale s) atTop atTop :=
  (tendsto_natCast_atTop_atTop.comp (dilationTendsto hK hs)).atTop_mul_atTop₀ tendsto_id

/-- Paper: prop:positive (Proposition F.32), L₀ tends to infinity.
-/
theorem blockMarginTendsto {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    Tendsto (blockMargin s) atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp (radiusTendsto hK hs))

/-- Paper: prop:positive (Proposition F.32), D remains below the
original frame bound exp(sqrt(nu)).
-/
theorem dilationLeFrameBound {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ Y : ℝ in atTop, dilation s Y ≤ LambertDigits.Arithmetic.Model.PaperParameter.D Y := by
  filter_upwards [chiLeHalfNu hK hs,
    LambertDigits.Arithmetic.Model.PaperParameter.nu_tendsto.eventually_ge_atTop 1] with Y hchi hnu
  apply Nat.floor_mono
  apply Real.exp_le_exp.mpr
  apply Real.sqrt_le_sqrt
  have hχ : chi s Y ≤ nu Y := by linarith
  have hr : Real.sqrt (nu Y) ≤ nu Y := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · linarith
    · nlinarith
  exact (Real.sqrt_le_sqrt hχ).trans hr

end LambertDigits.Profiles.Adaptive.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.availableSpreadTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.dilationTendsto
#print axioms LambertDigits.Profiles.Adaptive.Adaptive.dilationLeFrameBound
