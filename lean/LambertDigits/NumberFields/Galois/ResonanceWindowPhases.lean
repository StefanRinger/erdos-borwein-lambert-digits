import LambertDigits.NumberFields.Galois.ResonanceWindowSelection
import LambertDigits.NumberFields.Galois.ResonanceWindowSchema
import LambertDigits.NumberFields.Galois.WindowStartSelection

/-! # Absolute window phases with the original initial weights -/
noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model LambertDigits.Poisson.Hits
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Galois.PartiallyActiveWindow
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
open PartiallyActiveField

def absoluteWindows (r C G R q : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (b : ℤ) :
    Finset (Fin (R * G) → Fin (cellCount r C Y η * G)) :=
  WindowSelection.windows (words Y η) (r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (r * ell Y) R G q (fun a => (r : ℤ) * coverIndex a s.val) b

theorem absoluteWindows_subset (r C G R q : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (b : ℤ) :
    absoluteWindows r C G R q Y η s b ⊆ windows r C G R Y η :=
  WindowSelection.windows_subset _ _ _ _ _ _ _ _

theorem absoluteWindows_eventually (r C G R q : ℕ) (hr : 0 < r)
    (hG : 0 < G) (hR : 0 < R) (hq : 0 < q) (η : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Fin (Q Y), ∀ b : ℤ,
      ((windows r C G R Y η).card : ℝ) / (2 * (q : ℝ)) ≤
        (absoluteWindows r C G R q Y η s b).card := by
  filter_upwards [physical_window_width r C hr (R + 2 * q ^ 2)] with Y hwide
  intro s b
  apply WindowSelection.windows_density _ _ _ _ _ _ _ _ hR hG hq
  omega

/-- Arbitrary predetermined absolute phases retain the joint window
limit. This includes offset r*ceil(n/a) and any prescribed time phase. -/
theorem absolute_window_error_tendsto {r C G R q : ℕ} (hr : 0 < r)
    (hG : 0 < G) (hR : 0 < R) (hq : 0 < q) {η : ℝ}
    {l : Filter ℝ} (hl : l ≤ atTop)
    (F : ∀ Y, LambertDigits.Probability.ReadField (Fin (Q Y)) (cellCount r C Y η * G) (k C Y))
    (lam : ∀ Y, Fin (Q Y) → Fin (cellCount r C Y η * G) → ℝ)
    (θ : ℝ → Fin (R * G) → ℝ) (b : ∀ Y, Fin (Q Y) → ℤ)
    (hfull : Tendsto (fun Y => LambertDigits.Poisson.Hits.windowErrorFamily (F Y)
      (fun _ => windows r C G R Y η) (lam Y) (θ Y)) l (𝓝 0)) :
    Tendsto (fun Y => LambertDigits.Poisson.Hits.windowErrorFamily (F Y)
      (fun s => absoluteWindows r C G R q Y η s (b Y s)) (lam Y) (θ Y)) l (𝓝 0) := by
  apply WindowSelection.window_error_subset_tendsto F
    (fun Y _ => windows r C G R Y η)
    (fun Y s => absoluteWindows r C G R q Y η s (b Y s)) lam θ
    (2 * (q : ℝ)) (by positivity) _ hfull
  filter_upwards [(absoluteWindows_eventually r C G R q hr hG hR hq η).filter_mono hl]
    with Y hY
  exact ⟨fun s => absoluteWindows_subset r C G R q Y η s (b Y s), fun s => hY s (b Y s)⟩

/-- The same phase restriction is valid for the already restored,
nonnegative arithmetic vector error, with no second restoration step. -/
theorem absolute_arithmetic_error_tendsto {r C G R q : ℕ} (hr : 0 < r)
    (hG : 0 < G) (hR : 0 < R) (hq : 0 < q) {η : ℝ}
    {l : Filter ℝ} (hl : l ≤ atTop)
    (err : ∀ Y, Fin (Q Y) → (Fin (R * G) → Fin (cellCount r C Y η * G)) → ℝ)
    (herr : ∀ Y s v, 0 ≤ err Y s v) (b : ∀ Y, Fin (Q Y) → ℤ)
    (hfull : Tendsto (fun Y => ∑ s : Fin (Q Y), initialWeight Y s *
      ((∑ v ∈ windows r C G R Y η, err Y s v) / (windows r C G R Y η).card)) l (𝓝 0)) :
    Tendsto (fun Y => ∑ s : Fin (Q Y), initialWeight Y s *
      ((∑ v ∈ absoluteWindows r C G R q Y η s (b Y s), err Y s v) /
        (absoluteWindows r C G R q Y η s (b Y s)).card)) l (𝓝 0) := by
  apply WindowSelection.weighted_nonneg_mean_subset_tendsto
    (fun Y => initialWeight Y) initial_weight_nonneg
    (fun Y _ => windows r C G R Y η)
    (fun Y s => absoluteWindows r C G R q Y η s (b Y s)) err herr
    (2 * (q : ℝ)) (by positivity) _ hfull
  filter_upwards [(absoluteWindows_eventually r C G R q hr hG hR hq η).filter_mono hl]
    with Y hY
  exact ⟨fun s => absoluteWindows_subset r C G R q Y η s (b Y s), fun s => hY s (b Y s)⟩

#print axioms absoluteWindows_eventually
#print axioms absolute_window_error_tendsto
#print axioms absolute_arithmetic_error_tendsto
end LambertDigits.NumberFields.Galois.PartiallyActiveWindow
