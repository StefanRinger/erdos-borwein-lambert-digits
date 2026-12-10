import LambertDigits.Resonance.SplitPivot
import LambertDigits.Resonance.SplitLimits
import LambertDigits.Resonance.ProfileCards

/-! # The two-class word estimate and the common coverage input -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential

namespace LambertDigits.Resonance.Lattice.SplitPoisson

variable {c r t : ℕ} (d : MultiValueData (fun _ : Fin 2 => c ^ t))
local notation "S" => scales d c r t
local notation "B" => c ^ r
local notation "π₀" => pivot d (S)
local notation "C" => paperData d (B) (Scales.θ (S)) (π₀)

theorem local_atoms (hB : 0 < (B)) (h : (S).Valid d)
    (hfits : ∀ᶠ Y in atTop, ∃ D, uses d (S) Y D) (F : SiteFunction (C))
    (hF : OnCleanSites d (B) (S).θ (π₀) 0 (fun n => (n : ℤ)) F) :
    LocalAtoms (C) F hB := by
  filter_upwards [hfits, eventually_geometry d h] with Y hf hg
  intro s _ w word e
  obtain ⟨hm, hc⟩ := hf.choose_spec
  have he := (C).mean_eq_classWindowMass (paperData_parameters d (B) (S).θ (π₀)) Y
  have eq : (C).pivotCounts Y s w =
      pivotCounts ((S).grid d Y) hf.choose (C) Y s (siteRecord d (B) (S).θ (π₀) Y s w)
        (MembershipParameters.center d Y) := pivot_eq d (S) hf s w
  rw [eq]
  exact local_atom (C) Y s (siteRecord d (B) (S).θ (π₀) Y s w)
    (MembershipParameters.center d Y) F w hB (hg _ hm) (fun _ => rfl)
    (hF Y s w) ((he 0).trans hm.left) ((he 1).trans hm.right) (cap_eq d hm hc) word e

/-- The only common input is the expected score bound for the chosen
pivots. The atom estimate and dominance refer to exactly those pivots. -/
theorem cards_of_coverage (hB : 2 ≤ (B)) (h : (S).Valid d)
    (hm : ∀ᶠ Y : ℕ in atTop, 2 ≤ d.classWindowMass Y 0 ∧ 2 ≤ d.classWindowMass Y 1)
    (hcov : (S).Dominates d (π₀) ((S).splitCardModel d) (fun _ _ => Set.univ) →
      (C).CardCoverage (B)) :
    CardInputs d hB 0 (fun n => (n : ℤ)) := by
  have hfits : ∀ᶠ Y in atTop, ∃ D, uses d (S) Y D := h.split_fits rfl hm
  exact ⟨(S).θ, π₀, h.positive.and h.theta_small, hcov (dominates d (S) hfits),
    local_atoms d (by omega) h hfits⟩

end LambertDigits.Resonance.Lattice.SplitPoisson
