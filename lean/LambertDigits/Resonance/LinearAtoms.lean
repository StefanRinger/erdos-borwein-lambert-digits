import LambertDigits.Resonance.LinearMarginal
import LambertDigits.Resonance.LinearSites

/-! # The local atom bound at the selected clean sites -/

noncomputable section
open Finset Filter
open scoped Classical
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters
open LambertDigits.Digits.Foundation.EntropyTransfer

theorem atoms (d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))) (B : ℕ) (θ : ℕ → ℝ)
    (params : ℕ → SelectionParameters 2) (hB : 0 < B) {κ c₀ : ℝ}
    (hbudget : ∀ᶠ Y in atTop, Budget (masked d B θ) B Y (params Y) κ c₀)
    (hcenter : ∀ Y, (params Y).center = MembershipParameters.center d Y)
    (hL : ∀ Y, (params Y).L0 = L0 d Y)
    (F : SiteFunction (paperData d B θ (pivot d B θ params)))
    (hF : OnCleanSites d B θ (pivot d B θ params) 0 (fun n => (n : ℤ)) F) :
    LocalAtoms (paperData d B θ (pivot d B θ params)) F hB := by
  filter_upwards [hbudget] with Y hK
  intro s _ w word e
  let C := masked d B θ
  let P := params Y
  let Z := zeroPaperSelection d B θ
  let V := fun (c : C.ActualCell Y P) (u : C.ActualCellSites Y s w P c) =>
    (siteRecord d B θ Z Y s w c.1 u.val).outsideClassCount 0
  have hm (c : C.ActualCell Y P) (u : C.ActualCellSites Y s w P c) :
      SiteMember d B θ Z Y s w (MembershipParameters.center d Y) (L0 d Y) c.1 u.val := by
    apply (masked_member d B θ Y s w c.1 u.val).mp
    have h := ((C.mem_actualCellMembers Y s w P c.1 c.2 u.val).mp u.property).2
    unfold P at h
    rw [hcenter, hL] at h
    exact h
  have heq : (paperData d B θ (pivot d B θ params)).pivotCounts Y s w =
      pivots C Y s w P := funext (pivot_eq d B θ Y s w params)
  rw [heq]
  refine marginal C Y s w P V F hB hK ?_ ?_ word e
  · intro c u
    rw [show P.center = _ from hcenter Y, show P.L0 = _ from hL Y]
    exact_mod_cast (hm c u).2.2 0
  · intro c u z
    rw [hF Y s w c.1 u.val z (hm c u).2.1, masked_coefficient d B θ Y s w c.1 u.val (hm c u)]
    let W := (siteRecord d B θ Z Y s w c.1 u.val).outsideClassCount
    change pureValue d 0 (fun n => (n : ℤ)) W z =
      ((z 0 : ℝ) + W 0) * ((d.coeff 1 * ∏ b, (2 : ℝ) ^ W b) * ∏ b, (2 : ℝ) ^ z b)
    simp only [pureValue, Int.cast_natCast]
    simp only [pow_add, Finset.prod_mul_distrib, Nat.cast_add,
      Nat.cast_ofNat]
    ring

end LambertDigits.Resonance.Lattice.Linear
