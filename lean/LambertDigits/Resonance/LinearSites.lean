import LambertDigits.Resonance.LinearSelection

/-! # Exact membership for the auxiliary coefficient -/

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.MultiValue.Model.Exponential.AdaptiveParameters
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Resonance.Geometry.Converse

variable (d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))) (B : ℕ) (θ : ℕ → ℝ)
local notation "C" => masked d B θ
local notation "Z" => zeroPaperSelection d B θ

theorem masked_parameters : (C).PaperParameters B :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

variable (Y s : ℕ) (w : (masked d B θ).Remainder Y s) (r : (masked d B θ).Dilation Y)
  (j : ↥(Ioc 0 ((masked d B θ).J Y)))

theorem masked_coefficient
    (h : SiteMember d B θ Z Y s w (MembershipParameters.center d Y) (L0 d Y) r j) :
    (C).coefficient Y s w r j = (d.coeff 1 : ℝ) * ∏ b, (2 : ℝ) ^
      (siteRecord d B θ Z Y s w r j).outsideClassCount b := by
  exact ite_eq_left h

theorem masked_member :
    (C).PaperMember Y s w (MembershipParameters.center d Y) (L0 d Y) r j ↔
      SiteMember d B θ Z Y s w (MembershipParameters.center d Y) (L0 d Y) r j := by
  constructor
  · rintro ⟨_,e,he,_⟩
    by_contra hn
    have hz : (C).coefficient Y s w r j = 0 := ite_eq_right hn
    rw [hz] at he
    refine mul_ne_zero (exceptional_constant_ne_zero d) ?_ he.symm
    exact prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (by norm_num)
  · intro h
    refine ⟨h.1, fun b => ((siteRecord d B θ Z Y s w r j).outsideClassCount b : ℤ), ?_, h.2.2⟩
    rw [masked_coefficient d B θ Y s w r j h]
    simp only [Nat.cast_ofNat, zpow_natCast]

theorem pivot_eq (params : ℕ → SelectionParameters 2) (x : (C).Source Y) :
    (Exponential.paperData d B θ (pivot d B θ params)).pivotCounts Y s w x =
      pivots (C) Y s w (params Y) x :=
  paperData_finiteSelection_pivot d B θ _ Y s w x

end LambertDigits.Resonance.Lattice.Linear
