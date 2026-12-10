import LambertDigits.Resonance.ColourPivots
import LambertDigits.Resonance.ColourAtoms
import LambertDigits.Resonance.ColourHits
import LambertDigits.Resonance.PositiveInterface
import LambertDigits.Resonance.Coverage

/-! # The tagged exchange for one colour with positive mass share -/

noncomputable section
open Filter Real Finset
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Colour
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters

variable (d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))) {r : ℕ} {κ : ℝ}
local notation "S" => scales d r κ
local notation "B" => (2 : ℕ) ^ r
local notation "π₀" => Scales.colourPivot (scales d r κ) d
local notation "C" => paperData d (B) (Scales.θ (scales d r κ)) (π₀)

theorem atoms (hB : 0 < (B)) (h : (S).Valid d) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hshare : ∀ᶠ Y : ℕ in atTop, κ * mu d.majorantModel Y ≤ d.classWindowMass (Y : ℝ) 0)
    (F : SiteFunction (C))
    (hF : OnCleanSites d (B) (S).θ (π₀) 0 (fun n => (n : ℤ)) F) :
    LocalAtoms (C) F hB := by
  have ht := mu_tendsto d.majorantModel
  filter_upwards [h.eventually_good, budgets d h, hshare, ht.eventually_gt_atTop 0,
    (Real.tendsto_sqrt_atTop.comp ht).eventually_ge_atTop (12 / κ)]
    with Y hy hb h₀ hμ hb'
  intro l _ b word e
  let P := (S).grid d Y
  let W := siteRecord d (B) (S).θ (π₀) Y l b
  let v := MembershipParameters.center d Y
  have heq : (C).pivotCounts Y l b = P.colourPivots (C) Y l W v hy.valid :=
    (S).colourPivot_eq d hy.valid l b
  rw [heq]
  refine P.colour_marginal_atom (C) Y l W v F b hB rfl hy.valid ?_ hb.1 hb.2
    (hF Y l b) word e
  have hmean := (C).mean_eq_classWindowMass (paperData_parameters d (B) (S).θ (π₀)) Y
  have hsum : (C).mean Y 0 + (C).mean Y 1 = mu d.majorantModel Y := by
    rw [hmean 0, hmean 1, ← Fin.sum_univ_two]
    exact d.sum_classWindowMass Y
  have hbig : 12 * sqrt (mu d.majorantModel Y) ≤ κ * mu d.majorantModel Y := by
    have hh : 12 ≤ κ * sqrt (mu d.majorantModel Y) := by
      rw [mul_comm]
      exact (div_le_iff₀ hk).mp hb'
    have hm := mul_le_mul_of_nonneg_right hh (sqrt_nonneg (mu d.majorantModel Y))
    rwa [mul_assoc, Real.mul_self_sqrt hμ.le] at hm
  have hH : (P.H : ℝ) ≤ κ / 100 * sqrt (mu d.majorantModel Y) :=
    Nat.floor_le (by positivity : 0 ≤ κ / 100 * sqrt (mu d.majorantModel Y))
  have hL : 8 * (P.L₀ : ℝ) ≤ P.H := by
    have h1 : (S).t = 1 := rfl
    simpa only [h1, Nat.cast_one, mul_one] using! hy.hL
  intro c
  rw [hsum]
  apply Band.regular _ hy.valid _ _ _ hL hk hk' hμ _ hbig hH
  · change ((1 : ℕ) : ℝ) * (mu d.majorantModel Y + Scales.vbar d Y) = _
    have hv : Scales.vbar d Y = v 0 + v 1 := Fin.sum_univ_two _
    rw [Nat.cast_one, one_mul, hv, Int.cast_add, add_assoc]
  · intro i
    change |((W c.1 i.val).outsideClassCount 0 : ℝ) - (v 0 : ℝ)| ≤ P.L₀
    exact_mod_cast (mem_filter.mp i.property).2.2 0
  · intro i
    change |((W c.1 i.val).outsideClassCount 1 : ℝ) - (v 1 : ℝ)| ≤ P.L₀
    exact_mod_cast (mem_filter.mp i.property).2.2 1
  · rw [← hmean 0] at h₀
    linarith

end LambertDigits.Resonance.Lattice.Colour

namespace LambertDigits.Resonance.Lattice

theorem positiveCards : PositiveCards := by
  intro r hr hB d κ hk hk' hshare
  let S := Colour.scales d r κ
  have h : S.Valid d := Colour.valid d hr hk hk'
  exact ⟨S.θ, S.colourPivot d, h.positive.and h.theta_small,
    h.coverage (S.colourPivot d) (S.colourModel d) (S.colourReserve d)
      (Colour.hits d h hk hk' hshare) (S.colour_dominates d h rfl),
    Colour.atoms d (by omega) h hk hk' hshare⟩

#print axioms positiveCards

end LambertDigits.Resonance.Lattice
