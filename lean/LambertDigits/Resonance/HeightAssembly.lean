import LambertDigits.Resonance.Coverage
import LambertDigits.Resonance.HeightAtoms
import LambertDigits.Resonance.HeightPivots
import LambertDigits.Resonance.HeightLimits
import LambertDigits.Resonance.ProfileCards

/-! # One-class input to the normality frame -/

noncomputable section
open Filter Real
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Height
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters
open LambertDigits.Profiles.Adaptive

variable {c r t : ℕ} (d : MultiValueData (fun _ : Fin 1 => c ^ t))
  {δ w Γ : ℝ} {ψ : ℕ → ℤ} {N : ℕ} {s : ℕ → ℝ}

def scales (r : ℕ) (w Γ δ : ℝ) : Scales :=
  let ε := min 1 (w / 10)
  let k := fun Y => δ / (2 * log c) * nu d.majorantModel Y
  let hit := stripConstant t (ε / 2)
  let a := hit / t / (16 * r)
  ⟨c,r,t,ε,8 * t + 7,hit,k,fun Y => costConstant Γ a / varrho d.majorantModel Y *
      exp (-k Y * log c)⟩

local notation "S" => scales d r w Γ δ
local notation "B" => c ^ r
local notation "π₀" => Scales.profilePivot (S) d
local notation "C" => paperData d (B) (Scales.θ (S)) (π₀)

theorem valid (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (hδ : 0 < δ)
    (hw : 0 < w) (hΓ : 1 ≤ Γ) : (S).Valid d := by
  have hq : 1 < (c : ℝ) := by exact_mod_cast hc
  have hl := log_pos hq
  have he : 0 < min 1 (w / 10) := by positivity
  have hh := stripConstant_pos ht (half_pos he)
  have ha : 0 < stripConstant t (min 1 (w / 10) / 2) / t / (16 * r) := by
    have ht' : 0 < t := ht
    have hr' : 0 < r := hr
    positivity
  exact Scales.valid_profile d hc hr ht he (min_le_left _ _)
    (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 7)) hh
    (by positivity : 0 < δ / (2 * log c)) (costConstant_pos hΓ ha)

theorem atoms (hB : 0 < (B)) (h : (S).Valid d) (hδ : 0 < δ) (hd : δ ≤ 1/4)
    (hN : 1 ≤ N) (hp : ProfileClass ψ N w Γ s) (hm : MonotoneOn ψ (Set.Ici N))
    (hs : ∀ n : ℕ, N ≤ n → (n : ℝ) ^ (δ - 1/2) ≤ s n)
    (F : SiteFunction (C)) (hF : OnCleanSites d (B) (S).θ (π₀) 0 ψ F) :
    LocalAtoms (C) F hB := by
  have hg : 7 ≤ (S).guard := le_add_of_nonneg_left (by positivity : 0 ≤ 8 * (t : ℝ))
  have he : (S).ε ≤ w / 10 := min_le_right _ _
  filter_upwards [h.eventually_good, h.budgets he hg (fun _ => rfl) (fun _ => rfl)
    hδ hd hN hp hs] with Y hy hb
  obtain ⟨n,ho,hb⟩ := hb
  intro l _ b word e
  let P := (S).grid d Y
  have hmean : (C).mean Y 0 = mu d.majorantModel Y := by
    have heq := d.sum_classWindowMass Y
    rw [Fin.sum_univ_one] at heq
    exact ((C).mean_eq_classWindowMass (paperData_parameters d (B) (S).θ (π₀)) Y 0).trans heq
  have hv : Scales.vbar d Y = MembershipParameters.center d Y 0 := Fin.sum_univ_one _
  have hreg : P.Regular ((C).mean Y 0) (MembershipParameters.center d Y 0) := by
    rw [hmean, ← hv]
    refine ⟨hy.valid, rfl, hy.hsmall, hy.hbulk, ?_⟩
    have hpos : 0 < ((S).H d Y : ℝ) := Nat.cast_pos.mpr hy.valid.hH
    linarith [hy.hsmall, Nat.cast_nonneg (α := ℝ) (L0 d.majorantModel Y)]
  rw [← hmean, hv] at ho
  have heq : (C).pivotCounts Y l b =
      P.pivots (C) Y l (siteRecord d (B) (S).θ (π₀) Y l b)
        (MembershipParameters.center d Y) hy.valid := (S).profilePivot_eq d hy.valid l b
  rw [heq]
  have hc : 0 < c := lt_of_lt_of_le (by decide : 0 < 2) h.hc
  exact P.marginal_atom (C) Y l (siteRecord d (B) (S).θ (π₀) Y l b)
    (MembershipParameters.center d Y) F b hB hc rfl rfl hreg ho hb hp hm (hF Y l b) word e

end LambertDigits.Resonance.Lattice.Height

namespace LambertDigits.Resonance.Lattice

theorem profileCards : ProfileCards := by
  intro c r t hc hr ht hB d δ hδ hd ψ N w Γ s hN hp hm hs
  let S := Height.scales d r w Γ δ
  have h : S.Valid d := Height.valid d hc hr ht hδ hp.widthPos hp.gammaGeOne
  have hhit : S.hit = stripConstant S.t (S.ε / 2) := rfl
  exact ⟨S.θ, S.profilePivot d, h.positive.and h.theta_small,
    h.coverage (S.profilePivot d) (S.profileCardModel d) (S.profileReserve d)
      (h.profile_hits hhit) (S.profile_dominates d h),
    Height.atoms d (by omega) h hδ hd hN hp hm hs⟩

#print axioms profileCards

end LambertDigits.Resonance.Lattice
