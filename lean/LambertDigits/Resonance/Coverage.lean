import LambertDigits.Resonance.CoverageCells
import LambertDigits.Resonance.CoverageRates

/-! # Coverage of the profile model by lattice cards -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Scales.Valid
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters
variable {rank : ℕ} {a : Fin rank → ℕ} {S : Scales} {d : MultiValueData a}
local notation "B" => S.c ^ S.r

/-- The pointwise row comparison is the only input involving the actual selection.
The lower estimate counts model hits on the deterministic base before averaging
the arithmetic deletions. -/
theorem coverage (h : S.Valid d) (pivot : PaperSelection d B S.θ)
    (q : ℕ → ℕ → (Fin rank → ℕ) → Option ℤ) (R : ℕ → ℤ → Set (Option ℤ))
    (hhits : ∀ᶠ Y in atTop, (S.grid d Y).Hits (d.classWindowMass Y) (q Y) (R Y)
      (S.t * S.concentration))
    (hdom : S.Dominates d pivot q R) :
    (paperData d B S.θ pivot).CardCoverage B := by
  let C := paperData d B S.θ pivot
  obtain ⟨A, hA, hmask⟩ := S.exclusion_eventually d pivot h
  apply C.cardCoverage_of_meanScore_lower B (S.lower d A) (h.lower_tendsto hA)
  filter_upwards [h.eventually_good, hhits, hdom, hmask, AP_size_eventually d.majorantModel,
    (ell_tendsto d.majorantModel).eventually_gt_atTop 0,
    MembershipParameters.memberOutBound_nonneg_eventually d hA] with Y hy hh hd hm hN hL hp
  let P := S.grid d Y
  let ρ := varrho d.majorantModel Y
  let pout := MembershipParameters.memberOutBound d A Y
  have hP := paperData_parameters d B S.θ pivot
  have hQ : 0 < C.Q Y := Q_pos d.majorantModel Y
  have hN' : 2 * C.Q Y ≤ C.scale Y := by
    unfold C
    rw [hP.Q_eq, ModelData.scale_eq_actual _ hP]
    exact hN
  have hD : 0 < Fintype.card (C.Dilation Y) := by
    rw [Fintype.card_coe, Nat.card_Ioc]
    change 0 < d.dilationNat Y - d.dilationNat Y / 2
    have := d.dilationNat_pos Y
    omega
  have hcost : 0 ≤ P.cost ρ pout := by
    have hτ : 0 < P.threshold := hy.valid.hτ
    exact mul_nonneg (mul_nonneg (by positivity) hy.hρ.le) hp
  have hc := P.mean_lower C Y hy.valid hQ hN' (S.count d pivot q R Y)
    (fun _ _ _ _ => P.modelCount_le _ _ _ _ _)
    (fun s hs z r => hd s hs (C.remainder Y s z.1) z.2 r)
    hcost (S.cell_lower d pivot q R h hy hN' hp hm hh)
  exact P.normalized_score C Y hy.valid hL hD hQ hN' h.hc hy.hθ hy.hθ'
    hy.hρ h.reserve_pos hp rfl hc

#print axioms coverage
end LambertDigits.Resonance.Lattice.Scales.Valid
