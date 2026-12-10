import LambertDigits.Resonance.CoverageNormalized

/-! # Arithmetic and Poisson inputs to a common cell estimate -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Scales
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters
open LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Resonance.Geometry.Converse

variable {rank : ℕ} {a : Fin rank → ℕ} (S : Scales) (d : MultiValueData a)
  (pivot : PaperSelection d (S.c ^ S.r) S.θ)
  (q : ℕ → ℕ → (Fin rank → ℕ) → Option ℤ) (R : ℕ → ℤ → Set (Option ℤ))
local notation "B" => S.c ^ S.r
local notation "C" => paperData d B S.θ pivot

def count (Y : ℕ) : Grid.Count C Y := fun s r u z =>
  (S.grid d Y).modelCount u (S.retained d pivot Y s ((C).remainder Y s z.1) r u)
    (q Y) (R Y) ((C).rowSource Y s r z.2)

theorem cell_lower (h : S.Valid d) {Y : ℕ} (hy : S.Good d Y)
    (hN : 2 * (C).Q Y ≤ (C).scale Y)
    {A : ℝ} (hp : 0 ≤ MembershipParameters.memberOutBound d A Y)
    (hm : S.Exclusion d pivot A Y)
    (hh : (S.grid d Y).Hits (d.classWindowMass Y) (q Y) (R Y) (S.t * S.concentration))
    (r : (C).Dilation Y) (u : ℤ) (hu : u ∈ (S.grid d Y).cells ((C).L Y)) :
    let P := S.grid d Y
    let ρ := varrho d.majorantModel Y
    (P.blocks : ℝ) * (1 - P.loss S.concentration ρ) -
      P.cost ρ (MembershipParameters.memberOutBound d A Y) * P.length u ≤
      Grid.cellAverage C Y (S.count d pivot q R Y) r u := by
  let P := S.grid d Y
  let ρ := varrho d.majorantModel Y
  let pout := MembershipParameters.memberOutBound d A Y
  have hP := paperData_parameters d B S.θ pivot
  have hQ : 0 < (C).Q Y := Q_pos d.majorantModel Y
  have hJ : (C).L Y ≤ (C).J Y := Nat.le_add_right _ _
  have hr := (C).dilation_pos r
  have hdiv : (r : ℕ) * roughPeriod ((C).D Y) ∣ (C).Q Y :=
    dilation_mul_roughPeriod_dvd_modulus hr (mem_Ioc.mp r.property).2
  have hρ : roughDensity ((C).D Y) = ρ := by rw [roughDensity_eq]; rfl
  have hh' : P.Hits ((C).mean Y) (q Y) (R Y) (P.t * S.concentration) := by
    rw [show (C).mean Y = d.classWindowMass Y from funext ((C).mean_eq_classWindowMass hP Y)]
    exact hh
  let V := fun s : Fin ((C).Q Y) => ∑' z, (C).coupling Y s z *
    (S.count d pivot q R Y s r u z : ℝ)
  have hV (s : Fin ((C).Q Y)) : 0 ≤ V s :=
    tsum_nonneg fun z => mul_nonneg ((C).coupling_nonneg Y s hQ hN z) (Nat.cast_nonneg _)
  have hcov := P.coverage_mean hy.valid hy.hH hu hJ hr hQ hdiv h.concentration_pos hy.hρ hρ hp
    rfl V hV (fun s hs => P.occupancy (D := (C).D Y) (s := s) (d := r) (u := u)
      hy.valid ((C).mean_nonneg Y) ((C).coupling_nonneg Y s hQ hN)
      ((C).coupling_hasSum Y s hQ hN) (fun z => (C).rowSource Y s r z.2)
      ((C).coupling_row_marginal Y s hQ hN r)
      (fun z => S.retained d pivot Y s ((C).remainder Y s z.1) r u) (q Y) (R Y)
      h.concentration_pos hp hh' hs (hm s r u))
  apply le_trans _ hcov
  apply le_of_eq
  dsimp only [Grid.cost, Grid.loss, P]
  ring

end LambertDigits.Resonance.Lattice.Scales
