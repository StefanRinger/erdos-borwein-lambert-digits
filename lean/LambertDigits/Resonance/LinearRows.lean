import LambertDigits.Resonance.LinearResponse
import LambertDigits.MultiValue.Model.Exponential.FullRowsIdentity

/-! # Exact row sum for a linear factor on exponential cards -/

noncomputable section
open Finset
open scoped Classical
namespace LambertDigits.Resonance.Lattice.Linear
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Resonance.Geometry.Converse
open LambertDigits.Digits.Foundation.PoissonCells

variable {d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))}
  (C : ModelData d) (Y s : ℕ) (w : C.Remainder Y s)
  (P : SelectionParameters 2) (x : C.Source Y)

local notation "A" => C.ActualCellSites Y s w P
local notation "loc" => C.actualCellLocation Y s w P

def outer (F : SiteFunction C) (B : ℕ) (l : C.Dilation Y) : ℝ :=
  (∑ j : {j : ↥(Ioc 0 (C.J Y)) // C.site Y s l j ∉ cellSiteMask A loc},
    F Y s w l j.val (fun b => x (C.site Y s l j.val, b)) / (B : ℝ) ^ (j.val : ℕ)) /
      (d.coeff 1 : ℝ)

variable (V : ∀ c : C.ActualCell Y P, C.ActualCellSites Y s w P c → ℕ) (F : SiteFunction C)
  {B : ℕ} {κ c₀ : ℝ}

private theorem member_term (K : Budget C B Y P κ c₀)
    (hF : ∀ c u z, F Y s w c.1 u.val z =
      ((z 0 : ℝ) + V c u) * (C.coefficient Y s w c.1 u.val * ∏ b, (2 : ℝ) ^ z b))
    (c : C.ActualCell Y P) (u : A c) :
    F Y s w c.1 u.val (fun b => x (C.site Y s c.1 u.val, b)) / (B : ℝ) ^ (u.val : ℕ) =
      (d.coeff 1 : ℝ) * response C Y s w P x V c u u := by
  have hlog : 0 < Real.log (B : ℝ) := by
    rw [← K.base_log]
    exact mul_pos (Real.log_pos (C.pivotValue_one_lt P)) K.angle_pos
  have hB := zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg B)).mp hlog)
  let z := fun b => x (C.site Y s c.1 u.val, b)
  let e := C.actualCellExponent Y s w P c u
  have he := (C.actualCellExponent_spec Y s w P c u).1
  have ht := full_term_eq_card_size_mul_site_mantissa (values := fun _ => ((2 : ℕ) : ℝ))
    P.pivot (fun _ => by norm_num) hB K.theta_pivot K.class_logs K.base_log
    z e P.center (u.val : ℕ)
  simp only [Nat.cast_ofNat] at ht he
  rw [hF c u, he, response, ModelData.actualFullCard, factor_card]
  unfold ModelData.actualMemberMantissa
  simp only [Nat.cast_ofNat]
  rw [← mul_assoc ((2 : ℝ) ^ _), mul_comm ((2 : ℝ) ^ _), ← ht]
  ring

theorem row_identity (hH : 0 < P.H) (K : Budget C B Y P κ c₀)
    (hF : ∀ c u z, F Y s w c.1 u.val z =
      ((z 0 : ℝ) + V c u) * (C.coefficient Y s w c.1 u.val * ∏ b, (2 : ℝ) ^ z b))
    (y : C.Source Y) (σ : CellPermutations A)
    (hout : (C.actualRawProtocol Y s w P y).2 = (C.actualRawProtocol Y s w P x).2)
    (hcard : ∀ c u, C.actualFullCard Y s w P y c (σ c u) = C.actualFullCard Y s w P x c u)
    (l : C.Dilation Y) :
    modelSum C F B Y s w y l =
      rowValue A Prod.fst (response C Y s w P x V) (outer C Y s w P x F B)
        (fun _ => d.coeff 1) σ l := by
  let G := C.actualCellReadGeometry Y s w P hH
  let f := fun j : ↥(Ioc 0 (C.J Y)) =>
    F Y s w l j (fun b => y (C.site Y s l j, b)) / (B : ℝ) ^ (j : ℕ)
  let γ : ℝ := d.coeff 1
  have hg : γ ≠ 0 := by unfold γ; exact_mod_cast d.coeff_one_ne_zero
  have hrest : (∑ j : {j : ↥(Ioc 0 (C.J Y)) // G.site l j ∉ cellSiteMask A G.loc},
      f j.val) = γ * outer C Y s w P x F B l := by
    unfold outer
    rw [mul_div_cancel₀ _ hg]
    apply sum_congr rfl
    intro j _
    have he : (fun b => y (C.site Y s l j.val, b)) =
        (fun b => x (C.site Y s l j.val, b)) := by
      funext b
      exact congrFun hout ⟨(C.site Y s l j.val, b),
        fun hm => j.property ((full_cell_mask_mem_iff loc _ b).mp hm)⟩
    dsimp only [f]
    rw [he]
  have hmembers : (∑ v ∈ towerRowCards A G.owner l, f (G.jmap v.1 v.2)) =
      γ * ∑ v ∈ towerRowCards A Prod.fst l, assignedValue A (response C Y s w P x V) σ v := by
    rw [mul_sum]
    symm
    apply sum_equiv (Equiv.sigmaCongrRight σ)
    · intro v
      simp only [towerRowCards, mem_filter, mem_univ, true_and, Equiv.sigmaCongrRight_apply]
      rfl
    · rintro ⟨c,u⟩ hv
      have he : c.1 = l := (mem_filter.mp hv).2
      let j := (σ c u).val
      change γ * response C Y s w P x V c u (σ c u) = F Y s w l j
        (fun b => y (C.site Y s l j, b)) / (B : ℝ) ^ (j : ℕ)
      rw [← he, member_term C Y s w P y V F K hF c (σ c u)]
      unfold response
      rw [hcard]
  change (∑ j, f j) = _
  rw [G.row_sum_partition l, hmembers, hrest, add_comm, ← mul_add]
  rfl

end LambertDigits.Resonance.Lattice.Linear
