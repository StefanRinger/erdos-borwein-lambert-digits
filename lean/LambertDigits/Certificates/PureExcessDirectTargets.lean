import LambertDigits.Certificates.PureExcessDirectMarks
import LambertDigits.Certificates.PureExcessAggregation
import LambertDigits.Binary.ProxyMarkTargets

/-! The actual source labels and target rates for the original rational slope. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectTargets
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding PureDirectModel

set_option backward.isDefEq.respectTransparency false

variable {a r t : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ)

abbrev size : ℕ := Fintype.card (FiniteProxyLabel d sites k₀ (phasePeriod r t))

def physicalCell (Y η : ℝ) (v : Fin (cellCount r Y η)) : ℕ × ℕ :=
  ((cellsEncoding (words Y η) (r*x0 Y) (r*ell Y)).symm v).val

def cellLabel {J : ℕ} (v : Fin (J*size (r := r) (t := t) d sites k₀)) :
    FiniteProxyLabel d sites k₀ (phasePeriod r t) :=
  (Fintype.equivFin (FiniteProxyLabel d sites k₀ (phasePeriod r t))).symm
    (finProdFinEquiv.symm v).2

def sourceLabel (hq : 0 < phasePeriod r t) (Y η : ℝ)
    (s : Fin (Q Y)) (i : Fin (k Y)) (v : Fin (cellCount r Y η)) :
    Fin (size (r := r) (t := t) d sites k₀) :=
  (Fintype.equivFin (FiniteProxyLabel d sites k₀ (phasePeriod r t)))
    (ProxyMarkTargets.periodicLabel d sites k₀ hq
      (coverIndex (physicalCell Y η v).1 s.val+
        positionsIndex (physicalCell Y η v).1 s.val i.val))

def target (Y η : ℝ) (s : Fin (Q Y))
    (v : Fin (cellCount r Y η*size (r := r) (t := t) d sites k₀)) : ℝ :=
  let c := physicalCell Y η (marksCellProjection v)
  let γ := cellLabel d sites k₀ v
  if Int.ModEq (t : ℤ) ((r : ℤ)*coverIndex c.1 s.val+c.2) ((r : ℤ)*γ.2.val)
  then (t : ℝ)/r * finiteProxyDensity d sites k₀ (phasePeriod r t) γ else 0

theorem rate_bounds (hr : 0 < r) (ht : 0 < t)
    (hprime : ∀ p ∈ sites, Nat.Prime p)
    (γ : FiniteProxyLabel d sites k₀ (phasePeriod r t)) :
    0 ≤ (t : ℝ)/r*finiteProxyDensity d sites k₀ (phasePeriod r t) γ ∧
      (t : ℝ)/r*finiteProxyDensity d sites k₀ (phasePeriod r t) γ ≤ 1 := by
  have hq : 0 < phasePeriod r t :=
    Nat.div_pos (Nat.gcd_le_right r ht) (Nat.gcd_pos_of_pos_right r ht)
  have hrg : Nat.gcd r t ≤ r := Nat.gcd_le_left t hr
  have htq : Nat.gcd r t * phasePeriod r t = t :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right r t)
  have htrq : t ≤ r*phasePeriod r t := by nlinarith
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hqR : (0 : ℝ) < phasePeriod r t := by exact_mod_cast hq
  constructor
  · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hrR.le)
      (finiteProxyDensity_nonneg d sites k₀ _ γ)
  · calc
      _ ≤ (t : ℝ)/r*(1/(phasePeriod r t : ℝ)) :=
        mul_le_mul_of_nonneg_left (finiteProxyDensity_le_inv_phase d k₀ hq hprime γ)
          (div_nonneg (Nat.cast_nonneg _) hrR.le)
      _ = (t : ℝ)/(r*phasePeriod r t) := by ring
      _ ≤ 1 := (div_le_one (mul_pos hrR hqR)).mpr (by exact_mod_cast htrq)

theorem target_bounds (hr : 0 < r) (ht : 0 < t)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (Y η : ℝ) (s : Fin (Q Y))
    (v : Fin (cellCount r Y η*size (r := r) (t := t) d sites k₀)) :
    0 ≤ target d sites k₀ Y η s v ∧ target d sites k₀ Y η s v ≤ 1 := by
  unfold target
  dsimp only
  split_ifs
  · exact rate_bounds d sites k₀ hr ht hprime _
  · norm_num

def sourceWeight (hq : 0 < phasePeriod r t) (Y : ℝ) (s : Fin (Q Y)) (dj : ℕ×ℕ) : ℝ :=
  (t : ℝ)/r * finiteProxyDensity d sites k₀ (phasePeriod r t)
    (ProxyMarkTargets.periodicLabel d sites k₀ hq (coverIndex dj.1 s.val+dj.2))

theorem target_landing (hq : 0 < phasePeriod r t) (Y η : ℝ)
    (good : Fin (Q Y) → Prop) (s : Fin (Q Y)) (i : Fin (k Y))
    (y : ℕ) (v : Fin (cellCount r Y η))
    (hv : v ∈ PureDirectModel.sourceList r t Y η good s i y) :
    target d sites k₀ Y η s (marksCellLift (sourceLabel d sites k₀ hq Y η s i) v) =
      sourceWeight d sites k₀ hq Y s
        ((physicalCell Y η v).1,positionsIndex (physicalCell Y η v).1 s.val i.val) := by
  let c := physicalCell Y η v
  have hraw : c ∈ PureDirectLists.rawList r t (words Y η) (x0 Y) (ell Y)
      (LPrime Y) s.val (kappa Y s) (retained Y good s) i.val y :=
    (mem_encode_list_iff _ v).mp hv
  obtain ⟨_,hd,_,_,j,_,_,hj,hland⟩ := PureDirectLists.mem_rawList_iff.mp hraw
  have hidx : positionsIndex c.1 s.val i.val = j := positions_index_eq (dilations_pos hd) hj
  have hlandZ : (c.2 : ℤ)+(t : ℤ)*((y : ℤ)+kappa Y s c.1 i.val) = (r : ℤ)*j := by
    exact_mod_cast hland
  have hphase : Int.ModEq (t : ℤ) ((r : ℤ)*coverIndex c.1 s.val+c.2)
      ((r : ℤ)*(ProxyMarkTargets.periodicLabel d sites k₀ hq
        (coverIndex c.1 s.val+j)).2.val) := by
    rw [ProxyMarkTargets.periodicLabel_phase]
    have h₁ : Int.ModEq (t : ℤ) ((r : ℤ)*coverIndex c.1 s.val+c.2)
        ((r : ℤ)*(coverIndex c.1 s.val+j : ℕ)) := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨(y : ℤ)+kappa Y s c.1 i.val,?_⟩
      push_cast
      nlinarith
    exact h₁.trans (phasePeriod_modEq_scaled (Nat.mod_modEq _ _).symm)
  simp only [target,cellLabel,sourceLabel,marksCellLift,Equiv.symm_apply_apply,
    marksCellProjection,sourceWeight]
  change (if Int.ModEq (t : ℤ) ((r : ℤ)*coverIndex c.1 s.val+c.2)
    ((r : ℤ)*(ProxyMarkTargets.periodicLabel d sites k₀ hq
      (coverIndex c.1 s.val+positionsIndex c.1 s.val i.val)).2.val) then _ else _) = _
  rw [hidx,if_pos hphase]

theorem sourceWeight_mean_eventually (hq : 0 < phasePeriod r t)
    (hprime : ∀ p ∈ sites, Nat.Prime p) :
    ∀ᶠ Y : ℝ in atTop, ∀ v : ℕ, 0 < v → v ≤ D Y → ∀ j : ℕ,
      (∑ s : Fin (Q Y), initialWeight Y s*sourceWeight d sites k₀ hq Y s (v,j)) =
        (t : ℝ)/r * ∑ γ : FiniteProxyLabel d sites k₀ (phasePeriod r t),
          (finiteProxyDensity d sites k₀ (phasePeriod r t) γ)^2 := by
  filter_upwards [ProxyMarkTargets.initial_label_mean_eventually d sites k₀ hq hprime]
    with Y hY
  intro v hv hvD j
  have hpoint (s : Fin (Q Y)) : sourceWeight d sites k₀ hq Y s (v,j) =
      ∑ γ : FiniteProxyLabel d sites k₀ (phasePeriod r t),
        (if ProxyMarkTargets.periodicLabel d sites k₀ hq (coverIndex v s.val+j)=γ then 1 else 0)*
          ((t : ℝ)/r*finiteProxyDensity d sites k₀ (phasePeriod r t) γ) := by
    simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true,sourceWeight]
  simp_rw [hpoint,mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc,← sum_mul,hY _ v hv hvD j]
  apply sum_congr rfl
  intro γ _
  ring

end LambertDigits.Certificates.PureDirectTargets

#print axioms LambertDigits.Certificates.PureDirectTargets.target_bounds
#print axioms LambertDigits.Certificates.PureDirectTargets.target_landing
#print axioms LambertDigits.Certificates.PureDirectTargets.sourceWeight_mean_eventually
