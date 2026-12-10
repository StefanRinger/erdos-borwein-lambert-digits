import LambertDigits.Resonance.LinearMask
import LambertDigits.MultiValue.Model.Exponential.MembershipModel

/-! # Joint loss from the arithmetic remainder and the distinguished class -/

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

variable {d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))}

open LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.ZeroBlocks

private theorem add_mark (d : MultiValueData (fun _ : Fin 2 => (2 : ℕ))) (A : ℝ) (Y : ℕ) :
    MembershipParameters.memberOutBound d A Y + 1 / (L0 d Y : ℝ) ^ 2 ≤
      MembershipParameters.memberOutBound d (A + 1) Y := by
  have h : 0 ≤ 1 / (L0 d Y : ℝ) ^ 2 := by positivity
  unfold MembershipParameters.memberOutBound
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.memberOutBound
  rw [← add_assoc _ A, add_div _ 1]
  push_cast
  change 0 ≤ 1 /
    (LambertDigits.Normality.Divergence.Exponential.ActiveParameters.L0 d.majorantModel Y : ℝ)^2 at h
  linarith

private theorem combined (C : ModelData d) (Y s : ℕ) (P : SelectionParameters 2)
    (c : C.ActualCell Y P) (j : ↥(Ioc 0 (C.J Y))) (hj : j ∈ C.actualCellBase Y s P c.1 c.2)
    (hQ : 0 < C.Q Y) (hN : 2 * C.Q Y ≤ C.scale Y)
    (hμ : 0 < C.mean Y 0) (hL : 0 < P.L0) :
    weightedEventMass (C.coupling Y s) {z | j ∉ retained C Y s P c z} ≤
    weightedEventMass (C.coupling Y s) {z | ¬ C.PaperMember Y s (C.remainder Y s z.1)
      P.center P.L0 c.1 j} + 1 / (P.L0 : ℝ) ^ 2 := by
  have hp := C.coupling_nonneg Y s hQ hN
  have hs := (C.coupling_hasSum Y s hQ hN).summable
  refine le_trans ?_ (add_le_add le_rfl (mark_loss C Y s P c hQ hN hμ hL j))
  apply le_trans _ (weightedEventMass_union_le hp hs _ _)
  apply weightedEventMass_mono hp hs
  intro z hz
  by_contra! h
  have h' := not_or.mp h
  apply hz
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hj).1,
    not_not.mp h'.1⟩, not_not.mp h'.2⟩

variable (B : ℕ) (θ : ℕ → ℝ)
local notation "C" => masked d B θ

private theorem arithmetic_loss (Y s : ℕ) (r : (C).Dilation Y) (j : ↥(Ioc 0 ((C).J Y)))
    (hR : RoughAt ((C).D Y) (ceilIndex (r : ℕ) s + (j : ℕ)))
    (hQ : 0 < (C).Q Y) (hN : 2 * (C).Q Y ≤ (C).scale Y) :
    weightedEventMass ((C).coupling Y s)
      {z | ¬ (C).PaperMember Y s ((C).remainder Y s z.1)
        (MembershipParameters.center d Y) (L0 d Y) r j} ≤
    (apSample ((C).scale Y) ((C).Q Y) s hQ hN).expectation (fun n =>
      if Exponential.paperMembershipBad d ((C).D Y) ((C).primes Y)
          (MembershipParameters.center d Y) (L0 d Y) (n + ((C).site Y s r j : ℕ))
      then (1 : ℝ) else 0) := by
  rw [← (C).coupling_arithmetic_event Y s hQ hN]
  unfold weightedEventMass
  have hs := ((C).coupling_hasSum Y s hQ hN).summable
  apply Summable.tsum_le_tsum _ (hs.indicator _) (hs.indicator _)
  intro z
  by_cases hn : z.1 ∈ apClass ((C).scale Y) ((C).Q Y) s
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with hm _ hbad
    · exact (C).coupling_nonneg Y s hQ hN z
    · rfl
    · rfl
    · exact (hm ((masked_member d B θ Y s _ r j).mpr
        (siteMember_of_good d B θ (zeroPaperSelection d B θ) Y s z.1 hn _ _ r j hR hbad))).elim
  · have hz := (C).coupling_zero_outside Y s z.1 hQ hN hn z.2
    simp only [Set.indicator_apply, hz, ite_self, le_refl]

theorem mask_loss (hB : 2 ≤ B) (p : WindowPivot d) (κ : ℝ)
    (hμ : ∀ᶠ Y in atTop, 0 < (C).mean Y 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ Y in atTop, ∀ (s : ℕ)
      (c : (C).ActualCell Y (p.selection B κ Y)),
      ∀ j ∈ (C).actualCellBase Y s (p.selection B κ Y) c.1 c.2,
      weightedEventMass ((C).coupling Y s) {z | j ∉ retained (C) Y s (p.selection B κ Y) c z} ≤
        MembershipParameters.memberOutBound d A Y := by
  obtain ⟨A,hA,hbound⟩ := MembershipParameters.actual_memberOutBound_eventually d hB
  refine ⟨A + 1, by linarith, ?_⟩
  filter_upwards [hbound, hμ,
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.AP_size_eventually d.majorantModel]
    with Y hb hm hN
  intro s c j hj
  have hQ : 0 < (C).Q Y := d.modulusNat_pos Y
  refine (combined (C) Y s (p.selection B κ Y) c j hj hQ hN hm (p.L0_pos Y)).trans ?_
  apply le_trans _ (add_mark d A Y)
  apply add_le_add_left
  refine (arithmetic_loss B θ Y s c.1 j (mem_filter.mp hj).2 hQ hN).trans ?_
  have ht : ((C).site Y s c.1 j : ℕ) ≤ MembershipParameters.T d B Y :=
    Nat.le_of_lt_succ ((C).site Y s c.1 j).isLt
  rw [(C).primes_eq_membership (masked_parameters d B θ)]
  exact hb s _ ht hN

end LambertDigits.Resonance.Lattice.Linear
