import LambertDigits.Resonance.CoverageHits
import LambertDigits.Resonance.CoverageGood
import LambertDigits.Resonance.ProfileSites
import LambertDigits.MultiValue.Model.Exponential.MembershipModel

/-! # Excluding nonmembers in the arithmetic coupling -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology
namespace LambertDigits.Resonance.Lattice.Scales
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Normality.Divergence.Exponential.ActiveParameters
open LambertDigits.Resonance.Geometry.Converse

variable (S : Scales) {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a)
  (pivot : PaperSelection d (S.c ^ S.r) S.θ)
local notation "B" => S.c ^ S.r
local notation "C" => paperData d B S.θ pivot

def retained (Y s : ℕ) (w : (C).Remainder Y s) (r : (C).Dilation Y) (u : ℤ) :=
  (S.grid d Y).members s r u (siteRecord d B S.θ pivot Y s w r)
    (MembershipParameters.center d Y)

def Dominates (q : ℕ → ℕ → (Fin rank → ℕ) → Option ℤ)
    (R : ℕ → ℤ → Set (Option ℤ)) : Prop :=
  ∀ᶠ Y in atTop, ∀ s ∈ range ((C).Q Y), ∀ (w : (C).Remainder Y s) (x : (C).Source Y)
    (r : (C).Dilation Y),
    (∑ u ∈ (S.grid d Y).cells ((C).L Y), (S.grid d Y).modelCount u
      (S.retained d pivot Y s w r u) (q Y) (R Y) ((C).rowSource Y s r x)) ≤
    ((C).pivotCounts Y s w x r : ℕ)

def Exclusion (A : ℝ) (Y : ℕ) : Prop :=
  ∀ s : ℕ, ∀ r : (C).Dilation Y, ∀ u : ℤ,
    ∀ j ∈ (S.grid d Y).sites ((C).J Y) ((C).D Y) s r u,
    weightedEventMass ((C).coupling Y s)
      {z | j ∉ S.retained d pivot Y s ((C).remainder Y s z.1) r u} ≤
    MembershipParameters.memberOutBound d A Y

theorem exclusion_le (Y s : ℕ) (r : (C).Dilation Y) (u : ℤ) (j : ↥(Ioc 0 ((C).J Y)))
    (hj : j ∈ (S.grid d Y).sites ((C).J Y) ((C).D Y) s r u)
    (hQ : 0 < (C).Q Y) (hN : 2 * (C).Q Y ≤ (C).scale Y) :
    weightedEventMass ((C).coupling Y s)
      {z | j ∉ S.retained d pivot Y s ((C).remainder Y s z.1) r u} ≤
    (apSample ((C).scale Y) ((C).Q Y) s hQ hN).expectation (fun n =>
      if paperMembershipBad d ((C).D Y) ((C).primes Y) (MembershipParameters.center d Y)
        (L0 d.majorantModel Y) (n + ((C).site Y s r j : ℕ)) then (1 : ℝ) else 0) := by
  rw [← (C).coupling_arithmetic_event Y s hQ hN]
  unfold weightedEventMass
  apply Summable.tsum_le_tsum _
    (((C).coupling_hasSum Y s hQ hN).summable.indicator _)
    (((C).coupling_hasSum Y s hQ hN).summable.indicator _)
  intro z
  have hp := (C).coupling_nonneg Y s hQ hN z
  by_cases hn : z.1 ∈ apClass ((C).scale Y) ((C).Q Y) s
  · by_cases hbad : paperMembershipBad d ((C).D Y) ((C).primes Y) (MembershipParameters.center d Y)
        (L0 d.majorantModel Y) (z.1 + ((C).site Y s r j : ℕ))
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ite_eq_left hbad]
      split <;> first | exact hp | rfl
    · have hR := (mem_filter.mp ((S.grid d Y).sites_subset _ _ _ _ _ hj)).2
      have hm := siteMember_of_good d B S.θ pivot Y s z.1 hn _ _ r j hR hbad
      have hj' : j ∈ S.retained d pivot Y s ((C).remainder Y s z.1) r u :=
        mem_filter.mpr ⟨hj, hm.2⟩
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hj', not_true_eq_false,
        ite_false, ite_eq_right hbad, le_refl]
  · have hz := (C).coupling_zero_outside Y s z.1 hQ hN hn z.2
    simp only [Set.indicator_apply, hz, ite_self, le_refl]

theorem exclusion_eventually (h : S.Valid d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ Y in atTop, S.Exclusion d pivot A Y := by
  obtain ⟨A, hA, hbound⟩ := MembershipParameters.actual_memberOutBound_eventually d h.base
  refine ⟨A, hA, ?_⟩
  filter_upwards [hbound, AP_size_eventually d.majorantModel] with Y hb hAP
  intro s r u j hj
  have hP := paperData_parameters d B S.θ pivot
  have hQ : 0 < (C).Q Y := Q_pos d.majorantModel Y
  have hN : 2 * (C).Q Y ≤ (C).scale Y := by
    rw [hP.Q_eq, (C).scale_eq_actual hP]
    exact hAP
  apply (S.exclusion_le d pivot Y s r u j hj hQ hN).trans
  have ht : ((C).site Y s r j : ℕ) ≤ MembershipParameters.T d B Y := by
    exact Nat.le_of_lt_succ ((C).site Y s r j).isLt
  have hbad := hb s ((C).site Y s r j : ℕ) ht hAP
  rw [(C).primes_eq_membership hP]
  exact hbad

end LambertDigits.Resonance.Lattice.Scales
