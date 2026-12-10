import LambertDigits.Resonance.ProfileRecords
import LambertDigits.Resonance.ProfileModel
import LambertDigits.MultiValue.Model.Exponential.ActualData
import LambertDigits.MultiValue.Model.Exponential.MembershipArithmetic

/-! # Clean sites in the common finite remainder code -/

noncomputable section
open Filter Finset
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Digits.Foundation.EntropyTransfer
open LambertDigits.Digits.Foundation.Resonant
open LambertDigits.Resonance.Geometry.Converse (RoughAt)

variable {rank : ℕ} {a : Fin rank → ℕ}
variable (d : MultiValueData a) (B : ℕ) (θ : ℕ → ℝ) (pivot : PaperSelection d B θ)

local notation "C" => paperData d B θ pivot

/-- The full valuation record decoded at the row site. -/
def siteRecord (Y s : ℕ) (w : (C).Remainder Y s) (r : (C).Dilation Y) (j : ↥(Ioc 0 ((C).J Y))) :
    PaperRestRecord rank ((C).D Y) :=
  ((C).paperDecodeSite Y s w ((C).site Y s r j)).expand ((C).Q Y) s ((C).site Y s r j : ℕ)

def SiteMember (Y s : ℕ) (w : (C).Remainder Y s) (center : Fin rank → ℤ)
    (L0 : ℕ) (r : (C).Dilation Y) (j : ↥(Ioc 0 ((C).J Y))) : Prop :=
  RoughAt ((C).D Y) (ceilIndex (r : ℕ) s + (j : ℕ)) ∧
    Clean (siteRecord d B θ pivot Y s w r j) r ∧
    ∀ b, |((siteRecord d B θ pivot Y s w r j).outsideClassCount b : ℤ) - center b| ≤ (L0 : ℤ)

/-- Value at a clean site with outside counts V and freely varying inside counts z. -/
def pureValue (b : Fin rank) (ψ : ℕ → ℤ) (V z : Fin rank → ℕ) : ℝ :=
  (d.coeff 1 : ℝ) * (ψ (z b + V b) : ℝ) * ∏ i, (a i : ℝ) ^ (z i + V i)

def OnCleanSites (b : Fin rank) (ψ : ℕ → ℤ) (F : SiteFunction C) : Prop :=
  ∀ Y s w r j z, Clean (siteRecord d B θ pivot Y s w r j) r →
    F Y s w r j z = pureValue d b ψ (siteRecord d B θ pivot Y s w r j).outsideClassCount z

theorem siteRecord_actual (Y s n : ℕ) (hn : n ∈ apClass ((C).scale Y) ((C).Q Y) s)
    (r : (C).Dilation Y) (j : ↥(Ioc 0 ((C).J Y))) :
    siteRecord d B θ pivot Y s ((C).remainder Y s n) r j =
      paperRestRecord d ((C).D Y) ((C).primes Y) (n + ((C).site Y s r j : ℕ)) := by
  have hQ : 0 < (C).Q Y :=
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.Q_pos d.majorantModel Y
  change ((C).paperDecodeSite Y s (((C).paperProtocol Y s).encode n)
    ((C).site Y s r j)).expand ((C).Q Y) s ((C).site Y s r j : ℕ) = _
  rw [(C).paperDecodeSite_encode Y s n hn r j, paperEcapRestRecord_expand d ((C).primes Y) hQ hn]

theorem siteMember_of_good (Y s n : ℕ) (hn : n ∈ apClass ((C).scale Y) ((C).Q Y) s)
    (center : Fin rank → ℤ) (L0 : ℕ) (r : (C).Dilation Y) (j : ↥(Ioc 0 ((C).J Y)))
    (hR : RoughAt ((C).D Y) (ceilIndex (r : ℕ) s + (j : ℕ)))
    (hgood : ¬paperMembershipBad d ((C).D Y) ((C).primes Y) center L0
      (n + ((C).site Y s r j : ℕ))) :
    SiteMember d B θ pivot Y s ((C).remainder Y s n) center L0 r j := by
  have hrQ : (r : ℕ) ∣ (C).Q Y :=
    LambertDigits.Normality.Divergence.Exponential.ActiveParameters.dilation_dvd_Q
      d.majorantModel Y r.2
  have hm : 0 < ceilIndex (r : ℕ) n + (j : ℕ) :=
    Nat.add_pos_right _ (mem_Ioc.mp j.2).1
  have hread := (C).actual_read_numerator Y s n r j hrQ hn
  have hRa := (C).rough_ap_read_of_paperParameters (paperData_parameters d B θ pivot) Y s n hn r j hR
  unfold SiteMember
  rw [siteRecord_actual d B θ pivot Y s n hn r j]
  refine ⟨hR, ⟨?_, ?_⟩, ?_⟩
  · have hno : ∀ p : ℕ, p.Prime → (C).D Y < p → ¬ p^2 ∣ n + ((C).site Y s r j : ℕ) :=
      fun p hp hpD hd => hgood (Or.inl ⟨p, hp, hpD, hd⟩)
    have hpos : 0 < n + ((C).site Y s r j : ℕ) := by
      rw [hread]
      exact Nat.mul_pos ((C).dilation_pos r) hm
    simp only [paperRestRecord, paperRepeatedPrimes_empty_of_no_square hpos hno,
      Finset.empty_val, Multiset.map_zero]
  · intro p hp
    obtain ⟨hpD,hp'⟩ := Nat.mem_primesLE.mp hp
    rw [paperRestRecord_smallValuation d _ _ _ p hpD, hread,
      Nat.factorization_mul ((C).dilation_pos r).ne' hm.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hRa p hp' hpD), add_zero]
  · exact fun b => le_of_not_gt (fun h => hgood (Or.inr ⟨b,h⟩))

end LambertDigits.Resonance.Lattice
