import LambertDigits.Certificates.PureExcessGeneral
import LambertDigits.Certificates.PureExcessDensities

/-! Exact phase support and square-density centre for the original r,t. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding

def purePhysicalPhase {r t : ℕ} (ht : 0 < t) (ξ : Fin (phasePeriod r t)) : Fin t := by
  letI : NeZero t := ⟨ht.ne'⟩
  exact ⟨(-(r : ZMod t)*(ξ.val : ZMod t)).val, ZMod.val_lt _⟩

theorem purePhysicalPhase_cast {r t : ℕ} (ht : 0 < t) (ξ : Fin (phasePeriod r t)) :
    pureSourcePhase r t ξ.val = (purePhysicalPhase ht ξ).val := by
  letI : NeZero t := ⟨ht.ne'⟩
  change pureSourcePhase r t ξ.val = ((-(r : ZMod t)*(ξ.val : ZMod t)).val : ℤ)
  simpa only [pureSourcePhase,Int.cast_mul,Int.cast_neg,Int.cast_natCast]
    using (ZMod.val_intCast (n := t) (-(r : ℤ)*(ξ.val : ℤ))).symm

theorem purePhysicalPhase_injective {r t : ℕ} (ht : 0 < t) :
    Function.Injective (purePhysicalPhase (r := r) ht) := by
  intro ξ η h
  have hp : pureSourcePhase r t ξ.val = pureSourcePhase r t η.val :=
    (purePhysicalPhase_cast ht ξ).trans
      ((congrArg (fun z : Fin t => (z.val : ℤ)) h).trans (purePhysicalPhase_cast ht η).symm)
  have hm := (pureSourcePhase_eq_iff ht ξ.val η.val).mp hp
  simp only [Nat.mod_eq_of_lt ξ.isLt,Nat.mod_eq_of_lt η.isLt] at hm
  exact Fin.ext hm

theorem pureSourcePhase_embedding_iff {r t : ℕ} (ht : 0 < t)
    (n : ℕ) (ξ : Fin (phasePeriod r t)) :
    pureSourcePhase r t n = (purePhysicalPhase ht ξ).val ↔
      n % phasePeriod r t = ξ.val := by
  rw [← purePhysicalPhase_cast ht ξ]
  simpa only [Nat.mod_eq_of_lt ξ.isLt] using pureSourcePhase_eq_iff (r := r) ht n ξ.val

theorem purePaperCodeDensity_outside_phase_image {sites S₀ : Finset ℕ} {k c r t R : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (ht : 0 < t)
    (γ : (ZMod (c^(r*R)))ˣ) (φ : Fin t)
    (hφ : φ ∉ (univ : Finset (Fin (phasePeriod r t))).image (purePhysicalPhase ht)) :
    purePaperCodeDensity tags r t R γ φ = 0 := by
  have hq : 0 < phasePeriod r t :=
    Nat.div_pos (Nat.gcd_le_right r ht) (Nat.gcd_pos_of_pos_right r ht)
  have hno (n : ℕ) : pureSourcePhase r t n ≠ φ.val := by
    intro h
    let ξ : Fin (phasePeriod r t) := ⟨n % phasePeriod r t,Nat.mod_lt _ hq⟩
    have he : pureSourcePhase r t n = (purePhysicalPhase ht ξ).val :=
      (pureSourcePhase_embedding_iff ht n ξ).mpr rfl
    apply hφ
    refine mem_image.mpr ⟨ξ,mem_univ _,?_⟩
    apply Fin.ext
    exact_mod_cast he.symm.trans h
  simp [purePaperCodeDensity,positiveLabelFrequency,pureCodePhaseLabel,hno]

theorem purePaperCodeDensity_encoded {a c r t R : ℕ} [NeZero c]
    (d : GeneralLocalData a) {sites : Finset ℕ} (k : ℕ)
    (tags : PrimeTags (ValuationActiveTag sites d.S₀ k) c)
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 0 < t) (hR : tags.bound ≤ R)
    (hprime : ∀ p ∈ sites, Nat.Prime p)
    (x : FiniteValuationConfig sites d.S₀ k) (ξ : Fin (phasePeriod r t)) :
    purePaperCodeDensity tags r t R (configurationUnit tags (r*R) x)
      (purePhysicalPhase ht ξ) = finiteProxyDensity d sites k (phasePeriod r t) (x,ξ) := by
  have hq : 0 < phasePeriod r t :=
    Nat.div_pos (Nat.gcd_le_right r ht) (Nat.gcd_pos_of_pos_right r ht)
  have hevent (n : ℕ) :
      (valuationCode tags n ≠ 0 ∧
        (valuationCode tags n : ZMod (c^(r*R))) = configurationUnit tags (r*R) x ∧
        pureSourcePhase r t n = (purePhysicalPhase ht ξ).val) ↔
      finiteValuationLabel sites d.S₀ k (phasePeriod r t) n = (x,ξ.val) := by
    rw [configurationUnit_general_iff tags hc hr hR,
      pureSourcePhase_embedding_iff ht n ξ]
    simp only [finiteValuationLabel,Prod.mk.injEq]
    have hn := Nat.ne_of_gt (valuationCode_pos tags n)
    tauto
  have hfreq :
      positiveLabelFrequency (pureCodePhaseLabel tags r t)
        (fun z => z.1 ≠ 0 ∧ (z.1 : ZMod (c^(r*R))) = configurationUnit tags (r*R) x ∧
          z.2 = (purePhysicalPhase ht ξ).val) =
      positiveLabelFrequency (finiteValuationLabel sites d.S₀ k (phasePeriod r t))
        (fun z => z = (x,ξ.val)) := by
    funext N
    unfold positiveLabelFrequency
    simp only [pureCodePhaseLabel,hevent]
  have hπ := purePaperCodeDensity_tendsto tags r t R ht hprime
    (configurationUnit tags (r*R) x) (purePhysicalPhase ht ξ)
  rw [hfreq] at hπ
  exact tendsto_nhds_unique hπ (finiteProxyDensity_frequency d k hq hprime (x,ξ))

/-- Physical phases outside the source embedding contribute zero. -/
theorem purePaperCodeCenter_encoded {a c r t R : ℕ} [NeZero c]
    (d : GeneralLocalData a) {sites : Finset ℕ} (k : ℕ)
    (tags : PrimeTags (ValuationActiveTag sites d.S₀ k) c)
    (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 0 < t) (hR : tags.bound ≤ R)
    (hprime : ∀ p ∈ sites, Nat.Prime p)
    (x : FiniteValuationConfig sites d.S₀ k) :
    purePaperCodeCenter tags r t R (configurationUnit tags (r*R) x) =
      (t : ℝ)/(2*r) * ∑ ξ : Fin (phasePeriod r t),
        (finiteProxyDensity d sites k (phasePeriod r t) (x,ξ))^2 := by
  let γ := configurationUnit tags (r*R) x
  have hs : (∑ ξ : Fin (phasePeriod r t),
        (purePaperCodeDensity tags r t R γ (purePhysicalPhase ht ξ))^2) =
      ∑ φ : Fin t, (purePaperCodeDensity tags r t R γ φ)^2 := by
    calc
      _ = ∑ φ ∈ (univ : Finset (Fin (phasePeriod r t))).image (purePhysicalPhase ht),
          (purePaperCodeDensity tags r t R γ φ)^2 := by
        rw [sum_image]
        intro ξ hξ η hη h
        exact purePhysicalPhase_injective ht h
      _ = _ := by
        apply sum_subset (subset_univ _)
        intro φ _ hφ
        rw [purePaperCodeDensity_outside_phase_image tags ht γ φ hφ,zero_pow (by decide)]
  unfold purePaperCodeCenter
  rw [← hs]
  simp only [γ,purePaperCodeDensity_encoded d k tags hc hr ht hR hprime]

end LambertDigits.Certificates

#print axioms LambertDigits.Certificates.purePaperCodeDensity_encoded
#print axioms LambertDigits.Certificates.purePaperCodeCenter_encoded
