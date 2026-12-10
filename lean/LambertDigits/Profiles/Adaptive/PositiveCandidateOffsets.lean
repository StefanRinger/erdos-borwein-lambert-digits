import LambertDigits.Profiles.Adaptive.PositiveCandidateSelection

/-! Selective exact candidate-offset identities. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveCandidates
open LambertDigits.Foundations.Entropy

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
theorem ceilingBounds {d : ℕ} (hd : 0 < d) (s : ℕ) :
    s ≤ d*ceilingIndex d s ∧ d*ceilingIndex d s < s+d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo : (s : ℝ)/(d : ℝ) ≤ (ceilingIndex d s : ℝ) :=
    Nat.le_ceil ((s : ℝ)/(d : ℝ))
  have hhi : (ceilingIndex d s : ℝ) < (s : ℝ)/(d : ℝ)+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hlo' := (div_le_iff₀ hdR).mp hlo
  have hhi' := mul_lt_mul_of_pos_right hhi hdR
  have he : ((s : ℝ)/(d : ℝ)+1)*(d : ℝ) = (s : ℝ)+d := by
    rw [add_mul, div_mul_cancel₀ _ hdR.ne', one_mul]
  rw [he] at hhi'
  constructor
  · have h : (s : ℝ) ≤ (d : ℝ)*(ceilingIndex d s : ℝ) := by
      simpa only [mul_comm] using hlo'
    exact_mod_cast h
  · have h : (d : ℝ)*(ceilingIndex d s : ℝ) < (s : ℝ)+d := by
      simpa only [mul_comm] using hhi'
    exact_mod_cast h

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
def candidateSite (d s j : ℕ) : ℕ := d*(ceilingIndex d s+j)
/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
def candidateOffset (d s j : ℕ) : ℕ := candidateSite d s j-s

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
theorem candidateSiteCovers {d : ℕ} (hd : 0 < d) (s j : ℕ) :
    s ≤ candidateSite d s j := by
  have h := (ceilingBounds hd s).1
  unfold candidateSite
  rw [Nat.mul_add]
  omega

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
theorem candidateOffsetAdd {d : ℕ} (hd : 0 < d) (s j : ℕ) :
    s+candidateOffset d s j = candidateSite d s j := by
  have h := candidateSiteCovers hd s j
  unfold candidateOffset
  omega

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
theorem candidateOffsetLt {d : ℕ} (hd : 0 < d) (s j : ℕ) :
    candidateOffset d s j < d*(j+1) := by
  have h := ceilingBounds hd s
  unfold candidateOffset candidateSite
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
theorem candidateOffsetStep {d : ℕ} (hd : 0 < d) (s j : ℕ) :
    candidateOffset d s j = candidateOffset d s 0+d*j := by
  have h := (ceilingBounds hd s).1
  unfold candidateOffset candidateSite
  simp only [Nat.add_zero,Nat.mul_add]
  omega

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
theorem candidateOffsetModEq {d n s : ℕ} (hd : 0 < d) (hns : Nat.ModEq d n s)
    (j : ℕ) : candidateOffset d n j = candidateOffset d s j := by
  have hn : Nat.ModEq d (n+candidateOffset d n 0) 0 := by
    rw [candidateOffsetAdd hd]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hs : Nat.ModEq d (s+candidateOffset d s 0) 0 := by
    rw [candidateOffsetAdd hd]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have ht := hns.add_left_cancel (hn.trans hs.symm)
  have htn : candidateOffset d n 0 < d := by
    simpa only [Nat.zero_add,Nat.mul_one] using candidateOffsetLt hd n 0
  have hts : candidateOffset d s 0 < d := by
    simpa only [Nat.zero_add,Nat.mul_one] using candidateOffsetLt hd s 0
  have he := ht.eq_of_lt_of_lt htn hts
  rw [candidateOffsetStep hd n j,candidateOffsetStep hd s j,he]

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
theorem candidateOffsetSourceIdentity {D d n s : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (hns : Nat.ModEq (frameworkModulus D) n s) (j : ℕ) :
    n+candidateOffset d s j = d*(ceilingIndex d n+j) := by
  have hdQ : d ∣ frameworkModulus D :=
    dvd_mul_of_dvd_left (LambertDigits.Arithmetic.Model.dvd_divisor_modulus (mem_Icc.mpr ⟨hd,hdD⟩)) _
  rw [← candidateOffsetModEq hd (hns.of_dvd hdQ) j]
  exact candidateOffsetAdd hd n j

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
theorem candidateFieldAtSource {D H0 k L0 B n s d j : ℕ}
    (hj : (d,j) ∈ candidateField D H0 k L0 B s)
    (hns : Nat.ModEq (frameworkModulus D) n s) :
    isRough D (ceilingIndex d n+j) ∧
      LambertDigits.Digits.Foundation.Pivot.IsUnshared D d (ceilingIndex d n+j) ∧
      smallCount D (ceilingIndex d n+j) = 0 := by
  have hoct := (candidateFieldUnshared hj).1
  have hd : 0 < d := by have := hoct.1; omega
  obtain ⟨_,b,_,hrough,hpos⟩ := memCandidateField.mp hj
  have hx : isRough D (ceilingIndex d s+j) := by
    apply (frameRoughIff D _).mp
    rw [← hpos]
    exact firstRoughSiteRough D d H0 k L0 s b hrough
  have hactual := unpartitioned_at_actual_source hoct hx hns
    (candidateOffsetSourceIdentity hd hoct.2 hns j)
    (candidateOffsetAdd hd s j)
  exact ⟨hactual.2.1,unpartitioned_of_rough hoct hactual.2.1,hactual.2.2⟩

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
theorem candidateOffsetInjective (D H0 k L0 B s : ℕ) :
    Set.InjOn (fun dj : ℕ × ℕ => candidateOffset dj.1 s dj.2)
      (↑(candidateField D H0 k L0 B s) : Set (ℕ × ℕ)) := by
  rintro ⟨d,j⟩ hdj ⟨e,t⟩ het heq
  obtain ⟨hoctd,hu⟩ := candidateFieldUnshared hdj
  obtain ⟨hocte,_⟩ := candidateFieldUnshared het
  have hd : 0 < d := by have := hoctd.1; omega
  have he : 0 < e := by have := hocte.1; omega
  have hsite : candidateSite d s j = candidateSite e s t := by
    rw [← candidateOffsetAdd hd s j, ← candidateOffsetAdd he s t]
    exact congrArg (fun x => s+x) heq
  have hde : d = e := by
    by_contra hde
    apply hu e hocte (fun hed => hde hed.symm)
    change e ∣ candidateSite d s j
    rw [hsite]
    exact dvd_mul_right _ _
  subst e
  have hjt : j = t := by
    have h := Nat.eq_of_mul_eq_mul_left hd hsite
    omega
  exact congrArg (Prod.mk d) hjt

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
def candidateOffsets (D H0 k L0 B s : ℕ) : Finset ℕ :=
  (candidateField D H0 k L0 B s).image fun dj => candidateOffset dj.1 s dj.2

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
theorem candidateOffsetsCard (D H0 k L0 B s : ℕ) :
    (candidateOffsets D H0 k L0 B s).card = (candidateField D H0 k L0 B s).card :=
  card_image_iff.mpr (candidateOffsetInjective D H0 k L0 B s)

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
theorem candidateOffsetsMean (D H0 k B : ℕ) {L0 : ℕ} (hL : 0 < L0) :
    ((dilations D).card : ℝ)*(B : ℝ)*
        (1-1/((L0 : ℝ)*Roughness.rho (framePrimes D))) ≤
      (∑ s : Fin (frameworkModulus D), ((candidateOffsets D H0 k L0 B s.val).card : ℝ))/
        (frameworkModulus D : ℝ) := by
  simp_rw [candidateOffsetsCard]
  rw [Fin.sum_univ_eq_sum_range
    (fun s => ((candidateField D H0 k L0 B s).card : ℝ))]
  exact candidateFieldMean D H0 k B hL

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
theorem candidateOffsetLtWindow {D H0 k L0 B s d j ell : ℕ}
    (hL : 0 < L0) (hfit : H0+B*(k+L0)+L0 ≤ ell)
    (hj : (d,j) ∈ candidateField D H0 k L0 B s) :
    candidateOffset d s j < D*(ell+1) := by
  have hoct := (candidateFieldUnshared hj).1
  have hd : 0 < d := by have := hoct.1; omega
  have hpos := candidateFieldPositions hL hfit hj
  exact (candidateOffsetLt hd s j).trans_le
    (Nat.mul_le_mul hoct.2 (by omega))

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
def candidateModelIndex {D H0 k L0 B s ell C : ℕ}
    (hL : 0 < L0) (hfit : H0+B*(k+L0)+L0 ≤ ell) (hC : D*(ell+1) ≤ C)
    (dj : ↥(candidateField D H0 k L0 B s)) : Fin C :=
  ⟨candidateOffset dj.val.1 s dj.val.2,
    lt_of_lt_of_le (candidateOffsetLtWindow hL hfit dj.property) hC⟩

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
theorem candidateModelIndexInjective {D H0 k L0 B s ell C : ℕ}
    (hL : 0 < L0) (hfit : H0+B*(k+L0)+L0 ≤ ell) (hC : D*(ell+1) ≤ C) :
    Function.Injective (candidateModelIndex (s := s) hL hfit hC) := by
  intro a b h
  apply Subtype.ext
  exact (candidateOffsetInjective D H0 k L0 B s) a.property b.property (congrArg Fin.val h)

/-- Paper: prop:positive (Proposition F.32), exact unshared candidate coordinates on the arithmetic source.
-/
theorem candidateOffsetUniqueAgainstRow {D H0 k L0 B s e j d u : ℕ}
    (hj : (e,j) ∈ candidateField D H0 k L0 B s)
    (hd : LambertDigits.Digits.Foundation.Pivot.InOctave D d)
    (heq : candidateOffset d s u = candidateOffset e s j) : e = d ∧ j = u := by
  obtain ⟨he,hu⟩ := candidateFieldUnshared hj
  have he0 : 0 < e := by have := he.1; omega
  have hd0 : 0 < d := by have := hd.1; omega
  have hsite : candidateSite d s u = candidateSite e s j := by
    rw [← candidateOffsetAdd hd0,← candidateOffsetAdd he0]
    exact congrArg (fun x => s+x) heq
  have hed : e = d := by
    by_contra hne
    apply hu d hd (fun hde => hne hde.symm)
    change d ∣ candidateSite e s j
    rw [← hsite]
    exact dvd_mul_right _ _
  subst d
  have hpos : u = j := by
    have h := Nat.eq_of_mul_eq_mul_left he0 hsite
    omega
  exact ⟨rfl,hpos.symm⟩

end LambertDigits.Profiles.Adaptive.PositiveCandidates

#print axioms LambertDigits.Profiles.Adaptive.PositiveCandidates.candidateOffsetInjective
#print axioms LambertDigits.Profiles.Adaptive.PositiveCandidates.candidateOffsetsMean
