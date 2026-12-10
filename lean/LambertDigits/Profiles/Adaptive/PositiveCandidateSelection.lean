import LambertDigits.Profiles.Adaptive.PositiveCandidateChain
import Mathlib.Data.Finset.Max

/-! Candidate selection for the arithmetic source. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveCandidates
open LambertDigits.Foundations.Entropy
/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
def searchStart (H0 k L0 b : ℕ) : ℕ := H0+b*(k+L0)+k

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
def roughSearchSites (D d H0 k L0 s b : ℕ) : Finset ℕ :=
  (range L0).filter fun t => Roughness.roughAt (framePrimes D)
    (ceilingIndex d s+searchStart H0 k L0 b+t)

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
def firstRoughSite (D d H0 k L0 s b : ℕ) : ℕ :=
  searchStart H0 k L0 b +
    if h : (roughSearchSites D d H0 k L0 s b).Nonempty then
      (roughSearchSites D d H0 k L0 s b).min' h else 0

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
def candidateBlocks (D H0 k L0 B s : ℕ) : Finset (ℕ × ℕ) :=
  ((dilations D).product (range B)).filter fun db =>
    (roughSearchSites D db.1 H0 k L0 s db.2).Nonempty

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
def candidateField (D H0 k L0 B s : ℕ) : Finset (ℕ × ℕ) :=
  (candidateBlocks D H0 k L0 B s).image fun db =>
    (db.1,firstRoughSite D db.1 H0 k L0 s db.2)

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
def fullBlocks (H0 k L0 ell : ℕ) : ℕ := (ell-L0-H0)/(k+L0)

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
theorem firstRoughSiteInSearch (D d H0 k s b : ℕ) {L0 : ℕ} (hL : 0 < L0) :
    searchStart H0 k L0 b ≤ firstRoughSite D d H0 k L0 s b ∧
      firstRoughSite D d H0 k L0 s b < searchStart H0 k L0 b+L0 := by
  unfold firstRoughSite
  split_ifs with h
  · have hm := (mem_filter.mp (min'_mem (roughSearchSites D d H0 k L0 s b) h)).1
    have ht := mem_range.mp hm
    omega
  · omega

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
theorem firstRoughSiteRough (D d H0 k L0 s b : ℕ)
    (h : (roughSearchSites D d H0 k L0 s b).Nonempty) :
    Roughness.roughAt (framePrimes D)
      (ceilingIndex d s+firstRoughSite D d H0 k L0 s b) := by
  have hm := (mem_filter.mp (min'_mem (roughSearchSites D d H0 k L0 s b) h)).2
  simpa only [firstRoughSite, dif_pos h, Nat.add_assoc] using hm

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
theorem firstRoughSiteMinimal (D d H0 k L0 s b : ℕ)
    (h : (roughSearchSites D d H0 k L0 s b).Nonempty)
    {t : ℕ} (ht : t ∈ roughSearchSites D d H0 k L0 s b) :
    firstRoughSite D d H0 k L0 s b ≤ searchStart H0 k L0 b+t := by
  unfold firstRoughSite
  rw [dif_pos h]
  exact Nat.add_le_add_left (min'_le _ _ ht) _

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
theorem firstRoughSiteSeparation (D d H0 k s : ℕ) {L0 b c : ℕ}
    (hL : 0 < L0) (hbc : b < c) :
    firstRoughSite D d H0 k L0 s b+k < firstRoughSite D d H0 k L0 s c := by
  have hb := firstRoughSiteInSearch D d H0 k s b hL
  have hc := firstRoughSiteInSearch D d H0 k s c hL
  have hmul := Nat.mul_le_mul_right (k+L0) (Nat.succ_le_of_lt hbc)
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hmul
  dsimp only [searchStart] at hb hc
  omega

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
theorem firstRoughSiteInjective (D d H0 k s : ℕ) {L0 : ℕ} (hL : 0 < L0) :
    Function.Injective (firstRoughSite D d H0 k L0 s) := by
  intro b c he
  rcases lt_trichotomy b c with h | h | h
  · have hh := firstRoughSiteSeparation D d H0 k s hL h
    omega
  · exact h
  · have hh := firstRoughSiteSeparation D d H0 k s hL h
    omega

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
theorem candidatePairInjective (D H0 k s : ℕ) {L0 : ℕ} (hL : 0 < L0) :
    Function.Injective (fun db : ℕ × ℕ =>
      (db.1,firstRoughSite D db.1 H0 k L0 s db.2)) := by
  rintro ⟨d,b⟩ ⟨e,c⟩ he
  have hd : d = e := congrArg Prod.fst he
  subst e
  have hj := congrArg Prod.snd he
  exact congrArg (Prod.mk d) (firstRoughSiteInjective D d H0 k s hL hj)

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
theorem candidateFieldCard (D H0 k B s : ℕ) {L0 : ℕ} (hL : 0 < L0) :
    (candidateField D H0 k L0 B s).card = (candidateBlocks D H0 k L0 B s).card :=
  card_image_of_injective _ (candidatePairInjective D H0 k s hL)

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
theorem candidateFieldCardSum (D H0 k B s : ℕ) {L0 : ℕ} (hL : 0 < L0) :
    ((candidateField D H0 k L0 B s).card : ℝ) =
      ∑ d ∈ dilations D, ∑ b ∈ range B,
        if (roughSearchSites D d H0 k L0 s b).Nonempty then (1 : ℝ) else 0 := by
  rw [candidateFieldCard D H0 k B s hL]
  simp only [candidateBlocks, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  exact Finset.sum_product _ _ _

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
theorem candidateBlockFailure {D d L0 : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (hL : 0 < L0) (H0 k b : ℕ) :
    (((range (frameworkModulus D)).filter fun s =>
      ¬(roughSearchSites D d H0 k L0 s b).Nonempty).card : ℝ)/(frameworkModulus D : ℝ) ≤
        1/((L0 : ℝ)*Roughness.rho (framePrimes D)) := by
  have he (s : ℕ) : ¬(roughSearchSites D d H0 k L0 s b).Nonempty ↔
      cofactorChainCount D d L0 (searchStart H0 k L0 b) s = 0 := by
    simp only [roughSearchSites, cofactorChainCount, Roughness.roughProgressionCount,
      one_mul, not_nonempty_iff_eq_empty, card_eq_zero]
  simpa only [he] using
    actualChainEmptyBound hd hdD (searchStart H0 k L0 b) hL

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
theorem candidateBlockSuccess {D d L0 : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (hL : 0 < L0) (H0 k b : ℕ) :
    1-1/((L0 : ℝ)*Roughness.rho (framePrimes D)) ≤
      (∑ s ∈ range (frameworkModulus D),
        if (roughSearchSites D d H0 k L0 s b).Nonempty then (1 : ℝ) else 0)/
        (frameworkModulus D : ℝ) := by
  have hfail := candidateBlockFailure hd hdD hL H0 k b
  have hQr : (0 : ℝ) < frameworkModulus D := by exact_mod_cast framework_modulus_pos D
  have hpartition :
      (∑ s ∈ range (frameworkModulus D),
        if (roughSearchSites D d H0 k L0 s b).Nonempty then (1 : ℝ) else 0)+
      (((range (frameworkModulus D)).filter fun s =>
        ¬(roughSearchSites D d H0 k L0 s b).Nonempty).card : ℝ) = frameworkModulus D := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      ← sum_add_distrib]
    calc
      _ = ∑ _s ∈ range (frameworkModulus D), (1 : ℝ) := by
        apply sum_congr rfl
        intro s _
        split_ifs <;> norm_num
      _ = _ := by simp
  have he :
      (∑ s ∈ range (frameworkModulus D),
        if (roughSearchSites D d H0 k L0 s b).Nonempty then (1 : ℝ) else 0)/
        (frameworkModulus D : ℝ)+
      (((range (frameworkModulus D)).filter fun s =>
        ¬(roughSearchSites D d H0 k L0 s b).Nonempty).card : ℝ)/(frameworkModulus D : ℝ) = 1 := by
    rw [← add_div, hpartition, div_self hQr.ne']
  linarith

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
theorem candidateFieldMean (D H0 k B : ℕ) {L0 : ℕ} (hL : 0 < L0) :
    ((dilations D).card : ℝ)*(B : ℝ)*
        (1-1/((L0 : ℝ)*Roughness.rho (framePrimes D))) ≤
      (∑ s ∈ range (frameworkModulus D), ((candidateField D H0 k L0 B s).card : ℝ))/
        (frameworkModulus D : ℝ) := by
  have hcard (s : ℕ) := candidateFieldCardSum D H0 k B s hL
  simp_rw [hcard]
  rw [sum_comm]
  simp_rw [sum_comm (s := range (frameworkModulus D)) (t := range B)]
  rw [sum_div]
  simp_rw [sum_div]
  calc
    _ = ∑ d ∈ dilations D, ∑ _b ∈ range B,
        (1-1/((L0 : ℝ)*Roughness.rho (framePrimes D))) := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      have hmem := mem_Ioc.mp hd
      have hdpos : 0 < d := by omega
      apply sum_le_sum
      intro b _
      simpa only [sum_div] using candidateBlockSuccess hdpos hmem.2 hL H0 k b

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
theorem memCandidateField {D H0 k L0 B s d j : ℕ} :
    (d,j) ∈ candidateField D H0 k L0 B s ↔
      d ∈ dilations D ∧ ∃ b < B,
        (roughSearchSites D d H0 k L0 s b).Nonempty ∧
        firstRoughSite D d H0 k L0 s b = j := by
  constructor
  · intro hj
    obtain ⟨⟨e,b⟩,hb,he⟩ := mem_image.mp hj
    have hed : e = d := congrArg Prod.fst he
    subst e
    have hej : firstRoughSite D d H0 k L0 s b = j := congrArg Prod.snd he
    obtain ⟨hpair,hrough⟩ := mem_filter.mp hb
    obtain ⟨hd,hb⟩ := mem_product.mp hpair
    exact ⟨hd,b,mem_range.mp hb,hrough,hej⟩
  · rintro ⟨hd,b,hb,hr,hej⟩
    apply mem_image.mpr
    refine ⟨(d,b),mem_filter.mpr ⟨mem_product.mpr ⟨hd,mem_range.mpr hb⟩,hr⟩,?_⟩
    exact congrArg (Prod.mk d) hej

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
theorem fullBlocksFit (H0 k L0 ell : ℕ) (hH : H0+L0 ≤ ell) :
    H0+fullBlocks H0 k L0 ell*(k+L0)+L0 ≤ ell := by
  have h := Nat.div_mul_le_self (ell-L0-H0) (k+L0)
  unfold fullBlocks
  omega

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
theorem candidateFieldPositions {D H0 k L0 B s d j ell : ℕ}
    (hL : 0 < L0) (hfit : H0+B*(k+L0)+L0 ≤ ell)
    (hj : (d,j) ∈ candidateField D H0 k L0 B s) :
    H0 ≤ j ∧ j+L0 ≤ ell := by
  obtain ⟨_,b,hb,_,hej⟩ := memCandidateField.mp hj
  have hbounds := firstRoughSiteInSearch D d H0 k s b hL
  have hmul := Nat.mul_le_mul_right (k+L0) (Nat.succ_le_of_lt hb)
  simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hmul
  dsimp only [searchStart] at hbounds
  omega

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
theorem candidateFieldSeparation {D H0 k L0 B s d j t : ℕ}
    (hL : 0 < L0) (hj : (d,j) ∈ candidateField D H0 k L0 B s)
    (ht : (d,t) ∈ candidateField D H0 k L0 B s) (hjt : j < t) : j+k < t := by
  obtain ⟨_,b,_,_,hb⟩ := memCandidateField.mp hj
  obtain ⟨_,c,_,_,hc⟩ := memCandidateField.mp ht
  rcases lt_trichotomy b c with h | h | h
  · have hh := firstRoughSiteSeparation D d H0 k s hL h
    omega
  · subst c
    omega
  · have hh := firstRoughSiteSeparation D d H0 k s hL h
    omega

/-- Paper: prop:positive (Proposition F.32), actual first rough candidate in each complete block.
-/
theorem candidateFieldUnshared {D H0 k L0 B s d j : ℕ}
    (hj : (d,j) ∈ candidateField D H0 k L0 B s) :
    LambertDigits.Digits.Foundation.Pivot.InOctave D d ∧
      LambertDigits.Digits.Foundation.Pivot.IsUnshared D d (ceilingIndex d s+j) := by
  obtain ⟨⟨e,b⟩,hb,he⟩ := mem_image.mp hj
  have hed : e = d := congrArg Prod.fst he
  subst e
  have hej : firstRoughSite D d H0 k L0 s b = j := congrArg Prod.snd he
  obtain ⟨hpair,hrough⟩ := mem_filter.mp hb
  have hd := (mem_product.mp hpair).1
  have hmem := mem_Ioc.mp hd
  have hoct : LambertDigits.Digits.Foundation.Pivot.InOctave D d := ⟨by omega,hmem.2⟩
  refine ⟨hoct,unpartitioned_of_rough hoct ?_⟩
  apply (frameRoughIff D _).mp
  rw [← hej]
  exact firstRoughSiteRough D d H0 k L0 s b hrough

end LambertDigits.Profiles.Adaptive.PositiveCandidates

#print axioms LambertDigits.Profiles.Adaptive.PositiveCandidates.candidateFieldMean
#print axioms LambertDigits.Profiles.Adaptive.PositiveCandidates.candidateFieldSeparation
