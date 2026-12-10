import LambertDigits.Additive.GeneralSourceMass

/-! # Exact finite distinction between repeated sources and represented targets -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators
namespace LambertDigits.Pairs.Arithmetic

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), a source is repeated
when a strictly smaller source in the same finite sample has its image. -/
def hasEarlierSource (h : ℕ→ℕ) (S : Finset ℕ) (n : ℕ) : Prop :=
  ∃m∈S,m<n ∧ h m=h n

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), precisely one source
in every nonempty finite image fibre has no smaller partner. -/
theorem firstSourcesCardEqImages (h : ℕ→ℕ) (S : Finset ℕ) :
    (S.filter (fun n=>¬hasEarlierSource h S n)).card=(S.image h).card := by
  apply card_bij (fun n _=>h n)
  · intro n hn
    exact mem_image.mpr ⟨n,(mem_filter.mp hn).1,rfl⟩
  · intro n hn m hm he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hnm | hmn
    · exact (mem_filter.mp hm).2 ⟨n,(mem_filter.mp hn).1,hnm,he⟩
    · exact (mem_filter.mp hn).2 ⟨m,(mem_filter.mp hm).1,hmn,he.symm⟩
  · intro y hy
    obtain ⟨n,hn,hny⟩ := mem_image.mp hy
    let T := S.filter (fun m=>h m=y)
    have hT : T.Nonempty := ⟨n,mem_filter.mpr ⟨hn,hny⟩⟩
    let m := T.min' hT
    have hm : m∈T := min'_mem T hT
    refine ⟨m,mem_filter.mpr ⟨(mem_filter.mp hm).1,?_⟩,(mem_filter.mp hm).2⟩
    rintro ⟨k,hk,hkm,hke⟩
    have hkT : k∈T := mem_filter.mpr ⟨hk,hke.trans (mem_filter.mp hm).2⟩
    have hmk : m ≤ k := min'_le T k hkT
    omega

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), the count of sources
with a smaller partner plus the distinct image count is exactly the sample size. -/
theorem repeatedPlusImagesCard (h : ℕ→ℕ) (S : Finset ℕ) :
    (S.filter (hasEarlierSource h S)).card+(S.image h).card=S.card := by
  rw [←firstSourcesCardEqImages]
  exact card_filter_add_card_filter_not (hasEarlierSource h S)

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), modifying a specified
set of sources increases the number of distinct images by at most that set's size. -/
theorem imageCardLeImageCardAddBad (f g : ℕ→ℕ) (S : Finset ℕ) (bad : ℕ→Prop)
    (hagree : ∀n∈S,¬bad n→f n=g n) :
    (S.image f).card ≤ (S.image g).card+(S.filter bad).card := by
  have hsub : S.image f⊆S.image g∪(S.filter bad).image f := by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    by_cases hb : bad n
    · exact mem_union_right _ (mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,hb⟩,rfl⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨n,hn,(hagree n hn hb).symm⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), the exact finite
distinct-image perturbation bound used after fixing the truncation. -/
theorem distinctImageCountChange (f g : ℕ→ℕ) (S : Finset ℕ) :
    |((S.image f).card : ℝ)-((S.image g).card : ℝ)| ≤
      ((S.filter (fun n=>f n≠g n)).card : ℝ) := by
  have hf := imageCardLeImageCardAddBad f g S (fun n=>f n≠g n)
    (fun n _ h=>not_not.mp h)
  have hg := imageCardLeImageCardAddBad g f S (fun n=>f n≠g n)
    (fun n _ h=>(not_not.mp h).symm)
  have hfR : ((S.image f).card : ℝ) ≤ (S.image g).card+(S.filter (fun n=>f n≠g n)).card := by
    exact_mod_cast hf
  have hgR : ((S.image g).card : ℝ) ≤ (S.image f).card+(S.filter (fun n=>f n≠g n)).card := by
    exact_mod_cast hg
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), the literal positive
prefix repeat count agrees with the finite smaller-partner predicate. -/
theorem repeatedSourcesNatEq (w : ℕ→ℕ) (N : ℕ) :
    repeatedSources w (N : ℝ)=
      ((Icc 1 N).filter (hasEarlierSource (shift w) (Icc 1 N))).card := by
  simp only [repeatedSources,prefixCount,Nat.floor_natCast]
  congr 1
  ext n
  simp only [mem_filter,mem_Icc,hasEarlierSource]
  constructor
  · rintro ⟨hn,m,hm,hmn,he⟩
    exact ⟨hn,m,⟨hm,by omega⟩,hmn,he⟩
  · rintro ⟨hn,m,hm,hmn,he⟩
    exact ⟨hn,m,hm.1,hmn,he⟩

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), precisely one source
per image is excluded from the literal smaller-partner count. -/
theorem repeatedSourcesPlusImages (w : ℕ→ℕ) (N : ℕ) :
    repeatedSources w (N : ℝ)+((Icc 1 N).image (shift w)).card=N := by
  rw [repeatedSourcesNatEq]
  simpa using repeatedPlusImagesCard (shift w) (Icc 1 N)

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), represented targets
in the positive prefix are images of sources in that same prefix. -/
theorem representedTargetsSubsetImages (w : ℕ→ℕ) (N : ℕ) :
    (Icc 1 N).filter (fun m=>H w m≠0)⊆(Icc 1 N).image (shift w) := by
  intro m hm
  obtain ⟨hm,hH⟩ := mem_filter.mp hm
  obtain ⟨n,hn,himage⟩ := (H_ne_zero_iff w m).mp hH
  exact mem_image.mpr ⟨n,mem_Icc.mpr ⟨hn,
    (source_le_height w n).trans (himage ▸ (mem_Icc.mp hm).2)⟩,himage⟩

/-- Paper: cor:additive-shift-pairs (Corollary 4.4), repeated sources
are bounded by nonvalues for every nonnegative displacement, without correlation. -/
theorem repeatedSourcesLeVoids (w : ℕ→ℕ) (N : ℕ) :
    repeatedSources w (N : ℝ) ≤ V w (N : ℝ) := by
  have hp := repeatedSourcesPlusImages w N
  have hsub := card_le_card (representedTargetsSubsetImages w N)
  have hsplit := card_filter_add_card_filter_not (s := Icc 1 N) (fun m=>H w m=0)
  change ((Icc 1 N).filter (fun m=>¬H w m=0)).card ≤
    ((Icc 1 N).image (shift w)).card at hsub
  have hV : V w (N : ℝ)=((Icc 1 N).filter (fun m=>H w m=0)).card := by
    simp only [LambertDigits.Additive.Model.V,prefixCount,Nat.floor_natCast]
    congr 1
    ext m
    simp only [mem_filter]
  simp only [Nat.card_Icc,Nat.add_sub_cancel_right] at hsplit
  rw [hV]
  omega

end LambertDigits.Pairs.Arithmetic
