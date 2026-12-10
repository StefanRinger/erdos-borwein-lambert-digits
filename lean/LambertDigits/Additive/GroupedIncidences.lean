import LambertDigits.Additive.GroupedLists

/-! # Exact finite averaged incidence counting for the independent group shift -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), fixing
one pattern member, different group starts across all uniform residues
give different original cells. -/
theorem groupedMemberMapInjective (F : Finset ℕ) (x₀ f : ℕ) :
    Function.Injective (fun ru : Fin (patternSpan F)×(ℕ×ℕ) =>
      (ru.2.1,groupedStart F x₀ ru.1 ru.2.2+f)) := by
  intro ru sv he
  have hd := congrArg Prod.fst he
  have hx := congrArg Prod.snd he
  change ru.2.1=sv.2.1 at hd
  have hstart : ru.1.val+patternSpan F*ru.2.2=sv.1.val+patternSpan F*sv.2.2 := by
    dsimp only [groupedStart] at hx
    omega
  have hmod := congrArg (fun n => n%patternSpan F) hstart
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ru.1.isLt,
    Nat.mod_eq_of_lt sv.1.isLt] at hmod
  have hprod : patternSpan F*ru.2.2=patternSpan F*sv.2.2 := by omega
  have hu := Nat.eq_of_mul_eq_mul_left (patternSpanPositive F) hprod
  exact Prod.ext (Fin.ext hmod) (Prod.ext hd hu)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), averaging
all independent residue shifts uses each original cell at most once per
pattern member. There is no growing offset-union factor. -/
theorem sumGroupedTargetsCardLe (F ds : Finset ℕ) (x₀ ell : ℕ) (A : Finset (ℕ×ℕ)) :
    (∑r : Fin (patternSpan F),(groupedTargets F ds x₀ ell r A).card)≤F.card*A.card := by
  let T := (univ : Finset (Fin (patternSpan F)))×ˢgroupedCells F ds x₀ ell
  let member : ℕ → Fin (patternSpan F)×(ℕ×ℕ) → ℕ×ℕ :=
    fun f ru => (ru.2.1,groupedStart F x₀ ru.1 ru.2.2+f)
  let S := T.filter fun ru => ∃f∈F,member f ru∈A
  have he : (∑r : Fin (patternSpan F),(groupedTargets F ds x₀ ell r A).card)=S.card := by
    simp only [S,T,member,groupedTargets,card_eq_sum_ones,sum_filter,sum_product]
  have hsub : S⊆F.biUnion (fun f => T.filter (fun ru => member f ru∈A)) := by
    intro ru hru
    obtain ⟨hT,f,hf,hA⟩ := mem_filter.mp hru
    exact mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨hT,hA⟩⟩
  have hc (f : ℕ) : (T.filter (fun ru => member f ru∈A)).card≤A.card := by
    rw [←card_image_of_injective _ (groupedMemberMapInjective F x₀ f)]
    apply card_le_card
    intro dx hdx
    obtain ⟨ru,hru,rfl⟩ := mem_image.mp hdx
    exact (mem_filter.mp hru).2
  calc
    _ = S.card := he
    _ ≤ (F.biUnion (fun f => T.filter (fun ru => member f ru∈A))).card := card_le_card hsub
    _ ≤ ∑f∈F,(T.filter (fun ru => member f ru∈A)).card := card_biUnion_le
    _ ≤ ∑_f∈F,A.card := sum_le_sum (fun f _ => hc f)
    _ = _ := by simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
same exact averaged pattern-size bound holds for every hypothetical
read list of the original arithmetic construction. -/
theorem sumGroupedListCardLe (F ds : Finset ℕ) (x₀ ell L a : ℕ)
    (κ : ℕ → ℕ → ℕ) (read : ℕ → Prop) (t y : ℕ) :
    (∑r : Fin (patternSpan F),(groupedList F ds x₀ ell L a κ read r t y).card)≤
      F.card*listsMultiplicity ds L a read t := by
  simp_rw [groupedListCard]
  exact (sumGroupedTargetsCardLe F ds x₀ ell _).trans
    (Nat.mul_le_mul_left F.card (card_raw_target_list_le _ _ _ _ _ _ _ _ _))

end LambertDigits.Additive

#print axioms LambertDigits.Additive.sumGroupedListCardLe
