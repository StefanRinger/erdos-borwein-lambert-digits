import LambertDigits.Additive.Model.TamePairSources
import LambertDigits.Additive.SourceCollisionUpper

/-! # Source collision bounds for an arbitrary bounded displacement

The finite counting arguments do not require additivity of the shift.
Only its literal bound on the finite source set is used.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
every image fibre of a displacement bounded by M has at most M+1 sources. -/
theorem boundedDisplacementFiberCard (f : ℕ → ℕ) (S : Finset ℕ) (M h : ℕ)
    (hbound : ∀n∈S,f n≤M) :
    (S.filter (fun n => shift f n=h)).card≤M+1 := by
  have hsub : S.filter (fun n => shift f n=h) ⊆ Icc (h-M) h := by
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    have hb := hbound n hn
    change n+f n=h at he
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h := card_le_card hsub
  rw [Nat.card_Icc] at h
  omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the number of partners of any selected source set uses the actual
displacement bound, without assuming the nonlinear shift is additive. -/
theorem boundedDisplacementCrossPairsCard (f : ℕ → ℕ) (S T : Finset ℕ) (M : ℕ)
    (hbound : ∀n∈T,f n≤M) :
    ((S×ˢT).filter (fun p => shift f p.1=shift f p.2)).card≤
      S.card*(M+1) := by
  have he : ((S×ˢT).filter (fun p => shift f p.1=shift f p.2)).card=
      ∑n∈S,(T.filter (fun m => shift f m=shift f n)).card := by
    simp only [card_filter,sum_product]
    apply sum_congr rfl
    intro n hn
    apply sum_congr rfl
    intro m hm
    simp only [eq_comm]
  rw [he]
  calc
    _ ≤ ∑_n∈S,(M+1) := sum_le_sum (fun n hn => boundedDisplacementFiberCard f T M _ hbound)
    _ = _ := by simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
discarding sources changes the literal ordered collision count by at
most twice their count times the actual fibre bound. -/
theorem orderedCollisionBadSourceLoss (f : ℕ → ℕ) (S : Finset ℕ) (bad : ℕ → Prop)
    (M : ℕ) (hbound : ∀n∈S,f n≤M) :
    (orderedSourcePairs f S).card≤
      (orderedSourcePairs f (S.filter (fun n => ¬bad n))).card+
        2*(M+1)*(S.filter bad).card := by
  let A := orderedSourcePairs f (S.filter (fun n => ¬bad n))
  let B := (((S.filter bad)×ˢS).filter
    (fun p => shift f p.1=shift f p.2))
  let C := ((S×ˢ(S.filter bad)).filter
    (fun p => shift f p.1=shift f p.2))
  have hsub : orderedSourcePairs f S⊆A∪B∪C := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hpS,hqS,hne⟩ := mem_offDiag.mp hp
    by_cases hpb : bad p.1
    · apply mem_union_left
      apply mem_union_right
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hpS,hpb⟩,hqS⟩,he⟩
    · by_cases hqb : bad p.2
      · apply mem_union_right
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hpS,mem_filter.mpr ⟨hqS,hqb⟩⟩,he⟩
      · apply mem_union_left
        apply mem_union_left
        exact mem_filter.mpr ⟨mem_offDiag.mpr
          ⟨mem_filter.mpr ⟨hpS,hpb⟩,mem_filter.mpr ⟨hqS,hqb⟩,hne⟩,he⟩
  have hB : B.card≤(S.filter bad).card*(M+1) :=
    boundedDisplacementCrossPairsCard f (S.filter bad) S M hbound
  have hswap : C.card=B.card := by
    apply card_bij (fun p _ => Prod.swap p)
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hpS,hqS⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hqS,hpS⟩,he.symm⟩
    · intro p hp q hq he
      exact Prod.swap_injective he
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hpS,hqS⟩ := mem_product.mp hp
      exact ⟨Prod.swap p,mem_filter.mpr ⟨mem_product.mpr ⟨hqS,hpS⟩,he.symm⟩,
        Prod.swap_swap p⟩
  have hcard := (card_le_card hsub).trans (card_union_le (A∪B) C)
  have hab := card_union_le A B
  change (orderedSourcePairs f S).card≤A.card+_ 
  rw [hswap] at hcard
  nlinarith [hB,hab]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
extending the source interval costs only the actual finite partner bound. -/
theorem intervalCollisionBoundedExtension (f : ℕ → ℕ) (a b R M : ℕ)
    (hbound : ∀n∈Ioc a (b+R),f n≤M) :
    intervalCollisionCount_f f a (b+R) ≤ intervalCollisionCount_f f a b+R*(M+1) := by
  let T := (((Ioc a (b+R))×ˢIoc b (b+R)).filter
    (fun p => p.1<p.2 ∧ shift f p.1=shift f p.2))
  have hsub : plusPairsF f (Ioc a (b+R))⊆plusPairsF f (Ioc a b)∪T := by
    intro p hp
    obtain ⟨hp,hpq,he⟩ := mem_filter.mp hp
    obtain ⟨hp1,hp2⟩ := mem_product.mp hp
    obtain ⟨hp1a,hp1b⟩ := mem_Ioc.mp hp1
    obtain ⟨hp2a,hp2b⟩ := mem_Ioc.mp hp2
    by_cases hq : p.2≤b
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Ioc.mpr ⟨hp1a,by omega⟩,mem_Ioc.mpr ⟨hp2a,hq⟩⟩,hpq,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Ioc.mpr ⟨hp1a,hp1b⟩,mem_Ioc.mpr ⟨by omega,hp2b⟩⟩,hpq,he⟩)
  have hT : T.card≤R*(M+1) := by
    have he : T.card=∑q∈Ioc b (b+R),
        ((Ioc a (b+R)).filter (fun p => p<q ∧ shift f p=shift f q)).card := by
      simp only [T,card_filter,sum_product]
      rw [sum_comm]
    rw [he]
    calc
      _ ≤ ∑q∈Ioc b (b+R),(M+1) := by
        apply sum_le_sum
        intro q hq
        refine (card_le_card ?_).trans (boundedDisplacementFiberCard f (Ioc a (b+R)) M (shift f q) hbound)
        intro p hp
        exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩
      _ = _ := by simp
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hT _))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the finite source-boundary error with its actual nonlinear displacement cap. -/
def boundedSourceCollisionBoundary (M : ℕ) (u : ℝ) (L : ℕ) : ℝ :=
  ((L+1 : ℕ) : ℝ)*(M+1)/u

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the original AP source law transfers bounded nonlinear collisions to
their literal C_f statistic, retaining the exact finite-window boundary. -/
theorem sampleWindowBoundedCollisions (f : ℕ → ℕ) {N : ℝ} {Q d : ℕ}
    (hQ : 0<Q) (hN : 4*(Q : ℝ)≤N) (hd : 0<d) (L M : ℕ)
    (hbound : ∀n∈Ioc ⌊N/d⌋₊ (⌊2*(N/d)⌋₊+(L+1)),f n≤M) :
    (∑n∈sample N,pointMass N Q n*
      intervalCollisionCount_f f (coverIndex d n) (coverIndex d n+L))≤
        (L : ℝ)*(1+4*Q/N)*(C_f f (N/d)+boundedSourceCollisionBoundary M (N/d) L) := by
  have hNpos : 0<N := by
    have hQr : (0 : ℝ)<Q := by exact_mod_cast hQ
    linarith
  have hdr : (0 : ℝ)<d := by exact_mod_cast hd
  have hs := mean_window_collision_f_le f (sample N) (coverIndex d)
    (pointMass N Q) L ⌊N/d⌋₊ (⌊2*(N/d)⌋₊+(L+1))
    (d*((1+4*Q/N)/N)) (by positivity)
    (fun n _ => point_mass_nonneg N Q n)
    (fun n hn => by
      have hb := cover_index_source_bounds hNpos.le hd hn
      exact ⟨hb.1,by omega⟩)
    (point_mass_cover_atom_le hQ hN hd)
  have hb : (intervalCollisionCount_f f ⌊N/d⌋₊ (⌊2*(N/d)⌋₊+(L+1)) : ℝ)≤
      intervalCollisionCount_f f ⌊N/d⌋₊ ⌊2*(N/d)⌋₊+
        ((L+1 : ℕ) : ℝ)*(M+1) := by
    exact_mod_cast intervalCollisionBoundedExtension f _ _ (L+1) M hbound
  refine hs.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_)
  unfold C_f intervalCollisionCount_f boundedSourceCollisionBoundary
  field_simp
  <;> ring

end LambertDigits.Additive
