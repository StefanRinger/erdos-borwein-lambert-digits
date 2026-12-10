import LambertDigits.Additive.ColoredWildPhaseLists
import LambertDigits.Additive.ColoredPhaseGeometry
import LambertDigits.Additive.ColoredCollisionSources
import LambertDigits.Arithmetic.Model.PairReadLength

/-! # Uniform collision bounds for the actual coloured phase paths -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical BigOperators
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), each hitting arbitrary read value uses a different position in the same genuine word. -/
theorem coloredPhaseHitsLeLength (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a : ℕ) (b : Fin g) (read : ℕ → Prop) (hpos : ∀ d ∈ ds, 0 < d)
    (y : Fin T.card → ℕ) (c : Fin (phaseCellCount ds x₀ ell g)) :
    ReadField.hits (fun i => coloredPhaseList w ds x₀ ell L Q hg hx hphase a b read
      (coloredOffsetEquiv T i).val (y i)) c ≤ L := by
  let v := (phaseCellCode ds x₀ ell hg hx hphase a b).symm c
  have hd : v.val.1 ∈ ds := ((memPhaseCells ds x₀ ell a g b _ _).mp v.property).1
  have hdpos := hpos v.val.1 hd
  have hs (i : Fin T.card)
      (hi : c ∈ coloredPhaseList w ds x₀ ell L Q hg hx hphase a b read
        (coloredOffsetEquiv T i).val (y i)) :
      positionsIndex v.val.1 a (coloredOffsetEquiv T i).val ∈ Icc 1 L ∧
        sourceShift v.val.1 a (positionsIndex v.val.1 a (coloredOffsetEquiv T i).val) =
          (coloredOffsetEquiv T i).val := by
    have hraw := (memEncodePhaseCells ds x₀ ell hg hx hphase a b _ c).mp hi
    obtain ⟨_,_,_,_,j,hj1,hjL,ht,_⟩ := mem_raw_target_list_iff.mp (mem_filter.mp hraw).1
    rw [positions_index_eq hdpos ht]
    exact ⟨mem_Icc.mpr ⟨hj1,hjL⟩,ht⟩
  have hbound : (univ.filter (fun i : Fin T.card =>
      c ∈ coloredPhaseList w ds x₀ ell L Q hg hx hphase a b read
        (coloredOffsetEquiv T i).val (y i))).card ≤ (Icc 1 L).card := by
    apply card_le_card_of_injOn
      (fun i : Fin T.card => positionsIndex v.val.1 a (coloredOffsetEquiv T i).val)
    · intro i hi
      exact (hs i (mem_filter.mp hi).2).1
    · intro i hi j hj he
      have hi' := (hs i (mem_filter.mp hi).2).2
      have hj' := (hs j (mem_filter.mp hj).2).2
      apply (coloredOffsetEquiv T).injective
      apply Subtype.ext
      exact hi'.symm.trans ((congrArg (sourceShift v.val.1 a) he).trans hj')
  simpa only [ReadField.hits,Nat.card_Icc,Nat.add_sub_cancel] using hbound

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the arbitrary phase pair test is bounded by the true word length times the incidence count. -/
theorem coloredPhasePairStatisticLeLengthIncidences (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀)
    (a : ℕ) (b : Fin g) (read : ℕ → Prop) (hpos : ∀ d ∈ ds, 0 < d)
    (y : Fin T.card → ℕ) :
    pairStatistic (fun i => coloredPhaseList w ds x₀ ell L Q hg hx hphase a b read
      (coloredOffsetEquiv T i).val (y i)) ≤ (L : ℝ) * (ds.card * L) := by
  have hb := pair_statistic_le_of_hits_and_card_sum (I := ds.card * L) _
    (coloredPhaseHitsLeLength w ds T x₀ ell L Q hg hx hphase a b read hpos y)
  apply le_trans (hb ?_)
  · simp only [Nat.cast_mul,le_refl]
  · exact (sum_le_sum (fun i _ => coloredPhaseListCardLeMultiplicity w ds x₀ ell L Q
    hg hx hphase a b read (coloredOffsetEquiv T i).val (y i))).trans
      (coloredPhaseMultiplicitySum ds T L a read)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual incidence-filtered model pair test has the same uniform length bound, including outside all comparison events. -/
theorem coloredWildModelPairStatisticLeLengthIncidences (w : ℕ → ℕ) (P k C cap : ℕ)
    (upper : ℝ) (ds T : Finset ℕ) (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g)
    (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀) (a : ℕ) (b : Fin g) (read : ℕ → Prop)
    (hpos : ∀ d ∈ ds, 0 < d) (nz : ℕ × (Offset T × Fin (C+1) → ℕ)) :
    pairStatistic (coloredWildModelPhasePath w P k C cap upper ds T x₀ ell L Q
      hg hx hphase a b read nz) ≤ (L : ℝ) * (ds.card * L) := by
  let y : Fin T.card → ℕ := fun i => weightedColorPath C T nz.2 i +
    coloredRestPath w C cap upper T (fun t => read t.val) nz.1 i
  apply (pairStatistic_mono (x := coloredWildModelPhasePath w P k C cap upper ds T
    x₀ ell L Q hg hx hphase a b read nz)
    (y := fun i => coloredPhaseList w ds x₀ ell L Q hg hx hphase a b read
      (coloredOffsetEquiv T i).val (y i)) ?_).trans
    (coloredPhasePairStatisticLeLengthIncidences w ds T x₀ ell L Q hg hx hphase a b read hpos y)
  intro i
  rw [←coloredWildPhaseListAtCoupling]
  exact coloredWildPhaseListSubset w P k ds x₀ ell L Q hg hx hphase a b read _ _

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the all-phase model pair sum has a uniform bound without an offset-count factor. -/
theorem coloredWildModelPairSumLeBound (w : ℕ → ℕ) (P k C cap : ℕ)
    (upper : ℝ) (ds T : Finset ℕ) (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g)
    (hx : x₀ ≤ ell) (hphase : g ∣ ell-x₀) (a : ℕ) (read : ℕ → Prop)
    (hpos : ∀ d ∈ ds, 0 < d) (nz : ℕ × (Offset T × Fin (C+1) → ℕ)) :
    (∑ b : Fin g, pairStatistic (coloredWildModelPhasePath w P k C cap upper ds T
      x₀ ell L Q hg hx hphase a b read nz)) ≤ (g : ℝ) * L * (ds.card * L) := by
  calc
    _ ≤ ∑ b : Fin g, (L : ℝ) * (ds.card * L) := sum_le_sum (fun b _ =>
      coloredWildModelPairStatisticLeLengthIncidences w P k C cap upper ds T
        x₀ ell L Q hg hx hphase a b read hpos nz)
    _ = _ := by simp; ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), genuine ordered source pairs in a length-L word have the universal quadratic count bound. -/
theorem orderedSourcePairsWindowCardLe (w : ℕ → ℕ) (m L : ℕ) :
    (orderedSourcePairs w (Ioc m (m+L))).card ≤ L*L := by
  calc
    _ ≤ ((Ioc m (m+L)).product (Ioc m (m+L))).card := by
      apply card_le_card
      intro pq hpq
      have hp := mem_offDiag.mp (mem_filter.mp hpq).1
      exact mem_product.mpr ⟨hp.1,hp.2.1⟩
    _ = _ := by simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the true finite source-pair observable is globally bounded, even at zero-mass source points. -/
theorem orderedSourcePairsSumLe (w : ℕ → ℕ) (ds : Finset ℕ) (L n : ℕ) :
    (∑ d ∈ ds, ((orderedSourcePairs w (Ioc (coverIndex d n) (coverIndex d n+L))).card : ℝ)) ≤
      (L : ℝ) * (ds.card * L) := by
  calc
    _ ≤ ∑ d ∈ ds, (L : ℝ) * L := sum_le_sum (fun d _ => by
      exact_mod_cast orderedSourcePairsWindowCardLe w (coverIndex d n) L)
    _ = _ := by simp; ring

end LambertDigits.Additive
#print axioms LambertDigits.Additive.coloredWildModelPairStatisticLeLengthIncidences
#print axioms LambertDigits.Additive.orderedSourcePairsSumLe
