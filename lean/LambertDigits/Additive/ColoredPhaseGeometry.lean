import LambertDigits.Additive.ColoredPhaseField
import LambertDigits.Additive.Model.TamePrimeParts

/-! # The retained phase-list geometry

The mask is the original multiplicity and small-prime-factor deletion
rule, followed by the literal test that an incidence is read. Every
geometric bound is proved from these lists, including hypothetical values.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Sieve.PrimeClasses
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The original good-class, multiplicity and small-prime-factor mask, evaluated
on the actual gcd fixed by the common initial modulus. -/
def coloredPhaseRetained (good : Prop) (full : Finset ℕ)
    (D a mStar B₁ Q : ℕ) (t : ℕ) : Prop :=
  arithRetained good full D a mStar B₁ (coloredSmallPart Q a) t

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
An offset pays its rest budget only when it is retained and actually read. -/
def coloredPhaseRead (good : Prop) (ds full : Finset ℕ)
    (D L a mStar B₁ Q : ℕ) (t : ℕ) : Prop :=
  coloredPhaseRetained good full D a mStar B₁ Q t ∧
    (shiftIncidences ds L a t).Nonempty

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
A paid offset has an actual source incidence and therefore a dilation divisor. -/
theorem coloredPhaseReadHasDivisor (good : Prop) (ds full : Finset ℕ)
    (D L a mStar B₁ Q : ℕ) (hpos : ∀ d ∈ ds, 0 < d)
    {t : ℕ} (ht : coloredPhaseRead good ds full D L a mStar B₁ Q t) :
    ∃ d ∈ ds, d ∣ a + t := by
  obtain ⟨⟨d, j⟩, hdj⟩ := ht.2
  obtain ⟨hdj, hdt⟩ := mem_filter.mp hdj
  have hd := (mem_product.mp hdj).1
  exact ⟨d, hd, hdt ▸ dvd_add_source_shift (hpos d hd)⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The retained list is a literal sublist of the original deletion-rule list. -/
theorem coloredPhaseTargetsSubsetRetained (w : ℕ → ℕ) (good : Prop)
    (ds full : Finset ℕ) (D x₀ ell L Q a g mStar B₁ : ℕ) (b : Fin g) (t y : ℕ) :
    coloredPhaseTargets w ds x₀ ell L Q a g b
      (coloredPhaseRead good ds full D L a mStar B₁ Q) t y ⊆
    rawTargetList ds x₀ ell L a (modelKappa w (coloredSmallPart Q a))
      (arithRetained good full D a mStar B₁ (coloredSmallPart Q a)) t y := by
  intro dx hdx
  have h := mem_raw_target_list_iff.mp (mem_filter.mp hdx).1
  exact mem_raw_target_list_iff.mpr ⟨h.1.1, h.2⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every hypothetical encoded list is bounded by its actual read multiplicity. -/
theorem coloredPhaseListCardLeMultiplicity (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L Q : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell)
    (hphase : g ∣ ell - x₀) (a : ℕ) (b : Fin g) (read : ℕ → Prop) (t y : ℕ) :
    (coloredPhaseList w ds x₀ ell L Q hg hx hphase a b read t y).card ≤
      listsMultiplicity ds L a read t := by
  rw [coloredPhaseListCard]
  exact coloredPhaseTargetsCardLe w ds x₀ ell L Q a g b read t y

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual finite offset numbering preserves the full incidence sum. -/
theorem coloredPhaseMultiplicitySum (ds T : Finset ℕ) (L a : ℕ) (read : ℕ → Prop) :
    (∑ i : Fin T.card, listsMultiplicity ds L a read (coloredOffsetEquiv T i).val) ≤
      ds.card * L := by
  calc
    _ = ∑ t : Offset T, listsMultiplicity ds L a read t.val :=
      (coloredOffsetEquiv T).sum_comp _
    _ = ∑ t ∈ T, listsMultiplicity ds L a read t := sum_coe_sort _ _
    _ ≤ ds.card * L := sum_lists_multiplicity_le ds T L a read

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The explicit original multiplicity deletion gives the claimed per-offset cap. -/
theorem coloredPhaseMultiplicityBound (good : Prop) (ds full : Finset ℕ)
    (D L a mStar B₁ Q : ℕ) (hpos : ∀ d ∈ ds, 0 < d) (hsub : ds ⊆ full) (t : ℕ) :
    listsMultiplicity ds L a
      (coloredPhaseRead good ds full D L a mStar B₁ Q) t ≤ mStar :=
  lists_multiplicity_le_to_deletion hpos hsub L a mStar _ (fun _ ht => ht.1.2.1) t

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual phase lists inherit the proved additive hypothetical co-degree;
the only growth input is the stated prime-power bound. -/
theorem coloredPhaseTargetsCoDegree {w : ℕ → ℕ} (hw : additive w) {Csmall : ℕ}
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    (good : Prop) (ds full : Finset ℕ) (D x₀ ell L Q a g mStar B₁ : ℕ)
    (b : Fin g) (hQ : 0 < Q) (hpos : ∀ d ∈ ds, 0 < d)
    (hbound : ∀ d ∈ ds, d ≤ D) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (t t' y y' : ℕ) (htt' : t ≠ t') :
    ((coloredPhaseTargets w ds x₀ ell L Q a g b
      (coloredPhaseRead good ds full D L a mStar B₁ Q) t y) ∩
     (coloredPhaseTargets w ds x₀ ell L Q a g b
      (coloredPhaseRead good ds full D L a mStar B₁ Q) t' y')).card ≤
        2 * (Csmall * B₁) + 1 := by
  apply (card_le_card (inter_subset_inter
    (coloredPhaseTargetsSubsetRetained w good ds full D x₀ ell L Q a g mStar B₁ b t y)
    (coloredPhaseTargetsSubsetRetained w good ds full D x₀ ell L Q a g mStar B₁ b t' y'))).trans
  apply tame_hypothetical_codegree hw hpow hpos hbound (coloredSmallPart Q a)
  · intro v
    exact (Nat.gcd_pos_of_pos_left (a + v) hQ).ne'
  · intro d hd v hdv
    exact Nat.dvd_gcd (hdQ d hd) hdv
  · exact htt'

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The lossless phase code preserves the same hypothetical co-degree bound. -/
theorem coloredPhaseListCoDegree {w : ℕ → ℕ} (hw : additive w) {Csmall : ℕ}
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    (good : Prop) (ds full : Finset ℕ) (D x₀ ell L Q mStar B₁ : ℕ) {g : ℕ}
    (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (a : ℕ) (b : Fin g)
    (hQ : 0 < Q) (hpos : ∀ d ∈ ds, 0 < d)
    (hbound : ∀ d ∈ ds, d ≤ D) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (t t' y y' : ℕ) (htt' : t ≠ t') :
    ((coloredPhaseList w ds x₀ ell L Q hg hx hphase a b
      (coloredPhaseRead good ds full D L a mStar B₁ Q) t y) ∩
     (coloredPhaseList w ds x₀ ell L Q hg hx hphase a b
      (coloredPhaseRead good ds full D L a mStar B₁ Q) t' y')).card ≤
        2 * (Csmall * B₁) + 1 := by
  unfold coloredPhaseList
  rw [← encodePhaseCellsInter, encodePhaseCellsCard _ _ _ _ _ _ _ _ _
    (inter_subset_left.trans (coloredPhaseTargetsSubset _ _ _ _ _ _ _ _ _ _ _ _))]
  exact coloredPhaseTargetsCoDegree hw hpow good ds full D x₀ ell L Q a g mStar B₁ b
    hQ hpos hbound hdQ t t' y y' htt'

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal read multiplicities in the chosen finite offset numbering. -/
def coloredPhaseMultiplicity (ds full T : Finset ℕ) (D L Q mStar B₁ : ℕ)
    (good : Fin Q → Prop) (a : Fin Q) (i : Fin T.card) : ℕ :=
  listsMultiplicity ds L a.val
    (coloredPhaseRead (good a) ds full D L a.val mStar B₁ Q)
    (coloredOffsetEquiv T i).val

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every field with these exact phase-list alphabets has the proved complete
geometric bounds; no phase intensity is an input. -/
theorem coloredPhaseGeometry {w : ℕ → ℕ} (hw : additive w) {Csmall : ℕ}
    (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    (ds full T : Finset ℕ) (D x₀ ell L Q mStar B₁ : ℕ) {g : ℕ}
    (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (b : Fin g)
    (hQ : 0 < Q) (hpos : ∀ d ∈ ds, 0 < d)
    (hbound : ∀ d ∈ ds, d ≤ D) (hsub : ds ⊆ full) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (good : Fin Q → Prop)
    (F : ReadField (Fin Q) (phaseCellCount ds x₀ ell g) T.card)
    (hzul : ∀ a i, F.admissible a i =
      coloredPhaseAlphabet w ds x₀ ell L Q hg hx hphase a.val b
        (coloredPhaseRead (good a) ds full D L a.val mStar B₁ Q)
        (coloredOffsetEquiv T i).val) :
    Geometry F (ds.card * L) (2 * (Csmall * B₁) + 1) mStar
      (coloredPhaseMultiplicity ds full T D L Q mStar B₁ good) := by
  constructor
  · intro a i z hz
    rw [hzul a i] at hz
    obtain ⟨y, rfl⟩ := (memColoredPhaseAlphabet _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hz
    exact coloredPhaseListCardLeMultiplicity _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · intro a
    exact coloredPhaseMultiplicitySum ds T L a.val _
  · intro a i
    exact coloredPhaseMultiplicityBound (good a) ds full D L a.val mStar B₁ Q
      hpos hsub (coloredOffsetEquiv T i).val
  · intro a i j hij z hz z' hz'
    rw [hzul a i] at hz
    rw [hzul a j] at hz'
    obtain ⟨y, rfl⟩ := (memColoredPhaseAlphabet _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hz
    obtain ⟨y', rfl⟩ := (memColoredPhaseAlphabet _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hz'
    exact coloredPhaseListCoDegree hw hpow (good a) ds full D x₀ ell L Q mStar B₁
      hg hx hphase a.val b hQ hpos hbound hdQ
      (coloredOffsetEquiv T i).val (coloredOffsetEquiv T j).val y y'
      (fun he => hij ((coloredOffsetEquiv T).injective (Subtype.ext he)))
  · omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The actual coupled coloured phase field satisfies all geometric conditions
under the original retention mask and the stated prime-power bound. -/
theorem coloredPhaseFieldGeometry {w : ℕ → ℕ} (hw : additive w)
    (C cap Csmall : ℕ) (hpow : ∀ p v : ℕ, p.Prime → 1 ≤ v → w (p ^ v) ≤ Csmall * v)
    (upper : ℝ) (ds full T P : Finset ℕ) (hC : ∀ p ∈ P, w p ≤ C)
    (D x₀ ell L Q mStar B₁ : ℕ) (hQ : 0 < Q) {g : ℕ}
    (hg : 0 < g) (hx : x₀ ≤ ell) (hphase : g ∣ ell - x₀) (b : Fin g)
    (hpos : ∀ d ∈ ds, 0 < d) (hbound : ∀ d ∈ ds, d ≤ D)
    (hsub : ds ⊆ full) (hdQ : ∀ d ∈ ds, d ∣ Q) (good : Fin Q → Prop)
    {N ξ : ℝ}
    (K : ∀ a : Fin Q, ColorModelCoupling N ξ Q T P (valueColor w C P hC) a) :
    Geometry
      (coloredPhaseField w C cap upper ds T P hC x₀ ell L Q hQ hg hx hphase b K
        (fun a => coloredPhaseRead (good a) ds full D L a.val mStar B₁ Q))
      (ds.card * L) (2 * (Csmall * B₁) + 1) mStar
      (coloredPhaseMultiplicity ds full T D L Q mStar B₁ good) :=
  coloredPhaseGeometry hw hpow ds full T D x₀ ell L Q mStar B₁ hg hx hphase b hQ
    hpos hbound hsub hdQ good _ (fun _ _ => rfl)

end LambertDigits.Additive
