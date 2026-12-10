import LambertDigits.Additive.ColoredPhaseRestorationSource
import LambertDigits.Additive.Model.TameOutsideSources

/-! # Exact inner source counts in the original phase cells -/
noncomputable section
open Filter Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- The literal number of inner sources landing at an output offset. -/
def arithmeticInnerCount (w : ℕ → ℕ) (m L x : ℕ) : ℕ :=
  ((Icc 1 L).filter (fun j => j+w (m+j)=x)).card

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
Every hit in the full phase path is one actual inner source, and every
actual inner source occurs once; repeated source images remain counted. -/
theorem fullArithmeticPhaseHitsEqInner (w : ℕ → ℕ) (ds T : Finset ℕ)
    (x₀ ell L : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell)
    (hphase : g ∣ ell-x₀) (a n : ℕ) (b : Fin g)
    (hpos : ∀ d ∈ ds, 0 < d)
    (hcover : ∀ d ∈ ds, ∀ j ∈ Icc 1 L, sourceShift d a j ∈ T)
    (c : Fin (phaseCellCount ds x₀ ell g)) :
    let dx := ((phaseCellCode ds x₀ ell hg hx hphase a b).symm c).val
    ReadField.hits (arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b (fun _ => True)) c =
      arithmeticInnerCount w (coverIndex dx.1 n) L dx.2 := by
  let v := (phaseCellCode ds x₀ ell hg hx hphase a b).symm c
  have hd : v.val.1 ∈ ds := ((memPhaseCells ds x₀ ell a g b _ _).mp v.property).1
  have hdpos := hpos v.val.1 hd
  let A := (Icc 1 L).filter (fun j => j+w (coverIndex v.val.1 n+j)=v.val.2)
  have ht (j : ℕ) (hj : j ∈ A) : sourceShift v.val.1 a j ∈ T :=
    hcover v.val.1 hd j (mem_filter.mp hj).1
  change (univ.filter (fun i : Fin T.card => c ∈
    arithmeticPhasePath w ds T x₀ ell L hg hx hphase a n b (fun _ => True) i)).card = A.card
  symm
  apply card_bij (fun j hj => (coloredOffsetEquiv T).symm ⟨sourceShift v.val.1 a j,ht j hj⟩)
  · intro j hj
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    apply (memEncodePhaseCells ds x₀ ell hg hx hphase a b _ c).mpr
    apply (memArithmeticPhaseTargets w ds x₀ ell L a n g b _ _ _ _).mpr
    refine ⟨trivial,v.property,j,(mem_filter.mp hj).1,?_,(mem_filter.mp hj).2⟩
    simp [v]
  · intro j hj j' hj' he
    apply source_shift_injective hdpos a
    have he' := congrArg (fun i : Fin T.card => ((coloredOffsetEquiv T) i).val) he
    simpa only [Equiv.apply_symm_apply] using he'
  · intro i hi
    have hraw := (memEncodePhaseCells ds x₀ ell hg hx hphase a b _ c).mp (mem_filter.mp hi).2
    obtain ⟨_,_,j,hj,htj,hland⟩ :=
      (memArithmeticPhaseTargets w ds x₀ ell L a n g b _ _ _ _).mp hraw
    refine ⟨j,mem_filter.mpr ⟨hj,hland⟩,?_⟩
    apply (coloredOffsetEquiv T).injective
    apply Subtype.ext
    simpa only [Equiv.apply_symm_apply] using htj

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The inner-offset count is exactly the literal original source fiber. -/
theorem arithmeticInnerCountSourceFiber (w : ℕ → ℕ) (m L x : ℕ) :
    arithmeticInnerCount w m L x =
      ((Ioc m (m+L)).filter (fun q => shift w q=m+x)).card := by
  unfold arithmeticInnerCount
  apply card_bij (fun j _ => m+j)
  · intro j hj
    obtain ⟨hj,hh⟩ := mem_filter.mp hj
    have hj' := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,
      by unfold shift; omega⟩
  · intro j hj j' hj' he
    omega
  · intro q hq
    obtain ⟨hq,hh⟩ := mem_filter.mp hq
    have hq' := mem_Ioc.mp hq
    refine ⟨q-m,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,by omega⟩
    rw [Nat.add_sub_of_le hq'.1.le]
    unfold shift at hh
    omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
In the absence of an actual outside source, the inner source count is
the full arithmetic multiplicity H, with no exceptional resampling. -/
theorem arithmeticInnerCountEqH (w : ℕ → ℕ) (m L x : ℕ)
    (hout : ¬LambertDigits.Additive.Model.TameModel.outsideHits w m L x) :
    arithmeticInnerCount w m L x = H w (m+x) := by
  rw [arithmeticInnerCountSourceFiber]
  unfold H
  congr 1
  ext q
  simp only [mem_filter,mem_Ioc,mem_Icc]
  constructor
  · rintro ⟨⟨hm,hL⟩,hh⟩
    refine ⟨⟨by omega,?_⟩,hh⟩
    unfold shift at hh
    omega
  · rintro ⟨⟨hq1,hqx⟩,hh⟩
    refine ⟨?_,hh⟩
    by_contra hn
    exact hout ⟨q,hq1,by simpa only [mem_Ioc] using hn,hh⟩

/-- The actual phase mean of a test of the literal inner count. -/
def arithmeticPhaseCountMean (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a n g : ℕ) (b : Fin g) (φ : ℕ → ℝ) : ℝ :=
  (∑ dx ∈ phaseCells ds x₀ ell a g b,
    φ (arithmeticInnerCount w (coverIndex dx.1 n) L dx.2)) /
      (phaseCellCount ds x₀ ell g : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The literal actual phase count mean is nonnegative for a nonnegative test. -/
theorem arithmeticPhaseCountMeanNonneg (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a n g : ℕ) (b : Fin g) (φ : ℕ → ℝ) (hφ : ∀ n, 0 ≤ φ n) :
    0 ≤ arithmeticPhaseCountMean w ds x₀ ell L a n g b φ :=
  div_nonneg (sum_nonneg (fun _ _ => hφ _)) (Nat.cast_nonneg _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The original phase normalization retains the upper bound one. -/
theorem arithmeticPhaseCountMeanLeOne (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L a n : ℕ) {g : ℕ} (hg : 0 < g) (hx : x₀ ≤ ell)
    (hphase : g ∣ ell-x₀) (b : Fin g) (φ : ℕ → ℝ) (hφ : ∀ n, φ n ≤ 1) :
    arithmeticPhaseCountMean w ds x₀ ell L a n g b φ ≤ 1 := by
  have hs : (∑ dx ∈ phaseCells ds x₀ ell a g b,
      φ (arithmeticInnerCount w (coverIndex dx.1 n) L dx.2)) ≤
      (phaseCellCount ds x₀ ell g : ℝ) := by
    calc
      _ ≤ ∑ _dx ∈ phaseCells ds x₀ ell a g b, (1 : ℝ) := sum_le_sum (fun _ _ => hφ _)
      _ = _ := by simp only [sum_const,nsmul_eq_mul,mul_one,
        phaseCellsCard ds x₀ ell a hg hx hphase b,phaseCellCount]
  exact (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans (div_self_le_one _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The original class phase is exactly the actual source phase for every count test. -/
theorem arithmeticPhaseCountMeanAtSource (w : ℕ → ℕ) (ds : Finset ℕ)
    (x₀ ell L Q n a g : ℕ) (b : Fin g) (φ : ℕ → ℝ)
    (hpos : ∀ d ∈ ds, 0 < d) (hdQ : ∀ d ∈ ds, d ∣ Q)
    (hgQ : ∀ d ∈ ds, g ∣ Q/d) (hna : Nat.ModEq Q n a) :
    arithmeticPhaseCountMean w ds x₀ ell L a n g b φ =
      arithmeticPhaseCountMean w ds x₀ ell L n n g b φ := by
  unfold arithmeticPhaseCountMean
  rw [phaseCellsAtSource ds x₀ ell Q n a g b hpos hdQ hgQ hna]

end LambertDigits.Additive
