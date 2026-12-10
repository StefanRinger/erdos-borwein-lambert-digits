import LambertDigits.Additive.NonlinearPoissonFailure
import LambertDigits.Additive.NonlinearIntensityIdentity
import LambertDigits.Additive.NonlinearReadLoss

/-! # The true nonlinear central incidence balance -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive.Nonlinear

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the original central incidence count reserves the true margin at both ends. -/
def centralIncidenceCount (alpha η Y : ℝ) : ℕ :=
  (words η Y).card*(wordLength alpha Y-margin alpha Y-margin alpha Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual total model incidence count uses the complete dependent coupling. -/
def modelTotal (alpha η Y : ℝ) (a : Fin (PaperParameter.Q Y))
    (nz : ℕ×(Offset (offsets alpha Y)×Fin 2→ℕ)) : ℝ :=
  ∑t : Offset (offsets alpha Y),
    ((nonlinearModelTargets (powerValue alpha) (PaperParameter.w Y)
      (PaperParameter.windowUpper Y) (words η Y) (offsets alpha Y)
      (margin alpha Y) (wordLength alpha Y) (readLength alpha Y)
      (PaperParameter.Q Y) a.val (readMask alpha η Y a) nz t).card : ℝ)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual central offset fibers partition every original central incidence. -/
theorem centralFiberSum (alpha η Y : ℝ) (a : Fin (PaperParameter.Q Y)) :
    (∑t : Offset (offsets alpha Y),
      (nonlinearCentralFiber (words η Y) (margin alpha Y) (wordLength alpha Y) a.val t.val).card)=
      centralIncidenceCount alpha η Y := by
  let A := words η Y×ˢIoc (margin alpha Y) (wordLength alpha Y-margin alpha Y)
  have hA (dj : ℕ×ℕ) (hdj : dj∈A) :
      sourceShift dj.1 a.val dj.2∈offsets alpha Y := by
    obtain ⟨hd,hj⟩ := mem_product.mp hdj
    apply sourceOffsetMem alpha η Y hd _ a.val
    have hh := (mem_Ioc.mp hj).2
    unfold readLength
    omega
  calc
    _ = A.card := by
      change (∑t : Offset (offsets alpha Y),(A.filter
        (fun dj => sourceShift dj.1 a.val dj.2=t.val)).card)=A.card
      simp only [card_eq_sum_ones,sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro dj hdj
      let q : Offset (offsets alpha Y) := ⟨sourceShift dj.1 a.val dj.2,hA dj hdj⟩
      change (∑t : Offset (offsets alpha Y),if q.val=t.val then 1 else 0)=1
      simp only [←Subtype.ext_iff,sum_ite_eq,mem_univ,if_true]
    _ = _ := by simp only [A,card_product,Nat.card_Ioc,centralIncidenceCount]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the real complete-model incidence count is nonnegative. -/
theorem modelTotalNonneg (alpha η Y : ℝ) (a : Fin (PaperParameter.Q Y))
    (nz : ℕ×(Offset (offsets alpha Y)×Fin 2→ℕ)) : 0≤modelTotal alpha η Y a nz :=
  sum_nonneg (fun _ _ => Nat.cast_nonneg _)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the complete-model incidence count never exceeds the original read incidences. -/
theorem modelTotalLeIncidence (alpha η Y : ℝ) (a : Fin (PaperParameter.Q Y))
    (nz : ℕ×(Offset (offsets alpha Y)×Fin 2→ℕ)) :
    modelTotal alpha η Y a nz ≤ incidenceCount alpha η Y := by
  calc
    _ ≤ ∑t : Offset (offsets alpha Y),
        ((shiftIncidences (words η Y) (readLength alpha Y) a.val t.val).card : ℝ) := by
      apply sum_le_sum
      intro t ht
      exact_mod_cast (nonlinearRawTargetsCard _ _ _ _ _ _ _ _ _ _).trans
        (show listsMultiplicity (words η Y) (readLength alpha Y) a.val
          (readMask alpha η Y a) t.val≤
            (shiftIncidences (words η Y) (readLength alpha Y) a.val t.val).card by
          unfold listsMultiplicity
          split_ifs <;> omega)
    _ = ∑t∈offsets alpha Y,
        ((shiftIncidences (words η Y) (readLength alpha Y) a.val t).card : ℝ) :=
      sum_coe_sort (offsets alpha Y) (fun t => ((shiftIncidences (words η Y) (readLength alpha Y) a.val t).card : ℝ))
    _ ≤ _ := by exact_mod_cast
      sum_shift_incidences_le (words η Y) (offsets alpha Y) (readLength alpha Y) a.val

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
every actual read-discard sum is nonnegative before any averaging. -/
theorem readDiscardSumNonneg (alpha η Y : ℝ) (a : Fin (PaperParameter.Q Y)) :
    0≤readDiscardSum alpha η Y a := by
  exact sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual central incidence balance pays only genuine read deletions and
one simultaneous Poisson failure on the same complete coupling. -/
theorem centralBalance {alpha η Y : ℝ} (ha : 0≤alpha) (hlam : 1≤scale Y)
    (hnu : 1≤PaperParameter.nu Y) (hcap : 2*(PaperParameter.w Y : ℝ)≤scale Y)
    (a : Fin (PaperParameter.Q Y)) (nz : ℕ×(Offset (offsets alpha Y)×Fin 2→ℕ)) :
    (centralIncidenceCount alpha η Y : ℝ)≤modelTotal alpha η Y a nz+
      readDiscardSum alpha η Y a+
      (if poissonFailure alpha Y nz then (centralIncidenceCount alpha η Y : ℝ) else 0) := by
  by_cases hb : poissonFailure alpha Y nz
  · rw [if_pos hb]
    linarith [modelTotalNonneg alpha η Y a nz,readDiscardSumNonneg alpha η Y a]
  rw [if_neg hb,add_zero,←centralFiberSum alpha η Y a,Nat.cast_sum]
  calc
    _ ≤ ∑t : Offset (offsets alpha Y),
        (((nonlinearModelTargets (powerValue alpha) (PaperParameter.w Y)
          (PaperParameter.windowUpper Y) (words η Y) (offsets alpha Y)
          (margin alpha Y) (wordLength alpha Y) (readLength alpha Y)
          (PaperParameter.Q Y) a.val (readMask alpha η Y a) nz t).card : ℝ)+
          if readMask alpha η Y a t.val then (0 : ℝ)
          else (shiftIncidences (words η Y) (readLength alpha Y) a.val t.val).card) := by
      apply sum_le_sum
      intro t ht
      by_cases hr : readMask alpha η Y a t.val
      · rw [if_pos hr,add_zero]
        exact_mod_cast centralFiberCardLeModel ha hlam hnu hcap a nz t hr (poissonCapAtOffset hb t)
      · rw [if_neg hr]
        have hc : ((nonlinearCentralFiber (words η Y) (margin alpha Y)
            (wordLength alpha Y) a.val t.val).card : ℝ)≤
            (shiftIncidences (words η Y) (readLength alpha Y) a.val t.val).card := by
          exact_mod_cast card_le_card (nonlinearCentralFiberSubset
            (show wordLength alpha Y≤readLength alpha Y by unfold readLength; omega))
        exact hc.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    _ = _ := by
      rw [sum_add_distrib]
      apply congrArg (fun r : ℝ => modelTotal alpha η Y a nz+r)
      exact sum_coe_sort (offsets alpha Y) (fun t =>
        if readMask alpha η Y a t then (0 : ℝ)
        else (shiftIncidences (words η Y) (readLength alpha Y) a.val t).card)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual central balance passes to its original complete-coupling expectation. -/
theorem centralMeanBalance {alpha η Y : ℝ} (ha : 0≤alpha) (hlam : 1≤scale Y)
    (hnu : 1≤PaperParameter.nu Y) (hcap : 2*(PaperParameter.w Y : ℝ)≤scale Y)
    (K : Couplings alpha Y) (a : Fin (PaperParameter.Q Y)) :
    (centralIncidenceCount alpha η Y : ℝ)≤(K a).law.mean (modelTotal alpha η Y a)+
      readDiscardSum alpha η Y a+
      (centralIncidenceCount alpha η Y : ℝ)*(K a).law.eventMass (poissonFailure alpha Y) := by
  let p := (K a).law
  let f := modelTotal alpha η Y a
  let C : ℝ := centralIncidenceCount alpha η Y
  let D := readDiscardSum alpha η Y a
  let bad := fun nz => if poissonFailure alpha Y nz then C else 0
  have hf := p.mean_summable_bounded f (incidenceCount alpha η Y)
    (modelTotalNonneg alpha η Y a) (modelTotalLeIncidence alpha η Y a)
  have hD := p.sum.summable.mul_right D
  have hb := p.mean_summable_bounded bad C
    (fun _ => by dsimp only [bad]; split_ifs <;> positivity)
    (fun _ => by dsimp only [bad]; split_ifs <;> first | exact le_rfl | positivity)
  have hfD : Summable (fun nz => p.mass nz*(f nz+D)) := by
    simpa only [mul_add] using hf.add hD
  have hsum : Summable (fun nz => p.mass nz*(f nz+D+bad nz)) := by
    simpa only [mul_add] using hfD.add hb
  have hh := p.mean_le_mean (fun _ => C) (fun nz => f nz+D+bad nz)
    (p.sum.summable.mul_right C) hsum
    (centralBalance ha hlam hnu hcap a)
  rw [p.mean_const,p.mean_add _ _ hfD hb,p.mean_add _ _ hf hD,
    p.mean_const] at hh
  simpa only [bad,p.mean_indicator_mul] using hh

end LambertDigits.Additive.Nonlinear
#print axioms LambertDigits.Additive.Nonlinear.centralMeanBalance
