import LambertDigits.Poisson.Hits.MarksPath

/-!
# Actual τ lists and the global comparison event

The arithmetic list uses v₂(τ((n+t)/d)) and U((n+t)/d) directly.
On the comparison event it is exactly the model list.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits.TauArray
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

def arithHeightsList (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k Y)) : Finset (Fin (J Y η)) :=
  minusTargetList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val
    (fun d t => LambertDigits.Digits.Laws.vTau ((n + t) / d)) (retained Y gut s) i.val 0

def arithLabelCode (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (n t : ℕ) :
    Fin (J Y η) → Fin (G R) := fun a =>
  (Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R))
    (markResidue R hR ((n + t) /
      ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val.1))

def arithList (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k Y)) : Finset (Fin (J Y η * G R)) :=
  marksListLift (arithLabelCode Y η R hR n i.val) (arithHeightsList Y η gut s n i)

theorem arith_list_excluded (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (gut : Fin (Q Y) → Prop) (s : Fin (Q Y)) (n : ℕ) (i : Fin (k Y))
    (hi : ¬retained Y gut s i.val) : arithList Y η R hR gut s n i = ∅ := by
  simp only [arithList, arithHeightsList, minusTargetList,
    raw_minus_target_list_excluded _ _ _ _ _ _ _ hi,
    encode_list_empty, marks_list_lift_empty]

theorem markResidue_eq_of_markU_eq (R : ℕ) (hR : 1 ≤ R) {n m : ℕ}
    (hn : n ≠ 0) (hm : m ≠ 0) (h : LambertDigits.Digits.Laws.markU n = LambertDigits.Digits.Laws.markU m) :
    markResidue R hR n = markResidue R hR m := by
  apply Subtype.ext
  apply Fin.ext
  rw [markResidue_val R hR hn, markResidue_val R hR hm, h]

/-- The height field agrees exactly on every retained source. -/
theorem arith_heights_list_eq_heights_list (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ)
    (hnpos : 0 < n) (hn : n % Q Y = s.val)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ∀ t ∈ candidates Y, ((n + t).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hlarge : ∀ t ∈ candidates Y, ∀ p : ℕ, p.Prime → P Y < p → ¬p ^ 2 ∣ n + t)
    (i : Fin (k Y)) :
    arithHeightsList Y η (goodClass Y) s n i =
      heightsList Y η (goodClass Y) s i
        (meanCount Y n i.val + remainderCount Y n i.val) := by
  unfold arithHeightsList heightsList minusTargetList
  congr 1
  unfold rawMinusTargetList
  by_cases hi : retained Y (goodClass Y) s i.val
  · simp only [if_pos hi]
    congr 1
    apply image_congr
    intro dj hdj
    obtain ⟨hdj, hdt⟩ := mem_filter.mp hdj
    obtain ⟨hd, hj⟩ := mem_product.mp hdj
    have ht : i.val ∈ candidates Y := mem_range.mpr i.isLt
    have hdnt : dj.1 ∣ n + i.val := by
      have hmod : Nat.ModEq (Q Y) n s.val := by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt s.isLt] using hn
      exact ((hmod.add_right i.val).dvd_iff (hdQ _ hd)).mpr
        (hdt ▸ dvd_add_source_shift (dilations_pos hd))
    have hE := (tau_decomposition Y s n i.val dj.1 (by omega) (dilations_pos hd)
      (hdQ _ hd) hdnt (hdP _ hd) hn (hi.1.1 i.val ht)
      (hlarge i.val ht) hPU (hrest i.val ht)).1
    apply Prod.ext
    · rfl
    · dsimp only
      unfold kappa
      rw [hE]
      omega
  · simp only [if_neg hi]

/-- The source mark of the arithmetic list is exactly the label chosen
in advance. This assertion is needed only on actual incidences. -/
theorem arith_label_code_eq_on_list (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (n : ℕ) (hnpos : 0 < n) (hn : n % Q Y = s.val)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ∀ t ∈ candidates Y, ((n + t).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hlarge : ∀ t ∈ candidates Y, ∀ p : ℕ, p.Prime → P Y < p → ¬p ^ 2 ∣ n + t)
    (i : Fin (k Y)) (a : Fin (J Y η))
    (ha : a ∈ arithHeightsList Y η (goodClass Y) s n i) :
    arithLabelCode Y η R hR n i.val a = labelCode Y η R hR s i.val a := by
  let c := ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val
  have hraw := (mem_encode_list_iff _ a).mp ha
  obtain ⟨hi, hd, _, _, j, _, _, htj, _⟩ := mem_raw_minus_target_list_iff.mp hraw
  have ht : i.val ∈ candidates Y := mem_range.mpr i.isLt
  have hds : c.1 ∣ s.val + i.val := htj ▸ dvd_add_source_shift (dilations_pos hd)
  have hdnt : c.1 ∣ n + i.val := by
    have hmod : Nat.ModEq (Q Y) n s.val := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt s.isLt] using hn
    exact ((hmod.add_right i.val).dvd_iff (hdQ _ hd)).mpr hds
  have hU := (tau_decomposition Y s n i.val c.1 (by omega) (dilations_pos hd)
    (hdQ _ hd) hdnt (hdP _ hd) hn (hi.1.1 i.val ht)
    (hlarge i.val ht) hPU (hrest i.val ht)).2
  have hnd : (n + i.val) / c.1 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (by omega) hdnt) (dilations_pos hd)).ne'
  have hdA := dvd_small_partial Y s c.1 i.val (hdQ _ hd) hds
  have hAd : smallPartial Y s i.val / c.1 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (small_partial_pos Y s i.val) hdA)
      (dilations_pos hd)).ne'
  exact congrArg (Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R))
    (markResidue_eq_of_markU_eq R hR hnd hAd hU)

/-- Exact equality of all marked cells on the arithmetic comparison
event; initial weights and cell sets are unchanged. -/
theorem arith_list_eq_list (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (n : ℕ) (hnpos : 0 < n) (hn : n % Q Y = s.val)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ∀ t ∈ candidates Y, ((n + t).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hlarge : ∀ t ∈ candidates Y, ∀ p : ℕ, p.Prime → P Y < p → ¬p ^ 2 ∣ n + t)
    (i : Fin (k Y)) :
    arithList Y η R hR (goodClass Y) s n i =
      list Y η R hR (goodClass Y) s i
        (meanCount Y n i.val + remainderCount Y n i.val) := by
  unfold arithList list marksListLift
  rw [← arith_heights_list_eq_heights_list Y η s n hnpos hn hdQ hdP hPU hrest hlarge i]
  apply image_congr
  intro a ha
  unfold marksCellLift
  rw [arith_label_code_eq_on_list Y η R hR s n hnpos hn hdQ hdP hPU hrest hlarge i a ha]

/-- On the good event of the full model coupling, the entire path agrees. -/
theorem model_lists_path_eq_arith_list (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (K : ModelCoupling Y s) (nz : ℕ × (Offset Y → ℕ))
    (hnz : K.law.mass nz ≠ 0)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ∀ t ∈ candidates Y, ((nz.1 + t).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hlarge : ∀ t ∈ candidates Y, ∀ p : ℕ, p.Prime → P Y < p → ¬p ^ 2 ∣ nz.1 + t)
    (hmodell : ∀ t : Offset Y, meanCount Y nz.1 t.val = nz.2 t) :
    modelListsPath Y η R hR (goodClass Y) s nz =
      arithList Y η R hR (goodClass Y) s nz.1 := by
  have hclass := mem_filter.mp (model_coupling_on_class Y s K nz hnz)
  have hnpos : 0 < nz.1 := by
    have := (mem_Ioc.mp hclass.1).1
    omega
  funext i
  unfold modelListsPath
  rw [list_masked_remainder]
  have hzi : poissonPathEquiv Y nz.2 i = meanCount Y nz.1 i.val :=
    (hmodell ((offsetEquivFin Y).symm i)).symm
  rw [hzi]
  exact (arith_list_eq_list Y η R hR s nz.1 hnpos hclass.2 hdQ hdP hPU hrest hlarge i).symm

#print axioms arith_list_eq_list
#print axioms model_lists_path_eq_arith_list

end LambertDigits.Poisson.Hits.TauArray
