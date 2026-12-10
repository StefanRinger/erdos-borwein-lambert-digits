import LambertDigits.Poisson.Hits.MarksDeletion
import LambertDigits.Foundations.Canonical.Poisson_Hits.PairsMarks

/-! # Concrete marked array hits as actual source fibers -/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits.TauArray
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

theorem source_at_offset (Y : ℝ) (s : Fin (Q Y)) (n d j t : ℕ)
    (hn : n % Q Y = s.val) (hd : 0 < d) (hdQ : d ∣ Q Y)
    (ht : sourceShift d s.val j = t) :
    (n + t) / d = coverIndex d n + j := by
  have hmod : Nat.ModEq (Q Y) n s.val := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt s.isLt] using hn
  have h := fixed_shifts hd hdQ hmod j
  rw [ht] at h
  rw [← h, Nat.mul_div_cancel_left _ hd]

theorem mem_full_arith_list_iff (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (i : Fin (k Y)) (a : Fin (J Y η * G R)) :
    let c := ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm
      (marksCellProjection a)).val
    a ∈ fullArithList Y η R hR s n i ↔
      ∃ j, 1 ≤ j ∧ j ≤ LPrime Y ∧ sourceShift c.1 s.val j = i.val ∧
        LambertDigits.Digits.Laws.hTau (coverIndex c.1 n + j) = coverIndex c.1 n + c.2 ∧
        LambertDigits.Digits.Laws.markU (coverIndex c.1 n + j) % 2 ^ R = (cellMark R a).val.val := by
  let c := (cellsEncoding (words Y η) (x0 Y) (ell Y)).symm (marksCellProjection a)
  have hd : c.val.1 ∈ words Y η := (mem_product.mp c.property).1
  have hx : c.val.2 ∈ Ioc (x0 Y) (ell Y) := (mem_product.mp c.property).2
  change a ∈ fullArithList Y η R hR s n i ↔
    ∃ j, 1 ≤ j ∧ j ≤ LPrime Y ∧ sourceShift c.val.1 s.val j = i.val ∧
      LambertDigits.Digits.Laws.hTau (coverIndex c.val.1 n + j) = coverIndex c.val.1 n + c.val.2 ∧
      LambertDigits.Digits.Laws.markU (coverIndex c.val.1 n + j) % 2 ^ R = (cellMark R a).val.val
  constructor
  · intro ha
    obtain ⟨b, hb, hba⟩ := mem_image.mp ha
    have hbproj : b = marksCellProjection a := by
      simpa only [marks_projection_lift] using congrArg marksCellProjection hba
    subst b
    have hraw := (mem_encode_list_iff _ (marksCellProjection a)).mp hb
    obtain ⟨_, _, _, _, j, hj1, hjL, htj, hland⟩ := mem_raw_minus_target_list_iff.mp hraw
    have hquot := source_at_offset Y s n c.val.1 j i.val hn
      (dilations_pos hd) (hdQ _ hd) htj
    have hqpos : (n + i.val) / c.val.1 ≠ 0 := by rw [hquot]; omega
    have htag : arithLabelCode Y η R hR n i.val (marksCellProjection a) =
        (finProdFinEquiv.symm a).2 := by
      simpa only [marksCellLift, Equiv.symm_apply_apply] using
        congrArg (fun z : Fin (J Y η * G R) => (finProdFinEquiv.symm z).2) hba
    have hmark : markResidue R hR ((n + i.val) / c.val.1) = cellMark R a := by
      simpa only [arithLabelCode, cellMark, Equiv.symm_apply_apply] using
        congrArg (Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)).symm htag
    refine ⟨j, hj1, hjL, htj, ?_, ?_⟩
    · unfold LambertDigits.Digits.Laws.hTau
      change c.val.2 + 0 + LambertDigits.Digits.Laws.vTau ((n + i.val) / c.val.1) = j at hland
      rw [hquot] at hland
      omega
    · have hval := congrArg (fun γ : LambertDigits.Digits.Laws.OddResidue R => γ.val.val) hmark
      rw [markResidue_val R hR hqpos, hquot] at hval
      exact hval
  · rintro ⟨j, hj1, hjL, htj, hland, hmark⟩
    have hquot := source_at_offset Y s n c.val.1 j i.val hn
      (dilations_pos hd) (hdQ _ hd) htj
    have hqpos : (n + i.val) / c.val.1 ≠ 0 := by rw [hquot]; omega
    apply mem_image.mpr
    refine ⟨marksCellProjection a, ?_, ?_⟩
    · apply (mem_encode_list_iff _ (marksCellProjection a)).mpr
      apply mem_raw_minus_target_list_iff.mpr
      refine ⟨trivial, hd, (mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2,
        j, hj1, hjL, htj, ?_⟩
      unfold LambertDigits.Digits.Laws.hTau at hland
      change c.val.2 + 0 + LambertDigits.Digits.Laws.vTau ((n + i.val) / c.val.1) = j
      rw [hquot]
      have hxpos := (mem_Ioc.mp hx).1
      omega
    · have hmark' : markResidue R hR ((n + i.val) / c.val.1) = cellMark R a := by
        apply Subtype.ext
        apply Fin.ext
        rw [markResidue_val R hR hqpos, hquot]
        exact hmark
      have htag : arithLabelCode Y η R hR n i.val (marksCellProjection a) =
          (finProdFinEquiv.symm a).2 := by
        simpa only [arithLabelCode, cellMark, Equiv.apply_symm_apply] using
          congrArg (Fintype.equivFin (LambertDigits.Digits.Laws.OddResidue R)) hmark'
      apply finProdFinEquiv.symm.injective
      simp only [marksCellLift, Equiv.symm_apply_apply]
      exact Prod.ext rfl htag

theorem shifted_source_fiber_card_tau (R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (m L h : ℕ) :
    ((Icc 1 L).filter fun j => LambertDigits.Digits.Laws.hTau (m + j) = h ∧
      LambertDigits.Digits.Laws.markU (m + j) % 2 ^ R = γ.val.val).card =
      ((Ioc m (m + L)).filter fun q => LambertDigits.Digits.Laws.hTau q = h ∧
        LambertDigits.Digits.Laws.markU q % 2 ^ R = γ.val.val).card := by
  apply card_bij (fun j _ => m + j)
  · intro j hj
    obtain ⟨hj, hh⟩ := mem_filter.mp hj
    have hj' := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hh⟩
  · intro j _ j' _ heq
    omega
  · intro q hq
    obtain ⟨hq, hh⟩ := mem_filter.mp hq
    have hq' := mem_Ioc.mp hq
    refine ⟨q - m, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · simpa only [Nat.add_sub_of_le hq'.1.le] using hh
    · omega

theorem full_arith_list_hits_eq (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y) (a : Fin (J Y η * G R)) :
    let c := ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm
      (marksCellProjection a)).val
    ReadField.hits (fullArithList Y η R hR s n) a =
      ((Ioc (coverIndex c.1 n) (coverIndex c.1 n + LPrime Y)).filter
        fun q => LambertDigits.Digits.Laws.hTau q = coverIndex c.1 n + c.2 ∧
          LambertDigits.Digits.Laws.markU q % 2 ^ R = (cellMark R a).val.val).card := by
  let c := (cellsEncoding (words Y η) (x0 Y) (ell Y)).symm (marksCellProjection a)
  have hd : c.val.1 ∈ words Y η := (mem_product.mp c.property).1
  change ReadField.hits (fullArithList Y η R hR s n) a =
    ((Ioc (coverIndex c.val.1 n) (coverIndex c.val.1 n + LPrime Y)).filter
      fun q => LambertDigits.Digits.Laws.hTau q = coverIndex c.val.1 n + c.val.2 ∧
        LambertDigits.Digits.Laws.markU q % 2 ^ R = (cellMark R a).val.val).card
  rw [← shifted_source_fiber_card_tau]
  symm
  unfold ReadField.hits
  let sourceSet := (Icc 1 (LPrime Y)).filter fun j =>
    LambertDigits.Digits.Laws.hTau (coverIndex c.val.1 n + j) = coverIndex c.val.1 n + c.val.2 ∧
      LambertDigits.Digits.Laws.markU (coverIndex c.val.1 n + j) % 2 ^ R = (cellMark R a).val.val
  have ht (j : ℕ) (hj : j ∈ sourceSet) : sourceShift c.val.1 s.val j < k Y :=
    (source_shift_lt (dilations_pos hd) (dilations_le hd)
      (mem_Icc.mp (mem_filter.mp hj).1).2 s.val).trans_le (Nat.le_succ _)
  apply card_bij (fun j hj => (⟨sourceShift c.val.1 s.val j, ht j hj⟩ : Fin (k Y)))
  · intro j hj
    have hj' := mem_filter.mp hj
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact (mem_full_arith_list_iff Y η R hR s n hn hdQ _ a).mpr
      ⟨j, (mem_Icc.mp hj'.1).1, (mem_Icc.mp hj'.1).2, rfl, hj'.2⟩
  · intro j _ j' _ heq
    exact source_shift_injective (dilations_pos hd) s.val (congrArg Fin.val heq)
  · intro i hi
    obtain ⟨j, hj1, hjL, htj, hland, hmark⟩ :=
      (mem_full_arith_list_iff Y η R hR s n hn hdQ i a).mp (mem_filter.mp hi).2
    exact ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, hjL⟩, hland, hmark⟩, Fin.ext htj⟩

#print axioms full_arith_list_hits_eq

end LambertDigits.Poisson.Hits.TauArray
