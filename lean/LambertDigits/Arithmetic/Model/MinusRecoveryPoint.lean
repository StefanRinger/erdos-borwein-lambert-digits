import LambertDigits.Arithmetic.Model.MinusModelField
import LambertDigits.Arithmetic.Model.MinusElementary

/-! # Pointwise restoration of negative landings

The untruncated arithmetic landing on positive target cells agrees
exactly with the model coupling. Each restored incidence can remove
at most one previously empty cell.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model
set_option backward.isDefEq.respectTransparency false

def innerMinusEmpty (m L x : ℕ) : Prop :=
  ∀ j ∈ Icc 1 L, hMinus (m + j) ≠ m + x

theorem hminus_zero_inner_minus_empty (m L x : ℕ) (h : Hminus (m + x) = 0) :
    innerMinusEmpty m L x := by
  intro j hj
  exact (Hminus_eq_zero_iff (m + x)).mp h (m + j) (by have := (mem_Icc.mp hj).1; omega)

theorem inner_minus_empty_or_outside (m L x : ℕ) (hi : innerMinusEmpty m L x) :
    Hminus (m + x) = 0 ∨ ∃ q : ℕ, 1 ≤ q ∧ q ∉ Ioc m (m + L) ∧ hMinus q = m + x := by
  by_cases hh : Hminus (m + x) = 0
  · exact Or.inl hh
  · right
    have he : ∃ q : ℕ, 1 ≤ q ∧ hMinus q = m + x := by
      by_contra hn
      apply hh
      apply (Hminus_eq_zero_iff _).mpr
      intro q hq hland
      exact hn ⟨q, hq, hland⟩
    obtain ⟨q, hq, hland⟩ := he
    refine ⟨q, hq, ?_, hland⟩
    intro hinner
    have hj : q - m ∈ Icc 1 L := by
      have := mem_Ioc.mp hinner
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    exact hi (q - m) hj (by simpa only [Nat.add_sub_of_le (mem_Ioc.mp hinner).1.le] using hland)

/-- Comparison with all sources incurs exactly the cost of the external hit test. -/
theorem inner_minus_empty_indicator_le (m L x : ℕ) :
    (if innerMinusEmpty m L x then (1 : ℝ) else 0) ≤
      emptyMinusIndicator (m + x) +
        if (∃ q : ℕ, 1 ≤ q ∧ q ∉ Ioc m (m + L) ∧ hMinus q = m + x) then 1 else 0 := by
  by_cases hi : innerMinusEmpty m L x
  · rw [if_pos hi]
    rcases inner_minus_empty_or_outside m L x hi with hh | ha
    · simp only [emptyMinusIndicator, if_pos hh]
      split_ifs <;> norm_num
    · rw [if_pos ha]
      have h0 : 0 ≤ emptyMinusIndicator (m + x) := by unfold emptyMinusIndicator; split_ifs <;> norm_num
      linarith
  · rw [if_neg hi]
    have h0 : 0 ≤ emptyMinusIndicator (m + x) := by unfold emptyMinusIndicator; split_ifs <;> norm_num
    split_ifs <;> linarith

def rawMinusArithList (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) : Finset (ℕ × ℕ) :=
  if retained t then
    ((shiftIncidences ds L s t).image
      (fun dj => (dj.1, dj.2 - omega (coverIndex dj.1 n + dj.2)))).filter
        (fun dx => dx ∈ cells ds x₀ ell)
  else ∅

def minusArithSourceList (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) : Finset (Fin (ds.card * (ell - x₀))) :=
  encodeList ds x₀ ell (rawMinusArithList ds x₀ ell L s n retained t)

theorem raw_minus_arith_list_subset (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) :
    rawMinusArithList ds x₀ ell L s n retained t ⊆ cells ds x₀ ell := by
  intro a ha
  unfold rawMinusArithList at ha
  split_ifs at ha
  · exact (mem_filter.mp ha).2
  · simp at ha

theorem minus_arith_source_list_eq_ite (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) :
    minusArithSourceList ds x₀ ell L s n retained t =
      if retained t then minusArithSourceList ds x₀ ell L s n (fun _ => True) t else ∅ := by
  by_cases ht : retained t
  · simp only [minusArithSourceList, rawMinusArithList, if_pos ht, if_true]
  · simp only [minusArithSourceList, rawMinusArithList, if_neg ht, encode_list_empty]

theorem card_minus_arith_source_list_le (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (retained : ℕ → Prop) (t : ℕ) :
    (minusArithSourceList ds x₀ ell L s n retained t).card ≤
      (shiftIncidences ds L s t).card := by
  rw [minusArithSourceList, card_encode_list (raw_minus_arith_list_subset _ _ _ _ _ _ _ _)]
  unfold rawMinusArithList
  split_ifs
  · exact (card_filter_le _ _).trans card_image_le
  · simp

/-- Deletions incur exactly the cost given by the number of deleted incidences. -/
theorem empty_loss_minus_deletion (ds : Finset ℕ) (x₀ ell L s n k : ℕ)
    (retained : ℕ → Prop) :
    (emptyCells (fun i : Fin k => minusArithSourceList ds x₀ ell L s n retained i.val)).card ≤
      (emptyCells (fun i : Fin k => minusArithSourceList ds x₀ ell L s n (fun _ => True) i.val)).card +
      ∑ i : Fin k, if retained i.val then 0 else (shiftIncidences ds L s i.val).card := by
  apply (empty_loss_le_lists_differences _ _).trans
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  rw [minus_arith_source_list_eq_ite ds x₀ ell L s n retained i.val]
  by_cases hi : retained i.val
  · simp [hi]
  · simp only [hi, if_false, sdiff_empty]
    exact card_minus_arith_source_list_le _ _ _ _ _ _ _ _

theorem mem_raw_minus_arith_list_iff {ds : Finset ℕ} {x₀ ell L s n t d x : ℕ}
    {retained : ℕ → Prop} :
    (d, x) ∈ rawMinusArithList ds x₀ ell L s n retained t ↔
      retained t ∧ d ∈ ds ∧ x₀ < x ∧ x ≤ ell ∧
        ∃ j, 1 ≤ j ∧ j ≤ L ∧ sourceShift d s j = t ∧
          hMinus (coverIndex d n + j) = coverIndex d n + x := by
  by_cases hb : retained t
  · simp only [rawMinusArithList, if_pos hb, mem_filter, mem_image,
      shiftIncidences, incidences, cells, mem_product, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨d', j⟩, ⟨⟨hd, hj⟩, ht⟩, heq⟩, hcell⟩
      have hd' : d' = d := congrArg Prod.fst heq
      subst d'
      refine ⟨hb, hcell.1, hcell.2.1, hcell.2.2, j, hj.1, hj.2, ht, ?_⟩
      have hx := congrArg Prod.snd heq
      dsimp only at hx
      unfold hMinus
      omega
    · rintro ⟨_, hd, hx₀, hxell, j, hj₁, hjL, ht, hx⟩
      refine ⟨⟨(d, j), ⟨⟨hd, hj₁, hjL⟩, ht⟩, ?_⟩, hd, hx₀, hxell⟩
      apply Prod.ext
      · rfl
      · unfold hMinus at hx
        dsimp only
        omega
  · simp [rawMinusArithList, hb]

namespace MinusArray
open PaperParameter PaperArray

def arithList (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (n : ℕ) (i : Fin (k Y)) : Finset (Fin (J Y η)) :=
  minusArithSourceList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val n (retained Y gut s) i.val

def fullArithList (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ)
    (i : Fin (k Y)) : Finset (Fin (J Y η)) :=
  minusArithSourceList (words Y η) (x0 Y) (ell Y) (LPrime Y) s.val n (fun _ => True) i.val

theorem full_arith_list_empty_iff (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ)
    (a : Fin (J Y η)) :
    a ∈ emptyCells (fullArithList Y η s n) ↔
      innerMinusEmpty (coverIndex ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val.1 n)
        (LPrime Y) ((cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a).val.2 := by
  let c := (cellsEncoding (words Y η) (x0 Y) (ell Y)).symm a
  have hc := mem_product.mp c.property
  have hd : c.val.1 ∈ words Y η := hc.1
  have hx : c.val.2 ∈ Ioc (x0 Y) (ell Y) := hc.2
  rw [mem_empty_cells]
  change (∀ i : Fin (k Y), a ∉ fullArithList Y η s n i) ↔
    innerMinusEmpty (coverIndex c.val.1 n) (LPrime Y) c.val.2
  constructor
  · intro h j hj hland
    let t := sourceShift c.val.1 s.val j
    have ht : t < k Y := (source_shift_lt (dilations_pos hd)
      (dilations_le hd) (mem_Icc.mp hj).2 s.val).trans_le (Nat.le_succ _)
    let i : Fin (k Y) := ⟨t, ht⟩
    apply h i
    apply (mem_encode_list_iff _ a).mpr
    exact mem_raw_minus_arith_list_iff.mpr ⟨trivial, hd, (mem_Ioc.mp hx).1, (mem_Ioc.mp hx).2,
      j, (mem_Icc.mp hj).1, (mem_Icc.mp hj).2, rfl, hland⟩
  · intro h i hai
    have hcraw := (mem_encode_list_iff _ a).mp hai
    rcases mem_raw_minus_arith_list_iff.mp hcraw with ⟨_, _, _, _, j, hj1, hjL, _, hland⟩
    exact h j (mem_Icc.mpr ⟨hj1, hjL⟩) hland

theorem arith_list_eq_list (Y η : ℝ) (gut : Fin (Q Y) → Prop) (s : Fin (Q Y))
    (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ∀ t ∈ candidates Y, ((n + t).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (i : Fin (k Y)) :
    arithList Y η gut s n i =
      list Y η gut s i (meanCount Y n i.val + remainderCount Y n i.val) := by
  unfold arithList list minusArithSourceList minusTargetList
  congr 1
  unfold rawMinusArithList rawMinusTargetList
  by_cases hi : retained Y gut s i.val
  · simp only [if_pos hi]
    congr 1
    apply image_congr
    intro dj hdj
    rcases mem_filter.mp hdj with ⟨hdj, hdt⟩
    rcases mem_product.mp hdj with ⟨hd, hj⟩
    have hw := omega_of_source Y s n dj.1 dj.2 i.val hn
      (dilations_pos hd) (mem_Icc.mp hj).1 hdt (hdQ _ hd) (hdP _ hd)
      (hcover _ hd) hPU (hrest i.val (mem_range.mpr i.isLt))
    apply Prod.ext
    · rfl
    · dsimp only
      rw [hw]
      omega
  · simp only [if_neg hi]

/-- On the good event of the full coupling, the finite lists agree
exactly with the retained arithmetic minus landings. -/
theorem model_list_eq_arith_list (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (K : ModelCoupling Y s) (nz : ℕ × (Offset Y → ℕ))
    (hnz : K.law.mass nz ≠ 0)
    (hdQ : ∀ d ∈ words Y η, d ∣ Q Y)
    (hdP : ∀ d ∈ words Y η, d ≤ P Y)
    (hcover : ∀ d ∈ words Y η, ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ∀ t ∈ candidates Y, ((nz.1 + t).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hmodell : ∀ t : Offset Y, meanCount Y nz.1 t.val = nz.2 t)
    (i : Fin (k Y)) :
    list Y η gut s i (poissonPathEquiv Y nz.2 i + remainderPath Y η gut s nz.1 i) =
      arithList Y η gut s nz.1 i := by
  have hn : nz.1 % Q Y = s.val :=
    (mem_filter.mp (model_coupling_on_class Y s K nz hnz)).2
  rw [list_masked_remainder]
  have hzi : poissonPathEquiv Y nz.2 i = meanCount Y nz.1 i.val :=
    (hmodell ((offsetEquivFin Y).symm i)).symm
  rw [hzi]
  exact (arith_list_eq_list Y η gut s nz.1 hn hdQ hdP hcover hPU hrest i).symm

theorem empty_loss_arith_deletion (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) :
    (emptyCells (arithList Y η gut s n)).card ≤
      (emptyCells (fullArithList Y η s n)).card +
      ∑ i : Fin (k Y), if retained Y gut s i.val then 0
        else (shiftIncidences (words Y η) (LPrime Y) s.val i.val).card :=
  empty_loss_minus_deletion _ _ _ _ _ _ _ _

#print axioms model_list_eq_arith_list
#print axioms empty_loss_arith_deletion
#print axioms full_arith_list_empty_iff

end MinusArray

end LambertDigits.Arithmetic.Model
