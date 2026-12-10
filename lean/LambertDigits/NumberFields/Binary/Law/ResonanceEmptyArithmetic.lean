import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.ResonanceEmptyCoupling
import LambertDigits.NumberFields.Binary.Law.ResonanceEmptyHeight
import LambertDigits.NumberFields.Binary.Law.PairTransferArithmetic

/-! # Actual support-filtered minus lists and integer heights -/

noncomputable section
open LambertDigits.NumberFields.Galois
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveEmptyField
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel
variable {c t : ℕ} (d : PartiallyActiveData c t)

def rawArithmeticList (r : ℕ) (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (keep : ℕ → Prop) (u : ℕ) : Finset (ℕ × ℕ) :=
  if keep u then
    (((shiftIncidences ds L s u).filter
      (fun aj => d.unitMark (coverIndex aj.1 n + aj.2) ≠ 0)).image
        (fun aj => (aj.1, aj.2 - d.exponent (coverIndex aj.1 n + aj.2) / r))).filter
          (fun az => az ∈ cells ds x₀ ell)
  else ∅

def arithmeticList (r : ℕ) (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (keep : ℕ → Prop) (u : ℕ) : Finset (Fin (ds.card * (ell - x₀))) :=
  encodeList ds x₀ ell (rawArithmeticList d r ds x₀ ell L s n keep u)

theorem rawArithmeticList_subset (r : ℕ) (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (keep : ℕ → Prop) (u : ℕ) :
    rawArithmeticList d r ds x₀ ell L s n keep u ⊆ cells ds x₀ ell := by
  unfold rawArithmeticList
  split_ifs
  · intro az haz
    exact (Finset.mem_filter.mp haz).2
  · exact Finset.empty_subset _

theorem arithmeticList_card_le (r : ℕ) (ds : Finset ℕ) (x₀ ell L s n : ℕ)
    (keep : ℕ → Prop) (u : ℕ) :
    (arithmeticList d r ds x₀ ell L s n keep u).card ≤ (shiftIncidences ds L s u).card := by
  rw [arithmeticList, card_encode_list (rawArithmeticList_subset d r ds x₀ ell L s n keep u)]
  unfold rawArithmeticList
  split_ifs
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (Finset.card_filter_le _ _))
  · simp

theorem mem_rawArithmeticList_iff {r : ℕ} {ds : Finset ℕ} {x₀ ell L s n u a h : ℕ}
    {keep : ℕ → Prop} :
    (a, h) ∈ rawArithmeticList d r ds x₀ ell L s n keep u ↔
      keep u ∧ a ∈ ds ∧ x₀ < h ∧ h ≤ ell ∧
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ L ∧ sourceShift a s j = u ∧
          d.unitMark (coverIndex a n + j) ≠ 0 ∧
          d.height r (coverIndex a n + j) = (coverIndex a n + h : ℕ) := by
  by_cases hk : keep u
  · simp only [rawArithmeticList, if_pos hk, mem_filter, mem_image,
      shiftIncidences, incidences, cells, mem_product, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨b, j⟩, ⟨⟨⟨hb, hj0, hj1⟩, hju⟩, hU⟩, heq⟩, ha, hh0, hh1⟩
      have hba : b = a := congrArg Prod.fst heq
      subst b
      have hheight := congrArg Prod.snd heq
      refine ⟨hk, ha, hh0, hh1, j, hj0, hj1, hju, hU, ?_⟩
      dsimp only at hheight
      unfold PartiallyActiveData.height
      push_cast
      omega
    · rintro ⟨_, ha, hh0, hh1, j, hj0, hj1, hju, hU, hheight⟩
      refine ⟨⟨(a, j), ⟨⟨⟨ha, hj0, hj1⟩, hju⟩, hU⟩, ?_⟩, ha, hh0, hh1⟩
      apply Prod.ext
      · rfl
      unfold PartiallyActiveData.height at hheight
      push_cast at hheight
      dsimp only
      omega
  · simp [rawArithmeticList, hk]

theorem source_quotient (Y : ℝ) (s : Fin (Q Y)) {n a j u : ℕ}
    (hn : n % Q Y = s.val) (ha : 0 < a) (haQ : a ∣ Q Y)
    (hju : sourceShift a s.val j = u) :
    (n + u) / a = coverIndex a n + j := by
  have hnmod : Nat.ModEq (Q Y) n s.val := by
    change n % Q Y = s.val % Q Y
    rw [Nat.mod_eq_of_lt s.isLt, hn]
  have hs := fixed_shifts ha haQ hnmod j
  rw [hju] at hs
  rw [← hs, Nat.mul_div_cancel_left _ ha]

def arithmeticPath (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k C Y)) :
    Finset (Fin (LambertDigits.Additive.Model.TameParameters.J C Y η)) :=
  arithmeticList d r (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)
    (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val n (retained Y good s) i.val

def fullArithmeticPath (r C : ℕ) (Y η : ℝ) (s : Fin (Q Y)) (n : ℕ)
    (i : Fin (k C Y)) : Finset (Fin (LambertDigits.Additive.Model.TameParameters.J C Y η)) :=
  arithmeticList d r (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)
    (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val n (fun _ => True) i.val

theorem empiricalPath_eq_arithmeticPath (r C : ℕ) (hr : 0 < r) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (hn : n % Q Y = s.val)
    (hdQ : ∀ a ∈ words Y η, a ∣ Q Y) (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ∀ i : Fin (k C Y), ((n + i.val).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hsquare : ∀ i : Fin (k C Y), ∀ p : ℕ, p.Prime → P Y < p → ¬p ^ 2 ∣ n + i.val)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    empiricalPath d r C Y η (goodClass C Y) s n =
      arithmeticPath d r C Y η (goodClass C Y) s n := by
  funext i
  ext a
  let ah := wholeCell C Y η a
  have hcell := mem_product.mp
    ((cellsEncoding (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)).symm a).property
  have hword : ah.1 ∈ words Y η := hcell.1
  have hh : LambertDigits.Additive.Model.TameParameters.x0 C Y < ah.2 ∧ ah.2 ≤ ell Y := mem_Ioc.mp hcell.2
  have hmarks (j : ℕ) (hj0 : 1 ≤ j) (hj1 : j ≤ LambertDigits.Additive.Model.TameParameters.LPrime C Y)
      (hji : sourceShift ah.1 s.val j = i.val) (hk : retained Y (goodClass C Y) s i.val) :=
    PartiallyActiveField.source_landing_marks d C Y η (goodClass C Y) s n i ah.1 j hn
      hword hj0 hj1 hji hk (hdQ _ hword) hPU (hrest i)
      (nonsaturation_on_source C Y s n i.val hn hk.1 (mem_range.mpr i.isLt))
      (hsquare i) hS
  change (a ∈ ListFilter.list (sourceList d r C Y η (goodClass C Y))
      (keepSupport d C Y η) s i _) ↔ a ∈ arithmeticList d r (words Y η)
        (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y) (LambertDigits.Additive.Model.TameParameters.LPrime C Y)
        s.val n (retained Y (goodClass C Y) s) i.val
  rw [ListFilter.list, mem_filter, sourceList_mem_iff_raw, arithmeticList,
    mem_encode_list_iff, mem_rawArithmeticList_iff]
  change ((ah ∈ EmptyLists.rawList _ _ _ _ _ _ _ _ _ _ _) ∧
      d.unitMark (smallPartial Y s i.val / ah.1) ≠ 0) ↔
    retained Y (goodClass C Y) s i.val ∧ ah.1 ∈ words Y η ∧
      LambertDigits.Additive.Model.TameParameters.x0 C Y < ah.2 ∧ ah.2 ≤ ell Y ∧
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ LambertDigits.Additive.Model.TameParameters.LPrime C Y ∧
        sourceShift ah.1 s.val j = i.val ∧
        d.unitMark (coverIndex ah.1 n + j) ≠ 0 ∧
        d.height r (coverIndex ah.1 n + j) = (coverIndex ah.1 n + ah.2 : ℕ)
  constructor
  · rintro ⟨ha, hU⟩
    obtain ⟨z, hz, hceil⟩ := EmptyLists.mem_rawList_iff.mp ha
    change coverIndex r z = ah.2 at hceil
    obtain ⟨hk, _, hz0, hz1, j, hj0, hj1, hji, hland⟩ := PureLists.mem_rawList_iff.mp hz
    have hmk := hmarks j hj0 hj1 hji hk
    rw [source_quotient Y s hn (dilations_pos hword) (hdQ _ hword) hji] at hmk
    refine ⟨hk, hword, hh.1, hh.2, j, hj0, hj1, hji, ?_, ?_⟩
    · rw [hmk.2]
      exact hU
    · have hactual : z + d.exponent (coverIndex ah.1 n + j) = r * j := by
        change z + t * _ + PartiallyActiveField.kappa d Y s ah.1 i.val = r * j at hland
        omega
      simpa only [hceil] using d.height_of_physical_landing hr hactual
  · rintro ⟨hk, _, _, _, j, hj0, hj1, hji, hU, hheight⟩
    have hmk := hmarks j hj0 hj1 hji hk
    rw [source_quotient Y s hn (dilations_pos hword) (hdQ _ hword) hji] at hmk
    obtain ⟨z, hz0, hz1, hactual, hceil⟩ := d.physical_landing_of_height hr hh.1 hh.2 hheight
    refine ⟨EmptyLists.mem_rawList_iff.mpr ⟨z, ?_, hceil⟩, ?_⟩
    · apply PureLists.mem_rawList_iff.mpr
      refine ⟨hk, hword, hz0, hz1, j, hj0, hj1, hji, ?_⟩
      change z + t * _ + PartiallyActiveField.kappa d Y s ah.1 i.val = r * j
      omega
    · rw [← hmk.2]
      exact hU

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveEmptyField
