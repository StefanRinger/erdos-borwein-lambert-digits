import LambertDigits.NumberFields.Galois.PairTransferCoupling
import LambertDigits.NumberFields.Galois.ResonanceSourceDecomposition
import LambertDigits.Additive.Model.TameInitialClasses

/-!
# Exact actual source lists

The arithmetic list directly uses E((n+i)/a). Its landing equation is
z+E((n+i)/a)=r*j. Neither full activity nor additivity of E is assumed.
Higher prime squares and the remainder cap are used only when comparing
with the empirical active reading field.
-/

noncomputable section
open Finset LambertDigits.Arithmetic.Model
open scoped BigOperators Classical

namespace LambertDigits.NumberFields.Galois
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Additive.Model.TameModel

namespace PureLists

theorem rawList_congr_landing {r t : ℕ} {ds : Finset ℕ} {x₀ ell L s u y y' : ℕ}
    {κ κ' : ℕ → ℕ → ℕ} {keep : ℕ → Prop}
    (h : ∀ a ∈ ds, ∀ j, 1 ≤ j → j ≤ L → sourceShift a s j = u → keep u →
      t * y + κ a u = t * y' + κ' a u) :
    rawList r t ds x₀ ell L s κ keep u y = rawList r t ds x₀ ell L s κ' keep u y' := by
  ext az
  rcases az with ⟨a, z⟩
  rw [mem_rawList_iff, mem_rawList_iff]
  constructor
  · rintro ⟨hk, ha, hz0, hz1, j, hj0, hj1, hji, hland⟩
    refine ⟨hk, ha, hz0, hz1, j, hj0, hj1, hji, ?_⟩
    have he := h a ha j hj0 hj1 hji hk
    omega
  · rintro ⟨hk, ha, hz0, hz1, j, hj0, hj1, hji, hland⟩
    refine ⟨hk, ha, hz0, hz1, j, hj0, hj1, hji, ?_⟩
    have he := h a ha j hj0 hj1 hji hk
    omega

end PureLists

namespace PartiallyActiveField
variable {c t : ℕ} (d : PartiallyActiveData c t)

def arithmeticList (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k C Y)) : Finset (Fin (cellCount r C Y η)) :=
  PureLists.list r t (words Y η) (LambertDigits.Additive.Model.TameParameters.x0 C Y) (ell Y)
    (LambertDigits.Additive.Model.TameParameters.LPrime C Y) s.val
    (fun a v => d.exponent ((n + v) / a)) (retained Y good s) i.val 0

/-- One actual source, with its height and unit mark restored together. -/
theorem source_landing_marks (C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k C Y)) (a j : ℕ)
    (hn : n % Q Y = s.val) (ha : a ∈ words Y η)
    (hj0 : 1 ≤ j) (hj1 : j ≤ LambertDigits.Additive.Model.TameParameters.LPrime C Y)
    (hji : sourceShift a s.val j = i.val) (hk : retained Y good s i.val)
    (haQ : a ∣ Q Y) (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ((n + i.val).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hsat : ∀ p : ℕ, p.Prime → p ≤ P Y → ¬p ^ exponentQ Y p ∣ n + i.val)
    (hsquare : ∀ p : ℕ, p.Prime → P Y < p → ¬p ^ 2 ∣ n + i.val)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    t * ActiveSourceModel.arithmeticReadPath d.factors.P₀ C Y
        (fun i => read C Y η good s i.val) n i + kappa d Y s a i.val =
      d.exponent ((n + i.val) / a) ∧
    d.unitMark ((n + i.val) / a) = d.unitMark (smallPartial Y s i.val / a) := by
  have hnmod : Nat.ModEq (Q Y) n s.val := by
    change n % Q Y = s.val % Q Y
    rw [Nat.mod_eq_of_lt s.isLt, hn]
  have hsource := fixed_shifts (dilations_pos ha) haQ hnmod j
  rw [hji] at hsource
  have hn0 : n + i.val ≠ 0 := by
    rw [← hsource]
    exact Nat.mul_ne_zero (dilations_pos ha).ne' (by omega)
  have hdiv : a ∣ n + i.val := ⟨coverIndex a n + j, hsource.symm⟩
  have hread : read C Y η good s i.val :=
    ⟨hk, ⟨(a, j), mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_Icc.mpr ⟨hj0, hj1⟩⟩, hji⟩⟩⟩
  have he := d.active_source_decomposition Y s n i.val a hn0 haQ hdiv hn hPU hrest hsat hsquare hS
  refine ⟨?_, he.2⟩
  simp only [ActiveSourceModel.arithmeticReadPath,
    ActiveSourceModel.remainderPath, if_pos hread, kappa]
  omega

theorem empiricalList_eq_arithmetic (r C : ℕ) (Y η : ℝ) (good : Fin (Q Y) → Prop)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k C Y))
    (hn : n % Q Y = s.val) (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ((n + i.val).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hsat : ∀ p : ℕ, p.Prime → p ≤ P Y → ¬p ^ exponentQ Y p ∣ n + i.val)
    (hsquare : ∀ p : ℕ, p.Prime → P Y < p → ¬p ^ 2 ∣ n + i.val)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    sourceList d r C Y η good s i
      (ActiveSourceModel.arithmeticReadPath d.factors.P₀ C Y
        (fun i => read C Y η good s i.val) n i) =
      arithmeticList d r C Y η good s n i := by
  unfold sourceList arithmeticList PureLists.list LambertDigits.Certificates.PureDirectLists.list
  apply congrArg (encodeList (words Y η) (r * LambertDigits.Additive.Model.TameParameters.x0 C Y)
    (r * ell Y))
  apply PureLists.rawList_congr_landing
  intro a ha j hj0 hj1 hji hk
  simpa only [mul_zero, zero_add] using
    (source_landing_marks d C Y η good s n i a j hn ha hj0 hj1 hji hk
      (hdQ a ha) hPU hrest hsat hsquare hS).1

theorem empiricalList_eq_arithmetic_good (r C : ℕ) (Y η : ℝ)
    (s : Fin (Q Y)) (n : ℕ) (i : Fin (k C Y))
    (hn : n % Q Y = s.val) (hdQ : ∀ a ∈ words Y η, a ∣ Q Y)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ((n + i.val).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hsquare : ∀ p : ℕ, p.Prime → P Y < p → ¬p ^ 2 ∣ n + i.val)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P Y) :
    sourceList d r C Y η (goodClass C Y) s i
      (ActiveSourceModel.arithmeticReadPath d.factors.P₀ C Y
        (fun i => read C Y η (goodClass C Y) s i.val) n i) =
      arithmeticList d r C Y η (goodClass C Y) s n i := by
  by_cases hs : goodClass C Y s
  · exact empiricalList_eq_arithmetic d r C Y η (goodClass C Y) s n i hn hdQ hPU hrest
      (nonsaturation_on_source C Y s n i.val hn hs (mem_range.mpr i.isLt)) hsquare hS
  · have hkeep : ¬retained Y (goodClass C Y) s i.val := fun h => hs h.1
    unfold sourceList arithmeticList PureLists.list LambertDigits.Certificates.PureDirectLists.list
      LambertDigits.Certificates.PureDirectLists.rawList
    simp only [if_neg hkeep, encode_list_empty]
    rfl

end PartiallyActiveField
end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveField.empiricalList_eq_arithmetic
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveField.empiricalList_eq_arithmetic_good
#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveField.source_landing_marks
