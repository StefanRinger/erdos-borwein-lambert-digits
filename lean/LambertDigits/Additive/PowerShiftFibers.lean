import LambertDigits.Additive.PowerShiftDefinitions
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Max

/-! # Explicit fibres of the nonlinear floor-power map -/
noncomputable section
open Finset Real
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), powers at
least one separate successive integral exponents by at least one. -/
theorem powerValueStrictMono {alpha : ℝ} (ha : 1 ≤ alpha) :
    StrictMono (powerValue alpha) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hstep : (n : ℝ)^alpha+1 ≤ ((n+1 : ℕ) : ℝ)^alpha := by
    simpa only [Nat.cast_add, Nat.cast_one, Real.one_rpow] using
      Real.add_rpow_le_rpow_add (Nat.cast_nonneg n) (by norm_num : (0 : ℝ) ≤ 1) ha
  have hfloor := Nat.floor_mono hstep
  rw [Nat.floor_add_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hfloor
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hfloor

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every
floor-power fibre has at most one exponent when alpha is at least one. -/
theorem powerValueFiberCardLeOne {alpha : ℝ} (ha : 1 ≤ alpha) (K b : ℕ) :
    (powerValueFiber alpha K b).card ≤ 1 := by
  apply card_le_one.mpr
  intro m hm n hn
  exact (powerValueStrictMono ha).injective
    ((mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the existing
real Bernoulli inequality gives the inverse modulus of continuity of a
concave power, also when the smaller argument is zero. -/
theorem concavePowerDifferenceLower {alpha x y : ℝ}
    (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hx : 0 ≤ x) (hy : 0 < y) :
    alpha*(y-x) ≤ y^(1-alpha)*(y^alpha-x^alpha) := by
  have hratio : 0 ≤ x/y := div_nonneg hx hy.le
  have hBern := rpow_one_add_le_one_add_mul_self
    (s := x/y-1) (by linarith : -1 ≤ x/y-1) ha.le ha1
  have hone : 1+(x/y-1)=x/y := by ring
  rw [hone, Real.div_rpow hx hy.le] at hBern
  have hscaled := mul_le_mul_of_nonneg_right hBern hy.le
  have hyPow : y^alpha ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  have heq : y^(1-alpha)*(y^alpha-x^alpha) =
      y-(x^alpha/y^alpha)*y := by
    rw [Real.rpow_sub hy, Real.rpow_one]
    field_simp
  rw [heq]
  have hrhs : (1+alpha*(x/y-1))*y=y+alpha*x-alpha*y := by
    field_simp
    ring
  rw [hrhs] at hscaled
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), exponents
up to R in one concave floor-power fibre have span at most R^(1-alpha)/alpha. -/
theorem powerValueFiberSpan {alpha R : ℝ} (ha : 0 < alpha) (ha1 : alpha ≤ 1)
    (hR : 1 ≤ R) {m n : ℕ} (hmn : m ≤ n) (hnR : (n : ℝ) ≤ R)
    (heq : powerValue alpha m=powerValue alpha n) :
    (n : ℝ)-(m : ℝ) ≤ R^(1-alpha)/alpha := by
  by_cases hn : n=0
  · have hm : m=0 := by omega
    subst n
    subst m
    simp only [Nat.cast_zero,sub_self]
    exact div_nonneg (Real.rpow_nonneg (by linarith) _) ha.le
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hgap := concavePowerDifferenceLower ha ha1 (Nat.cast_nonneg m) hnpos
  have hmono : (m : ℝ)^alpha ≤ (n : ℝ)^alpha :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hmn) ha.le
  have hfloorN := Nat.lt_floor_add_one ((n : ℝ)^alpha)
  have hfloorM := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m) alpha)
  change ⌊(m : ℝ)^alpha⌋₊=⌊(n : ℝ)^alpha⌋₊ at heq
  rw [←heq] at hfloorN
  have hdiff : (n : ℝ)^alpha-(m : ℝ)^alpha ≤ 1 := by linarith
  have hbase : (n : ℝ)^(1-alpha) ≤ R^(1-alpha) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hnR (by linarith)
  have hRpow : 0 ≤ R^(1-alpha) := Real.rpow_nonneg (by linarith) _
  have hb : (n : ℝ)^(1-alpha)*((n : ℝ)^alpha-(m : ℝ)^alpha) ≤ R^(1-alpha) :=
    (mul_le_mul_of_nonneg_right hbase (sub_nonneg.mpr hmono)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiff hRpow)
  apply (le_div_iff₀ ha).mpr
  linarith

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
finite concave floor-power fibre has the explicit cardinality used by
both the reference atom bound and the matching-fibre collision sum. -/
theorem powerValueFiberCardLe {alpha R : ℝ} (ha : 0 < alpha) (ha1 : alpha ≤ 1)
    (hR : 1 ≤ R) (K b : ℕ) (hKR : (K : ℝ) ≤ R) :
    ((powerValueFiber alpha K b).card : ℝ) ≤ 1+R^(1-alpha)/alpha := by
  let S := powerValueFiber alpha K b
  by_cases hS : S.Nonempty
  · let m := S.min' hS
    let n := S.max' hS
    have hm : m ∈ S := min'_mem S hS
    have hn : n ∈ S := max'_mem S hS
    have hmn : m ≤ n := min'_le S n hn
    have hnK : n ≤ K := by
      have h := mem_range.mp (mem_filter.mp hn).1
      omega
    have hsame : powerValue alpha m=powerValue alpha n :=
      (mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
    have hspan := powerValueFiberSpan ha ha1 hR hmn
      ((Nat.cast_le.mpr hnK).trans hKR) hsame
    have hsubset : S ⊆ Icc m n := by
      intro j hj
      exact mem_Icc.mpr ⟨min'_le S j hj,le_max' S j hj⟩
    have hcard := card_le_card hsubset
    rw [Nat.card_Icc] at hcard
    have hcardNat : S.card+m ≤ n+1 := by omega
    have hcardCast : (S.card : ℝ)+(m : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast hcardNat
    have hcardR : (S.card : ℝ) ≤ (n : ℝ)+1-m := by
      linarith
    change (S.card : ℝ) ≤ _
    linarith
  · have hEmpty : S=∅ := not_nonempty_iff_eq_empty.mp hS
    change (S.card : ℝ) ≤ _
    rw [hEmpty,card_empty,Nat.cast_zero]
    positivity

end LambertDigits.Additive

#print axioms LambertDigits.Additive.powerValueStrictMono
#print axioms LambertDigits.Additive.powerValueFiberSpan
#print axioms LambertDigits.Additive.powerValueFiberCardLe
