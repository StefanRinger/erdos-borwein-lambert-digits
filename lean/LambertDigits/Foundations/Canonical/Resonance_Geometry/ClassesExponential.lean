import LambertDigits.Foundations.Canonical.Resonance_Geometry.Classes
import LambertDigits.Foundations.Canonical.Resonance_Geometry.ResidueClasses
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Parameter

/-!
# The exponential lower bound on the actual good residue classes

The only local probability bound is a bound on the same actual modelHit
used by Bonferroni. The literal paper error eta absorbs the sieve error
exp(-100 k), although eta itself uses the smaller displayed epsilon1.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.Geometry
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Digits.Foundation.Resonant

lemma probe_nat_eq_apClass (N Q : ℕ) (s : Fin Q) :
    probe (N : ℝ) Q s = apClass N Q s.val := by
  unfold probe LambertDigits.Arithmetic.Model.initialClass LambertDigits.Arithmetic.Model.sample apClass
  have hcast : 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, Nat.floor_natCast, Nat.floor_natCast]

namespace Window

lemma classGoodProbability_eq_apMean {a : ℕ} (f : Window) (d : MStarData a)
    (c r t N : ℕ) (s : Fin (supportModulus f.w)) :
    f.classGoodProbability d c r t (N : ℝ) s =
      apMean N (supportModulus f.w) s.val
        (fun n => if f.good d c r t n then 1 else 0) := by
  unfold classGoodProbability apMean
  rw [probe_nat_eq_apClass]
  rw [← sum_filter]
  simp

/-- A complete local class lower bound, already in the form used by Jensen. -/
theorem class_good_probability_exponential {a c : ℕ} (f : Window) (d : MStarData a)
    (hc : 2 ≤ c) (r t : ℕ) (N : ℝ) (L k u : ℕ)
    (hfL : f.L = L) (hkL : k = Parameter.order L)
    (hsieve : f.SieveSetup N k u) (hk : 2 ≤ k)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (s : Fin (supportModulus f.w))
    (δ heightCut atom : ℝ) (hδ : 0 < δ)
    (hs : s.val ∈ f.goodResidues d c r t k δ heightCut)
    (hatom : 0 ≤ atom) (hatomquarter : atom ≤ 1 / 4)
    (hlocal : ∀ j ∈ Ioc 0 f.S, f.modelHit d c r t s.val j ≤ atom)
    (hbudget : (5 / δ) / f.M₀ c t ≤ 1 / 2) :
    (1 / 3 : ℝ) * Real.exp (-(1 + 2 * atom) * f.Upsilon d c r t s.val) -
      Parameter.eta L - f.tupleRemainder N k * f.tupleTestCount k (f.M₀ c t) ≤
        f.classGoodProbability d c r t N s := by
  have hM : 0 < f.M₀ c t := by
    unfold M₀
    have hcpos : 0 < c := by omega
    positivity
  have hsumP : (∑ j ∈ Ioc 0 f.S, f.modelHit d c r t s.val j) ≤
      f.Upsilon d c r t s.val :=
    sum_le_sum (fun j _ => f.modelHit_le_hitProbability d c r t s.val j)
  have hsumV : (∑ j ∈ Ioc 0 f.S, f.modelTail d c r t s.val j) ≤
      f.Phi d c r t s.val :=
    sum_le_sum (fun j _ => f.modelTail_le_tailExpectation d c r t s.val j)
  have hs' := hs
  simp only [goodResidues, mem_filter] at hs'
  have hgood := hs'.2
  have hratio0 : 0 ≤ f.Phi d c r t s.val / f.M₀ c t :=
    div_nonneg (f.Phi_nonneg d c r t s.val) hM.le
  have hratio : f.Phi d c r t s.val / f.M₀ c t ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right hgood.2.1 hM.le).trans hbudget
  have hquarter : ∀ j ∈ Ioc 0 f.S, f.modelHit d c r t s.val j ≤ 1 / 4 :=
    fun j hj => (hlocal j hj).trans hatomquarter
  have hclass := f.class_good_probability_explicit d hc r t N k u hsieve hk hS s
    (f.Phi d c r t s.val) hquarter (hsumP.trans hgood.1) hsumV
  have hprod := f.class_hit_product_lower d c r t s.val atom hatom
    (by linarith) hlocal
  have hexp : Real.exp (-(1 + 2 * atom) * f.Upsilon d c r t s.val) ≤
      Real.exp (-(1 + 2 * atom) *
        (∑ j ∈ Ioc 0 f.S, f.modelHit d c r t s.val j)) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hsumP (by linarith : 0 ≤ 1 + 2 * atom)
    nlinarith
  have hprod' := hexp.trans hprod
  have hcoef : (1 / 3 : ℝ) ≤ 1 - 4 * f.Phi d c r t s.val / (3 * f.M₀ c t) := by
    have heq : 4 * f.Phi d c r t s.val / (3 * f.M₀ c t) =
        (4 / 3 : ℝ) * (f.Phi d c r t s.val / f.M₀ c t) := by ring
    rw [heq]
    linarith
  have hprod0 : 0 ≤ ∏ j ∈ Ioc 0 f.S, (1 - f.modelHit d c r t s.val j) :=
    (Real.exp_pos _).le.trans hprod'
  have hmain : (1 / 3 : ℝ) *
      Real.exp (-(1 + 2 * atom) * f.Upsilon d c r t s.val) ≤
      (∏ j ∈ Ioc 0 f.S, (1 - f.modelHit d c r t s.val j)) *
        (1 - 4 * f.Phi d c r t s.val / (3 * f.M₀ c t)) := by
    have h₁ := mul_le_mul_of_nonneg_left hprod' (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have h₂ := mul_le_mul_of_nonneg_right hcoef hprod0
    nlinarith
  have hqcast : ((2 * k - 2 : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
    simp only [Nat.cast_sub (by omega : 2 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat]
  have hrel : Real.exp (-100 * (k : ℝ)) * Real.exp ((k : ℝ) / 10) ≤
      Real.exp (-((2 * k - 2 : ℕ) : ℝ)) := by
    rw [← Real.exp_add, hqcast]
    apply Real.exp_le_exp.mpr
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hsmall : (1 + f.Phi d c r t s.val / f.M₀ c t) *
      (Real.exp (-((2 * k - 2 : ℕ) : ℝ)) +
        Real.exp (-100 * (k : ℝ)) * Real.exp ((k : ℝ) / 10)) ≤
      3 * Real.exp (-((2 * k - 2 : ℕ) : ℝ)) := by
    have hepos := Real.exp_pos (-((2 * k - 2 : ℕ) : ℝ))
    have hrpos : 0 ≤ Real.exp (-100 * (k : ℝ)) * Real.exp ((k : ℝ) / 10) := by positivity
    have hfac : 1 + f.Phi d c r t s.val / f.M₀ c t ≤ (3 / 2 : ℝ) := by linarith
    have hsum : Real.exp (-((2 * k - 2 : ℕ) : ℝ)) +
        Real.exp (-100 * (k : ℝ)) * Real.exp ((k : ℝ) / 10) ≤
        2 * Real.exp (-((2 * k - 2 : ℕ) : ℝ)) := by linarith
    calc
      _ ≤ (3 / 2 : ℝ) * (Real.exp (-((2 * k - 2 : ℕ) : ℝ)) +
          Real.exp (-100 * (k : ℝ)) * Real.exp ((k : ℝ) / 10)) :=
        mul_le_mul_of_nonneg_right hfac (add_nonneg hepos.le hrpos)
      _ ≤ (3 / 2 : ℝ) * (2 * Real.exp (-((2 * k - 2 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = _ := by ring
  have heta : 3 * Real.exp (-((2 * k - 2 : ℕ) : ℝ)) ≤ Parameter.eta L := by
    rw [hqcast, hkL]
    unfold Parameter.eta
    exact le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) (Parameter.epsilon1_nonneg L))
        (Real.exp_pos _).le)
  have herr := hsmall.trans heta
  linarith

end Window

#print axioms probe_nat_eq_apClass
#print axioms Window.classGoodProbability_eq_apMean
#print axioms Window.class_good_probability_exponential

end LambertDigits.Resonance.Geometry
