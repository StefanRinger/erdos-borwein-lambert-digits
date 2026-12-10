import LambertDigits.Normality.Divergence.ZeroActualClass
import LambertDigits.Normality.Divergence.ZeroResidueAverages
import LambertDigits.Foundations.Canonical.Resonance_Geometry.ClassesExponential

/-! # The finite exponential class estimate and Jensen transfer -/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Digits.Foundation.Resonant

namespace ZeroWindow

/-- Paper: app:zero-blocks (Appendix F.4). Literal finite class lower bound for the divergence data.
-/
lemma classGoodProbability_eq_apMean {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (c r t N : ℕ) (s : Fin (supportModulus f.w)) :
    f.classGoodProbability d c r t (N : ℝ) s =
      apMean N (supportModulus f.w) s.val
        (fun n => if f.good d c r t n then 1 else 0) := by
  unfold classGoodProbability apMean
  rw [probe_nat_eq_apClass]
  rw [← sum_filter]
  simp

/-- Paper: app:zero-blocks (Appendix F.4). Literal finite class lower bound for the divergence data.
-/
theorem class_good_probability_exponential {a c : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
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

#check @classGoodProbability_eq_apMean
#print axioms classGoodProbability_eq_apMean
#check @class_good_probability_exponential
#print axioms class_good_probability_exponential

end ZeroWindow
end LambertDigits.Normality.Divergence
