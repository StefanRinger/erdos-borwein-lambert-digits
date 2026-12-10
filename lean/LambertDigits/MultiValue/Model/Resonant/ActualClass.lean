import LambertDigits.MultiValue.Model.Resonant.ModelTests
import LambertDigits.Normality.Divergence.ZeroClass

/-! # The actual finite comparisons for the divergence class -/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.MultiValue.Model.Resonant
open LambertDigits.Normality.Divergence LambertDigits.Resonance.ZeroBlocks LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport

namespace ZeroWindow

/-- finite good-class estimate for the actual weighted model.
-/
def classGoodProbability {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (t : ℕ) (N : ℝ) (s : Fin (supportModulus f.w)) : ℝ :=
  (((probe N (supportModulus f.w) s).filter (f.good d t)).card : ℝ) /
    (probe N (supportModulus f.w) s).card

/-- finite good-class estimate for the actual weighted model.
-/
def tupleTestCount (f : ZeroWindow) (k : ℕ) (M : ℝ) : ℝ :=
  (∑ m ∈ range (2 * k), ((Ioc 0 f.S).card.choose m : ℝ)) +
    (∑ j ∈ Ioc 0 f.S, ∑ m ∈ range (2 * k - 2 + 1),
      (((Ioc 0 f.S).erase j).card.choose m : ℝ)) / M

/-- finite good-class estimate for the actual weighted model.
-/
lemma classGoodMass_eq_probability {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (t : ℕ) (N : ℝ) (s : Fin (supportModulus f.w)) :
    classGoodMass (probe N (supportModulus f.w) s) (Ioc 0 f.S)
      (fun _ => 1 / ((probe N (supportModulus f.w) s).card : ℝ))
      (f.H d t) (fun j n => f.V d t n j) (f.M₀ c t) =
        f.classGoodProbability d t N s := by
  have hset : ((probe N (supportModulus f.w) s).filter (fun n =>
      classHitCount (Ioc 0 f.S) (f.H d t) n = 0 ∧
        (∑ j ∈ Ioc 0 f.S, f.V d t n j) < f.M₀ c t)) =
      (probe N (supportModulus f.w) s).filter (f.good d t) := by
    apply filter_congr
    intro n hn
    rfl
  unfold classGoodMass classGoodProbability
  rw [hset]
  simp only [sum_const, nsmul_eq_mul]
  ring

/-- finite good-class estimate for the actual weighted model.
-/
theorem class_good_probability_explicit {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (hc : 2 ≤ c) (t : ℕ) (N : ℝ) (k u : ℕ)
    (hsieve : f.SieveSetup N k u) (hk : 2 ≤ k)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (s : Fin (supportModulus f.w)) (Φ : ℝ)
    (hquarter : ∀ j ∈ Ioc 0 f.S, f.modelHit d t s.val j ≤ 1 / 4)
    (hmean : (∑ j ∈ Ioc 0 f.S, f.modelHit d t s.val j) ≤ (k : ℝ) / 10)
    (hΦ : (∑ j ∈ Ioc 0 f.S, f.modelTail d t s.val j) ≤ Φ) :
    (∏ j ∈ Ioc 0 f.S, (1 - f.modelHit d t s.val j)) *
        (1 - 4 * Φ / (3 * f.M₀ c t)) -
      (1 + Φ / f.M₀ c t) *
        (Real.exp (-((2 * k - 2 : ℕ) : ℝ)) +
          Real.exp (-100 * (k : ℝ)) * Real.exp ((k : ℝ) / 10)) -
      f.tupleRemainder N k * f.tupleTestCount k (f.M₀ c t) ≤
        f.classGoodProbability d t N s := by
  have hc1 : 1 ≤ c := by omega
  have hM : 0 < f.M₀ c t := by
    unfold M₀
    have hcpos : 0 < c := by omega
    positivity
  have h := class_good_mass_explicit
    (probe N (supportModulus f.w) s) (Ioc 0 f.S)
    (fun _ => 1 / ((probe N (supportModulus f.w) s).card : ℝ))
    (f.H d t) (fun j n => f.V d t n j)
    (f.modelHit d t s.val) (f.modelTail d t s.val)
    k (Real.exp (-100 * (k : ℝ))) (f.tupleRemainder N k) (f.M₀ c t) Φ
    hk hM (Real.exp_pos _).le (fun _ _ => by positivity)
    (fun j _ n _ => ⟨f.V_nonneg d t n j, f.V_le_one d hc1 t n j⟩)
    (fun j _ n _ hV => f.V_pos_not_H d t n j hV)
    (fun j _ => f.modelHit_nonneg d t s.val j) hquarter
    (fun j _ => f.modelTail_nonneg d hc1 t s.val j)
    hmean hΦ
    (fun T hTJ hTk => f.hit_tuple_relative d t N k u hsieve hS s T hTJ hTk)
    (fun j hj T hTJ hTk =>
      f.marked_tuple_relative d hc1 t N k u hsieve hS s j hj T hTJ hTk)
  rw [f.classGoodMass_eq_probability d t N s] at h
  exact h

/-- finite good-class estimate for the actual weighted model.
-/
theorem class_hit_product_lower {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (t s : ℕ) (η : ℝ) (hη : 0 ≤ η) (hηhalf : η ≤ 1 / 2)
    (hmax : ∀ j ∈ Ioc 0 f.S, f.modelHit d t s j ≤ η) :
    Real.exp (-(1 + 2 * η) * (∑ j ∈ Ioc 0 f.S, f.modelHit d t s j)) ≤
      ∏ j ∈ Ioc 0 f.S, (1 - f.modelHit d t s j) :=
  by
    simpa only [neg_mul] using
      class_product_lower_exp (Ioc 0 f.S) (f.modelHit d t s) η
        hηhalf (fun j _ => f.modelHit_nonneg d t s j) hmax

/-- finite good-class estimate for the actual weighted model.
-/
theorem classGoodProbabilityPrinted {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (hc : 2 ≤ c) (t : ℕ) (N : ℝ) (k u : ℕ)
    (hsieve : f.SieveSetup N k u) (hk : 2 ≤ k)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (s : Fin (supportModulus f.w)) (Φ : ℝ)
    (hquarter : ∀ j ∈ Ioc 0 f.S, f.modelHit d t s.val j ≤ 1 / 4)
    (hmean : (∑ j ∈ Ioc 0 f.S, f.modelHit d t s.val j) ≤ (k : ℝ) / 10)
    (hΦ : (∑ j ∈ Ioc 0 f.S, f.modelTail d t s.val j) ≤ Φ) :
    (∏ j ∈ Ioc 0 f.S, (1 - f.modelHit d t s.val j)) *
        (1 - 4 * Φ / (3 * f.M₀ c t)) -
      (1 + Φ / f.M₀ c t) *
        (2 * Real.exp (-((2 * k - 2 : ℕ) : ℝ)) +
          2 * Real.exp (-100 * (k : ℝ)) * Real.exp ((k : ℝ) / 10)) -
      f.tupleRemainder N k * f.tupleTestCount k (f.M₀ c t) ≤
        f.classGoodProbability d t N s := by
  have h := f.class_good_probability_explicit d hc t N k u hsieve hk hS s Φ
    hquarter hmean hΦ
  have hΦ0 : 0 ≤ Φ :=
    (sum_nonneg (fun j _ => f.modelTail_nonneg d (by omega) t s.val j)).trans hΦ
  have hM : 0 < f.M₀ c t := by
    unfold M₀
    have hcpos : 0 < c := by omega
    positivity
  have he : 0 ≤ (1 + Φ / f.M₀ c t) *
      (Real.exp (-((2 * k - 2 : ℕ) : ℝ)) +
        Real.exp (-100 * (k : ℝ)) * Real.exp ((k : ℝ) / 10)) := by positivity
  nlinarith

#check classGoodProbabilityPrinted
#print axioms classGoodProbabilityPrinted

/-- finite good-class estimate for the actual weighted model.
-/
theorem classGoodProbabilityLiteral {c r : ℕ} (f : ZeroWindow) (d : Data c r)
    (hc : 2 ≤ c) (t : ℕ) (N : ℝ) (k u : ℕ)
    (hsieve : f.SieveSetup N k u) (hk : 2 ≤ k)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (s : Fin (supportModulus f.w)) (Φ : ℝ)
    (hquarter : ∀ j ∈ Ioc 0 f.S, f.modelHit d t s.val j ≤ 1 / 4)
    (hmean : (∑ j ∈ Ioc 0 f.S, f.modelHit d t s.val j) ≤ (k : ℝ) / 10)
    (hΦ : (∑ j ∈ Ioc 0 f.S, f.modelTail d t s.val j) ≤ Φ)
    (ε₁ : ℝ) (hε₁ : 0 ≤ ε₁) :
    (∏ j ∈ Ioc 0 f.S, (1 - f.modelHit d t s.val j)) *
        (1 - 4 * Φ / (3 * f.M₀ c t)) -
      (1 + Φ / f.M₀ c t) *
        (2 * Real.exp (-((2 * k - 2 : ℕ) : ℝ)) +
          2 * ε₁ * Real.exp ((k : ℝ) / 10)) -
      f.tupleRemainder N k * f.tupleTestCount k (f.M₀ c t) ≤
        f.classGoodProbability d t N s := by
  have h := f.class_good_probability_explicit d hc t N k u hsieve hk hS s Φ
    hquarter hmean hΦ
  have hΦ0 : 0 ≤ Φ :=
    (sum_nonneg (fun j _ => f.modelTail_nonneg d (by omega) t s.val j)).trans hΦ
  have hM : 0 < f.M₀ c t := by
    unfold M₀
    have hcpos : 0 < c := by omega
    positivity
  have hqcast : ((2 * k - 2 : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
    simp only [Nat.cast_sub (by omega : 2 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat]
  have hfast : Real.exp (-100 * (k : ℝ)) * Real.exp ((k : ℝ) / 10) ≤
      Real.exp (-((2 * k - 2 : ℕ) : ℝ)) := by
    rw [← Real.exp_add, hqcast]
    apply Real.exp_le_exp.mpr
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hrel0 : 0 ≤ 2 * ε₁ * Real.exp ((k : ℝ) / 10) := by positivity
  have he := mul_le_mul_of_nonneg_left
    (show Real.exp (-((2 * k - 2 : ℕ) : ℝ)) +
      Real.exp (-100 * (k : ℝ)) * Real.exp ((k : ℝ) / 10) ≤
        2 * Real.exp (-((2 * k - 2 : ℕ) : ℝ)) +
          2 * ε₁ * Real.exp ((k : ℝ) / 10) by linarith)
    (show 0 ≤ 1 + Φ / f.M₀ c t by positivity)
  linarith

#check classGoodProbabilityLiteral
#print axioms classGoodProbabilityLiteral

end ZeroWindow

#check @ZeroWindow.classGoodProbability
#print axioms ZeroWindow.classGoodProbability
#check @ZeroWindow.tupleTestCount
#print axioms ZeroWindow.tupleTestCount
#check @ZeroWindow.classGoodMass_eq_probability
#print axioms ZeroWindow.classGoodMass_eq_probability
#check @ZeroWindow.class_good_probability_explicit
#print axioms ZeroWindow.class_good_probability_explicit
#check @ZeroWindow.class_hit_product_lower
#print axioms ZeroWindow.class_hit_product_lower

end LambertDigits.MultiValue.Model.Resonant
