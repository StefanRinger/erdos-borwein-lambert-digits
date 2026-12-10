import LambertDigits.Foundations.Canonical.Resonance_Geometry.ModelTests

/-!
# Bonferroni for the same arithmetic Z and W

Both kinds of tuple inputs are proved in `ModelTests`; this file invokes
the existing finite Bonferroni theorem with those very H and V.  No
probabilistic comparison or independence premise is left in the statement.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Resonance.Geometry
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport
namespace Window

/-- The actual class fraction of Z = 0 and W < M₀. -/
def classGoodProbability {a : ℕ} (f : Window) (d : MStarData a)
    (c r t : ℕ) (N : ℝ) (s : Fin (supportModulus f.w)) : ℝ :=
  (((probe N (supportModulus f.w) s).filter (f.good d c r t)).card : ℝ) /
    (probe N (supportModulus f.w) s).card

/-- Number of the unmarked and marked finite tests, with the Markov divisor. -/
def tupleTestCount (f : Window) (k : ℕ) (M : ℝ) : ℝ :=
  (∑ m ∈ range (2 * k), ((Ioc 0 f.S).card.choose m : ℝ)) +
    (∑ j ∈ Ioc 0 f.S, ∑ m ∈ range (2 * k - 2 + 1),
      (((Ioc 0 f.S).erase j).card.choose m : ℝ)) / M

lemma classGoodMass_eq_probability {a : ℕ} (f : Window) (d : MStarData a)
    (c r t : ℕ) (N : ℝ) (s : Fin (supportModulus f.w)) :
    classGoodMass (probe N (supportModulus f.w) s) (Ioc 0 f.S)
      (fun _ => 1 / ((probe N (supportModulus f.w) s).card : ℝ))
      (f.H d c r t) (fun j n => f.V d c r t n j) (f.M₀ c t) =
        f.classGoodProbability d c r t N s := by
  have hset : ((probe N (supportModulus f.w) s).filter (fun n =>
      classHitCount (Ioc 0 f.S) (f.H d c r t) n = 0 ∧
        (∑ j ∈ Ioc 0 f.S, f.V d c r t n j) < f.M₀ c t)) =
      (probe N (supportModulus f.w) s).filter (f.good d c r t) := by
    apply filter_congr
    intro n hn
    rfl
  unfold classGoodMass classGoodProbability
  rw [hset]
  simp only [sum_const, nsmul_eq_mul]
  ring

/-- Lemma `zero:class` for the actual coefficients and the actual event.
Only the displayed numeric bounds defining a good residue class remain. -/
theorem class_good_probability_explicit {a c : ℕ} (f : Window) (d : MStarData a)
    (hc : 2 ≤ c) (r t : ℕ) (N : ℝ) (k u : ℕ)
    (hsieve : f.SieveSetup N k u) (hk : 2 ≤ k)
    (hS : ∀ p ∈ d.S₀, p ≤ f.w) (s : Fin (supportModulus f.w)) (Φ : ℝ)
    (hquarter : ∀ j ∈ Ioc 0 f.S, f.modelHit d c r t s.val j ≤ 1 / 4)
    (hmean : (∑ j ∈ Ioc 0 f.S, f.modelHit d c r t s.val j) ≤ (k : ℝ) / 10)
    (hΦ : (∑ j ∈ Ioc 0 f.S, f.modelTail d c r t s.val j) ≤ Φ) :
    (∏ j ∈ Ioc 0 f.S, (1 - f.modelHit d c r t s.val j)) *
        (1 - 4 * Φ / (3 * f.M₀ c t)) -
      (1 + Φ / f.M₀ c t) *
        (Real.exp (-((2 * k - 2 : ℕ) : ℝ)) +
          Real.exp (-100 * (k : ℝ)) * Real.exp ((k : ℝ) / 10)) -
      f.tupleRemainder N k * f.tupleTestCount k (f.M₀ c t) ≤
        f.classGoodProbability d c r t N s := by
  have hc1 : 1 ≤ c := by omega
  have hM : 0 < f.M₀ c t := by
    unfold M₀
    have hcpos : 0 < c := by omega
    positivity
  have h := class_good_mass_explicit
    (probe N (supportModulus f.w) s) (Ioc 0 f.S)
    (fun _ => 1 / ((probe N (supportModulus f.w) s).card : ℝ))
    (f.H d c r t) (fun j n => f.V d c r t n j)
    (f.modelHit d c r t s.val) (f.modelTail d c r t s.val)
    k (Real.exp (-100 * (k : ℝ))) (f.tupleRemainder N k) (f.M₀ c t) Φ
    hk hM (Real.exp_pos _).le (fun _ _ => by positivity)
    (fun j _ n _ => ⟨f.V_nonneg d c r t n j, f.V_le_one d hc1 r t n j⟩)
    (fun j _ n _ hV => f.V_pos_not_H d c r t n j hV)
    (fun j _ => f.modelHit_nonneg d c r t s.val j) hquarter
    (fun j _ => f.modelTail_nonneg d hc1 r t s.val j)
    hmean hΦ
    (fun T hTJ hTk => f.hit_tuple_relative d c r t N k u hsieve hS s T hTJ hTk)
    (fun j hj T hTJ hTk =>
      f.marked_tuple_relative d hc1 r t N k u hsieve hS s j hj T hTJ hTk)
  rw [f.classGoodMass_eq_probability d c r t N s] at h
  exact h

/-- The local product bound has coefficient tending to one as the largest
single-site hit probability tends to zero. -/
theorem class_hit_product_lower {a : ℕ} (f : Window) (d : MStarData a)
    (c r t s : ℕ) (η : ℝ) (hη : 0 ≤ η) (hηhalf : η ≤ 1 / 2)
    (hmax : ∀ j ∈ Ioc 0 f.S, f.modelHit d c r t s j ≤ η) :
    Real.exp (-(1 + 2 * η) * (∑ j ∈ Ioc 0 f.S, f.modelHit d c r t s j)) ≤
      ∏ j ∈ Ioc 0 f.S, (1 - f.modelHit d c r t s j) :=
  by
    simpa only [neg_mul] using
      class_product_lower_exp (Ioc 0 f.S) (f.modelHit d c r t s) η
        hηhalf (fun j _ => f.modelHit_nonneg d c r t s j) hmax

end Window

#print axioms Window.class_good_probability_explicit
#print axioms Window.class_hit_product_lower

end LambertDigits.Resonance.Geometry
