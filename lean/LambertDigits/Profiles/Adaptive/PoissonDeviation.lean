import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.PoissonEventMass
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The existing exponential Poisson deviation bound

Selective copy of the width-independent Poisson-deviation section.
The width parameter is arbitrary and will be set to epsilon sqrt(lambda) log(lambda)/3.
-/
noncomputable section
open Real
open scoped Classical
namespace LambertDigits.Profiles.Adaptive
open LambertDigits.Digits.Foundation.EntropyTransfer

/-- Paper: lem:window (Lemma F.31(c)), the exponential Poisson tail.
-/
theorem poissonUpperDeviation {μ a : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (haμ : a ≤ μ) :
    poissonEventMass μ {n | a ≤ (n : ℝ) - μ} ≤ exp (-(a^2 / (4*μ))) := by
  let t := a / (2*μ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    apply (div_le_one (by positivity : 0 < 2*μ)).mpr
    linarith
  have he : exp t - 1 - t ≤ t^2 :=
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg ht]))
  have h := poisson_event_exponential_bound hμ.le {n | a ≤ (n : ℝ)-μ}
    t (t*a) (fun n hn => mul_le_mul_of_nonneg_left hn ht)
  apply h.trans
  apply Real.exp_le_exp.mpr
  calc
    μ * (exp t - 1 - t) - t*a ≤ μ*t^2-t*a := by nlinarith
    _ = -(a^2/(4*μ)) := by dsimp [t]; field_simp [ne_of_gt hμ]; ring

/-- Paper: lem:window (Lemma F.31(c)), the exponential Poisson tail.
-/
theorem poissonLowerDeviation {μ a : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (haμ : a ≤ μ) :
    poissonEventMass μ {n | a ≤ μ - (n : ℝ)} ≤ exp (-(a^2 / (4*μ))) := by
  let t := -(a / (2*μ))
  have ht : t ≤ 0 := by
    dsimp only [t]
    exact neg_nonpos.mpr (div_nonneg ha.le (by positivity))
  have ht1 : |t| ≤ 1 := by
    rw [abs_of_nonpos ht]
    dsimp [t]
    simp only [neg_neg]
    apply (div_le_one (by positivity : 0 < 2*μ)).mpr
    linarith
  have he : exp t - 1 - t ≤ t^2 :=
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ht1)
  have h := poisson_event_exponential_bound hμ.le {n | a ≤ μ-(n : ℝ)}
    t ((-t)*a) (by
      intro n hn
      have hh := mul_le_mul_of_nonneg_left hn (neg_nonneg.mpr ht)
      nlinarith)
  apply h.trans
  apply Real.exp_le_exp.mpr
  calc
    μ * (exp t - 1 - t) - (-t)*a ≤ μ*t^2+t*a := by nlinarith
    _ = -(a^2/(4*μ)) := by dsimp [t]; field_simp [ne_of_gt hμ]; ring

/-- Paper: lem:window (Lemma F.31(c)), the exponential Poisson tail.
-/
theorem poissonAbsoluteDeviation {μ a : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (haμ : a ≤ μ) :
    poissonEventMass μ {n | a ≤ |(n : ℝ) - μ|} ≤ 2 * exp (-(a^2 / (4*μ))) := by
  have hset : {n : ℕ | a ≤ |(n : ℝ) - μ|} =
      {n : ℕ | a ≤ (n : ℝ)-μ} ∪ {n : ℕ | a ≤ μ-(n : ℝ)} := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_union, le_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  rw [hset]
  have h := poissonEventMass_union_le hμ.le
    {n | a ≤ (n : ℝ)-μ} {n | a ≤ μ-(n : ℝ)}
  have hu := poissonUpperDeviation hμ ha haμ
  have hl := poissonLowerDeviation hμ ha haμ
  linarith

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.poissonUpperDeviation
#print axioms LambertDigits.Profiles.Adaptive.poissonLowerDeviation
#print axioms LambertDigits.Profiles.Adaptive.poissonAbsoluteDeviation
