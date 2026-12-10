import LambertDigits.MultiValue.Model.Pisot.Endpoints

/-! # Several active values at every noninteger Pisot base

The argument permits an adaptive pivot among all active classes.
Consequently divergence of the full active mass is sufficient, without
a separate positive share for any one fixed class.
-/

noncomputable section
open Filter
open scoped Topology
namespace LambertDigits

/-- the actual multivalue coefficient point is uniformly
distributed under every irreducible integral Pisot matrix of degree at
least two, for every nonzero integral seed vector.
-/
theorem multi_value_pisot_orbit_uniform
    (q : ℕ) (hq : 2 ≤ q) (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ)
    (hA : LambertDigits.Pisot.Transfer.IsPisotMatrix A β) (v : Fin q → ℤ) (hv : v ≠ 0)
    {r : ℕ} (a : Fin r → ℕ) (g : ℕ → ℤ) (hg : LambertDigits.MultiValue.Model.IsMultiValue a g) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Transfer.matrixOrbit A (LambertDigits.Pisot.Transfer.matrixSeriesPoint A β v g)) :=
  LambertDigits.MultiValue.Model.theoremJ q hq A β hA v hv a g hg

/-- the companion orbit of the actual multivalue
coefficient series is Haar generic on all natural output scales.
-/
theorem multi_value_pisot_torus_uniform
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β)
    {r : ℕ} (a : Fin r → ℕ) (g : ℕ → ℤ) (hg : LambertDigits.MultiValue.Model.IsMultiValue a g) :
    LambertDigits.Pisot.Geometry.HaarGeneric (LambertDigits.Pisot.Geometry.torusPowerOrbit β
      (LambertDigits.Pisot.Geometry.betaSeries β g) (LambertDigits.Pisot.Geometry.pisotDegree β)) :=
  LambertDigits.MultiValue.Model.pisotMultiValue_torus β hβ hq a g hg

/-- the full greedy expansion is Parry generic,
with the existing absolute-value and finite-prefix convention for signed
real values. No independence or fixed-class mass-share premise is needed.
-/
theorem multi_value_pisot_series_normal
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β)
    {r : ℕ} (a : Fin r → ℕ) (g : ℕ → ℤ) (hg : LambertDigits.MultiValue.Model.IsMultiValue a g) :
    LambertDigits.Pisot.Geometry.IsBetaNormal β (LambertDigits.Pisot.Geometry.betaSeries β g) :=
  LambertDigits.MultiValue.Model.pisotMultiValueNormal β hβ hq a g hg

/-- every actual greedy word has its Parry
cylinder frequency, as a natural-scale limit for the full expansion.
-/
theorem multi_value_pisot_word_frequency
    (β : ℝ) (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (hq : 2 ≤ LambertDigits.Pisot.Geometry.pisotDegree β)
    {r : ℕ} (a : Fin r → ℕ) (g : ℕ → ℤ) (hg : LambertDigits.MultiValue.Model.IsMultiValue a g)
    (length : ℕ) (word : Fin length → ℕ) :
    Tendsto (LambertDigits.Pisot.Geometry.greedyFrequency β
      (LambertDigits.Pisot.Geometry.normalizedValue β (LambertDigits.Pisot.Geometry.betaSeries β g)) length word) atTop
      (𝓝 ((LambertDigits.Pisot.Geometry.parryMeasure β).real (LambertDigits.Pisot.Geometry.greedyCylinder β length word))) :=
  LambertDigits.MultiValue.Model.pisotMultiValueWordFrequency β hβ hq a g hg length word

end LambertDigits

set_option pp.fullNames true
#check @LambertDigits.multi_value_pisot_orbit_uniform
#check @LambertDigits.multi_value_pisot_torus_uniform
#check @LambertDigits.multi_value_pisot_series_normal
#check @LambertDigits.multi_value_pisot_word_frequency
#print axioms LambertDigits.multi_value_pisot_orbit_uniform
#print axioms LambertDigits.multi_value_pisot_torus_uniform
#print axioms LambertDigits.multi_value_pisot_series_normal
#print axioms LambertDigits.multi_value_pisot_word_frequency
