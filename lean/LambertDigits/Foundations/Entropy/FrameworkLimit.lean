import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The final limit passage in the itinerary framework

This is the numerical conclusion of the proof of Proposition.
The errors tend to zero with the neighborhood parameter θ fixed;
only afterwards is θ sent to zero. A scale-dependent θ is not inserted
into a theorem proved only for fixed θ.
-/

open Filter
open scoped Topology

namespace LambertDigits.Foundations.Entropy

/-- The two quantitative entropy comparisons give all actual eventual
lower bounds for the short entropy rate. -/
theorem framework_eventually_lower_bound {ι : Type*} {l : Filter ι}
    {h : ℝ} (hh : 0 < h) (b e c kurzFehler lang kurz : ι → ℝ)
    (hb : Tendsto b l (𝓝 h)) (he : Tendsto e l (𝓝 0))
    (hc : Tendsto c l (𝓝 0)) (hk : Tendsto kurzFehler l (𝓝 0))
    (hlang : ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 6 →
      ∀ᶠ Y in l, (1 - 14 * θ) * b Y - 3 * e Y / θ - c Y ≤ lang Y)
    (hkurz : ∀ᶠ Y in l, lang Y ≤ kurz Y + kurzFehler Y)
    (a : ℝ) (ha : a < h) : ∀ᶠ Y in l, a < kurz Y := by
  let θ : ℝ := min (1 / 6) ((h - a) / (28 * h))
  have hθ : 0 < θ := lt_min (by norm_num) (div_pos (sub_pos.mpr ha) (by positivity))
  have hθmax : θ ≤ 1 / 6 := min_le_left _ _
  have hθsmall : θ * (28 * h) ≤ h - a :=
    (le_div_iff₀ (by positivity : 0 < 28 * h)).mp (min_le_right _ _)
  have hlimit : a < (1 - 14 * θ) * h := by nlinarith
  have hconv : Tendsto
      (fun Y => (1 - 14 * θ) * b Y - 3 * e Y / θ - c Y - kurzFehler Y)
      l (𝓝 ((1 - 14 * θ) * h)) := by
    simpa only [mul_zero, zero_div, sub_zero] using
      (((hb.const_mul (1 - 14 * θ)).sub ((he.const_mul 3).div_const θ)).sub hc).sub hk
  filter_upwards [hconv.eventually (lt_mem_nhds hlimit), hlang θ hθ hθmax, hkurz]
    with Y hconvY hlangY hkurzY
  linarith

/-- The proposition's liminf conclusion holds along every nontrivial
filter, in particular along an arbitrary unbounded set of real scales. -/
theorem framework_liminf_lower_bound {ι : Type*} {l : Filter ι} [l.NeBot]
    {h : ℝ} (hh : 0 < h) (b e c kurzFehler lang kurz : ι → ℝ)
    (hb : Tendsto b l (𝓝 h)) (he : Tendsto e l (𝓝 0))
    (hc : Tendsto c l (𝓝 0)) (hk : Tendsto kurzFehler l (𝓝 0))
    (hlang : ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 6 →
      ∀ᶠ Y in l, (1 - 14 * θ) * b Y - 3 * e Y / θ - c Y ≤ lang Y)
    (hkurz : ∀ᶠ Y in l, lang Y ≤ kurz Y + kurzFehler Y)
    (hoben : l.IsBoundedUnder (· ≤ ·) kurz) : h ≤ liminf kurz l := by
  have hunten : l.IsBoundedUnder (· ≥ ·) kurz :=
    ⟨h - 1, (framework_eventually_lower_bound hh b e c kurzFehler lang kurz
      hb he hc hk hlang hkurz (h - 1) (by linarith)).mono fun _ hx => hx.le⟩
  apply (le_liminf_iff hoben.isCoboundedUnder_ge hunten).mpr
  exact framework_eventually_lower_bound hh b e c kurzFehler lang kurz hb he hc hk hlang hkurz

#print axioms framework_eventually_lower_bound
#print axioms framework_liminf_lower_bound

end LambertDigits.Foundations.Entropy
