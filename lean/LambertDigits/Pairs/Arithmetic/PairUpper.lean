import LambertDigits.Pairs.Arithmetic.PairLimits
import LambertDigits.NumberFields.Galois.ResonanceGeometricUpperBound

/-! # From the original Ex_R to the sharp cumulative pair upper bound -/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
def crossingRateSum (r R : ℕ) (Y : ℝ) : ℝ :=
  ∑ γ ∈ d.unitClasses r R, (d.crossingPairs r R γ Y : ℝ) / Y

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem crossingRateSum_tendsto (r R : ℕ) (hr : 0 < r) :
    Tendsto (d.crossingRateSum r R) atTop (𝓝 0) := by
  have hh := tendsto_finset_sum (d.unitClasses r R)
    (fun γ hγ => d.crossingPairs_div_tendsto r R γ hr)
  change Tendsto (fun Y => ∑ γ ∈ d.unitClasses r R,
    (d.crossingPairs r R γ Y : ℝ) / Y) atTop (𝓝 0)
  simpa only [sum_const_zero] using hh

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem totalCumulativePairs_split (r R : ℕ) {Y : ℝ} (hY : 0 < Y) :
    d.totalCumulativePairs r R (2 * Y) = d.totalCumulativePairs r R Y +
      Y * (d.totalCollision r R Y + d.crossingRateSum r R Y) := by
  have hh (γ : ℕ) : (d.cumulativePairs r R γ (2 * Y) : ℝ) =
      d.cumulativePairs r R γ Y +
        Y * (d.collision r R γ Y + (d.crossingPairs r R γ Y : ℝ) / Y) := by
    have hs := d.cumulativePairs_split r R γ hY.le
    have hsR : (d.cumulativePairs r R γ (2 * Y) : ℝ) =
        d.cumulativePairs r R γ Y + d.collisionCount r R γ Y + d.crossingPairs r R γ Y := by
      exact_mod_cast hs
    rw [hsR]
    unfold collision
    field_simp
    <;> ring
  unfold totalCumulativePairs totalCollision crossingRateSum
  simp_rw [hh, sum_add_distrib, mul_add, sum_add_distrib, ← mul_sum]

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem contracting_step_of_paperExcess (r R : ℕ) (hr : 0 < r)
    (hex : Tendsto (d.paperExcess r R) atTop (𝓝 0))
    {η ε : ℝ} (hη : 0 < η) (hη4 : η < 1 / 4) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∃ u : ℝ,
      0 ≤ u ∧ u ≤ (1 / (2 - 2 * η)) * x ∧
        d.totalCumulativePairs r R x ≤ d.totalCumulativePairs r R u +
          (d.totalCollisionConstant r R + 2 * ε) * u := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    (hex.eventually (gt_mem_nhds (mul_pos hη hε)))
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((d.crossingRateSum_tendsto r R hr).eventually (gt_mem_nhds hε))
  let T := max 1 (max A B)
  refine ⟨2 * T, fun x hx => ?_⟩
  let Y := x / 2
  have hYT : T ≤ Y := by dsimp only [Y]; linarith
  have hY1 : 1 ≤ Y := (le_max_left _ _).trans hYT
  have hYA : A ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans hYT)
  have hYB : B ≤ Y := (le_max_right _ _).trans ((le_max_right _ _).trans hYT)
  obtain ⟨a, ha, hgood⟩ := d.exists_good_near_dilation r R Y hη (by linarith) hε (hA Y hYA)
  let u := (D Y : ℝ) * Y / a
  have ha0 : (0 : ℝ) < a := by exact_mod_cast dilations_pos ha
  have haD : (a : ℝ) ≤ D Y := by exact_mod_cast dilations_le ha
  have halo : (1 - η) * (D Y : ℝ) < a := dilations_restricted ha
  have hYu : Y ≤ u := by
    apply (le_div_iff₀ ha0).mpr
    nlinarith
  have hu : u ≤ Y / (1 - η) := by
    apply (div_le_div_iff₀ ha0 (show 0 < 1 - η by linarith)).mpr
    nlinarith
  have hu0 : 0 < u := by linarith
  have hsmall : u ≤ (1 / (2 - 2 * η)) * x := by
    apply hu.trans_eq
    dsimp only [Y]
    field_simp
    <;> ring
  have hxu : x ≤ 2 * u := by dsimp only [Y] at hYu; linarith
  have hcross := (hB u (hYB.trans hYu)).le
  refine ⟨u, hu0.le, hsmall, ?_⟩
  calc
    d.totalCumulativePairs r R x ≤ d.totalCumulativePairs r R (2 * u) :=
      d.totalCumulativePairs_mono r R hxu
    _ = d.totalCumulativePairs r R u + u *
        (d.totalCollision r R u + d.crossingRateSum r R u) :=
      d.totalCumulativePairs_split r R hu0
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left (add_le_add hgood hcross) hu0.le
      dsimp only [u] at hm ⊢
      nlinarith

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem cumulativeUpper_of_paperExcess (r R : ℕ) (hr : 0 < r)
    (hex : Tendsto (d.paperExcess r R) atTop (𝓝 0)) : d.CumulativeUpper r R := by
  intro ε hε
  let Γ := d.totalCollisionConstant r R
  have hΓ : 0 ≤ Γ := d.totalCollisionConstant_nonneg r R
  let η := min (1 / 8 : ℝ) (ε / (16 * (Γ + ε + 1)))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη8 : η ≤ 1 / 8 := min_le_left _ _
  have hηb : 16 * η * (Γ + ε + 1) ≤ ε := by
    have hh := (le_div_iff₀ (show 0 < 16 * (Γ + ε + 1) by positivity)).mp
      (min_le_right (1 / 8 : ℝ) (ε / (16 * (Γ + ε + 1))))
    change η * (16 * (Γ + ε + 1)) ≤ ε at hh
    nlinarith
  let ρ := 1 / (2 - 2 * η)
  have hρ0 : 0 < ρ := one_div_pos.mpr (by linarith)
  have hρ1 : ρ < 1 := (div_lt_one (by linarith : 0 < 2 - 2 * η)).mpr (by linarith)
  obtain ⟨X₀, hstep⟩ := d.contracting_step_of_paperExcess r R hr hex hη (by linarith)
    (by positivity : 0 < ε / 8)
  have hupper := global_upper_of_contracting_step (d.totalCumulativePairs r R)
    ρ (Γ + 2 * (ε / 8)) X₀ hρ0 hρ1 (by positivity)
    ((d.totalCumulativePairs_mono r R).monotoneOn (Set.Ici 0)) hstep (ε / 2) (by positivity)
  have hcoef : (Γ + 2 * (ε / 8)) * ρ / (1 - ρ) ≤ Γ + ε / 2 := by
    have he : (Γ + 2 * (ε / 8)) * ρ / (1 - ρ) = (Γ + ε / 4) / (1 - 2 * η) := by
      have hden : 0 < 2 - 2 * η := by linarith
      have hgap : 0 < 1 - 2 * η := by linarith
      have hρden : ρ * (2 - 2 * η) = 1 := div_mul_cancel₀ 1 hden.ne'
      have hratio : ρ / (1 - ρ) = 1 / (1 - 2 * η) := by
        apply (div_eq_div_iff (sub_pos.mpr hρ1).ne' hgap.ne').mpr
        nlinarith
      rw [mul_div_assoc, hratio]
      ring
    rw [he]
    apply (div_le_iff₀ (show 0 < 1 - 2 * η by linarith)).mpr
    nlinarith [mul_nonneg hη.le hε.le]
  filter_upwards [hupper, eventually_gt_atTop (0 : ℝ)] with X hX hX0
  apply (div_le_iff₀ hX0).mpr
  exact hX.trans (mul_le_mul_of_nonneg_right (by linarith) hX0.le)

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem cor_3_25_pair_equivalences (r R : ℕ) (hr : 0 < r) :
    (Tendsto (d.paperExcess r R) atTop (𝓝 0) ↔ d.CumulativeUpper r R) ∧
    (d.CumulativeUpper r R ↔ d.ClassCumulativeLimits r R) ∧
    (d.ClassCumulativeLimits r R ↔ d.ClassDyadicLimits r R) := by
  have hab := d.cumulativeUpper_of_paperExcess r R hr
  have hbc := d.class_cumulative_limits_of_upper r R hr
  have hcd := d.class_dyadic_limits_of_cumulative r R hr
  have hda := d.paperExcess_tendsto_of_class_dyadic r R
  exact ⟨⟨hab, fun h => hda (hcd (hbc h))⟩,
    ⟨hbc, d.upper_of_class_cumulative_limits r R⟩,
    ⟨hcd, fun h => hbc (hab (hda h))⟩⟩

#print axioms contracting_step_of_paperExcess
#print axioms cumulativeUpper_of_paperExcess
#print axioms cor_3_25_pair_equivalences
end LambertDigits.NumberFields.Galois.PartiallyActiveData
