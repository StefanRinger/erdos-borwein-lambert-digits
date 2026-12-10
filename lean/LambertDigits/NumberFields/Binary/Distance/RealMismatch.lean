import LambertDigits.NumberFields.Binary.Distance.HalfSquareWindow
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.PartiallyActive.HalfRealWindow

/-! # Actual real-character mismatch costs near the half frequency

The point estimate depends only on the real
prime values and the actual exponent bound; no density is postulated.
-/
noncomputable section
open Filter Finset LambertDigits.Correlation.Construction LambertDigits.Correlation.Interface
open scoped Classical BigOperators Topology
namespace LambertDigits.NumberFields.Binary.Distance

/-- The actual prime phase is uniformly close to its parity sign. -/
theorem multi_half_phase_error (j m : ℕ) (hjm : j ≤ m) {δ θ : ℝ}
    (hnear : PhaseDistanceAtMost δ (θ - 1 / 2)) :
    ‖LambertDigits.Collision.ePhase (θ * (j : ℝ)) - (-1 : ℂ) ^ j‖ ≤
      2 * Real.pi * (m : ℝ) * δ := by
  obtain ⟨k, hk⟩ := hnear
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hk
  have hhalf : LambertDigits.Collision.ePhase (1 / 2) = (-1 : ℂ) := by
    unfold LambertDigits.Collision.ePhase
    convert Complex.exp_pi_mul_I using 1 <;> congr 1 <;> push_cast <;> ring
  have hbase : LambertDigits.Collision.ePhase ((1 / 2 + (k : ℝ)) * (j : ℝ)) = (-1 : ℂ) ^ j := by
    rw [mul_comm, LambertDigits.Correlation.Natural.ePhase_nat_mul]
    rw [LambertDigits.Collision.ePhase_eq_phaseChar, LambertDigits.Digits.Laws.phaseChar_add_intCast,
      ← LambertDigits.Collision.ePhase_eq_phaseChar, hhalf]
  rw [← hbase]
  have he := LambertDigits.Digits.Laws.norm_phaseChar_sub_le
    (θ * (j : ℝ)) ((1 / 2 + (k : ℝ)) * (j : ℝ))
  simp only [← LambertDigits.Collision.ePhase_eq_phaseChar] at he
  have harg : |θ * (j : ℝ) - (1 / 2 + (k : ℝ)) * (j : ℝ)| ≤ (m : ℝ) * δ := by
    rw [show θ * (j : ℝ) - (1 / 2 + (k : ℝ)) * (j : ℝ) =
      (θ - 1 / 2 - (k : ℝ)) * (j : ℝ) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg j : 0 ≤ (j : ℝ))]
    exact (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)).trans
      (by have hjmR : (j : ℝ) ≤ m := by exact_mod_cast hjm
          nlinarith)
  have hscale := mul_le_mul_of_nonneg_left harg
    (show 0 ≤ 2 * Real.pi by positivity)
  exact he.trans (by nlinarith)

/-- Opposite real signs force cost at least one, including the small twist. -/
theorem real_mismatch_numerator (j m : ℕ) (hjm : j ≤ m) {δ θ t : ℝ}
    (hnear : PhaseDistanceAtMost δ (θ - 1 / 2))
    (hδ : 2 * Real.pi * (m : ℝ) * δ ≤ 1 / 2)
    {q p : ℕ} (χ : DirichletCharacter ℂ q)
    (hmismatch : χ (p : ZMod q) = -((-1 : ℂ) ^ j))
    (hheight : |t * Real.log (p : ℝ)| ≤ 1 / 2) :
    1 ≤ 1 - (LambertDigits.Collision.ePhase (θ * (j : ℝ)) *
      star (χ (p : ZMod q) * LambertDigits.PrimeInputs.archPhase t p)).re := by
  let z := LambertDigits.Collision.ePhase (θ * (j : ℝ))
  let σ : ℂ := (-1) ^ j
  have hσ : ‖σ‖ = 1 := by simp [σ]
  have hχ : ‖χ (p : ZMod q)‖ = 1 := by rw [hmismatch, norm_neg]; exact hσ
  have hprod : σ * star (χ (p : ZMod q)) = -1 := by
    rw [hmismatch]
    change ((-1 : ℂ) ^ j) * star (-((-1 : ℂ) ^ j)) = -1
    simp only [star_neg, star_pow, star_one, mul_neg, star_neg, ← mul_pow]
    norm_num
  have hd : ‖z * star (χ (p : ZMod q)) + 1‖ = ‖z - σ‖ := by
    have he : z * star (χ (p : ZMod q)) + 1 =
        (z - σ) * star (χ (p : ZMod q)) := by rw [sub_mul, hprod]; ring
    rw [he, norm_mul, norm_star, hχ, mul_one]
  have herr := multi_half_phase_error j m hjm hnear
  change ‖z - σ‖ ≤ _ at herr
  have hre := Complex.re_le_norm (z * star (χ (p : ZMod q)) + 1)
  rw [Complex.add_re, Complex.one_re, hd] at hre
  have hperturb := twist_numerator_perturbation
    (show ‖z‖ ≤ 1 by exact (LambertDigits.Collision.norm_ePhase _).le) χ t p
  change 1 - (z * star (χ (p : ZMod q))).re - _ ≤ _ at hperturb
  dsimp only [z] at *
  linarith

/-- Every actual mismatch prime may be selected from the full distance. -/
theorem real_mismatch_set_lower {m : ℕ} (d : ExponentPrimeData m)
    {g : ℕ → ℂ} (hg : ∀ n : ℕ, ‖g n‖ ≤ 1) {δ θ t Z : ℝ}
    (hnear : PhaseDistanceAtMost δ (θ - 1 / 2))
    (hδ : 2 * Real.pi * (m : ℝ) * δ ≤ 1 / 2)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (hS : S ⊆ (⌊Z⌋₊).primesLE)
    (hprime : ∀ p ∈ S, g p = LambertDigits.Collision.ePhase (θ * ((d.color p).val : ℝ)))
    (hmismatch : ∀ p ∈ S, χ (p : ZMod q) = -((-1 : ℂ) ^ (d.color p).val))
    (hheight : ∀ p ∈ S, |t * Real.log (p : ℝ)| ≤ 1 / 2) :
    (∑ p ∈ S, (p : ℝ)⁻¹) ≤ LambertDigits.PrimeInputs.distanceSquare g χ t Z := by
  apply le_trans _ (LambertDigits.PrimeInputs.sum_distance_summand_le_distance_square hg χ t Z S hS)
  apply sum_le_sum
  intro p hp
  have hn := real_mismatch_numerator (d.color p).val m (by omega)
    hnear hδ χ (hmismatch p hp) (hheight p hp)
  rw [LambertDigits.PrimeInputs.distanceSummand, hprime p hp]
  simpa only [one_div] using
    div_le_div_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) p)

/-- The growing small block always satisfies the pointwise perturbation budget. -/
theorem real_mismatch_perturbations_eventually (m : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      2 * Real.pi * (m : ℝ) * (LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) ≤ 1 / 2 ∧
      ∀ t : ℝ, |2 * t| < Real.log X ^ (-1 / 2 : ℝ) →
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ LambertDigits.PrimeInputs.smallUpperBound X →
          |t * Real.log (p : ℝ)| ≤ 1 / 2 := by
  have hgap : Tendsto (fun X : ℝ => LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp LambertDigits.Collision.lambda_tendsto
  have hscaled : Tendsto (fun X : ℝ => 2 * Real.pi * (m : ℝ) *
      LambertDigits.Collision.lambda X ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hgap.const_mul (2 * Real.pi * (m : ℝ))
  have hloggap : Tendsto (fun X : ℝ => Real.log X ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp Real.tendsto_log_atTop
  filter_upwards [hscaled.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hloggap.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_gt_atTop (1 : ℝ)] with X hδ herr hX
  refine ⟨by simpa only [mul_zero] using hδ.le, ?_⟩
  intro t ht p hp hupper
  have ht' : |t| ≤ Real.log X ^ (-1 / 2 : ℝ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
    have hnon := abs_nonneg t
    linarith
  have hh := LambertDigits.PrimeInputs.small_height_phase_bound hX hp ht' hupper
  simpa only [neg_mul, abs_neg] using hh.trans herr

#print axioms real_mismatch_set_lower
#print axioms real_mismatch_perturbations_eventually
end LambertDigits.NumberFields.Binary.Distance
