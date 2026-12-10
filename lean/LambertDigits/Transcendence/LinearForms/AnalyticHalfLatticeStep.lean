import LambertDigits.Transcendence.LinearForms.AnalyticPerturbation
import LambertDigits.Transcendence.LinearForms.AnalyticTaylorJets
import LambertDigits.Transcendence.LinearForms.Hermite

/-! # Complete analytic half-lattice propagation

All global norms, jet comparisons,
Taylor derivatives, and the independent Hermite inequality are applied
here as established theorems. The original contract remains unchanged;
the concluding declaration has no additional assumption.
-/

noncomputable section

open LambertDigits.Resonance.Geometry.Converse

namespace LambertDigits.Transcendence.LinearForms

/-- The original standard analytic step, without an open input. -/
theorem analytic_half_lattice_step : analyticHalfLatticeStep := by
  intro b a_c _ha
  let C : ℝ := a_c + 360 * (b.degree : ℝ) + 24 * cwAnalyticLogHeight b + 5
  refine ⟨cwAnalyticThreshold C (Real.log (b.u : ℝ)), ?_, ?_⟩
  · unfold cwAnalyticThreshold
    omega
  intro ν hν
  refine ⟨cwSeedHeightThreshold b.degree ν 1, le_max_left _ _, ?_⟩
  intro B hB0 p q hq hheight
  dsimp only
  intro J hJ c hsupport hcoeff hzero hΛ r k s hrk hs _hodd
  let P := cwParameters b.degree ν B
  let ρ : ℕ := 2 ^ J * P.S
  let H : ℕ := P.T / 2 ^ (J + 1)
  let n : ℕ := (ρ / 2) * H
  let z : ℂ := ((s : ℝ) / 2 : ℝ)
  have hB : 2 ≤ B := (cw_seed_threshold_bounds b.degree ν 1 B hB0).1
  have hmargin := cw_analytic_threshold_margins C (Real.log (b.u : ℝ)) ν B hν hB
  have hν4 : 4 ≤ ν := hmargin.nu_four
  have hν2 : 2 ≤ ν := by omega
  have hY : 0 ≤ cwScale ν 9 B :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (cw_scale_one_le ν 9 B (by omega) hB)
  have hΛ1 : |cwLinearForm b p q| ≤ 1 := hΛ.trans (by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show -cwScale ν 9 B ≤ 0 by linarith))
  have hsum : r + k ≤ (r + k) * 2 ^ (J + 1) :=
    Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)
  have hr : r ≤ P.T := by change r ≤ (cwParameters b.degree ν B).T; omega
  have hk : k ≤ P.T := by change k ≤ (cwParameters b.degree ν B).T; omega
  have hadmissible := cw_interpolation_node_admissible b.degree ν B J hν2 hB hJ
  have hρ : 2 ≤ ρ := hadmissible.2.1
  have hρnonneg : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have hradius : 6 * (ρ : ℝ) = 6 * (2 : ℝ) ^ J * (P.S : ℝ) := by
    dsimp only [ρ]
    push_cast
    ring
  have hcompare : ∀ R K : ℕ, R ≤ P.T → K ≤ P.T → ∀ w : ℂ,
      ‖w‖ ≤ 6 * (2 : ℝ) ^ J * (P.S : ℝ) →
      ‖cwComplexJet b P p q J R K c w - cwAnalyticJet b P p q J R K c w‖ ≤
        Real.exp (-cwScale ν 9 B / 2) := by
    intro R K hR hK w hw
    exact cwComplexJet_sub_analytic_norm_le_exp b ν B a_c hν4 hB0
      hmargin.comparison_square p q J R K hq hheight c hR hK hcoeff hsupport hΛ w hw
  have houter : ∀ w : ℂ, ‖w‖ ≤ 6 * (ρ : ℝ) →
      ‖cwAnalyticJet b P p q J r k c w‖ ≤ Real.exp (C * cwScale ν 7 B) := by
    intro w hw
    rw [hradius] at hw
    exact cwAnalyticJet_norm_le_exp b ν B a_c hν2 hB0 p q J r k hq hheight
      c hr hk hcoeff hsupport hΛ1 w hw
  have hjet : ∀ i : Fin (ρ / 2), ∀ m < H,
      ‖(m.factorial : ℂ)⁻¹ *
        iteratedDeriv m (cwAnalyticJet b P p q J r k c) (hermiteOddNodes ρ i)‖ ≤
          Real.exp (-cwScale ν 9 B / 3) := by
    intro i m hm
    let t : ℕ := 2 * (i : ℕ) + 1
    have ht : t < ρ := by have hi := i.isLt; dsimp [t]; omega
    have htodd : Odd t := ⟨(i : ℕ), by dsimp [t]⟩
    have htnorm : ‖(t : ℂ)‖ ≤ 6 * (2 : ℝ) ^ J * (P.S : ℝ) := by
      rw [Complex.norm_natCast, ← hradius]
      have htR : (t : ℝ) < ρ := by exact_mod_cast ht
      linarith
    change ‖(m.factorial : ℂ)⁻¹ *
      iteratedDeriv m (cwAnalyticJet b P p q J r k c) (t : ℂ)‖ ≤ _
    apply cwAnalyticJet_normalized_deriv_exp_bound b ν B p q J r k m t c
      (by omega) hB hmargin.taylor_square hzero hrk hm ht htodd
    intro R K hRK
    have hsumRK : R + K ≤ (R + K) * 2 ^ J :=
      Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)
    have hR : R ≤ P.T := by change R ≤ (cwParameters b.degree ν B).T; omega
    have hK : K ≤ P.T := by change K ≤ (cwParameters b.degree ν B).T; omega
    have hh := hcompare R K hR hK (t : ℂ) htnorm
    rwa [norm_sub_rev] at hh
  have hznorm : ‖z‖ = (s : ℝ) / 2 := by
    change ‖(((s : ℝ) / 2 : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsρ : (s : ℝ) ≤ 2 * (ρ : ℝ) := by
    have heq : 2 ^ (J + 1) * P.S = 2 * ρ := by
      dsimp only [ρ]
      rw [pow_succ]
      ring
    have hh : s < 2 * ρ := by rw [← heq]; exact hs
    exact_mod_cast hh.le
  have hz : ‖z‖ ≤ 2 * (ρ : ℝ) := by rw [hznorm]; linarith
  have hzouter : ‖z‖ ≤ 6 * (2 : ℝ) ^ J * (P.S : ℝ) := by
    rw [← hradius]
    linarith
  have hhermite := hermite_odd_grid_bound ρ H hρ
    (cwAnalyticJet_differentiable b P p q J r k c)
    (Real.exp_nonneg _) (Real.exp_nonneg _) houter hjet hz
  have herror := hcompare r k hr hk z hzouter
  have hn := cw_interpolation_node_bounds b.degree ν B J hν2 hB hJ
  have hnum := cw_interpolation_numeric (n := n)
    hmargin.outer_vs_Z hmargin.Y_vs_Z hmargin.Z_large hn.1 hn.2
    (Real.exp (-cwScale ν 9 B / 2))
    (Real.exp_le_exp.mpr (by linarith : -cwScale ν 9 B / 2 ≤ -cwScale ν 9 B / 3))
  have hreal : ‖cwComplexJet b P p q J r k c z‖ =
      |cwJet b P p q J r k c ((s : ℝ) / 2)| := by
    change ‖cwComplexJet b P p q J r k c (((s : ℝ) / 2 : ℝ) : ℂ)‖ = _
    rw [cwComplexJet_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hfinal : |cwJet b P p q J r k c ((s : ℝ) / 2)| ≤
      Real.exp (-cwScale ν 8 B / 1000) := by
    calc
      _ = ‖cwComplexJet b P p q J r k c z‖ := hreal.symm
      _ = ‖cwAnalyticJet b P p q J r k c z +
          (cwComplexJet b P p q J r k c z - cwAnalyticJet b P p q J r k c z)‖ := by
        congr 1
        ring
      _ ≤ ‖cwAnalyticJet b P p q J r k c z‖ +
          ‖cwComplexJet b P p q J r k c z - cwAnalyticJet b P p q J r k c z‖ :=
        norm_add_le _ _
      _ ≤ 2 * Real.exp (C * cwScale ν 7 B) * (2 / 3 : ℝ) ^ n +
          5 * (54 : ℝ) ^ n * Real.exp (-cwScale ν 9 B / 3) +
          Real.exp (-cwScale ν 9 B / 2) := add_le_add hhermite herror
      _ ≤ _ := hnum
  simpa only [neg_div] using hfinal

end LambertDigits.Transcendence.LinearForms

#print axioms LambertDigits.Transcendence.LinearForms.analytic_half_lattice_step
