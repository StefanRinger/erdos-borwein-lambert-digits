import LambertDigits.NumberFields.Galois.Foundations
import LambertDigits.NumberFields.Galois.PrimeWindow
import LambertDigits.Arithmetic.Model.ParameterBounds

/-!
# The Poisson mean of the active sources

The only replacement for the original mean is μ=κ₀ λ+O(ν). The independent
coordinates, their smallest atoms, and the source geometry remain defined
through this actual mean; no factor κ₀ is inserted into the later lattice density.
-/

noncomputable section
open Finset Filter LambertDigits.Arithmetic.Model
open scoped BigOperators Classical Topology

namespace LambertDigits.NumberFields.Galois.ActiveSourceModel
open LambertDigits.Arithmetic.Model.PaperParameter

abbrev activePrimes (P₀ : Set ℕ) (Y : ℝ) : Finset ℕ :=
  (meanPrimes Y).filter (fun p => p ∈ P₀)

def mean (P₀ : Set ℕ) (Y : ℝ) : ℝ :=
  ModelImport.mean (activePrimes P₀ Y)

theorem mean_nonneg (P₀ : Set ℕ) (Y : ℝ) : 0 ≤ mean P₀ Y :=
  ModelImport.mean_nonneg _

theorem active_primes_eq_window (P₀ : Set ℕ) (Y : ℝ) :
    activePrimes P₀ Y = LambertDigits.NumberFields.Galois.activeWindow P₀ (P Y : ℝ) (windowUpper Y) := by
  ext p
  simp only [activePrimes, meanPrimes, LambertDigits.NumberFields.Galois.activeWindow,
    Finset.mem_filter, Nat.cast_lt]

theorem mean_eq_window (P₀ : Set ℕ) (Y : ℝ) :
    mean P₀ Y = LambertDigits.NumberFields.Galois.activeWindowMass P₀ (P Y : ℝ) (windowUpper Y) := by
  unfold mean ModelImport.mean LambertDigits.NumberFields.Galois.activeWindowMass
  rw [active_primes_eq_window]
  simp only [one_div]

theorem mean_le_full (P₀ : Set ℕ) (Y : ℝ) : mean P₀ Y ≤ poissonMean Y := by
  unfold mean ModelImport.mean activePrimes poissonMean
  simp only [one_div]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro p hp hnot
  positivity

/-- Every active Mertens class has the expected scale, including κ₀=1/2. -/
theorem mean_distance {P₀ : Set ℕ} {κ : ℝ}
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ Y : ℝ in atTop,
      |mean P₀ Y - κ * lambda Y| ≤ A * nu Y := by
  obtain ⟨C, Y₀, hC, hY₀, hwindow⟩ := LambertDigits.NumberFields.Galois.activeMertens_window hM
  refine ⟨C + 20 * |κ|, by positivity, ?_⟩
  have hPtop : Tendsto (fun Y => (P Y : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P_tendsto
  filter_upwards [hPtop.eventually_ge_atTop Y₀, eventually_p_le_window_upper,
    eventually_log_log_N_bounds, eventually_log_log_P_bounds,
    lambda_tendsto.eventually_gt_atTop 0, nu_tendsto.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with Y hP horder hN hPlogs hlam hnu hY
  have hN1 : 1 < N Y := hY.trans_le (Y_le_N (by linarith))
  have hW := hwindow (P Y : ℝ) (windowUpper Y) hP horder
  rw [← mean_eq_window P₀ Y, log_log_window_upper hN1 hlam] at hW
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog : |Real.log (Real.log (N Y)) - 4 * nu Y -
      Real.log (Real.log (P Y : ℝ)) - lambda Y| ≤ 20 * nu Y := by
    apply abs_le.mpr
    constructor <;> linarith [hN.1, hN.2, hPlogs.1, hPlogs.2]
  calc
    _ = |(mean P₀ Y - κ * (Real.log (Real.log (N Y)) - 4 * nu Y -
          Real.log (Real.log (P Y : ℝ)))) +
        κ * (Real.log (Real.log (N Y)) - 4 * nu Y -
          Real.log (Real.log (P Y : ℝ)) - lambda Y)| := by congr 1; ring
    _ ≤ |mean P₀ Y - κ * (Real.log (Real.log (N Y)) - 4 * nu Y -
          Real.log (Real.log (P Y : ℝ)))| +
        |κ| * |Real.log (Real.log (N Y)) - 4 * nu Y -
          Real.log (Real.log (P Y : ℝ)) - lambda Y| := by
      simpa only [abs_mul] using abs_add_le
        (mean P₀ Y - κ * (Real.log (Real.log (N Y)) - 4 * nu Y -
          Real.log (Real.log (P Y : ℝ))))
        (κ * (Real.log (Real.log (N Y)) - 4 * nu Y -
          Real.log (Real.log (P Y : ℝ)) - lambda Y))
    _ ≤ C + |κ| * (20 * nu Y) := add_le_add hW (mul_le_mul_of_nonneg_left hlog (abs_nonneg κ))
    _ ≤ (C + 20 * |κ|) * nu Y := by nlinarith

theorem mean_div_lambda_tendsto {P₀ : Set ℕ} {κ : ℝ}
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ) :
    Tendsto (fun Y => mean P₀ Y / lambda Y) atTop (𝓝 κ) := by
  obtain ⟨A, hA, hbound⟩ := mean_distance hM
  have hzero : Tendsto (fun Y => A * (nu Y / lambda Y)) atTop (𝓝 0) := by
    simpa only [mul_zero] using nu_div_lambda_tendsto.const_mul A
  have hdom : ∀ᶠ Y : ℝ in atTop,
      |mean P₀ Y / lambda Y - κ| ≤ A * (nu Y / lambda Y) := by
    filter_upwards [hbound, lambda_tendsto.eventually_gt_atTop 0] with Y hY hlam
    have heq : mean P₀ Y / lambda Y - κ =
        (mean P₀ Y - κ * lambda Y) / lambda Y := by field_simp
    rw [heq, abs_div, abs_of_pos hlam]
    calc
      _ ≤ (A * nu Y) / lambda Y := div_le_div_of_nonneg_right hY hlam.le
      _ = _ := by ring
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using squeeze_zero'
    (Eventually.of_forall (fun Y => abs_nonneg (mean P₀ Y / lambda Y - κ))) hdom hzero

theorem mean_eventually_lower {P₀ : Set ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ) :
    ∀ᶠ Y : ℝ in atTop, (κ / 2) * lambda Y ≤ mean P₀ Y := by
  have hh := (mean_div_lambda_tendsto hM).eventually
    (le_mem_nhds (by linarith : κ / 2 < κ))
  filter_upwards [hh, lambda_tendsto.eventually_gt_atTop 0] with Y hY hlam
  exact (le_div_iff₀ hlam).mp hY

theorem mean_tendsto {P₀ : Set ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ) :
    Tendsto (mean P₀) atTop atTop := by
  apply tendsto_atTop_mono' atTop (mean_eventually_lower hκ hM)
  exact Tendsto.const_mul_atTop (by positivity : 0 < κ / 2) lambda_tendsto

theorem mean_atom_threshold {P₀ : Set ℕ} {κ : ℝ}
    (hκ : 0 < κ) (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P₀ κ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ k : ℕ, poissonMass (mean P₀ Y) k ≤ ε :=
  poisson_atom_threshold (mean P₀) (mean_tendsto hκ hM) ε hε

#print axioms mean_distance
#print axioms mean_div_lambda_tendsto
#print axioms mean_atom_threshold

end LambertDigits.NumberFields.Galois.ActiveSourceModel
