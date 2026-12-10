import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Subwindow.FarField

/-! # Uniform near and far costs on the paper's progression

Proposition supplies one absolute variance constant. The exact finite
sample has positive arguments and the required corner divisibilities. Thus
the near entropy and centered far-error bounds hold with one threshold before
the residue class and corner are chosen.
-/

open Finset Filter Real
open scoped Topology

namespace LambertDigits.Averages

/-- The common single-site variance budget in Proposition, reused in the
near and far bounds of Proposition.
-/
noncomputable def remainderVarianceBudget (Cvar M : ℝ) (D : ℕ) (u : ℝ) : ℝ :=
  Cvar * M ^ 2 * (1 + log u + log (log ((D : ℝ) + 3)))

/-- The variance budget is nonnegative under the paper's parameter assumptions.
-/
theorem remainderVarianceBudget_nonneg {Cvar M u : ℝ} {D : ℕ}
    (hC : 0 ≤ Cvar) (hD : 2 ≤ D) (hu : 10 ≤ u) :
    0 ≤ remainderVarianceBudget Cvar M D u := by
  have hlogu : 0 ≤ log u := log_nonneg (by linarith)
  have hlogD := log_log_nat_add_three_nonneg hD
  unfold remainderVarianceBudget
  positivity

/-- Every corner dilation divides the prescribed progression modulus (the relevant section).
-/
theorem SubwindowCorner.divisor_dvd_lcmUpto {D W ℓ : ℕ} (c : SubwindowCorner D W ℓ) :
    c.divisor ∣ Nat.lcmUpto D :=
  dvd_lcm (mem_Icc.mpr ⟨c.divisor_pos, c.divisor_le⟩)

/-- Every sample point has the exact divisibility needed by its corner root
(the relevant section).
-/
theorem progression_corner_dvd {N : ℝ} {D W ℓ : ℕ} (s : ℤ)
    (c : SubwindowCorner D W ℓ) {n : ℤ}
    (hn : n ∈ progressionSet N (Nat.lcmUpto D) s) :
    (c.divisor : ℤ) ∣ n + residueLift c.divisor s := by
  obtain ⟨k, _, rfl⟩ := mem_image.mp hn
  exact dvd_affine_add_residueLift c.divisor_dvd_lcmUpto s k

/-- The finite near and far estimates apply simultaneously to the exact paper
sample once its coordinate variance bound holds.
-/
theorem progression_near_far_costs {B D W ℓ k : ℕ} (hB : 2 ≤ B) (hℓ : 1 ≤ ℓ)
    {f : ℕ → ℤ} (hf : IsCompletelyAdditive f) {M N V : ℝ} (hM : 0 ≤ M)
    (hfM : PrimeBound f M) (hN : 2 * (Nat.lcmUpto D : ℝ) ≤ N) (hV : 0 ≤ V)
    (y : ℝ) (s : ℤ) (hnear : ((W + D * k : ℕ) : ℝ) ≤ sqrt N / 10)
    (hvar : ∀ r : ℤ, 1 ≤ r → (r : ℝ) ≤ sqrt N / 10 →
      (progressionSample N (Nat.lcmUpto D) s (Nat.lcmUpto_pos D) hN).variance
        (fun n => arithmeticRemainder f (Nat.lcmUpto D) y (n + r)) ≤ V) :
    let S := progressionSample N (Nat.lcmUpto D) s (Nat.lcmUpto_pos D) hN
    S.H (nearRemainder f (Nat.lcmUpto D) y (W + D * k)) ≤
        (W + D * k : ℕ) * (logb 2 (V + 1) / 2 + 6) ∧
      ∀ c : SubwindowCorner D W ℓ,
        S.mean (fun n => |cornerFarError S B f (Nat.lcmUpto D) y (W + D * k) c s n|) ≤
          sqrt V / (B : ℝ) ^ k + remoteTailBudget B W D M N := by
  let S := progressionSample N (Nat.lcmUpto D) s (Nat.lcmUpto_pos D) hN
  have hN0 : 0 ≤ N := le_trans (by positivity) hN
  have hbounds : ∀ n ∈ S.s, N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N := by
    intro n hn
    have h := (mem_progressionSet_iff (Nat.lcmUpto_pos D) s n).mp hn
    exact ⟨h.1, h.2.1⟩
  refine ⟨nearRemainder_entropy_le S f (Nat.lcmUpto D) y (W + D * k) hV ?_, ?_⟩
  · intro r hr hrM
    exact hvar r (by exact_mod_cast hr)
      ((by exact_mod_cast hrM : (r : ℝ) ≤ (W + D * k : ℕ)).trans hnear)
  · intro c
    apply mean_abs_cornerFarError_le_of_variance hB hℓ S hf hM hfM hN0
      (Nat.lcmUpto D) y c s k _ _ _ hvar
    · intro n hn
      exact_mod_cast (hN0.trans (hbounds n hn).1.le)
    · exact fun n hn => (hbounds n hn).2
    · exact fun n hn => progression_corner_dvd s c hn

/-- Proposition gives uniform near and far costs with one absolute constant
chosen before all arithmetic parameters. The cutoff threshold is before `s`
and the corner. The free horizon `W+Dk` permits the later choice `k=D`, hence
`H₀=D²=o(W)` for `W=D³`, with far cost `sqrt V/B^D+ε`.
-/
theorem exists_uniform_subwindow_remainder_costs :
    ∃ Cvar : ℝ, 1 ≤ Cvar ∧ ∀ (B D W ℓ k : ℕ), 2 ≤ B → 2 ≤ D → 1 ≤ ℓ →
      ∀ (f : ℕ → ℤ) (M : ℝ), IsCompletelyAdditive f → PrimeBound f M →
      ∀ (u : ℝ), 10 ≤ u → ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℝ, 2 * (Nat.lcmUpto D : ℝ) ≤ N₀ ∧
        ∀ (N : ℝ) (hN : 2 * (Nat.lcmUpto D : ℝ) ≤ N), N₀ ≤ N →
        ∀ s : ℤ, 0 ≤ s → s < (Nat.lcmUpto D : ℤ) →
        let S := progressionSample N (Nat.lcmUpto D) s (Nat.lcmUpto_pos D) hN
        let V := remainderVarianceBudget Cvar M D u
        S.H (nearRemainder f (Nat.lcmUpto D) (N ^ (1 / u)) (W + D * k)) ≤
            (W + D * k : ℕ) * (logb 2 (V + 1) / 2 + 6) ∧
          ∀ c : SubwindowCorner D W ℓ,
            S.mean (fun n => |cornerFarError S B f (Nat.lcmUpto D)
              (N ^ (1 / u)) (W + D * k) c s n|) ≤ sqrt V / (B : ℝ) ^ k + ε := by
  obtain ⟨Cvar, hCvar, hvar⟩ := proposition_3_1
  refine ⟨Cvar, hCvar, ?_⟩
  intro B D W ℓ k hB hD hℓ f M hf hfM u hu ε hε
  have hM : 0 ≤ M := (abs_nonneg (f 2 : ℝ)).trans (hfM 2 Nat.prime_two)
  obtain ⟨N₁, hN₁, hbound⟩ := hvar f M hf hfM D hD u hu
  have ht := (tendsto_remoteTailBudget hB W D hM).eventually (Iio_mem_nhds hε)
  have hh := tendsto_sqrt_atTop.eventually_ge_atTop (10 * ((W + D * k : ℕ) : ℝ))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (ht.and hh)
  refine ⟨max N₁ N₂, hN₁.trans (le_max_left _ _), ?_⟩
  intro N hN hcut s hs hsL
  have hremote := (hN₂ N ((le_max_right _ _).trans hcut)).1
  have hnear : ((W + D * k : ℕ) : ℝ) ≤ sqrt N / 10 := by
    have := (hN₂ N ((le_max_right _ _).trans hcut)).2
    linarith
  have hv : 0 ≤ remainderVarianceBudget Cvar M D u :=
    remainderVarianceBudget_nonneg (by linarith) hD hu
  have hcost := progression_near_far_costs hB hℓ hf hM hfM hN hv (N ^ (1 / u)) s hnear
    (fun r hr hrN => hbound N hN ((le_max_left _ _).trans hcut) s r hs hsL hr hrN)
  refine ⟨hcost.1, fun c => (hcost.2 c).trans ?_⟩
  exact add_le_add le_rfl hremote.le

end LambertDigits.Averages
