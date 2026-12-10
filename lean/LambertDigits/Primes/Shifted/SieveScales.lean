import LambertDigits.Primes.Shifted.RealScales
import LambertDigits.Thin.SparseAsymptotics

/-! # The actual integer cutoffs in the shifted-prime sieve

The logarithmic cutoff is rounded down and the smooth-part threshold
is rounded up. Both choices obey the finite sieve hypotheses eventually.
-/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.Primes.Shifted

/-- `lem:shifted-omega`: the integer prime-sieving cutoff.
-/
def shiftedSieveCutoff (X : ℕ) : ℕ :=
  ⌊Real.exp (Real.log (X : ℝ) / (Real.log (Real.log (X : ℝ)))^2)⌋₊

/-- `lem:shifted-omega`: the integer smooth-part threshold.
-/
def shiftedSmoothCutoff (X : ℕ) : ℕ := ⌈Real.sqrt (X : ℝ)⌉₊

/-- `lem:shifted-omega`: all analytic scale conditions
hold simultaneously, with no dependence on the weight or factor count.
-/
theorem eventually_sieve_scale_conditions (A : ℝ) :
    ∀ᶠ X : ℕ in atTop,
      4 ≤ X ∧ 14 ≤ Real.log (Real.log (X : ℝ)) ∧
      2*(A+2) ≤ Real.log (Real.log (X : ℝ)) ∧
      176*(Real.log (Real.log (X : ℝ)))^2 ≤ Real.log (X : ℝ) ∧
      (Real.log (X : ℝ))^5 ≤ (X : ℝ)^((1 : ℝ)/4) := by
  have hx : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu := Real.tendsto_log_atTop.comp hx
  have hL := Real.tendsto_log_atTop.comp hu
  have hratio := ((LambertDigits.Thin.polylog_decay_tendsto_zero (by norm_num : (0 : ℝ) < 1) 2).comp hu).const_mul 176
  have hpower := (LambertDigits.Thin.polylog_decay_tendsto_zero (by norm_num : (0 : ℝ) < 1/4) 5).comp hx
  have hrsmall := hratio.eventually (gt_mem_nhds (by norm_num : 176*(0 : ℝ) < 1))
  have hpsmall := hpower.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [eventually_ge_atTop (4 : ℕ), hL.eventually_ge_atTop 14,
    hL.eventually_ge_atTop (2*(A+2)), hrsmall, hpsmall] with X hX hL14 hLA hr hp
  have hxr : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hu0 : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  refine ⟨hX, hL14, hLA, ?_, ?_⟩
  · have heq : 176*((Real.log (X : ℝ))^(-(1 : ℝ)) *
          (Real.log (Real.log (X : ℝ)))^2) =
        (176*(Real.log (Real.log (X : ℝ)))^2) / Real.log (X : ℝ) := by
      rw [Real.rpow_neg_one]
      ring
    change 176*((Real.log (X : ℝ))^(-(1 : ℝ)) *
      (Real.log (Real.log (X : ℝ)))^2) < 1 at hr
    rw [heq] at hr
    have h := (div_lt_iff₀ hu0).mp hr
    linarith
  · have heq : (X : ℝ)^(-(1 : ℝ)/4) * (Real.log (X : ℝ))^5 =
        (Real.log (X : ℝ))^5 / (X : ℝ)^((1 : ℝ)/4) := by
      rw [neg_div, Real.rpow_neg hxr.le]
      ring
    change (X : ℝ)^(-((1 : ℝ)/4)) * (Real.log (X : ℝ))^5 < 1 at hp
    rw [show -((1 : ℝ)/4) = -(1 : ℝ)/4 by ring, heq] at hp
    have h := (div_lt_iff₀ (Real.rpow_pos_of_pos hxr _)).mp hp
    linarith

/-- `lem:shifted-omega`: the chosen cutoffs satisfy the
finite sieve range, the square-root range, and both logarithmic bounds.
-/
theorem shifted_cutoffs_spec {X : ℕ} (hX : 4 ≤ X)
    (hL : 14 ≤ Real.log (Real.log (X : ℝ)))
    (hu : 176*(Real.log (Real.log (X : ℝ)))^2 ≤ Real.log (X : ℝ)) :
    64 ≤ shiftedSieveCutoff X ∧
      (shiftedSieveCutoff X : ℝ) ≤ (X : ℝ)^((1 : ℝ)/176) ∧
      1 ≤ shiftedSmoothCutoff X ∧ shiftedSmoothCutoff X ≤ X ∧
      Real.sqrt (X : ℝ) ≤ shiftedSmoothCutoff X ∧
      (shiftedSmoothCutoff X : ℝ) ≤ 2*Real.sqrt (X : ℝ) ∧
      Real.log (X : ℝ) / (2*(Real.log (Real.log (X : ℝ)))^2) ≤
        Real.log (shiftedSieveCutoff X : ℝ) ∧
      Real.log (shiftedSieveCutoff X : ℝ) ≤
        Real.log (X : ℝ) / (Real.log (Real.log (X : ℝ)))^2 := by
  let u := Real.log (X : ℝ)
  let L := Real.log u
  let v := u/L^2
  have hxr : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  have hu0 : 0 < u := Real.log_pos (by linarith)
  have hL0 : 0 < L := by dsimp [L, u]; linarith
  have hLsq : 0 < L^2 := sq_pos_of_pos hL0
  have hv : 176 ≤ v := (le_div_iff₀ hLsq).mpr hu
  have he : (64 : ℝ) ≤ Real.exp v := by
    have hexp := Real.add_one_le_exp v
    linarith
  have hT : 64 ≤ shiftedSieveCutoff X := Nat.le_floor he
  have hTr : (0 : ℝ) < shiftedSieveCutoff X := by exact_mod_cast (by omega : 0 < shiftedSieveCutoff X)
  have hvupper : v ≤ u/176 := by
    apply div_le_div_of_nonneg_left hu0.le (by norm_num)
    dsimp [L, u]
    nlinarith
  have hTupper : (shiftedSieveCutoff X : ℝ) ≤ (X : ℝ)^((1 : ℝ)/176) := by
    calc
      _ ≤ Real.exp v := Nat.floor_le (Real.exp_pos _).le
      _ ≤ Real.exp (u/176) := Real.exp_le_exp.mpr hvupper
      _ = _ := by rw [Real.rpow_def_of_pos hx0]; dsimp [u]; congr 1; ring
  have hr : 2 ≤ Real.sqrt (X : ℝ) := by
    have h := Real.sqrt_le_sqrt hxr
    rw [show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq_eq_abs]
      norm_num] at h
    exact h
  have hr0 : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
  have hrsq : (Real.sqrt (X : ℝ))^2 = (X : ℝ) := Real.sq_sqrt hx0.le
  have hB : 1 ≤ shiftedSmoothCutoff X := Nat.one_le_ceil_iff.mpr (by linarith)
  have hBX : shiftedSmoothCutoff X ≤ X := Nat.ceil_le.mpr (by nlinarith)
  have hBlow : Real.sqrt (X : ℝ) ≤ shiftedSmoothCutoff X := Nat.le_ceil _
  have hBupper : (shiftedSmoothCutoff X : ℝ) ≤ 2*Real.sqrt (X : ℝ) := by
    have h := Nat.ceil_lt_add_one hr0
    dsimp [shiftedSmoothCutoff]
    linarith
  have hloglow := (log_floor_lower (show (3 : ℝ) ≤ Real.exp v by linarith)).2
  rw [Real.log_exp] at hloglow
  have hlogup := Real.log_le_log hTr (Nat.floor_le (Real.exp_pos v).le)
  rw [Real.log_exp] at hlogup
  refine ⟨hT, hTupper, hB, hBX, hBlow, hBupper, ?_, hlogup⟩
  change u / (2*L^2) ≤ Real.log (⌊Real.exp v⌋₊ : ℝ)
  calc
    _ = v/2 := by dsimp [v]; ring
    _ ≤ _ := hloglow

end LambertDigits.Primes.Shifted

#print axioms LambertDigits.Primes.Shifted.eventually_sieve_scale_conditions
#print axioms LambertDigits.Primes.Shifted.shifted_cutoffs_spec
