import LambertDigits.Resonance.ZeroBlocks.LambertCollection

/-!
# Zero density of the actual small-prime window

The finite splitting estimate and the established Mertens-II power-window
limit imply that the literal prime-counting density tends to zero.
There is no prime number theorem or prime-density hypothesis in this module.

This supplies the factor π(D)/D in the actual small-prime record budget.
Prime density is derived from the existing Mertens-II theorem;
it is not an additional analytic input.
-/

open Finset Filter
open scoped Topology Classical

namespace LambertDigits.Digits.Foundation.EntropyTransfer

open Resonant

/-- Split the actual prime count at an arbitrary integer cutoff. -/
theorem smallPrimeWindow_card_div_le_cutoff {T N : ℕ}
    (hN : 0 < N) (hTN : T ≤ N) :
    ((smallPrimeWindow N).card : ℝ) / N ≤
      (T : ℝ) / N + primeReciprocalSum T N := by
  have hunion : smallPrimeWindow N = smallPrimeWindow T ∪ middleWindow T N := by
    ext p
    simp only [mem_union, mem_smallPrimeWindow, middleWindow, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hp, hpN⟩
      by_cases hpT : p ≤ T
      · exact Or.inl ⟨hp, hpT⟩
      · exact Or.inr ⟨⟨by omega, hpN⟩, hp⟩
    · rintro (⟨hp, hpT⟩ | ⟨⟨_, hpN⟩, hp⟩)
      · exact ⟨hp, hpT.trans hTN⟩
      · exact ⟨hp, hpN⟩
  have hcard : (smallPrimeWindow N).card ≤ T + (middleWindow T N).card := by
    rw [hunion]
    exact (card_union_le _ _).trans (Nat.add_le_add_right (smallPrimeWindow_card_le T) _)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ ((T : ℝ) + (middleWindow T N).card) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard) hNr.le
    _ = (T : ℝ) / N + ∑ p ∈ middleWindow T N, (1 : ℝ) / N := by
      simp [div_eq_mul_inv, add_mul]
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro p hp
      have hp' := mem_filter.mp hp
      have hpN := (mem_Ioc.mp hp'.1).2
      exact one_div_le_one_div_of_le
        (by exact_mod_cast hp'.2.pos) (by exact_mod_cast hpN)

/-- The small prefix in the splitting argument has vanishing relative size. -/
theorem floor_rpow_div_nat_tendsto_zero {a : ℝ} (ha : a < 1) :
    Tendsto (fun N : ℕ => (⌊(N : ℝ) ^ a⌋₊ : ℝ) / N) atTop (𝓝 0) := by
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (a - 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_sub] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _ hpow
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Real.rpow_sub_one hNr.ne' a]
  exact div_le_div_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg (by positivity) _)) hNr.le

/-- The actual primes have density zero, proved here from Mertens-II. -/
theorem smallPrimeWindow_card_div_tendsto_zero :
    Tendsto (fun D : ℕ => ((smallPrimeWindow D).card : ℝ) / D) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    exact Eventually.of_forall (fun D => lt_of_lt_of_le hx (by positivity))
  · intro ε hε
    let a : ℝ := Real.exp (-ε / 4)
    have ha0 : 0 < a := Real.exp_pos _
    have ha1 : a < 1 := by
      dsimp [a]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have hlog : Real.log a = -ε / 4 := by simp [a]
    have hprefix := (floor_rpow_div_nat_tendsto_zero ha1).eventually
      (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))
    have hwindow := (primeReciprocalSum_power_window_tendsto ha0 ha1.le).eventually
      (gt_mem_nhds (show Real.log 1 - Real.log a < ε / 2 by rw [hlog]; simp; linarith))
    filter_upwards [hprefix, hwindow, eventually_ge_atTop 1] with N hP hW hN
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hcut : ⌊(N : ℝ) ^ a⌋₊ ≤ N := by
      have hh := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hNr ha1.le)
      simpa using hh
    have hW' : primeReciprocalSum ⌊(N : ℝ) ^ a⌋₊ N < ε / 2 := by
      simpa using hW
    have hbound := smallPrimeWindow_card_div_le_cutoff (by omega : 0 < N) hcut
    linarith

/-- Exact identification with the standard natural prime-counting function. -/
theorem smallPrimeWindow_card_eq_primeCounting (D : ℕ) :
    (smallPrimeWindow D).card = Nat.primeCounting D := by
  rw [smallPrimeWindow_eq_primesLE, Nat.primesLE_card_eq_primeCounting]

theorem primeCounting_div_tendsto_zero :
    Tendsto (fun D : ℕ => (Nat.primeCounting D : ℝ) / D) atTop (𝓝 0) := by
  simpa only [smallPrimeWindow_card_eq_primeCounting] using
    smallPrimeWindow_card_div_tendsto_zero

/-- This is the form used for an actual diverging arithmetic cutoff. -/
theorem smallPrimeWindow_card_div_tendsto_zero_comp {D : ℕ → ℕ}
    (hD : Tendsto D atTop atTop) :
    Tendsto (fun N => ((smallPrimeWindow (D N)).card : ℝ) / D N) atTop (𝓝 0) :=
  smallPrimeWindow_card_div_tendsto_zero.comp hD

end LambertDigits.Digits.Foundation.EntropyTransfer
