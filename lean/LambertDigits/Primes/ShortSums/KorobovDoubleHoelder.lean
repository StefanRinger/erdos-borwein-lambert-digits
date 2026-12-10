import LambertDigits.Primes.ShortSums.KorobovHoelder
import LambertDigits.Primes.ShortSums.KorobovPhases

/-! # The complete finite double-Hölder reduction

Both power stages precede any root extraction. The first mean value
appears exactly as fiber energy; the second frequency sum is majorized
only in a subsequent analytic step.
-/

noncomputable section
open Finset Complex
open scoped BigOperators

namespace LambertDigits.Primes.ShortSums

theorem korobov_double_hoelder {I J D : Type*}
    [Fintype I] [Fintype J] [Fintype D] [Nonempty I] [Nonempty J]
    (f : I → D → ℤ) (β : J → UnitAddTorus D)
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∃ ε : J → ℂ, (∀ j, ‖ε j‖ = 1) ∧
      ‖∑ j : J, ∑ i : I, UnitAddTorus.mFourier (f i) (β j)‖ ^ (2 * r * s) ≤
        (Fintype.card J : ℝ) ^ ((r - 1) * (2 * s)) *
        (Fintype.card I : ℝ) ^ (r * (2 * s - 2)) *
        (frequencyEnergy f r : ℝ) *
          ∑ c ∈ tupleFrequencies f r,
            ‖∑ j : J, ε j * UnitAddTorus.mFourier c (β j)‖ ^ (2 * s) := by
  classical
  obtain ⟨ε, hε, hrot⟩ := exists_korobov_rotation f β r
  refine ⟨ε, hε, ?_⟩
  let V : (D → ℤ) → ℂ := fun c => ∑ j : J, ε j * UnitAddTorus.mFourier c (β j)
  let W : ℂ := ∑ c ∈ tupleFrequencies f r, (tupleMultiplicity f r c : ℂ) * V c
  have hmass : (∑ c ∈ tupleFrequencies f r, (tupleMultiplicity f r c : ℝ)) =
      (Fintype.card I : ℝ) ^ r := by
    exact_mod_cast sum_tuple_frequency f r
  have henergy : (∑ c ∈ tupleFrequencies f r, (tupleMultiplicity f r c : ℝ) ^ 2) =
      (frequencyEnergy f r : ℝ) := by
    exact_mod_cast sum_tuple_frequency_sq f r
  have hmasspos : 0 < ∑ c ∈ tupleFrequencies f r, (tupleMultiplicity f r c : ℝ) := by
    rw [hmass]
    exact pow_pos (by exact_mod_cast Fintype.card_pos) _
  have hW : ‖W‖ = ∑ j : J, ‖∑ i : I, UnitAddTorus.mFourier (f i) (β j)‖ ^ r := by
    change ‖∑ c ∈ tupleFrequencies f r, (tupleMultiplicity f r c : ℂ) * V c‖ = _
    rw [← hrot, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)
  have hfirst := korobov_norm_sum_pow_le_card (univ : Finset J) univ_nonempty
    (fun j => ∑ i : I, UnitAddTorus.mFourier (f i) (β j)) (r - 1)
  rw [Nat.sub_add_cancel hr, card_univ, ← hW] at hfirst
  have hsecond := norm_weighted_sum_pow_le (tupleFrequencies f r)
    (fun c => (tupleMultiplicity f r c : ℝ)) V (fun _ _ => Nat.cast_nonneg _)
    hmasspos (s - 1)
  have htwos : 2 * (s - 1) = 2 * s - 2 := by omega
  rw [Nat.sub_add_cancel hs, htwos, hmass, henergy, ← pow_mul] at hsecond
  have hp := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hfirst (2 * s)
  calc
    _ = (‖∑ j : J, ∑ i : I, UnitAddTorus.mFourier (f i) (β j)‖ ^ r) ^ (2 * s) := by
      rw [← pow_mul]
      congr 1
      ring
    _ ≤ ((Fintype.card J : ℝ) ^ (r - 1) * ‖W‖) ^ (2 * s) := hp
    _ = (Fintype.card J : ℝ) ^ ((r - 1) * (2 * s)) * ‖W‖ ^ (2 * s) := by
      rw [mul_pow, ← pow_mul]
    _ ≤ (Fintype.card J : ℝ) ^ ((r - 1) * (2 * s)) *
        ((Fintype.card I : ℝ) ^ (r * (2 * s - 2)) *
          (frequencyEnergy f r : ℝ) * ∑ c ∈ tupleFrequencies f r, ‖V c‖ ^ (2 * s)) := by
      apply mul_le_mul_of_nonneg_left hsecond
      positivity
    _ = _ := by dsimp [V]; ring

#print axioms korobov_double_hoelder

end LambertDigits.Primes.ShortSums
