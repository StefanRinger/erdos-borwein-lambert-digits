import LambertDigits.Profiles.Adaptive.AdaptiveRemainderAP
import LambertDigits.Profiles.Adaptive.PositiveSteepGeometry

/-! Selective finite AP prime-square argument, on the actual source and without conditioning. -/
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace LambertDigits.Profiles.Adaptive.Adaptive
open LambertDigits.Averages LambertDigits.Foundations.Entropy
/-- Paper: prop:positive (Proposition F.32), actual large-prime-square exception in every source AP.
-/
def largePrimeSquare (D t n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ D < p ∧ p ^ 2 ∣ n + t

/-- Paper: prop:positive (Proposition F.32), actual large-prime-square exception in every source AP.
-/
theorem largePrimeSquareFiniteBound {N : ℝ} {Q D : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hD : 0 < D)
    (hcop : ∀ p : ℕ, p.Prime → D < p → Nat.Coprime Q p)
    (s : Fin Q) (t V : ℕ)
    (hsize : ∀ n ∈ residueClassesSample N Q s, 1 ≤ n + t ∧ n + t ≤ V) :
    (naturalAPSample N Q s hQ hN).mean
      (fun n => if largePrimeSquare D t n then (1 : ℝ) else 0) ≤
        1 / (D : ℝ) + 2 * (Q : ℝ) * (Nat.sqrt V : ℝ) / N := by
  let S := naturalAPSample N Q s hQ hN
  let P : Finset ℕ := (Ioc D (Nat.sqrt V)).filter Nat.Prime
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNp : 0 < N := by linarith
  have hcover : ∀ n ∈ S.s,
      (if largePrimeSquare D t n then (1 : ℝ) else 0) ≤
        ∑ p ∈ P, if p ^ 2 ∣ n + t then (1 : ℝ) else 0 := by
    intro n hn
    by_cases hbad : largePrimeSquare D t n
    · rw [if_pos hbad]
      obtain ⟨p, hp, hpD, hpd⟩ := hbad
      have hnp := hsize n hn
      have hpV : p ^ 2 ≤ V := (Nat.le_of_dvd hnp.1 hpd).trans hnp.2
      have hpP : p ∈ P := mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨hpD, Nat.le_sqrt'.mpr hpV⟩, hp⟩
      have hsingle := single_le_sum
        (s := P) (f := fun p : ℕ => if p ^ 2 ∣ n + t then (1 : ℝ) else 0)
        (fun p _ => by split_ifs <;> norm_num) hpP
      simpa only [if_pos hpd] using hsingle
    · rw [if_neg hbad]
      exact sum_nonneg (fun p _ => by split_ifs <;> norm_num)
  have hsingle (p : ℕ) (hp : p ∈ P) :
      S.mean (fun n => if p ^ 2 ∣ n + t then (1 : ℝ) else 0) ≤
        1 / (p : ℝ) ^ 2 + 2 * (Q : ℝ) / N := by
    have hp' := mem_filter.mp hp
    simpa only [Nat.cast_pow] using progressionDivisorMeanLe
      hQ hN (pow_pos hp'.2.pos 2)
      ((hcop p hp'.2 (mem_Ioc.mp hp'.1).1).pow_right 2) s t
  have hsum : (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / (D : ℝ) := by
    calc
      _ ≤ ∑ p ∈ Ioc D (Nat.sqrt V), (1 : ℝ) / (p : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun p _ _ => by positivity)
      _ ≤ _ := LambertDigits.Arithmetic.Model.inverse_square_tail_le hD (Nat.sqrt V)
  have hcard : (P.card : ℝ) ≤ (Nat.sqrt V : ℝ) := by
    have hsub : P ⊆ Icc 1 (Nat.sqrt V) := by
      intro p hp
      have hp' := mem_Ioc.mp (mem_filter.mp hp).1
      exact mem_Icc.mpr ⟨by omega, hp'.2⟩
    have hnat : P.card ≤ Nat.sqrt V := by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
    exact_mod_cast hnat
  calc
    _ ≤ S.mean (fun n => ∑ p ∈ P, if p ^ 2 ∣ n + t then (1 : ℝ) else 0) :=
      S.mean_mono hcover
    _ = ∑ p ∈ P, S.mean (fun n => if p ^ 2 ∣ n + t then (1 : ℝ) else 0) :=
      S.mean_sum P _
    _ ≤ ∑ p ∈ P, (1 / (p : ℝ) ^ 2 + 2 * (Q : ℝ) / N) := sum_le_sum hsingle
    _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) +
        (P.card : ℝ) * (2 * (Q : ℝ) / N) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ 1 / (D : ℝ) + (Nat.sqrt V : ℝ) * (2 * (Q : ℝ) / N) :=
      add_le_add hsum (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = _ := by ring

/-- Paper: prop:positive (Proposition F.32), actual large-prime-square exception in every source AP.
-/
theorem largePrimeSquareAPBound {N : ℝ} {Q D : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) (hD : 0 < D)
    (hcop : ∀ p : ℕ, p.Prime → D < p → Nat.Coprime Q p)
    (s : Fin Q) (t : ℕ) (ht : (t : ℝ) ≤ N) :
    (naturalAPSample N Q s hQ hN).mean
      (fun n => if largePrimeSquare D t n then (1 : ℝ) else 0) ≤
        1 / (D : ℝ) + 4 * (Q : ℝ) / Real.sqrt N := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hNp : 0 < N := by linarith
  have hsize : ∀ n ∈ residueClassesSample N Q s,
      1 ≤ n + t ∧ n + t ≤ ⌊3 * N⌋₊ := by
    intro n hn
    have hn' := mem_Ioc.mp (mem_filter.mp hn).1
    have hnupper : (n : ℝ) ≤ 2 * N :=
      (show (n : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) by exact_mod_cast hn'.2).trans
        (Nat.floor_le (by positivity))
    refine ⟨by omega, Nat.le_floor ?_⟩
    push_cast
    linarith
  have hfinite := largePrimeSquareFiniteBound hQ hN hD hcop s t
    ⌊3 * N⌋₊ hsize
  have hsqrt : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hNp.le
  have hsqrtp : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNp
  have hcut : (Nat.sqrt ⌊3 * N⌋₊ : ℝ) ≤ 2 * Real.sqrt N := by
    have hsq : (Nat.sqrt ⌊3 * N⌋₊ : ℝ) ^ 2 ≤ 3 * N :=
      (show (Nat.sqrt ⌊3 * N⌋₊ : ℝ) ^ 2 ≤ (⌊3 * N⌋₊ : ℝ) by
        exact_mod_cast Nat.sqrt_le' ⌊3 * N⌋₊).trans (Nat.floor_le (by positivity))
    have hcut0 : (0 : ℝ) ≤ (Nat.sqrt ⌊3 * N⌋₊ : ℝ) := Nat.cast_nonneg _
    nlinarith [Real.sqrt_nonneg N]
  have herror : 2 * (Q : ℝ) * (Nat.sqrt ⌊3 * N⌋₊ : ℝ) / N ≤
      4 * (Q : ℝ) / Real.sqrt N := by
    calc
      _ ≤ 2 * (Q : ℝ) * (2 * Real.sqrt N) / N :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcut (by positivity)) hNp.le
      _ = _ := by
        field_simp [hNp.ne', hsqrtp.ne']
        nlinarith [congrArg (fun x : ℝ => 4 * (Q : ℝ) * x) hsqrt]
  exact hfinite.trans (add_le_add le_rfl herror)

end LambertDigits.Profiles.Adaptive.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.Adaptive.largePrimeSquareAPBound
