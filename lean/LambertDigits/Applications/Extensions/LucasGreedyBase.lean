

import LambertDigits.Pisot.Parry.Digits

/-! # Quantitative gap and tail stability for actual terminating greedy expansions -/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry
open scoped Topology BigOperators

namespace LambertDigits.NumberFields.Galois

/-- A terminating orbit cannot be too close below a reference orbit which
stays at least `c` above zero. -/
theorem terminating_greedy_gap {β c : ℝ} (hβ : 1 < β) (hc : 0 < c)
    (n : ℕ) {x y : ℝ} (hyx : y < x)
    (hx : ∀ i : ℕ, c ≤ (betaMap β)^[i] x)
    (hy : (betaMap β)^[n] y = 0) :
    c / β ^ n ≤ x - y := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  induction n generalizing x y with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hy
    simpa only [pow_zero, div_one, hy, sub_zero, Function.iterate_zero, id_eq] using hx 0
  | succ n ih =>
    have hfloor : ⌊β * y⌋ ≤ ⌊β * x⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_left hyx.le hβ0.le)
    have hdiff : betaMap β x - betaMap β y =
        β * (x - y) - ((⌊β * x⌋ - ⌊β * y⌋ : ℤ) : ℝ) := by
      simp only [betaMap, Int.fract, Int.cast_sub]
      ring
    by_cases heq : ⌊β * y⌋ = ⌊β * x⌋
    · have hsame : betaMap β x - betaMap β y = β * (x - y) := by
        rw [heq, sub_self, Int.cast_zero, sub_zero] at hdiff
        exact hdiff
      have hxy : betaMap β y < betaMap β x := by
        have : 0 < β * (x - y) := mul_pos hβ0 (sub_pos.mpr hyx)
        linarith
      have hxr (i : ℕ) : c ≤ (betaMap β)^[i] (betaMap β x) := by
        simpa only [Function.iterate_succ_apply] using hx (i + 1)
      have hyr : (betaMap β)^[n] (betaMap β y) = 0 := by
        simpa only [Function.iterate_succ_apply] using hy
      have hi := (div_le_iff₀ (pow_pos hβ0 n)).mp (ih hxy hxr hyr)
      apply (div_le_iff₀ (pow_pos hβ0 (n + 1))).mpr
      calc
        c ≤ (betaMap β x - betaMap β y) * β ^ n := hi
        _ = (x - y) * β ^ (n + 1) := by rw [hsame, pow_succ]; ring
    · have hlt : ⌊β * y⌋ + 1 ≤ ⌊β * x⌋ := by omega
      have hcast : (1 : ℝ) ≤ ((⌊β * x⌋ - ⌊β * y⌋ : ℤ) : ℝ) := by
        exact_mod_cast (show (1 : ℤ) ≤ ⌊β * x⌋ - ⌊β * y⌋ by omega)
      have hnext : c ≤ betaMap β x := by simpa using hx 1
      have hylt : betaMap β y < 1 := Int.fract_lt_one _
      have hstep : c < β * (x - y) := by linarith
      have hp : (1 : ℝ) ≤ β ^ n := one_le_pow₀ hβ.le
      have hmul : β * (x - y) ≤ (β * (x - y)) * β ^ n := by
        exact le_mul_of_one_le_right (mul_nonneg hβ0.le (sub_nonneg.mpr hyx.le)) hp
      apply (div_le_iff₀ (pow_pos hβ0 (n + 1))).mpr
      calc
        c ≤ (β * (x - y)) * β ^ n := hstep.le.trans hmul
        _ = (x - y) * β ^ (n + 1) := by rw [pow_succ]; ring

/-- A small positive tail keeps the entire terminating prefix unchanged at
the level of actual beta-map remainders. -/
theorem terminating_greedy_tail {β c y δ : ℝ}
    (hβ : 1 < β) (hc : 0 < c)
    (hend : ∀ i : ℕ, c ≤ (betaMap β)^[i] 1)
    (hy : y ∈ Set.Ico (0 : ℝ) 1) (hδ0 : 0 ≤ δ)
    (n : ℕ) (hterm : (betaMap β)^[n] y = 0)
    (hδ : δ < c / β ^ n) :
    (betaMap β)^[n] (y + δ) = β ^ n * δ := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hscaled : β ^ n * δ < c := by
    have ht := (lt_div_iff₀ (pow_pos hβ0 n)).mp hδ
    simpa only [mul_comm] using ht
  have hall : ∀ i : ℕ, i ≤ n →
      (betaMap β)^[i] (y + δ) = (betaMap β)^[i] y + β ^ i * δ := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hii : i ≤ n := Nat.le_trans (Nat.le_succ i) hi
      have hnext0 := LambertDigits.Pisot.Parry.betaMap_iterate_mem_Ico β hy (i + 1)
      have hnextterm : (betaMap β)^[n - (i + 1)] ((betaMap β)^[i + 1] y) = 0 := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi]
        exact hterm
      have hgap := terminating_greedy_gap hβ hc (n - (i + 1))
        hnext0.2 hend hnextterm
      have hp : β ^ (i + 1) * β ^ (n - (i + 1)) = β ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hi]
      have htail : β ^ (i + 1) * δ < c / β ^ (n - (i + 1)) := by
        apply (lt_div_iff₀ (pow_pos hβ0 _)).mpr
        calc
          (β ^ (i + 1) * δ) * β ^ (n - (i + 1)) =
              (β ^ (i + 1) * β ^ (n - (i + 1))) * δ := by ring
          _ < c := by rw [hp]; exact hscaled
      have hsmall : (betaMap β)^[i + 1] y + β ^ (i + 1) * δ < 1 := by linarith
      have hpositive : 0 ≤ (betaMap β)^[i + 1] y + β ^ (i + 1) * δ :=
        add_nonneg hnext0.1 (mul_nonneg (pow_pos hβ0 _).le hδ0)
      rw [Function.iterate_succ_apply', ih hii]
      change Int.fract (β * ((betaMap β)^[i] y + β ^ i * δ)) = _
      have hdecomp : β * ((betaMap β)^[i] y + β ^ i * δ) =
          (⌊β * ((betaMap β)^[i] y)⌋ : ℝ) +
            ((betaMap β)^[i + 1] y + β ^ (i + 1) * δ) := by
        rw [Function.iterate_succ_apply']
        have hf := Int.floor_add_fract (β * ((betaMap β)^[i] y))
        change _ + Int.fract _ = _ at hf
        simp only [betaMap, pow_succ]
        nlinarith
      rw [hdecomp, Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨hpositive, hsmall⟩
  simpa only [hterm, zero_add] using hall n le_rfl

end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.terminating_greedy_gap
#print axioms LambertDigits.NumberFields.Galois.terminating_greedy_tail
