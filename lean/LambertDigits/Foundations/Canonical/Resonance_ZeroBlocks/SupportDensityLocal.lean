import LambertDigits.Foundations.Canonical.Resonance_ZeroBlocks.SupportDensityCRT
import LambertDigits.Resonance.ZeroBlocks.SupportEuler
import Mathlib.Data.Nat.Count
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Local geometric approximation of a capped support law

The capped residue law differs from the full geometric valuation law only
on valuations at least the cap exponent. Its error is therefore at most
`p⁻ᵉ`, including arbitrary signs and zeros in exceptional local factors.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Resonance.ZeroBlocks

/-- A local support indicator, with no sign or multiplicativity assumption. -/
def localSupportIndicator {a : ℕ} (d : MStarData a) (p v : ℕ) : ℝ :=
  if d.localFactor p v ≠ 0 then 1 else 0

theorem localSupportIndicator_nonneg {a : ℕ} (d : MStarData a) (p v : ℕ) :
    0 ≤ localSupportIndicator d p v := by
  unfold localSupportIndicator
  split_ifs <;> norm_num

theorem localSupportIndicator_le_one {a : ℕ} (d : MStarData a) (p v : ℕ) :
    localSupportIndicator d p v ≤ 1 := by
  unfold localSupportIndicator
  split_ifs <;> norm_num

theorem cappedValuation_le (p e n : ℕ) : cappedValuation p e n ≤ e - 1 := by
  have h := card_le_card (filter_subset (fun v => p ^ v ∣ n) (Icc 1 (e - 1)))
  simpa only [cappedValuation, Nat.card_Icc, Nat.add_sub_cancel] using h

theorem cappedValuation_ge_iff_dvd {p e n v : ℕ} (hp : Nat.Prime p)
    (hv : v ≤ e - 1) : v ≤ cappedValuation p e n ↔ p ^ v ∣ n := by
  by_cases hn : n = 0
  · subst n
    simp [cappedValuation_zero, hv]
  · rw [cappedValuation_eq_min hp hn, le_min_iff]
    exact ⟨fun h => (hp.pow_dvd_iff_le_factorization hn).mpr h.1,
      fun h => ⟨(hp.pow_dvd_iff_le_factorization hn).mp h, hv⟩⟩

/-- A capped observable telescopes into exact divisibility indicators. -/
theorem capped_observable_eq_indicators {p e : ℕ} (hp : Nat.Prime p)
    (f : ℕ → ℝ) (n : ℕ) :
    f (cappedValuation p e n) = f 0 +
      ∑ v ∈ range (e - 1), (f (v + 1) - f v) *
        (if p ^ (v + 1) ∣ n then (1 : ℝ) else 0) := by
  have hfilter : (range (e - 1)).filter (fun v => p ^ (v + 1) ∣ n) =
      range (cappedValuation p e n) := by
    ext v
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hve, hdiv⟩
      have hvc := (cappedValuation_ge_iff_dvd hp (by omega : v + 1 ≤ e - 1)).mpr hdiv
      omega
    · intro hvc
      have hve := cappedValuation_le p e n
      exact ⟨by omega,
        (cappedValuation_ge_iff_dvd hp (by omega : v + 1 ≤ e - 1)).mp (by omega)⟩
  have hsum : (∑ v ∈ range (e - 1), (f (v + 1) - f v) *
      (if p ^ (v + 1) ∣ n then (1 : ℝ) else 0)) =
      ∑ v ∈ range (cappedValuation p e n), (f (v + 1) - f v) := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, hfilter]
  rw [hsum]
  exact eq_sum_range_sub f (cappedValuation p e n)

private theorem support_range_dvd_card_of_dvd {Q k : ℕ}
    (hk : 0 < k) (hkQ : k ∣ Q) :
    ((range Q).filter (fun n => k ∣ n)).card = Q / k := by
  have h := Nat.count_modEq_card Q hk 0
  rw [Nat.count_eq_card_filter_range] at h
  simpa only [Nat.modEq_zero_iff_dvd, Nat.zero_mod, Nat.mod_eq_zero_of_dvd hkQ,
    lt_self_iff_false, ↓reduceIte, Nat.add_zero] using h

private theorem support_mean_divisibility {Q k : ℕ}
    (hQ : 0 < Q) (hk : 0 < k) (hkQ : k ∣ Q) :
    (∑ n ∈ range Q, if k ∣ n then (1 : ℝ) else 0) / Q = 1 / k := by
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one, support_range_dvd_card_of_dvd hk hkQ]
  rw [Nat.cast_div hkQ (by exact_mod_cast hk.ne')]
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

private theorem geometric_difference_identity (f : ℕ → ℝ) (q : ℝ) (m : ℕ) :
    f 0 + (∑ v ∈ range m, (f (v + 1) - f v) * q ^ (v + 1)) =
      (1 - q) * (∑ v ∈ range (m + 1), f v * q ^ v) + f m * q ^ (m + 1) := by
  induction m with
  | zero =>
    simp only [sum_range_zero, add_zero, zero_add, sum_range_one, pow_zero, mul_one, pow_one]
    ring
  | succ m ih =>
    have hleft := sum_range_succ (fun v => (f (v + 1) - f v) * q ^ (v + 1)) m
    have hright := sum_range_succ (fun v => f v * q ^ v) (m + 1)
    rw [hleft, ← add_assoc, ih, hright]
    simp only [pow_succ]
    ring

/-- The finite capped law is an initial geometric segment plus the remaining
mass assigned to its top capped valuation. -/
theorem capped_observable_mean {p e : ℕ} (hp : Nat.Prime p) (he : 0 < e)
    (f : ℕ → ℝ) :
    (∑ n ∈ range (p ^ e), f (cappedValuation p e n)) / (p ^ e : ℕ) =
      (1 - (p : ℝ)⁻¹) * (∑ v ∈ range e, f v * ((p : ℝ)⁻¹) ^ v) +
        f (e - 1) * ((p : ℝ)⁻¹) ^ e := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpow0 : ((p ^ e : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero e hp.ne_zero
  have hfirst : (∑ n ∈ range (p ^ e), f 0) / (p ^ e : ℕ) = f 0 := by
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
  have hstep : (∑ n ∈ range (p ^ e), f (cappedValuation p e n)) / (p ^ e : ℕ) =
      f 0 + ∑ v ∈ range (e - 1), (f (v + 1) - f v) * ((p : ℝ)⁻¹) ^ (v + 1) := by
    simp_rw [capped_observable_eq_indicators hp f]
    rw [sum_add_distrib, add_div, hfirst, sum_comm, sum_div]
    congr 1
    apply sum_congr rfl
    intro v hv
    rw [← mul_sum, mul_div_assoc]
    have hvle : v + 1 ≤ e := by have h := mem_range.mp hv; omega
    rw [support_mean_divisibility (pow_pos hp.pos e) (pow_pos hp.pos (v + 1))
      (pow_dvd_pow p hvle)]
    simp only [Nat.cast_pow, one_div, inv_pow]
  rw [hstep, geometric_difference_identity]
  simp only [Nat.sub_add_cancel he]

/-- Exact local finite support formula. -/
theorem truncatedLocalSupportFactor_formula {a p : ℕ} (d : MStarData a)
    (w : ℕ) (hp : Nat.Prime p) :
    truncatedLocalSupportFactor d w p =
      (1 - (p : ℝ)⁻¹) * (∑ v ∈ range (supportExponent w p),
        localSupportIndicator d p v * ((p : ℝ)⁻¹) ^ v) +
      localSupportIndicator d p (supportExponent w p - 1) *
        ((p : ℝ)⁻¹) ^ supportExponent w p := by
  rw [← capped_observable_mean hp (supportExponent_pos w p) (localSupportIndicator d p)]
  unfold truncatedLocalSupportFactor predicateResidueDensity
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    localSupportIndicator]

private theorem support_weight_summable {a p : ℕ} (d : MStarData a)
    (hp : Nat.Prime p) :
    Summable (fun v : ℕ => localSupportIndicator d p v * ((p : ℝ)⁻¹) ^ v) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq : ‖(p : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp0)]
    exact (inv_lt_one₀ hp0).mpr (by exact_mod_cast hp.one_lt)
  apply (summable_geometric_of_norm_lt_one hq).of_nonneg_of_le
  · intro v
    exact mul_nonneg (localSupportIndicator_nonneg d p v) (by positivity)
  · intro v
    exact mul_le_of_le_one_left (by positivity) (localSupportIndicator_le_one d p v)

/-- Error of the capped residue factor: only genuine valuations at least e
can disagree with its top valuation. -/
theorem truncatedLocalSupportFactor_error {a p : ℕ} (d : MStarData a)
    (w : ℕ) (hp : Nat.Prime p) :
    |truncatedLocalSupportFactor d w p - localSupportFactor d p| ≤
      ((p : ℝ)⁻¹) ^ supportExponent w p := by
  let q : ℝ := (p : ℝ)⁻¹
  let e : ℕ := supportExponent w p
  let f : ℕ → ℝ := fun v => localSupportIndicator d p v * q ^ v
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := (inv_lt_one₀ hp0).mpr (by exact_mod_cast hp.one_lt)
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hf : Summable f := support_weight_summable d hp
  have hsplit : (∑ v ∈ range e, f v) + (∑' v : ℕ, f (v + e)) = ∑' v : ℕ, f v :=
    hf.sum_add_tsum_nat_add e
  have hgeometric : Summable (fun v : ℕ => q ^ (v + e)) :=
    (summable_geometric_of_norm_lt_one hnorm).comp_injective
      (i := fun v : ℕ => v + e) (fun _ _ h => Nat.add_right_cancel h)
  have htail0 : 0 ≤ (1 - q) * (∑' v : ℕ, f (v + e)) := by
    apply mul_nonneg (sub_nonneg.mpr hq1.le)
    exact tsum_nonneg (fun v => mul_nonneg (localSupportIndicator_nonneg d p (v + e))
      (pow_nonneg hq0 _))
  have htail1 : (1 - q) * (∑' v : ℕ, f (v + e)) ≤ q ^ e := by
    have hh : (∑' v : ℕ, f (v + e)) ≤ ∑' v : ℕ, q ^ (v + e) :=
      (hf.comp_injective (i := fun v : ℕ => v + e)
        (fun _ _ h => Nat.add_right_cancel h)).tsum_le_tsum
        (fun v => mul_le_of_le_one_left (pow_nonneg hq0 _)
          (localSupportIndicator_le_one d p (v + e))) hgeometric
    calc
      _ ≤ (1 - q) * (∑' v : ℕ, q ^ (v + e)) :=
        mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hq1.le)
      _ = q ^ e := by
        simp_rw [pow_add]
        rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hnorm, ← mul_assoc,
          mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hq1)), one_mul]
  have htop0 : 0 ≤ localSupportIndicator d p (e - 1) * q ^ e :=
    mul_nonneg (localSupportIndicator_nonneg d p (e - 1)) (pow_nonneg hq0 _)
  have htop1 : localSupportIndicator d p (e - 1) * q ^ e ≤ q ^ e :=
    mul_le_of_le_one_left (pow_nonneg hq0 _) (localSupportIndicator_le_one d p (e - 1))
  have hlocal : localSupportFactor d p = (1 - q) * (∑' v : ℕ, f v) := by
    unfold localSupportFactor
    congr 1
    apply tsum_congr
    intro v
    simp only [f, q, localSupportIndicator, ite_mul, one_mul, zero_mul]
  rw [truncatedLocalSupportFactor_formula d w hp, hlocal, ← hsplit]
  change |(1 - q) * (∑ v ∈ range e, f v) +
      localSupportIndicator d p (e - 1) * q ^ e -
      (1 - q) * ((∑ v ∈ range e, f v) + (∑' v : ℕ, f (v + e)))| ≤ q ^ e
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem truncatedLocalSupportFactor_nonneg {a : ℕ} (d : MStarData a) (w p : ℕ) :
    0 ≤ truncatedLocalSupportFactor d w p := by
  unfold truncatedLocalSupportFactor predicateResidueDensity
  positivity

theorem truncatedLocalSupportFactor_le_one {a p : ℕ} (d : MStarData a)
    (w : ℕ) (hp : Nat.Prime p) : truncatedLocalSupportFactor d w p ≤ 1 := by
  have hp0 : (0 : ℝ) < (p ^ supportExponent w p : ℕ) := by
    exact_mod_cast pow_pos hp.pos (supportExponent w p)
  unfold truncatedLocalSupportFactor predicateResidueDensity
  apply (div_le_one hp0).mpr
  exact_mod_cast (card_filter_le (range (p ^ supportExponent w p))
    (fun n => d.localFactor p (cappedValuation p (supportExponent w p) n) ≠ 0)).trans_eq
      (card_range _)

#print axioms truncatedLocalSupportFactor_error

end LambertDigits.Resonance.ZeroBlocks
