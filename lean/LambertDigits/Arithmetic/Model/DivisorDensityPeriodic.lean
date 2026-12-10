import LambertDigits.Arithmetic.Model.Exceptions
import LambertDigits.Arithmetic.Model.Positions

/-! # Periodic divisor density as natural density

The divisor range in Lemma is (D/2,D]. The residue-class fraction
already in use is identified with the density on positive integers
without an additional assumption. The prefix error is explicit.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Arithmetic.Model
set_option backward.isDefEq.respectTransparency false

/-- The prefix discrepancy of an arbitrary periodic test taking values in [0,1]. -/
theorem periodic_prefix_error {Q : ℕ} (hQ : 0 < Q) (f : ℕ → ℝ)
    (hp : ∀ n, f (n + Q) = f n) (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1)
    (N : ℕ) :
    |(∑ n ∈ Icc 1 N, f n) - (N : ℝ) * residueAverage Q f| ≤ Q := by
  let blocks := N / Q
  let r := N % Q
  let S := ∑ n ∈ range Q, f n
  let T := ∑ n ∈ range r, f (Q * blocks + n + 1)
  let g := fun n => f (n + 1)
  have hg : ∀ n, g (n + Q) = g n := by
    intro n
    simpa only [g, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp (n + 1)
  have hN : Q * blocks + r = N := Nat.div_add_mod N Q
  have hNr : (N : ℝ) = (Q : ℝ) * blocks + r := by exact_mod_cast hN.symm
  have hsplit : (∑ n ∈ Icc 1 N, f n) = (blocks : ℝ) * S + T := by
    rw [sum_Icc_one_eq_range_add_one]
    change (∑ n ∈ range N, g n) = _
    calc
      _ = ∑ n ∈ range (Q * blocks + r), g n := by rw [hN]
      _ = (∑ n ∈ range (Q * blocks), g n) + ∑ n ∈ range r, g (Q * blocks + n) :=
        sum_range_add g (Q * blocks) r
      _ = (blocks : ℝ) * S + T := by
        rw [sum_periodic_multiple Q g hg]
        have hs : (∑ n ∈ range Q, g n) = S := sum_periodic_block Q f hp 1
        rw [hs]
  have hT0 : 0 ≤ T := sum_nonneg (fun n _ => hf0 _)
  have hT1 : T ≤ (r : ℝ) := by
    calc
      T ≤ ∑ _n ∈ range r, (1 : ℝ) := sum_le_sum (fun n _ => hf1 _)
      _ = _ := by simp
  have hS0 : 0 ≤ S := sum_nonneg (fun n _ => hf0 _)
  have hS1 : S ≤ (Q : ℝ) := by
    calc
      S ≤ ∑ _n ∈ range Q, (1 : ℝ) := sum_le_sum (fun n _ => hf1 _)
      _ = _ := by simp
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hρ0 : 0 ≤ residueAverage Q f := div_nonneg hS0 hQr.le
  have hρ1 : residueAverage Q f ≤ 1 := (div_le_one hQr).mpr hS1
  have hρmul : (Q : ℝ) * residueAverage Q f = S := by
    unfold residueAverage
    field_simp
    rfl
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hr1 : (r : ℝ) ≤ Q := by exact_mod_cast (Nat.mod_lt N hQ).le
  have hR0 := mul_nonneg hr0 hρ0
  have hR1 := mul_le_mul_of_nonneg_left hρ1 hr0
  have heq : (∑ n ∈ Icc 1 N, f n) - (N : ℝ) * residueAverage Q f =
      T - (r : ℝ) * residueAverage Q f := by
    rw [hsplit, hNr, ← hρmul]
    ring
  rw [heq]
  apply abs_le.mpr
  constructor <;> nlinarith

/-- The literal divisor event from Lemma.
-/
def hasHalfDivisor (D n : ℕ) : Prop := ∃ d ∈ Ioc (D / 2) D, d ∣ n

def divisorPrefix (D N : ℕ) : Finset ℕ := (Icc 1 N).filter (hasHalfDivisor D)

def divisorPrefixProportion (D N : ℕ) : ℝ := (divisorPrefix D N).card / (N : ℝ)

theorem has_half_divisor_periodic (D n : ℕ) :
    hasHalfDivisor D (n + divisorModulus D) ↔ hasHalfDivisor D n := by
  have hdQ : ∀ d ∈ Ioc (D / 2) D, d ∣ divisorModulus D := by
    intro d hd
    exact dvd_divisor_modulus (mem_Icc.mpr
      ⟨by have := (mem_Ioc.mp hd).1; omega, (mem_Ioc.mp hd).2⟩)
  constructor
  · rintro ⟨d, hd, hdn⟩
    exact ⟨d, hd, (Nat.dvd_add_iff_left (hdQ d hd)).mpr hdn⟩
  · rintro ⟨d, hd, hdn⟩
    exact ⟨d, hd, dvd_add hdn (hdQ d hd)⟩

theorem divisor_density_eq_residue_average (D : ℕ) :
    divisorDensity D = residueAverage (divisorModulus D)
      (fun n => if hasHalfDivisor D n then (1 : ℝ) else 0) := by
  simp only [divisorDensity, residueAverage, hasHalfDivisor, card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  congr 1
  apply sum_congr rfl
  intro n hn
  by_cases h : ∃ d ∈ Ioc (D / 2) D, d ∣ n <;> simp only [h, if_true, if_false]

theorem divisor_prefix_card_eq_sum (D N : ℕ) :
    ((divisorPrefix D N).card : ℝ) =
      ∑ n ∈ Icc 1 N, if hasHalfDivisor D n then (1 : ℝ) else 0 := by
  simp only [divisorPrefix, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem divisor_density_nonneg (D : ℕ) : 0 ≤ divisorDensity D := by
  unfold divisorDensity
  positivity

theorem divisor_density_le_one (D : ℕ) : divisorDensity D ≤ 1 := by
  have hQ : (0 : ℝ) < divisorModulus D := by exact_mod_cast divisor_modulus_pos D
  apply (div_le_one hQ).mpr
  exact_mod_cast (card_filter_le (range (divisorModulus D))
    (fun s => ∃ d ∈ Ioc (D / 2) D, d ∣ s)).trans_eq (card_range _)

/-- The unnormalized prefix error; in particular, source 0 is not counted. -/
theorem divisor_prefix_card_error (D N : ℕ) :
    |((divisorPrefix D N).card : ℝ) - (N : ℝ) * divisorDensity D| ≤ divisorModulus D := by
  rw [divisor_prefix_card_eq_sum, divisor_density_eq_residue_average]
  apply periodic_prefix_error (divisor_modulus_pos D)
  · intro n
    have hh := has_half_divisor_periodic D n
    by_cases h : hasHalfDivisor D n
    · simp only [if_pos h, if_pos (hh.mpr h)]
    · simp only [if_neg h, if_neg (fun hn => h (hh.mp hn))]
  · intro n; split_ifs <;> norm_num
  · intro n; split_ifs <;> norm_num

/-- The explicit positive-prefix density discrepancy: the period divided by N. -/
theorem divisor_prefix_proportion_deviation (D : ℕ) {N : ℕ} (hN : 0 < N) :
    |divisorPrefixProportion D N - divisorDensity D| ≤ (divisorModulus D : ℝ) / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have heq : divisorPrefixProportion D N - divisorDensity D =
      (((divisorPrefix D N).card : ℝ) - (N : ℝ) * divisorDensity D) / N := by
    unfold divisorPrefixProportion
    field_simp
  rw [heq, abs_div, abs_of_pos hNr]
  exact div_le_div_of_nonneg_right (divisor_prefix_card_error D N) hNr.le

/-- The natural density exists and equals the residue-class fraction already in use. -/
theorem divisor_prefix_proportion_tendsto (D : ℕ) :
    Tendsto (divisorPrefixProportion D) atTop (𝓝 (divisorDensity D)) := by
  have hbound : Tendsto (fun N : ℕ => (divisorModulus D : ℝ) / N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
        (divisorModulus D : ℝ)
  have hdom : ∀ᶠ N : ℕ in atTop,
      |divisorPrefixProportion D N - divisorDensity D| ≤ (divisorModulus D : ℝ) / N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact divisor_prefix_proportion_deviation D hN
  have hh := squeeze_zero' (Eventually.of_forall (fun N => abs_nonneg
    (divisorPrefixProportion D N - divisorDensity D))) hdom hbound
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq] using hh

/-- A separately specified natural density value must agree with the period formulation. -/
theorem divisor_density_eq_of_prefix_tendsto (D : ℕ) {δ : ℝ}
    (hδ : Tendsto (divisorPrefixProportion D) atTop (𝓝 δ)) : divisorDensity D = δ :=
  tendsto_nhds_unique (divisor_prefix_proportion_tendsto D) hδ

#print axioms divisor_prefix_proportion_deviation
#print axioms divisor_prefix_proportion_tendsto

end LambertDigits.Arithmetic.Model
