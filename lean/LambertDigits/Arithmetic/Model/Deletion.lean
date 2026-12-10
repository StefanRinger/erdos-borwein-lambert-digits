import LambertDigits.Arithmetic.Model.Moment
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Exact finite deletion estimates

The word multiplicity is the literal number of divisors in the chosen
dilation set.  All residue averages use a full common period.  This file
formalizes the finite second-moment and Markov steps in
`eq:arith-deletion` (Proposition B.37(iii)); no asymptotic estimate is an
unnamed premise.

The two elementary periodic-average lemmas are adapted from the supplied
`LambertDigits.Digits.Foundation.Resonant.SmallProfileMean`.
-/

noncomputable section
open Finset Real
open scoped BigOperators Classical

namespace LambertDigits.Arithmetic.Model

def wordMultiplicity (ds : Finset ℕ) (n : ℕ) : ℕ :=
  (ds.filter (fun d => d ∣ n)).card

def residueAverage (Q : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ s ∈ range Q, f s) / (Q : ℝ)

theorem range_dvd_card_of_dvd {Q d : ℕ} (hd : 0 < d) (hdQ : d ∣ Q) :
    ((range Q).filter (fun a => d ∣ a)).card = Q / d := by
  have h := Nat.count_modEq_card Q hd 0
  rw [Nat.count_eq_card_filter_range] at h
  simpa only [Nat.modEq_zero_iff_dvd, Nat.zero_mod, Nat.mod_eq_zero_of_dvd hdQ,
    lt_self_iff_false, ↓reduceIte, Nat.add_zero] using h

theorem sum_periodic_block (Q : ℕ) (f : ℕ → ℝ)
    (hperiod : ∀ n, f (n + Q) = f n) (t : ℕ) :
    (∑ s ∈ range Q, f (s + t)) = ∑ s ∈ range Q, f s := by
  induction t with
  | zero => simp
  | succ t ih =>
      have h0 := sum_range_succ (fun s => f (s + t)) Q
      have h1 := sum_range_succ' (fun s => f (s + t)) Q
      have he : (fun s => f ((s + 1) + t)) = fun s => f (s + (t + 1)) := by
        funext s
        congr 1
        omega
      rw [he] at h1
      have hp : f (Q + t) = f t := by simpa only [Nat.add_comm] using hperiod t
      simp only [Nat.zero_add, hp] at h0 h1
      linarith

theorem sum_periodic_multiple (R : ℕ) (f : ℕ → ℝ)
    (hperiod : ∀ n, f (n + R) = f n) (k : ℕ) :
    (∑ s ∈ range (R * k), f s) = (k : ℝ) * ∑ s ∈ range R, f s := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      have hs : (∑ s ∈ range R, f (R * k + s)) = ∑ s ∈ range R, f s := by
        simpa only [Nat.add_comm] using sum_periodic_block R f hperiod (R * k)
      rw [hs, Nat.cast_add, Nat.cast_one]
      ring

/-- A mean over any positive multiple of a period is the same mean. -/
theorem residueAverage_period_dvd {R Q : ℕ} (hR : 0 < R) (hQ : 0 < Q)
    (hRQ : R ∣ Q) (f : ℕ → ℝ) (hperiod : ∀ n, f (n + R) = f n) (t : ℕ) :
    residueAverage Q (fun s => f (s + t)) = residueAverage R f := by
  rcases hRQ with ⟨k, rfl⟩
  have hk : 0 < k := by
    by_contra hk
    have hk0 : k = 0 := by omega
    simp [hk0] at hQ
  have hp (n : ℕ) : f (n + R + t) = f (n + t) := by
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hperiod (n + t)
  unfold residueAverage
  rw [sum_periodic_multiple R (fun n => f (n + t)) hp,
    sum_periodic_block R f hperiod, Nat.cast_mul]
  have hRr : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

/-- Exact support density on the original class space, with every shift retained. -/
theorem residueAverage_divisor_support {D Q : ℕ} (hQ : 0 < Q)
    (hDQ : divisorModulus D ∣ Q) (t : ℕ) :
    residueAverage Q (fun s =>
      if ∃ d ∈ Ioc (D / 2) D, d ∣ s + t then (1 : ℝ) else 0) =
      divisorDensity D := by
  let f : ℕ → ℝ := fun s => if ∃ d ∈ Ioc (D / 2) D, d ∣ s then 1 else 0
  have hp (s : ℕ) : f (s + divisorModulus D) = f s := by
    have he : (∃ d ∈ Ioc (D / 2) D, d ∣ s + divisorModulus D) ↔
        ∃ d ∈ Ioc (D / 2) D, d ∣ s := by
      constructor
      · rintro ⟨d, hd, hdvd⟩
        have hdR : d ∣ divisorModulus D := dvd_divisor_modulus
          (mem_Icc.mpr ⟨by have := (mem_Ioc.mp hd).1; omega, (mem_Ioc.mp hd).2⟩)
        exact ⟨d, hd, (Nat.dvd_add_iff_left hdR).mpr hdvd⟩
      · rintro ⟨d, hd, hdvd⟩
        have hdR : d ∣ divisorModulus D := dvd_divisor_modulus
          (mem_Icc.mpr ⟨by have := (mem_Ioc.mp hd).1; omega, (mem_Ioc.mp hd).2⟩)
        exact ⟨d, hd, dvd_add hdvd hdR⟩
    dsimp only [f]
    by_cases hs : ∃ d ∈ Ioc (D / 2) D, d ∣ s
    · rw [if_pos (he.mpr hs), if_pos hs]
    · rw [if_neg (fun h => hs (he.mp h)), if_neg hs]
  have hf : (fun s => if ∃ d ∈ Ioc (D / 2) D, d ∣ s + t then (1 : ℝ) else 0) =
      (fun s => f (s + t)) := by
    funext s
    dsimp only [f]
    split_ifs <;> rfl
  rw [hf, residueAverage_period_dvd (divisor_modulus_pos D) hQ hDQ f hp t]
  simp only [residueAverage, divisorDensity, f, card_filter, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  congr 1
  apply sum_congr rfl
  intro s hs
  split_ifs <;> rfl

theorem fin_mean_divisor_support {D Q : ℕ} (hQ : 0 < Q)
    (hDQ : divisorModulus D ∣ Q) (t : ℕ) :
    (∑ s : Fin Q, (Q : ℝ)⁻¹ *
      if ∃ d ∈ Ioc (D / 2) D, d ∣ s.val + t then (1 : ℝ) else 0) =
      divisorDensity D := by
  rw [← mul_sum, Fin.sum_univ_eq_sum_range
    (fun s => if ∃ d ∈ Ioc (D / 2) D, d ∣ s + t then (1 : ℝ) else 0)]
  simpa only [residueAverage, div_eq_mul_inv, mul_comm] using
    residueAverage_divisor_support hQ hDQ t

theorem wordMultiplicity_periodic {Q : ℕ} {ds : Finset ℕ}
    (hQ : ∀ d ∈ ds, d ∣ Q) (n : ℕ) :
    wordMultiplicity ds (n + Q) = wordMultiplicity ds n := by
  unfold wordMultiplicity
  congr 1
  ext d
  simp only [mem_filter]
  constructor
  · rintro ⟨hd, hdvd⟩
    exact ⟨hd, (Nat.dvd_add_iff_left (hQ d hd)).mpr hdvd⟩
  · rintro ⟨hd, hdvd⟩
    exact ⟨hd, dvd_add hdvd (hQ d hd)⟩

theorem wordMultiplicity_eq_sum (ds : Finset ℕ) (n : ℕ) :
    (wordMultiplicity ds n : ℝ) = ∑ d ∈ ds, if d ∣ n then (1 : ℝ) else 0 := by
  simp only [wordMultiplicity, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

theorem sum_wordMultiplicity_sq (ds S : Finset ℕ) :
    (∑ n ∈ S, (wordMultiplicity ds n : ℝ) ^ 2) =
      ∑ d ∈ ds, ∑ e ∈ ds,
        (((S.filter (fun n => d ∣ n ∧ e ∣ n)).card : ℕ) : ℝ) := by
  simp_rw [wordMultiplicity_eq_sum, pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply sum_congr rfl
  intro n hn
  split_ifs <;> norm_num <;> tauto

/-- Exact joint divisibility on a full common period, including residue zero. -/
theorem residueAverage_wordMultiplicity_sq {Q : ℕ} (hQpos : 0 < Q)
    (ds : Finset ℕ) (hds : ∀ d ∈ ds, 0 < d ∧ d ∣ Q) (t : ℕ) :
    residueAverage Q (fun s => (wordMultiplicity ds (s + t) : ℝ) ^ 2) =
      ∑ d ∈ ds, ∑ e ∈ ds, (Nat.gcd d e : ℝ) / ((d : ℝ) * e) := by
  unfold residueAverage
  rw [sum_periodic_block Q (fun n => (wordMultiplicity ds n : ℝ) ^ 2)
    (fun n => by rw [wordMultiplicity_periodic (fun d hd => (hds d hd).2)]),
    sum_wordMultiplicity_sq, sum_div]
  apply sum_congr rfl
  intro d hd
  rw [sum_div]
  apply sum_congr rfl
  intro e he
  have hd0 := (hds d hd).1
  have he0 := (hds e he).1
  have hl0 : 0 < Nat.lcm d e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd0.ne' he0.ne')
  have hlQ : Nat.lcm d e ∣ Q := Nat.lcm_dvd (hds d hd).2 (hds e he).2
  have hset : (range Q).filter (fun n => d ∣ n ∧ e ∣ n) =
      (range Q).filter (fun n => Nat.lcm d e ∣ n) := by
    ext n
    simp only [mem_filter, Nat.lcm_dvd_iff]
  rw [hset, range_dvd_card_of_dvd hl0 hlQ,
    Nat.cast_div hlQ (by exact_mod_cast hl0.ne')]
  have hmul : (Nat.gcd d e : ℝ) * Nat.lcm d e = (d : ℝ) * e := by
    exact_mod_cast Nat.gcd_mul_lcm d e
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
  have hlr : (Nat.lcm d e : ℝ) ≠ 0 := by exact_mod_cast hl0.ne'
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  have her : (e : ℝ) ≠ 0 := by exact_mod_cast he0.ne'
  field_simp
  nlinarith

/-- Pointwise cost of deleting a high-multiplicity word. -/
theorem multiplicity_deletion_le {b m : ℝ} (hb : 0 ≤ b) (hm : 0 < m) :
    (if m < b then b else 0) ≤ b ^ 2 / m := by
  split_ifs with h
  · apply (le_div_iff₀ hm).mpr
    nlinarith
  · positivity

/-- Pointwise cost of deleting a word with excessive restricted `Ω`. -/
theorem omega_deletion_le {b z B : ℝ} {k : ℕ}
    (hb : 0 ≤ b) (hz : 1 < z) :
    (if B < (k : ℝ) then b else 0) ≤ z ^ (-B) * b * z ^ k := by
  have hz0 : 0 < z := lt_trans zero_lt_one hz
  have hp : 0 < z ^ (-B) := Real.rpow_pos_of_pos hz0 _
  split_ifs with h
  · have hpow : (1 : ℝ) ≤ z ^ ((k : ℝ) - B) :=
      Real.one_le_rpow hz.le (sub_nonneg.mpr h.le)
    have heq : z ^ (-B) * z ^ k = z ^ ((k : ℝ) - B) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hz0]
      congr 1
      ring
    nlinarith
  · positivity

theorem deletion_union_le {b z B m : ℝ} {k : ℕ}
    (hb : 0 ≤ b) (hm : 0 < m) (hz : 1 < z) :
    (if m < b ∨ B < (k : ℝ) then b else 0) ≤
      b ^ 2 / m + z ^ (-B) * b * z ^ k := by
  have h1 := multiplicity_deletion_le hb hm
  have h2 := omega_deletion_le (B := B) (k := k) hb hz
  by_cases h : m < b
  · simp only [h, true_or, ↓reduceIte] at *
    nlinarith [show 0 ≤ z ^ (-B) * b * z ^ k by positivity]
  · by_cases hk : B < (k : ℝ)
    · simp only [h, hk, false_or, ↓reduceIte] at *
      nlinarith [sq_nonneg b]
    · simp only [h, hk, false_or, ↓reduceIte]
      positivity

theorem weighted_deletion_sum_le {α : Type*} (S : Finset α)
    (weight b : α → ℝ) (k : α → ℕ) {m z B : ℝ}
    (hw : ∀ a ∈ S, 0 ≤ weight a) (hb : ∀ a ∈ S, 0 ≤ b a)
    (hm : 0 < m) (hz : 1 < z) :
    (∑ a ∈ S, weight a * if m < b a ∨ B < (k a : ℝ) then b a else 0) ≤
      (∑ a ∈ S, weight a * b a ^ 2) / m +
        z ^ (-B) * ∑ a ∈ S, weight a * b a * z ^ k a := by
  calc
    _ ≤ ∑ a ∈ S, weight a * (b a ^ 2 / m + z ^ (-B) * b a * z ^ k a) :=
      sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
        (deletion_union_le (hb a ha) hm hz) (hw a ha)
    _ = _ := by simp only [mul_add, sum_add_distrib, sum_div, mul_div_assoc,
      mul_sum]; congr 1; apply sum_congr rfl; intro a ha; ring

theorem gcd_le_sum_common_divisors {D d e : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    (Nat.gcd d e : ℝ) ≤
      ∑ h ∈ Icc 1 D, if h ∣ d ∧ h ∣ e then (h : ℝ) else 0 := by
  have hg0 : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd
  have hgd : Nat.gcd d e ≤ d := Nat.le_of_dvd hd (Nat.gcd_dvd_left d e)
  have hgmem : Nat.gcd d e ∈ Icc 1 D := mem_Icc.mpr ⟨hg0, hgd.trans hdD⟩
  have hh := single_le_sum
    (f := fun h => if h ∣ d ∧ h ∣ e then (h : ℝ) else 0)
    (fun h _ => by split_ifs <;> positivity) hgmem
  simpa only [Nat.gcd_dvd_left, Nat.gcd_dvd_right, and_self, ↓reduceIte] using hh

theorem common_divisor_double_sum (D h : ℕ) :
    (∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D,
      if h ∣ d ∧ h ∣ e then (h : ℝ) else 0) =
        (h : ℝ) * ((D / h : ℕ) : ℝ) ^ 2 := by
  have hc : ((Icc 1 D).filter (fun d => h ∣ d)).card = D / h := by
    have hs : Icc 1 D = Ioc 0 D := by
      ext d
      simp only [mem_Icc, mem_Ioc]
      omega
    rw [hs, Nat.Ioc_filter_dvd_card_eq_div]
  rw [← hc]
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    pow_two, sum_mul, mul_sum]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro e he
  by_cases hhd : h ∣ d <;> by_cases hhe : h ∣ e <;> simp [hhd, hhe]

theorem sum_gcd_prefix_le (D : ℕ) :
    (∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, (Nat.gcd d e : ℝ)) ≤
      (D : ℝ) ^ 2 * ∑ h ∈ Icc 1 D, (h : ℝ)⁻¹ := by
  calc
    _ ≤ ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, ∑ h ∈ Icc 1 D,
        if h ∣ d ∧ h ∣ e then (h : ℝ) else 0 := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro e he
      exact gcd_le_sum_common_divisors (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
    _ = ∑ h ∈ Icc 1 D, ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D,
        if h ∣ d ∧ h ∣ e then (h : ℝ) else 0 := by
      simp_rw [sum_comm (s := Icc 1 D) (t := Icc 1 D)
        (f := fun e h => if h ∣ _ ∧ h ∣ e then (h : ℝ) else 0)]
      rw [sum_comm]
    _ = ∑ h ∈ Icc 1 D, (h : ℝ) * ((D / h : ℕ) : ℝ) ^ 2 := by
      apply sum_congr rfl
      intro h hh
      exact common_divisor_double_sum D h
    _ ≤ ∑ h ∈ Icc 1 D, (D : ℝ) ^ 2 * (h : ℝ)⁻¹ := by
      apply sum_le_sum
      intro h hh
      have hh0 : (0 : ℝ) < h := by exact_mod_cast (mem_Icc.mp hh).1
      have hq : ((D / h : ℕ) : ℝ) ≤ (D : ℝ) / h := Nat.cast_div_le
      have hq0 : (0 : ℝ) ≤ ((D / h : ℕ) : ℝ) := Nat.cast_nonneg _
      have hq2 : (((D / h : ℕ) : ℝ)) ^ 2 ≤ ((D : ℝ) / h) ^ 2 := by
        nlinarith [sq_nonneg (((D : ℝ) / h) - ((D / h : ℕ) : ℝ))]
      calc
        _ ≤ (h : ℝ) * ((D : ℝ) / h) ^ 2 := mul_le_mul_of_nonneg_left hq2 hh0.le
        _ = _ := by field_simp
    _ = _ := by rw [mul_sum]

/-- The full interval `(D/2,D]` has second moment at most `4(1+log D)`.
This uniform finite estimate also bounds every restricted dilation subset. -/
theorem gcd_sum_half_interval_le {D : ℕ} (hD : 0 < D) (ds : Finset ℕ)
    (hds : ds ⊆ Ioc (D / 2) D) :
    (∑ d ∈ ds, ∑ e ∈ ds, (Nat.gcd d e : ℝ) / ((d : ℝ) * e)) ≤
      4 * (1 + Real.log D) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hsub : ds ⊆ Icc 1 D := by
    intro d hd
    have hh := mem_Ioc.mp (hds hd)
    exact mem_Icc.mpr ⟨by omega, hh.2⟩
  have hcoef : 0 ≤ 4 / (D : ℝ) ^ 2 := by positivity
  calc
    _ ≤ ∑ d ∈ ds, ∑ e ∈ ds, (4 / (D : ℝ) ^ 2) * Nat.gcd d e := by
      apply sum_le_sum
      intro d hd
      apply sum_le_sum
      intro e he
      have hdhalf : (D : ℝ) ≤ 2 * d := by
        have hh := (mem_Ioc.mp (hds hd)).1
        exact_mod_cast (show D ≤ 2 * d by omega)
      have hehalf : (D : ℝ) ≤ 2 * e := by
        have hh := (mem_Ioc.mp (hds he)).1
        exact_mod_cast (show D ≤ 2 * e by omega)
      have hp := mul_le_mul hdhalf hehalf hDr.le (by positivity : (0 : ℝ) ≤ 2 * d)
      have hden : (D : ℝ) ^ 2 / 4 ≤ (d : ℝ) * e := by nlinarith
      calc
        _ ≤ (Nat.gcd d e : ℝ) / ((D : ℝ) ^ 2 / 4) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden
        _ = _ := by field_simp
    _ = (4 / (D : ℝ) ^ 2) * ∑ d ∈ ds, ∑ e ∈ ds, (Nat.gcd d e : ℝ) := by
      simp only [mul_sum]
    _ ≤ (4 / (D : ℝ) ^ 2) *
        ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, (Nat.gcd d e : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hcoef
      calc
        _ ≤ ∑ d ∈ ds, ∑ e ∈ Icc 1 D, (Nat.gcd d e : ℝ) :=
          sum_le_sum fun d _ => sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
          (fun d _ _ => sum_nonneg fun e _ => Nat.cast_nonneg _)
    _ ≤ (4 / (D : ℝ) ^ 2) * ((D : ℝ) ^ 2 * ∑ h ∈ Icc 1 D, (h : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_gcd_prefix_le D) hcoef
    _ = 4 * ∑ h ∈ Icc 1 D, (h : ℝ)⁻¹ := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        harmonic_le_one_add_log D

theorem residueAverage_wordMultiplicity_sq_le {D Q : ℕ} (hD : 0 < D) (hQ : 0 < Q)
    (ds : Finset ℕ) (hds : ds ⊆ Ioc (D / 2) D) (hdiv : ∀ d ∈ ds, d ∣ Q)
    (t : ℕ) :
    residueAverage Q (fun s => (wordMultiplicity ds (s + t) : ℝ) ^ 2) ≤
      4 * (1 + Real.log D) := by
  rw [residueAverage_wordMultiplicity_sq hQ ds
    (fun d hd => ⟨by have := (mem_Ioc.mp (hds hd)).1; omega, hdiv d hd⟩)]
  exact gcd_sum_half_interval_le hD ds hds

#print axioms residueAverage_divisor_support
#print axioms residueAverage_wordMultiplicity_sq
#print axioms residueAverage_wordMultiplicity_sq_le
#print axioms weighted_deletion_sum_le

end LambertDigits.Arithmetic.Model
