import LambertDigits.Arithmetic.Model.Array
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Samples, atoms and positions

Paper: `eq:arith-atom`, `eq:arith-positions`; Lemma B.29 with the larger
modulus `Q` actually used. The statements hold for real `N`.
No sieve or prime model is used.
-/

namespace LambertDigits.Arithmetic.Model

open Finset
open scoped BigOperators Classical

noncomputable section

def sample (N : ℝ) : Finset ℕ := Ioc ⌊N⌋₊ ⌊2 * N⌋₊

def initialClass (N : ℝ) (Q s : ℕ) : Finset ℕ :=
  (sample N).filter fun n => Nat.ModEq Q n s

def classesMean (N : ℝ) (Q s : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ initialClass N Q s, f n) / (initialClass N Q s).card

/-- First select a uniform class, then sample uniformly within it. -/
def samplesMean (N : ℝ) (Q : ℕ) (f : ℕ → ℝ) : ℝ :=
  (1 / (Q : ℝ)) * ∑ s ∈ range Q, classesMean N Q s f

def pointMass (N : ℝ) (Q : ℕ) (n : ℕ) : ℝ :=
  if n ∈ sample N then 1 / ((Q : ℝ) * (initialClass N Q n).card) else 0

/-- The exact residue-class error on an arbitrary natural interval. -/
theorem class_interval_card_error {a b Q s : ℕ} (hQ : 0 < Q) (hab : a ≤ b) :
    |(((Ioc a b).filter fun n => Nat.ModEq Q n s).card : ℝ) -
      ((b : ℝ) - a) / Q| < 1 := by
  let u : ℚ := ((b : ℚ) - s) / Q
  let v : ℚ := ((a : ℚ) - s) / Q
  have hQq : (0 : ℚ) < Q := by exact_mod_cast hQ
  have hnv : v ≤ u := by
    apply div_le_div_of_nonneg_right _ hQq.le
    exact sub_le_sub_right (by exact_mod_cast hab) _
  have hfloor : ⌊v⌋ ≤ ⌊u⌋ := Int.floor_mono hnv
  have hcount : (((Ioc a b).filter fun n => Nat.ModEq Q n s).card : ℤ) =
      ⌊u⌋ - ⌊v⌋ := by
    have h := Nat.Ioc_filter_modEq_card a b hQ s
    change (((Ioc a b).filter fun n => Nat.ModEq Q n s).card : ℤ) =
      max (⌊u⌋ - ⌊v⌋) 0 at h
    rwa [max_eq_left (sub_nonneg.mpr hfloor)] at h
  have hc : (((Ioc a b).filter fun n => Nat.ModEq Q n s).card : ℚ) =
      (⌊u⌋ : ℚ) - (⌊v⌋ : ℚ) := by exact_mod_cast hcount
  have huv : u - v = ((b : ℚ) - a) / Q := by dsimp [u, v]; ring
  have hu0 := Int.floor_le u
  have hu1 := Int.lt_floor_add_one u
  have hv0 := Int.floor_le v
  have hv1 := Int.lt_floor_add_one v
  have hrat : |(((Ioc a b).filter fun n => Nat.ModEq Q n s).card : ℚ) -
      ((b : ℚ) - a) / Q| < 1 := by
    rw [hc, ← huv]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcast : ((|(((Ioc a b).filter fun n => Nat.ModEq Q n s).card : ℚ) -
      ((b : ℚ) - a) / Q| : ℚ) : ℝ) < (1 : ℚ) := Rat.cast_lt.mpr hrat
  simpa using hcast

theorem sample_card_error {N : ℝ} (hN : 0 ≤ N) :
    |((sample N).card : ℝ) - N| < 1 := by
  have hfloor : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_mono (by linarith)
  have hlo := Nat.floor_le hN
  have hhi := Nat.lt_floor_add_one N
  have h2lo := Nat.floor_le (by linarith : 0 ≤ 2 * N)
  have h2hi := Nat.lt_floor_add_one (2 * N)
  simp only [sample, Nat.card_Ioc, Nat.cast_sub hfloor]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Real output scales cost at most one additional rounding error. -/
theorem initial_class_card_error {N : ℝ} {Q s : ℕ} (hN : 0 ≤ N) (hQ : 0 < Q) :
    |(Q : ℝ) * (initialClass N Q s).card - N| < Q + 1 := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hfloor : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_mono (by linarith)
  have hclass := class_interval_card_error (s := s) hQ hfloor
  have hsize := sample_card_error hN
  change |((initialClass N Q s).card : ℝ) -
    ((⌊2 * N⌋₊ : ℝ) - ⌊N⌋₊) / Q| < 1 at hclass
  simp only [sample, Nat.card_Ioc, Nat.cast_sub hfloor] at hsize
  have hmul : (((⌊2 * N⌋₊ : ℝ) - ⌊N⌋₊) / Q) * Q =
      (⌊2 * N⌋₊ : ℝ) - ⌊N⌋₊ := div_mul_cancel₀ _ hQr.ne'
  rcases abs_lt.mp hclass with ⟨hclo, hchi⟩
  rcases abs_lt.mp hsize with ⟨hslo, hshi⟩
  have hclomul := mul_lt_mul_of_pos_right hclo hQr
  have hchimul := mul_lt_mul_of_pos_right hchi hQr
  apply abs_lt.mpr
  constructor <;> nlinarith

theorem initial_class_nonempty {N : ℝ} {Q s : ℕ}
    (hQ : 0 < Q) (hN : 2 * (Q : ℝ) ≤ N) :
    (initialClass N Q s).Nonempty := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hN0 : 0 ≤ N := by linarith
  have hlo := (abs_lt.mp (initial_class_card_error (s := s) hN0 hQ)).1
  have hQc : 0 < (Q : ℝ) * (initialClass N Q s).card := by linarith
  have hc : 0 < ((initialClass N Q s).card : ℝ) :=
    pos_of_mul_pos_right hQc hQr.le
  exact card_pos.mp (by exact_mod_cast hc)

theorem point_mass_nonneg (N : ℝ) (Q n : ℕ) : 0 ≤ pointMass N Q n := by
  unfold pointMass
  split_ifs <;> positivity

/-- The explicit atom bound `(1+O(Q/N))/N`, without asymptotic notation. -/
theorem point_mass_le {N : ℝ} {Q n : ℕ} (hQ : 0 < Q)
    (hN : 4 * (Q : ℝ) ≤ N) : pointMass N Q n ≤ (1 + 4 * Q / N) / N := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hNr : 0 < N := by linarith
  unfold pointMass
  split_ifs with hn
  · have hc : 0 < ((initialClass N Q n).card : ℝ) := by
      exact_mod_cast card_pos.mpr (initial_class_nonempty (s := n) hQ (by linarith))
    have hlo := (abs_lt.mp (initial_class_card_error (s := n) hNr.le hQ)).1
    have hden : 0 < (Q : ℝ) * (initialClass N Q n).card := mul_pos hQr hc
    apply (div_le_div_iff₀ hden hNr).mpr
    have hright : (1 + 4 * (Q : ℝ) / N) * ((Q : ℝ) * (initialClass N Q n).card) ≥ N := by
      have hmult : (4 * (Q : ℝ) / N) * N = 4 * Q := div_mul_cancel₀ _ hNr.ne'
      have hlow : N - 2 * Q ≤ (Q : ℝ) * (initialClass N Q n).card := by linarith
      have hrnonneg : 0 ≤ 4 * (Q : ℝ) / N := by positivity
      have hrate : 4 * (Q : ℝ) / N ≤ 1 := (div_le_one hNr).mpr hN
      have hm := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 1 + 4 * (Q : ℝ) / N)
      nlinarith [mul_nonneg hQr.le (sub_nonneg.mpr hrate)]
    simpa only [one_mul] using hright
  · positivity

/-- The literal natural ceiling map. -/
def coverIndex (d n : ℕ) : ℕ := ⌈(n : ℝ) / d⌉₊

theorem mul_cover_index_from_shift {d n offset : ℕ} (hd : 0 < d)
    (ho : offset < d) (hdiv : d ∣ n + offset) :
    d * coverIndex d n = n + offset := by
  let q := (n + offset) / d
  have hmul : d * q = n + offset := Nat.mul_div_cancel' hdiv
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hq : q = 0
  · have hn : n = 0 := by rw [hq, Nat.mul_zero] at hmul; omega
    have hoff : offset = 0 := by rw [hq, Nat.mul_zero] at hmul; omega
    simp [hn, hoff, coverIndex]
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have hmulR : (d : ℝ) * q = n + offset := by exact_mod_cast hmul
    have hoffR : (offset : ℝ) < d := by exact_mod_cast ho
    have hceil : coverIndex d n = q := by
      unfold coverIndex
      apply (Nat.ceil_eq_iff hq).mpr
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      constructor
      · rw [lt_div_iff₀ hdR]
        nlinarith
      · rw [div_le_iff₀ hdR]
        nlinarith [show (0 : ℝ) ≤ offset from Nat.cast_nonneg offset]
    rw [hceil, hmul]

theorem mul_cover_index_eq_remainder_shift {d n s : ℕ} (hd : 0 < d)
    (hn : Nat.ModEq d n s) :
    d * coverIndex d n = n + remainderShift d s :=
  mul_cover_index_from_shift hd (remainder_shift_lt hd s) (dvd_add_remainder_shift hd hn)

theorem fixed_shifts {d Q n s : ℕ} (hd : 0 < d) (hdQ : d ∣ Q)
    (hn : Nat.ModEq Q n s) (j : ℕ) :
    d * (coverIndex d n + j) = n + sourceShift d s j := by
  have h := mul_cover_index_eq_remainder_shift hd (Nat.ModEq.of_dvd hdQ hn)
  simp only [sourceShift, Nat.mul_add, h, Nat.add_assoc]

/-- Every ceiling fiber contains at most `d` natural numbers. -/
theorem card_cover_fiber_le (T : Finset ℕ) {d : ℕ} (hd : 0 < d) (m : ℕ) :
    (T.filter fun n => coverIndex d n = m).card ≤ d := by
  have hcard : (T.filter fun n => coverIndex d n = m).card ≤ (range d).card := by
    apply card_le_card_of_injOn (remainderShift d)
    · intro n hn
      exact mem_range.mpr (remainder_shift_lt hd n)
    · intro n hn n' hn' heq
      have h := mul_cover_index_eq_remainder_shift hd (Nat.ModEq.refl n : Nat.ModEq d n n)
      have h' := mul_cover_index_eq_remainder_shift hd (Nat.ModEq.refl n' : Nat.ModEq d n' n')
      rw [(mem_filter.mp hn).2] at h
      rw [(mem_filter.mp hn').2] at h'
      omega
  simpa using hcard

/-- The atom bound after the ceiling map, for arbitrary finite weights. -/
theorem cover_atom_le (T : Finset ℕ) {d : ℕ} (hd : 0 < d) (m : ℕ)
    (w : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a) (hw : ∀ n ∈ T, w n ≤ a) :
    (∑ n ∈ T.filter (fun n => coverIndex d n = m), w n) ≤ d * a := by
  calc
    _ ≤ ∑ _n ∈ T.filter (fun n => coverIndex d n = m), a :=
      sum_le_sum (fun n hn => hw n (mem_filter.mp hn).1)
    _ = ((T.filter fun n => coverIndex d n = m).card : ℝ) * a := by simp
    _ ≤ d * a := mul_le_mul_of_nonneg_right (by exact_mod_cast card_cover_fiber_le T hd m) ha

theorem point_mass_cover_atom_le {N : ℝ} {Q d : ℕ} (hQ : 0 < Q)
    (hN : 4 * (Q : ℝ) ≤ N) (hd : 0 < d) (m : ℕ) :
    (∑ n ∈ (sample N).filter (fun n => coverIndex d n = m), pointMass N Q n) ≤
      d * ((1 + 4 * Q / N) / N) := by
  have hNr : 0 < N := by
    have : (0 : ℝ) < Q := by exact_mod_cast hQ
    linarith
  exact cover_atom_le (sample N) hd m (pointMass N Q)
    (by positivity) (fun _ _ => point_mass_le hQ hN)

theorem sum_initial_classes (N : ℝ) {Q : ℕ} (hQ : 0 < Q) (f : ℕ → ℝ) :
    (∑ s ∈ range Q, ∑ n ∈ initialClass N Q s, f n) = ∑ n ∈ sample N, f n := by
  calc
    _ = ∑ s ∈ range Q, ∑ n ∈ (sample N).filter (fun n => n % Q = s), f n := by
      apply sum_congr rfl
      intro s hs
      congr 1
      ext n
      simp only [initialClass, mem_filter, Nat.ModEq,
        Nat.mod_eq_of_lt (mem_range.mp hs)]
    _ = _ := sum_fiberwise_of_maps_to
      (fun n _ => mem_range.mpr (Nat.mod_lt n hQ)) f

theorem card_mul_classes_mean (N : ℝ) (Q s : ℕ) (f : ℕ → ℝ) :
    ((initialClass N Q s).card : ℝ) * classesMean N Q s f =
      ∑ n ∈ initialClass N Q s, f n := by
  by_cases h : (initialClass N Q s).card = 0
  · have he := card_eq_zero.mp h
    simp [classesMean, he]
  · have hc : ((initialClass N Q s).card : ℝ) ≠ 0 := by exact_mod_cast h
    unfold classesMean
    exact mul_div_cancel₀ _ hc

theorem sum_eq_weighted_classes (N : ℝ) {Q : ℕ} (hQ : 0 < Q) (f : ℕ → ℝ) :
    (∑ n ∈ sample N, f n) / N =
      ∑ s ∈ range Q, (((initialClass N Q s).card : ℝ) / N) * classesMean N Q s f := by
  rw [← sum_initial_classes N hQ f, sum_div]
  apply sum_congr rfl
  intro s hs
  rw [← card_mul_classes_mean N Q s f]
  ring

theorem classes_mean_nonneg {N : ℝ} {Q s : ℕ} {f : ℕ → ℝ}
    (hf : ∀ n ∈ sample N, 0 ≤ f n) : 0 ≤ classesMean N Q s f := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg fun n hn => hf n (mem_filter.mp hn).1

theorem classes_mean_le_one {N : ℝ} {Q s : ℕ} {f : ℕ → ℝ}
    (hf : ∀ n ∈ sample N, f n ≤ 1) : classesMean N Q s f ≤ 1 := by
  by_cases h : (initialClass N Q s).card = 0
  · simp [classesMean, h]
  · have hc : (0 : ℝ) < (initialClass N Q s).card := by
      exact_mod_cast Nat.pos_of_ne_zero h
    apply (div_le_iff₀ hc).mpr
    calc
      _ ≤ ∑ _n ∈ initialClass N Q s, (1 : ℝ) :=
        sum_le_sum fun n hn => hf n (mem_filter.mp hn).1
      _ = _ := by simp

theorem classes_weight_error {N : ℝ} {Q s : ℕ} (hN : 0 < N) (hQ : 0 < Q) :
    |((initialClass N Q s).card : ℝ) / N - 1 / (Q : ℝ)| ≤ 2 / N := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hclass := (initial_class_card_error (s := s) hN.le hQ).le
  have heq : ((initialClass N Q s).card : ℝ) / N - 1 / (Q : ℝ) =
      ((Q : ℝ) * (initialClass N Q s).card - N) / (Q * N) := by field_simp
  rw [heq, abs_div, abs_of_pos (mul_pos hQr hN)]
  calc
    _ ≤ (2 * (Q : ℝ)) / (Q * N) :=
      div_le_div_of_nonneg_right (hclass.trans (by linarith)) (by positivity)
    _ = 2 / N := by field_simp

/-- Residue-class averaging has an explicit error even for real `N`. -/
theorem samples_mean_near_sum {N : ℝ} {Q : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    (f : ℕ → ℝ) (hf0 : ∀ n ∈ sample N, 0 ≤ f n)
    (hf1 : ∀ n ∈ sample N, f n ≤ 1) :
    |samplesMean N Q f - (∑ n ∈ sample N, f n) / N| ≤ 2 * Q / N := by
  rw [abs_sub_comm, sum_eq_weighted_classes N hQ]
  unfold samplesMean
  have heq : (∑ s ∈ range Q, (((initialClass N Q s).card : ℝ) / N) * classesMean N Q s f) -
      (1 / (Q : ℝ)) * (∑ s ∈ range Q, classesMean N Q s f) =
      ∑ s ∈ range Q, ((((initialClass N Q s).card : ℝ) / N) - 1 / (Q : ℝ)) *
        classesMean N Q s f := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro s hs
    ring
  rw [heq]
  calc
    _ ≤ ∑ s ∈ range Q,
        |((((initialClass N Q s).card : ℝ) / N) - 1 / (Q : ℝ)) * classesMean N Q s f| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ range Q, 2 / N := by
      apply sum_le_sum
      intro s hs
      rw [abs_mul, abs_of_nonneg (classes_mean_nonneg hf0)]
      exact (mul_le_mul (classes_weight_error hN hQ) (classes_mean_le_one hf1)
        (classes_mean_nonneg hf0) (by positivity)).trans (by simp)
    _ = 2 * Q / N := by simp; ring

theorem initial_class_eq_of_mod_eq {N : ℝ} {Q n s : ℕ} (hn : Nat.ModEq Q n s) :
    initialClass N Q n = initialClass N Q s := by
  unfold initialClass
  apply filter_congr
  intro m hm
  change n % Q = s % Q at hn
  change m % Q = n % Q ↔ m % Q = s % Q
  rw [hn]

/-- The explicit point masses agree with the two-stage sampling procedure. -/
theorem sum_point_mass_mul {N : ℝ} {Q : ℕ} (hQ : 0 < Q) (f : ℕ → ℝ) :
    (∑ n ∈ sample N, pointMass N Q n * f n) = samplesMean N Q f := by
  rw [← sum_initial_classes N hQ (fun n => pointMass N Q n * f n)]
  unfold samplesMean
  rw [mul_sum]
  apply sum_congr rfl
  intro s hs
  calc
    (∑ n ∈ initialClass N Q s, pointMass N Q n * f n) =
        ∑ n ∈ initialClass N Q s,
          (1 / ((Q : ℝ) * (initialClass N Q s).card)) * f n := by
      apply sum_congr rfl
      intro n hn
      rw [pointMass, if_pos (mem_filter.mp hn).1,
        initial_class_eq_of_mod_eq (mem_filter.mp hn).2]
    _ = (1 / (Q : ℝ)) * classesMean N Q s f := by
      rw [← mul_sum]
      simp only [classesMean, div_eq_mul_inv, mul_inv_rev]
      ring

theorem sum_point_mass {N : ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hN : 2 * (Q : ℝ) ≤ N) : (∑ n ∈ sample N, pointMass N Q n) = 1 := by
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hclass : ∀ s, classesMean N Q s (fun _ => 1) = 1 := by
    intro s
    have hc : ((initialClass N Q s).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr (initial_class_nonempty (s := s) hQ hN)).ne'
    simp [classesMean, hc]
  have h := sum_point_mass_mul (N := N) hQ (fun _ => 1)
  simpa [samplesMean, hclass, hQr] using h

def coverBlock (d : ℕ) (p : ℕ × Fin d) : ℕ := d * p.1 - p.2.val

theorem cover_block_positive {d m : ℕ} (_hd : 0 < d) (hm : 0 < m) (r : Fin d) :
    0 < coverBlock d (m,r) := by
  have hdm : d ≤ d*m := by simpa using Nat.mul_le_mul_left d hm
  have hr := r.isLt
  dsimp [coverBlock]
  omega

theorem cover_index_cover_block {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (r : Fin d) :
    coverIndex d (coverBlock d (m,r)) = m := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdm : d ≤ d*m := by simpa using Nat.mul_le_mul_left d hm
  have hrle : r.val ≤ d*m := (Nat.le_of_lt r.isLt).trans hdm
  have hrR : (r.val : ℝ) < d := by exact_mod_cast r.isLt
  unfold coverIndex coverBlock
  apply (Nat.ceil_eq_iff hm.ne').mpr
  rw [Nat.cast_sub hrle, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  constructor
  · rw [lt_div_iff₀ hdR]
    nlinarith
  · rw [div_le_iff₀ hdR]
    have hr0 : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _
    nlinarith

theorem cover_block_inj_on {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    Set.InjOn (coverBlock d) (↑((Ioc a b) ×ˢ (univ : Finset (Fin d))) : Set (ℕ × Fin d)) := by
  rintro ⟨m,r⟩ hm ⟨n,s⟩ hn h
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp (mem_product.mp hm).1).1
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp (mem_product.mp hn).1).1
  have hmn := congrArg (coverIndex d) h
  rw [cover_index_cover_block hd hm0, cover_index_cover_block hd hn0] at hmn
  subst n
  have hdm : d ≤ d*m := by simpa using Nat.mul_le_mul_left d hm0
  have hrs : r = s := by
    apply Fin.ext
    have hr := r.isLt
    have hs := s.isLt
    dsimp [coverBlock] at h
    omega
  subst s
  rfl

theorem image_cover_blocks {d : ℕ} (hd : 0 < d) (a b : ℕ) :
    (((Ioc a b) ×ˢ (univ : Finset (Fin d))).image (coverBlock d)) = Ioc (d*a) (d*b) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  ext n
  constructor
  · intro hn
    obtain ⟨⟨m,r⟩, hp, rfl⟩ := mem_image.mp hn
    have hm := mem_Ioc.mp (mem_product.mp hp).1
    have hr := r.isLt
    have hdam : d*a+d ≤ d*m := by
      simpa only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left d (Nat.succ_le_of_lt hm.1)
    have hdmb : d*m ≤ d*b := Nat.mul_le_mul_left d hm.2
    exact mem_Ioc.mpr ⟨by dsimp [coverBlock]; omega, by dsimp [coverBlock]; omega⟩
  · intro hn
    have hn' := mem_Ioc.mp hn
    let m := coverIndex d n
    have hm : a < m ∧ m ≤ b := by
      constructor
      · apply Nat.lt_ceil.mpr
        rw [lt_div_iff₀ hdR]
        exact_mod_cast (by simpa only [Nat.mul_comm] using hn'.1 : a*d < n)
      · apply Nat.ceil_le.mpr
        rw [div_le_iff₀ hdR]
        exact_mod_cast (by simpa only [Nat.mul_comm] using hn'.2 : n ≤ b*d)
    have hndm : n ≤ d*m := by
      have hc := Nat.le_ceil ((n : ℝ)/d)
      have hmul := (div_le_iff₀ hdR).mp hc
      dsimp [m, coverIndex]
      exact_mod_cast (by nlinarith : (n : ℝ) ≤ d * ⌈(n : ℝ)/d⌉₊)
    have hdmlt : d*m < n+d := by
      have hc := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) hdR.le)
      have hmul := mul_lt_mul_of_pos_right hc hdR
      have hcancel := div_mul_cancel₀ (n : ℝ) hdR.ne'
      have hr : (d : ℝ) * m < n+d := by
        dsimp [m, coverIndex]
        nlinarith
      exact_mod_cast hr
    let r : Fin d := ⟨d*m-n, by omega⟩
    apply mem_image.mpr
    refine ⟨(m,r), mem_product.mpr ⟨mem_Ioc.mpr hm, mem_univ _⟩, ?_⟩
    dsimp [coverBlock, r]
    omega

/-- Summing over complete fibers repeats each actual quotient exactly `d` times. -/
theorem sum_cover_blocks {d : ℕ} (hd : 0 < d) (a b : ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ Ioc (d*a) (d*b), F (coverIndex d n)) =
      d * ∑ m ∈ Ioc a b, F m := by
  rw [← image_cover_blocks hd, sum_image (cover_block_inj_on hd a b), sum_product]
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp hm).1
  simp only [cover_index_cover_block hd hm0, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem floor_dilation_boundary {X : ℝ} {d : ℕ} (hX : 0 ≤ X) (hd : 0 < d) :
    d * ⌊X / d⌋₊ ≤ ⌊X⌋₊ ∧ ⌊X⌋₊ - d * ⌊X / d⌋₊ ≤ d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hlo := Nat.floor_le (div_nonneg hX hdR.le)
  have hhi := Nat.lt_floor_add_one (X / d)
  have hcancel : X / d * d = X := div_mul_cancel₀ _ hdR.ne'
  have hlmul := mul_le_mul_of_nonneg_right hlo hdR.le
  have hhmul := mul_lt_mul_of_pos_right hhi hdR
  have hl : d * ⌊X / d⌋₊ ≤ ⌊X⌋₊ := by
    apply Nat.le_floor
    push_cast
    nlinarith
  have hupper : ⌊X⌋₊ < d * (⌊X / d⌋₊ + 1) := by
    have hf := Nat.floor_le hX
    have hr : (⌊X⌋₊ : ℝ) < (d : ℝ) * (⌊X / d⌋₊ + 1) := by nlinarith
    exact_mod_cast hr
  exact ⟨hl, by rw [Nat.mul_add, Nat.mul_one] at hupper; omega⟩

theorem abs_sum_ioc_boundary_le {a b A B d : ℕ}
    (haA : a ≤ A) (hbB : b ≤ B) (hab : a ≤ b) (hAB : A ≤ B)
    (hAd : A - a ≤ d) (hBd : B - b ≤ d)
    (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) :
    |(∑ n ∈ Ioc A B, f n) - ∑ n ∈ Ioc a b, f n| ≤ d := by
  have hlow0 : 0 ≤ ∑ n ∈ Ioc a A, f n := sum_nonneg (fun n _ => hf0 n)
  have hupp0 : 0 ≤ ∑ n ∈ Ioc b B, f n := sum_nonneg (fun n _ => hf0 n)
  have hlow1 : (∑ n ∈ Ioc a A, f n) ≤ d := by
    calc
      _ ≤ ∑ _n ∈ Ioc a A, (1 : ℝ) := sum_le_sum (fun n _ => hf1 n)
      _ = (A - a : ℕ) := by simp
      _ ≤ d := by exact_mod_cast hAd
  have hupp1 : (∑ n ∈ Ioc b B, f n) ≤ d := by
    calc
      _ ≤ ∑ _n ∈ Ioc b B, (1 : ℝ) := sum_le_sum (fun n _ => hf1 n)
      _ = (B - b : ℕ) := by simp
      _ ≤ d := by exact_mod_cast hBd
  have h1 := sum_Ioc_consecutive f (Nat.zero_le A) hAB
  have h2 := sum_Ioc_consecutive f (Nat.zero_le a) hab
  have h3 := sum_Ioc_consecutive f (Nat.zero_le a) haA
  have h4 := sum_Ioc_consecutive f (Nat.zero_le b) hbB
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Only the two incomplete ceiling fibers cause an error. -/
theorem abs_cover_sum_boundary_le {N : ℝ} {d : ℕ} (hN : 0 ≤ N) (hd : 0 < d)
    (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) :
    |(∑ n ∈ sample N, f (coverIndex d n)) -
      d * ∑ m ∈ sample (N / d), f m| ≤ d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hl := floor_dilation_boundary hN hd
  have hr := floor_dilation_boundary (by linarith : 0 ≤ 2 * N) hd
  have hrw : (2 * N) / (d : ℝ) = 2 * (N / d) := by ring
  rw [hrw] at hr
  have hsmall : ⌊N / d⌋₊ ≤ ⌊2 * (N / d)⌋₊ :=
    Nat.floor_mono (by have : 0 ≤ N / (d : ℝ) := div_nonneg hN hdR.le; linarith)
  have hlarge : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_mono (by linarith)
  have h := abs_sum_ioc_boundary_le hl.1 hr.1 (Nat.mul_le_mul_left d hsmall) hlarge
    hl.2 hr.2 (fun n => f (coverIndex d n)) (fun n => hf0 _) (fun n => hf1 _)
  rw [sum_cover_blocks hd] at h
  exact h

def positionsMean (N : ℝ) (d : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ m ∈ sample (N / d), f m) / (sample (N / d)).card

theorem card_mul_positions_mean (N : ℝ) (d : ℕ) (f : ℕ → ℝ) :
    ((sample (N / d)).card : ℝ) * positionsMean N d f =
      ∑ m ∈ sample (N / d), f m := by
  by_cases h : (sample (N / d)).card = 0
  · have he := card_eq_zero.mp h
    simp [positionsMean, he]
  · have hc : ((sample (N / d)).card : ℝ) ≠ 0 := by exact_mod_cast h
    unfold positionsMean
    exact mul_div_cancel₀ _ hc

theorem positions_mean_nonneg {N : ℝ} {d : ℕ} {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) : 0 ≤ positionsMean N d f := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg (fun n _ => hf n)

theorem positions_mean_le_one {N : ℝ} {d : ℕ} {f : ℕ → ℝ}
    (hf : ∀ n, f n ≤ 1) : positionsMean N d f ≤ 1 := by
  by_cases h : (sample (N / d)).card = 0
  · simp [positionsMean, h]
  · have hc : (0 : ℝ) < (sample (N / d)).card := by
      exact_mod_cast Nat.pos_of_ne_zero h
    apply (div_le_iff₀ hc).mpr
    calc
      _ ≤ ∑ _n ∈ sample (N / d), (1 : ℝ) := sum_le_sum (fun n _ => hf n)
      _ = _ := by simp

theorem positions_normalization_error {N : ℝ} {d : ℕ} (hN : 0 ≤ N) (hd : 0 < d) :
    |(d : ℝ) * (sample (N / d)).card - N| ≤ d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h := (sample_card_error (div_nonneg hN hdR.le)).le
  have heq : (d : ℝ) * (sample (N / d)).card - N =
      d * (((sample (N / d)).card : ℝ) - N / d) := by field_simp
  rw [heq, abs_mul, abs_of_pos hdR]
  simpa using mul_le_mul_of_nonneg_left h hdR.le

theorem cover_sum_near_positions_mean {N : ℝ} {d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) :
    |(∑ n ∈ sample N, f (coverIndex d n)) / N - positionsMean N d f| ≤
      2 * d / N := by
  have hboundary := abs_cover_sum_boundary_le hN.le hd f hf0 hf1
  have hnorm := positions_normalization_error hN.le hd
  have hm0 := positions_mean_nonneg (N := N) (d := d) hf0
  have hm1 := positions_mean_le_one (N := N) (d := d) hf1
  have heq : (∑ n ∈ sample N, f (coverIndex d n)) - N * positionsMean N d f =
      ((∑ n ∈ sample N, f (coverIndex d n)) - d * ∑ m ∈ sample (N / d), f m) +
      ((d : ℝ) * (sample (N / d)).card - N) * positionsMean N d f := by
    rw [← card_mul_positions_mean N d f]
    ring
  have hraw : |(∑ n ∈ sample N, f (coverIndex d n)) - N * positionsMean N d f| ≤
      2 * d := by
    rw [heq]
    apply le_trans (abs_add_le _ _) _
    have hterm : |((d : ℝ) * (sample (N / d)).card - N) * positionsMean N d f| ≤ d := by
      rw [abs_mul, abs_of_nonneg hm0]
      exact (mul_le_mul hnorm hm1 hm0 (Nat.cast_nonneg d)).trans (by simp)
    linarith
  have hdiv : (∑ n ∈ sample N, f (coverIndex d n)) / N - positionsMean N d f =
      ((∑ n ∈ sample N, f (coverIndex d n)) - N * positionsMean N d f) / N := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos hN]
  exact div_le_div_of_nonneg_right hraw hN.le

/-- Lemma / (3.36), in the equivalent form for every test `0≤f≤1`.
The proof even gives the stronger constant `2(Q+d)/N`.
-/
theorem positions_bound {N : ℝ} {Q d D : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    (hd : 0 < d) (hdD : d ≤ D) (f : ℕ → ℝ)
    (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) :
    |samplesMean N Q (fun n => f (coverIndex d n)) - positionsMean N d f| ≤
      4 * ((Q : ℝ) + D) / N := by
  have h1 := samples_mean_near_sum hN hQ (fun n => f (coverIndex d n))
    (fun n _ => hf0 _) (fun n _ => hf1 _)
  have h2 := cover_sum_near_positions_mean hN hd f hf0 hf1
  have htriangle := abs_sub_le
    (samplesMean N Q (fun n => f (coverIndex d n)))
    ((∑ n ∈ sample N, f (coverIndex d n)) / N) (positionsMean N d f)
  have hcast : (d : ℝ) ≤ D := by exact_mod_cast hdD
  have hbound : 2 * (Q : ℝ) / N + 2 * (d : ℝ) / N ≤ 4 * ((Q : ℝ) + D) / N := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hN.le
    nlinarith [show (0 : ℝ) ≤ Q from Nat.cast_nonneg Q,
      show (0 : ℝ) ≤ D from Nat.cast_nonneg D]
  exact htriangle.trans ((add_le_add h1 h2).trans hbound)

/-- Finite total variation follows from exactly the bounded tests established above. -/
theorem finite_tv_le_from_tests {α : Type*} (T : Finset α) (p q : α → ℝ) {ε : ℝ}
    (hp : ∑ a ∈ T, p a = 1) (hq : ∑ a ∈ T, q a = 1)
    (htest : ∀ f : α → ℝ, (∀ a, 0 ≤ f a) → (∀ a, f a ≤ 1) →
      |(∑ a ∈ T, p a * f a) - ∑ a ∈ T, q a * f a| ≤ ε) :
    (1 / 2 : ℝ) * (∑ a ∈ T, |p a - q a|) ≤ ε := by
  let f : α → ℝ := fun a => if q a ≤ p a then 1 else 0
  have hf0 : ∀ a, 0 ≤ f a := by intro a; dsimp [f]; split_ifs <;> norm_num
  have hf1 : ∀ a, f a ≤ 1 := by intro a; dsimp [f]; split_ifs <;> norm_num
  have hzero : (∑ a ∈ T, (p a - q a)) = 0 := by rw [sum_sub_distrib, hp, hq]; ring
  have hpoint : ∀ a, |p a - q a| = 2 * ((p a - q a) * f a) - (p a - q a) := by
    intro a
    dsimp [f]
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
      ring
  have hsum : (∑ a ∈ T, |p a - q a|) =
      2 * ((∑ a ∈ T, p a * f a) - ∑ a ∈ T, q a * f a) := by
    simp_rw [hpoint]
    rw [sum_sub_distrib, hzero, sub_zero, ← mul_sum]
    simp only [sub_mul, sum_sub_distrib]
  calc
    (1 / 2 : ℝ) * (∑ a ∈ T, |p a - q a|) =
        (∑ a ∈ T, p a * f a) - ∑ a ∈ T, q a * f a := by rw [hsum]; ring
    _ ≤ |(∑ a ∈ T, p a * f a) - ∑ a ∈ T, q a * f a| := le_abs_self _
    _ ≤ ε := htest f hf0 hf1

def positionsMass (N : ℝ) (Q d m : ℕ) : ℝ :=
  ∑ n ∈ (sample N).filter (fun n => coverIndex d n = m), pointMass N Q n

def uniformPositionsMass (N : ℝ) (d m : ℕ) : ℝ :=
  if m ∈ sample (N / d) then 1 / ((sample (N / d)).card : ℝ) else 0

def positionsSupport (N : ℝ) (d : ℕ) : Finset ℕ :=
  ((sample N).image (coverIndex d)) ∪ sample (N / d)

/-- The usual half L¹ distance on the common finite support. -/
def positionsTV (N : ℝ) (Q d : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ m ∈ positionsSupport N d,
    |positionsMass N Q d m - uniformPositionsMass N d m|

theorem sum_positions_mass_mul (N : ℝ) (Q d : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ positionsSupport N d, positionsMass N Q d m * f m) =
      ∑ n ∈ sample N, pointMass N Q n * f (coverIndex d n) := by
  calc
    _ = ∑ m ∈ positionsSupport N d,
        ∑ n ∈ (sample N).filter (fun n => coverIndex d n = m),
          pointMass N Q n * f (coverIndex d n) := by
      apply sum_congr rfl
      intro m hm
      rw [positionsMass, sum_mul]
      apply sum_congr rfl
      intro n hn
      rw [(mem_filter.mp hn).2]
    _ = _ := sum_fiberwise_of_maps_to
      (fun n hn => mem_union_left _ (mem_image.mpr ⟨n, hn, rfl⟩))
      (fun n => pointMass N Q n * f (coverIndex d n))

theorem sum_uniform_positions_mass_mul (N : ℝ) (d : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ positionsSupport N d, uniformPositionsMass N d m * f m) =
      positionsMean N d f := by
  calc
    _ = ∑ m ∈ sample (N / d), uniformPositionsMass N d m * f m := by
      symm
      exact sum_subset (subset_union_right)
        (fun m _ hm => by simp [uniformPositionsMass, hm])
    _ = ∑ m ∈ sample (N / d), f m / ((sample (N / d)).card : ℝ) := by
      apply sum_congr rfl
      intro m hm
      simp only [uniformPositionsMass, if_pos hm]
      ring
    _ = positionsMean N d f := by rw [← sum_div]; rfl

theorem positions_sample_nonempty {N : ℝ} {d : ℕ} (hd : 0 < d) (hN : (d : ℝ) ≤ N) :
    (sample (N / d)).Nonempty := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hscale : 1 ≤ N / d := (one_le_div hdR).mpr hN
  have h := (abs_lt.mp (sample_card_error (by linarith : 0 ≤ N / (d : ℝ)))).1
  have hc : 0 < ((sample (N / d)).card : ℝ) := by linarith
  exact card_pos.mp (by exact_mod_cast hc)

/-- The position bound in literal total variation; both laws are actual
probability laws at the stated explicit thresholds. -/
theorem positionsTV_le {N : ℝ} {Q d D : ℕ} (hQ : 0 < Q)
    (hNQ : 2 * (Q : ℝ) ≤ N) (hd : 0 < d) (hdN : (d : ℝ) ≤ N) (hdD : d ≤ D) :
    positionsTV N Q d ≤ 4 * ((Q : ℝ) + D) / N := by
  have hN : 0 < N := lt_of_lt_of_le (by exact_mod_cast hd) hdN
  apply finite_tv_le_from_tests
  · have h := sum_positions_mass_mul N Q d (fun _ => 1)
    simpa only [mul_one, sum_point_mass hQ hNQ] using h
  · have h := sum_uniform_positions_mass_mul N d (fun _ => 1)
    have hc : ((sample (N / d)).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr (positions_sample_nonempty hd hdN)).ne'
    simpa [positionsMean, hc] using h
  · intro f hf0 hf1
    rw [sum_positions_mass_mul, sum_uniform_positions_mass_mul, sum_point_mass_mul hQ]
    exact positions_bound hN hQ hd hdD f hf0 hf1

end
end LambertDigits.Arithmetic.Model
