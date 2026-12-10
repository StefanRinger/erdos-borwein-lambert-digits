import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact octave density and periodic averaging

The density is counted over one complete period, including the zero residue.
The periodic summation lemmas are finite identities; no limiting density or
asymptotic error is used in the residue-class averaging.
-/

open Finset Real
open Classical

namespace LambertDigits.Averages

/-- Membership in the union of multiples of the divisors in one octave. -/
def octaveHit (D x : ℕ) : Prop :=
  ∃ d, D / 2 < d ∧ d ≤ D ∧ d ∣ x

/-- The exact fraction of residues in one lcm period that meet the octave. -/
noncomputable def octaveDensity (D : ℕ) : ℝ :=
  (((range (Nat.lcmUpto D)).filter
    fun x => ∃ d, D / 2 < d ∧ d ≤ D ∧ d ∣ x).card : ℝ) / Nat.lcmUpto D

/-- The octave as a subfamily of the original finite divisor index. -/
def octaveFamily (D : ℕ) : Finset (Fin D) :=
  univ.filter (fun d => D / 2 < d.val + 1)

/-- Membership in the finite octave family. -/
@[simp] theorem mem_octaveFamily {D : ℕ} (d : Fin D) :
    d ∈ octaveFamily D ↔ D / 2 < d.val + 1 := by
  simp [octaveFamily]

/-- Reindexing the octave family by its positive natural divisors. -/
theorem sum_octaveFamily {A : Type*} [AddCommMonoid A] (D : ℕ) (F : ℕ → A) :
    (∑ d ∈ octaveFamily D, F (d.val + 1)) = ∑ d ∈ Ioc (D / 2) D, F d := by
  refine sum_bij (fun d _ => d.val + 1) ?_ ?_ ?_ ?_
  · intro d hd
    exact mem_Ioc.mpr ⟨mem_octaveFamily d |>.mp hd, d.isLt⟩
  · intro d hd e he h
    exact Fin.ext (by omega)
  · intro d hd
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hd
    let e : Fin D := ⟨d - 1, by omega⟩
    refine ⟨e, ?_, ?_⟩
    · apply (mem_octaveFamily e).mpr
      dsimp [e]
      omega
    · dsimp [e]
      omega
  · intros
    rfl

/-- The octave contains exactly the upper half of the positive divisors. -/
theorem card_octaveFamily (D : ℕ) : (octaveFamily D).card = D - D / 2 := by
  simpa using sum_octaveFamily D (fun _ => (1 : ℕ))

/-- The exact density is nonnegative, including at the degenerate parameter zero. -/
theorem octaveDensity_nonneg (D : ℕ) : 0 ≤ octaveDensity D := by
  unfold octaveDensity
  positivity

/-- The exact density is at most one. -/
theorem octaveDensity_le_one (D : ℕ) : octaveDensity D ≤ 1 := by
  have hL : (0 : ℝ) < Nat.lcmUpto D := by exact_mod_cast Nat.lcmUpto_pos D
  rw [octaveDensity, div_le_one hL]
  exact_mod_cast (card_filter_le (range (Nat.lcmUpto D))
    (fun x => ∃ d, D / 2 < d ∧ d ≤ D ∧ d ∣ x)).trans_eq (card_range _)

/-- Every divisor in the octave divides the period. -/
theorem octave_divisor_dvd_period {D d : ℕ} (hd : D / 2 < d) (hdD : d ≤ D) :
    d ∣ Nat.lcmUpto D :=
  dvd_lcm (mem_Icc.mpr ⟨by omega, hdD⟩)

/-- The union of multiples is periodic with the prescribed lcm period. -/
theorem octaveHit_add_period_iff (D x : ℕ) :
    octaveHit D (x + Nat.lcmUpto D) ↔ octaveHit D x := by
  constructor
  · rintro ⟨d, hlo, hhi, hdiv⟩
    exact ⟨d, hlo, hhi,
      (Nat.dvd_add_iff_left (octave_divisor_dvd_period hlo hhi)).mpr hdiv⟩
  · rintro ⟨d, hlo, hhi, hdiv⟩
    exact ⟨d, hlo, hhi,
      (Nat.dvd_add_iff_left (octave_divisor_dvd_period hlo hhi)).mp hdiv⟩

/-- Repetition of a natural period, without an assumption that it is minimal. -/
theorem periodic_add_mul_nat {L : ℕ} (f : ℕ → ℝ)
    (hf : ∀ n, f (n + L) = f n) (n k : ℕ) : f (n + k * L) = f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    simpa only [Nat.succ_mul, ← Nat.add_assoc] using (hf (n + k * L)).trans ih

/-- Summing over a multiple of a period repeats the same finite sum. -/
theorem sum_range_mul_of_periodic {L : ℕ} (f : ℕ → ℝ)
    (hf : ∀ n, f (n + L) = f n) (k : ℕ) :
    (∑ x ∈ range (L * k), f x) = (k : ℝ) * ∑ x ∈ range L, f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have h : (∑ x ∈ range L, f (L * k + x)) = ∑ x ∈ range L, f x := by
      apply sum_congr rfl
      intro x _
      simpa only [Nat.mul_comm, Nat.add_comm] using periodic_add_mul_nat f hf x k
    rw [h, Nat.cast_succ]
    ring

/-- Enlarging a positive period does not change its exact finite mean. -/
theorem mean_range_eq_of_dvd_period {L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q)
    (hLQ : L ∣ Q) (f : ℕ → ℝ) (hf : ∀ n, f (n + L) = f n) :
    (∑ x ∈ range Q, f x) / Q = (∑ x ∈ range L, f x) / L := by
  obtain ⟨k, rfl⟩ := hLQ
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hk : k ≠ 0 := by intro h; simp [h] at hQ
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [sum_range_mul_of_periodic f hf, Nat.cast_mul]
  field_simp

/-- Translation preserves the sum over a complete natural period. -/
theorem sum_range_add_of_periodic {L : ℕ} (f : ℕ → ℝ)
    (hf : ∀ n, f (n + L) = f n) (r : ℕ) :
    (∑ s ∈ range L, f (s + r)) = ∑ s ∈ range L, f s := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h₁ := sum_range_succ (fun s => f (s + r)) L
    have h₂ := sum_range_succ' (fun s => f (s + r)) L
    have hper : f (L + r) = f r := by simpa only [Nat.add_comm] using hf r
    rw [hper] at h₁
    have h₂' : (∑ s ∈ range (L + 1), f (s + r)) =
        (∑ s ∈ range L, f (s + (r + 1))) + f r := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 r, Nat.zero_add] using h₂
    exact (add_right_cancel (h₂'.symm.trans h₁)).trans ih

/-- The density is the mean of its zero-one indicator over one period. -/
theorem octaveDensity_eq_indicator_mean (D : ℕ) :
    octaveDensity D =
      (∑ x ∈ range (Nat.lcmUpto D), if octaveHit D x then (1 : ℝ) else 0) /
        Nat.lcmUpto D := by
  rw [octaveDensity, ← sum_filter]
  simp only [octaveHit, sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- The same exact density is obtained over every positive multiple of the period. -/
theorem octaveDensity_eq_mean_of_period_dvd {D Q : ℕ} (hQ : 0 < Q)
    (hLQ : Nat.lcmUpto D ∣ Q) :
    ((∑ x ∈ range Q, if octaveHit D x then (1 : ℝ) else 0) / Q) = octaveDensity D := by
  rw [octaveDensity_eq_indicator_mean]
  apply mean_range_eq_of_dvd_period (Nat.lcmUpto_pos D) hQ hLQ
  intro n
  simp only [octaveHit_add_period_iff]

/-- A fixed shift meets exactly the same number of octave residues. -/
theorem sum_octaveHit_shift (D r : ℕ) :
    (∑ s ∈ range (Nat.lcmUpto D), if octaveHit D (s + r) then (1 : ℝ) else 0) =
      (Nat.lcmUpto D : ℝ) * octaveDensity D := by
  rw [sum_range_add_of_periodic (fun x => if octaveHit D x then (1 : ℝ) else 0)
    (fun n => by simp only [octaveHit_add_period_iff]) r,
    octaveDensity_eq_indicator_mean]
  exact (mul_div_cancel₀ _ (by exact_mod_cast (Nat.lcmUpto_pos D).ne')).symm

/-- Exact double counting of all positive offsets in a finite horizon. -/
theorem average_card_octave_offsets (D H : ℕ) :
    (∑ s ∈ range (Nat.lcmUpto D),
      (((range H).filter (fun r => octaveHit D (s + (r + 1)))).card : ℝ)) /
        Nat.lcmUpto D = (H : ℝ) * octaveDensity D := by
  have hcard (s : ℕ) :
      (((range H).filter (fun r => octaveHit D (s + (r + 1)))).card : ℝ) =
        ∑ r ∈ range H, if octaveHit D (s + (r + 1)) then (1 : ℝ) else 0 := by
    simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hcard]
  rw [sum_comm]
  simp_rw [sum_octaveHit_shift]
  simp only [sum_const, card_range, nsmul_eq_mul]
  have hL : (Nat.lcmUpto D : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcmUpto_pos D).ne'
  field_simp

end LambertDigits.Averages
