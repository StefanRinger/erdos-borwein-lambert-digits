import LambertDigits.Divisors.FiniteConditionalMoment
import LambertDigits.Divisors.FieldFilterMean
import LambertDigits.Divisors.TraceBounds

/-! # Finite divisor moments on arithmetic progressions

`prop:badic` and the moment extension in its proof: the finite
period mean costs the shift index, independently of the progression
modulus. The upper divisor cutoff is removed only after this estimate.
-/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology
namespace LambertDigits.Divisors
set_option backward.isDefEq.respectTransparency false

def progressionMomentPeriod (Q H : ℕ) : ℕ := Q * (H+1).factorial

theorem progressionMomentPeriod_pos {Q : ℕ} (hQ : 0 < Q) (H : ℕ) :
    0 < progressionMomentPeriod Q H := Nat.mul_pos hQ (Nat.factorial_pos _)

theorem progressionMomentPeriod_dvd {Q H a : ℕ} (ha : 0 < a) (haH : a ≤ H) :
    a ∣ progressionMomentPeriod Q H :=
  dvd_mul_of_dvd_right (Nat.dvd_factorial ha (by omega)) Q

def progressionFiniteTail (c : ℕ → ℤ) (k H Q i n : ℕ) : ℝ :=
  residueTail c k H (progressionMomentPeriod Q H)
    ((Q : ZMod (progressionMomentPeriod Q H)) * (n : ZMod (progressionMomentPeriod Q H)) + i)

def progressionFiniteMoment (c : ℕ → ℤ) (α : ℝ) (k H Q i n : ℕ) : ℝ :=
  progressionFiniteTail c k H Q i n ^ α

def progressionFiniteMean (c : ℕ → ℤ) (α : ℝ) (k H Q i : ℕ) : ℝ :=
  (∑ n ∈ range (progressionMomentPeriod Q H), progressionFiniteMoment c α k H Q i n) /
    (progressionMomentPeriod Q H : ℝ)

theorem progressionFiniteMoment_periodic (c : ℕ → ℤ) (α : ℝ) (k H Q i : ℕ) :
    Function.Periodic (progressionFiniteMoment c α k H Q i) (progressionMomentPeriod Q H) := by
  intro n
  simp only [progressionFiniteMoment, progressionFiniteTail, Nat.cast_add,
    ZMod.natCast_self, add_zero]

theorem progressionFiniteMoment_nonneg (c : ℕ → ℤ) (α : ℝ) (k H Q i n : ℕ) :
    0 ≤ progressionFiniteMoment c α k H Q i n :=
  Real.rpow_nonneg (residueTail_nonneg _ _ _ _ _) _

theorem progressionFiniteMean_nonneg (c : ℕ → ℤ) (α : ℝ) (k H Q i : ℕ) :
    0 ≤ progressionFiniteMean c α k H Q i := by
  unfold progressionFiniteMean
  apply div_nonneg
  · exact sum_nonneg (fun z hz => progressionFiniteMoment_nonneg c α k H Q i z)
  · positivity

theorem progressionFiniteMean_eq_period (c : ℕ → ℤ) (α : ℝ) (k H : ℕ)
    {Q : ℕ} (hQ : 0 < Q) (i : ℕ) :
    progressionFiniteMean c α k H Q i =
      (∑ n ∈ range (progressionMomentPeriod Q H), progressionFiniteMoment c α k H Q i n) /
        (progressionMomentPeriod Q H : ℝ) := rfl

/-- The finite conditional valuation coupling removes the progression
modulus from the limiting moment bound. -/
theorem progressionFiniteMean_le (c : ℕ → ℤ) (α : ℝ) (k H : ℕ)
    {Q i : ℕ} (hQ : 0 < Q) (hi : 0 < i) (hα : 0 ≤ α)
    {t : ℕ → ℝ}
    (hmean : ∀ R N : ℕ, (∑ n ∈ Icc 1 N, (positiveDivisorTail c R n)^α) ≤ t R*N) :
    progressionFiniteMean c α k H Q i ≤ (i : ℝ)*t k := by
  let P := progressionMomentPeriod Q H
  letI : NeZero Q := ⟨hQ.ne'⟩
  letI : NeZero P := ⟨(progressionMomentPeriod_pos hQ H).ne'⟩
  have hQP : Q ∣ P := dvd_mul_right _ _
  let r : ZMod Q := (i : ZMod Q)
  have hg : Nat.gcd r.val Q ∣ i := by
    have h1 : Nat.gcd r.val Q ∣ i % Q := by
      simpa only [r, ZMod.val_natCast] using Nat.gcd_dvd_left r.val Q
    have h2 : Nat.gcd r.val Q ∣ Q*(i/Q) :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_right r.val Q) _
    have hh := dvd_add h1 h2
    simpa only [Nat.mod_add_div] using hh
  have hh := residueClass_tail_moment_le hQP hi r hg c k H α (t k) hα
    (fun a ha haH => progressionMomentPeriod_dvd ha haH) (hmean k)
  rw [← finiteMean_affine_residueClass hQP r (i : ZMod P) (by simp [r])] at hh
  have he := finiteMean_zmod_val_eq_sum_range P (progressionFiniteMoment c α k H Q i)
  have he' : LambertDigits.Thin.finiteMean univ (fun z : ZMod P =>
      (residueTail c k H P ((Q : ZMod P)*z+(i : ZMod P)))^α) =
      progressionFiniteMean c α k H Q i := by
    simpa only [progressionFiniteMean, progressionFiniteMoment, progressionFiniteTail,
      P, ZMod.natCast_zmod_val] using he
  rw [← he']
  simpa only [add_comm] using hh

/-- The finite residue tail has its literal natural-divisor formula. -/
theorem progressionFiniteTail_eq (c : ℕ → ℤ) (k H : ℕ) {Q : ℕ}
    (hQ : 0 < Q) (i n : ℕ) (hn : 0 < Q*n+i) :
    progressionFiniteTail c k H Q i n =
      ∑ a ∈ (Q*n+i).divisors, if k < a ∧ a ≤ H then |(c a : ℝ)| else 0 := by
  let P := progressionMomentPeriod Q H
  letI : NeZero P := ⟨(progressionMomentPeriod_pos hQ H).ne'⟩
  have he : progressionFiniteTail c k H Q i n =
      ∑ a ∈ Ioc k H, if a ∣ Q*n+i then |(c a : ℝ)| else 0 := by
    unfold progressionFiniteTail residueTail
    apply sum_congr rfl
    intro a ha
    have haperiod : a ∣ P := progressionMomentPeriod_dvd (by have := (mem_Ioc.mp ha).1; omega)
      (mem_Ioc.mp ha).2
    simp only [← Nat.cast_mul, ← Nat.cast_add, dvd_natCast_val_iff haperiod]
  have hs : (Ioc k H).filter (fun a => a ∣ Q*n+i) =
      (Q*n+i).divisors.filter (fun a => k < a ∧ a ≤ H) := by
    ext a
    have hn0 : Q*n+i ≠ 0 := hn.ne'
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
    tauto
  rw [he, ← sum_filter, hs, sum_filter]

theorem progressionFiniteTail_split (c : ℕ → ℤ) {k H Q : ℕ}
    (hkH : k ≤ H) (hQ : 0 < Q) (i n : ℕ) (hn : 0 < Q*n+i) :
    positiveDivisorTail c k (Q*n+i) =
      progressionFiniteTail c k H Q i n + positiveDivisorTail c H (Q*n+i) := by
  rw [progressionFiniteTail_eq c k H hQ i n hn]
  unfold positiveDivisorTail
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  by_cases hak : k < a
  · by_cases haH : a ≤ H
    · simp [hak,haH,show ¬H<a by omega]
    · simp [hak,haH,show H<a by omega]
  · have hHa : ¬H<a := by omega
    simp [hak,hHa]

/-- Fractional powers of the discarded divisor tail dominate the
entire cutoff error, with no coefficientwise loss. -/
theorem progressionFiniteMoment_error (c : ℕ → ℤ) {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) {k H Q : ℕ} (hkH : k ≤ H)
    (hQ : 0 < Q) (i n : ℕ) (hn : 0 < Q*n+i) :
    |(positiveDivisorTail c k (Q*n+i))^α - progressionFiniteMoment c α k H Q i n| ≤
      (positiveDivisorTail c H (Q*n+i))^α := by
  have hsplit := progressionFiniteTail_split c hkH hQ i n hn
  have hf : 0 ≤ progressionFiniteTail c k H Q i n := residueTail_nonneg _ _ _ _ _
  have ht := positiveDivisorTail_nonneg c H (Q*n+i)
  have hlo := Real.rpow_le_rpow hf (by linarith :
    progressionFiniteTail c k H Q i n ≤ positiveDivisorTail c k (Q*n+i)) hα
  unfold progressionFiniteMoment
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  rw [hsplit]
  have hh := Real.rpow_add_le_add_rpow hf ht hα hα1
  linarith

end LambertDigits.Divisors
#print axioms LambertDigits.Divisors.progressionMomentPeriod_pos
#print axioms LambertDigits.Divisors.progressionMomentPeriod_dvd
#print axioms LambertDigits.Divisors.progressionFiniteMoment_periodic
#print axioms LambertDigits.Divisors.progressionFiniteMoment_nonneg
#print axioms LambertDigits.Divisors.progressionFiniteMean_nonneg
#print axioms LambertDigits.Divisors.progressionFiniteMean_eq_period
#print axioms LambertDigits.Divisors.progressionFiniteMean_le
#print axioms LambertDigits.Divisors.progressionFiniteTail_eq
#print axioms LambertDigits.Divisors.progressionFiniteTail_split
#print axioms LambertDigits.Divisors.progressionFiniteMoment_error
