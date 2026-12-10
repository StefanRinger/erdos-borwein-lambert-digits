import LambertDigits.Pairs.EqualValues.Assumptions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite weighted kernel sum

Abel summation is established directly by a strengthened finite induction.
The normalization of the positive kernel is an exact telescoping identity.
Neither a statement about special scales nor an asymptotic limit is used.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Pairs.EqualValues

/-- Finite Abel summation from an upper bound on all prefix sums.
The sequence `a` itself need not be nonnegative. -/
theorem sum_range_mul_le_of_prefix_le (a q : ℕ → ℝ) (C : ℝ)
    (hq0 : ∀ n, 0 ≤ q n) (hq : Antitone q)
    (ha : ∀ N : ℕ, (∑ i ∈ range N, a i) ≤ C * (N : ℝ)) (N : ℕ) :
    (∑ i ∈ range N, a i * q i) ≤ C * ∑ i ∈ range N, q i := by
  have hstrong : ∀ M : ℕ,
      (∑ i ∈ range M, a i * q i) ≤
        C * (∑ i ∈ range M, q i) +
          ((∑ i ∈ range M, a i) - C * (M : ℝ)) * q M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
        have hdef : (∑ i ∈ range (M + 1), a i) - C * ((M + 1 : ℕ) : ℝ) ≤ 0 :=
          sub_nonpos.mpr (ha (M + 1))
        have hstep := mul_le_mul_of_nonpos_left (hq (Nat.le_succ M)) hdef
        calc
          (∑ i ∈ range (M + 1), a i * q i) =
              (∑ i ∈ range M, a i * q i) + a M * q M := sum_range_succ _ _
          _ ≤ (C * (∑ i ∈ range M, q i) +
              ((∑ i ∈ range M, a i) - C * (M : ℝ)) * q M) + a M * q M :=
            add_le_add ih le_rfl
          _ = C * (∑ i ∈ range (M + 1), q i) +
              ((∑ i ∈ range (M + 1), a i) - C * ((M + 1 : ℕ) : ℝ)) * q M := by
            simp only [sum_range_succ, Nat.cast_add, Nat.cast_one]
            ring
          _ ≤ C * (∑ i ∈ range (M + 1), q i) +
              ((∑ i ∈ range (M + 1), a i) - C * ((M + 1 : ℕ) : ℝ)) * q (M + 1) :=
            add_le_add le_rfl hstep
  have hlast : ((∑ i ∈ range N, a i) - C * (N : ℝ)) * q N ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha N)) (hq0 N)
  exact (hstrong N).trans (add_le_of_nonpos_right hlast)

/-- Conversion between the two usual indexings of a positive
natural-number prefix. -/
theorem sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Icc 1 N, f k) = ∑ i ∈ range N, f (i + 1) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm]

/-- The Abel estimate over exactly the positive gaps. -/
theorem sum_Icc_mul_le_of_prefix_le (a q : ℕ → ℝ) (C : ℝ)
    (hq0 : ∀ n, 0 ≤ q n) (hq : Antitone q)
    (ha : ∀ N : ℕ, (∑ i ∈ Icc 1 N, a i) ≤ C * (N : ℝ)) (N : ℕ) :
    (∑ i ∈ Icc 1 N, a i * q i) ≤ C * ∑ i ∈ Icc 1 N, q i := by
  rw [sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range]
  apply sum_range_mul_le_of_prefix_le (fun i => a (i + 1)) (fun i => q (i + 1)) C
  · intro i
    exact hq0 (i + 1)
  · intro i j hij
    exact hq (Nat.add_le_add_right hij 1)
  · intro M
    simpa only [sum_Icc_one_eq_sum_range] using ha M

theorem collisionKernel_nonneg {R : ℝ} (hR : 0 < R) (k : ℕ) :
    0 ≤ collisionKernel R k := by
  unfold collisionKernel
  positivity

theorem collisionKernel_antitone {R : ℝ} (hR : 0 < R) :
    Antitone (collisionKernel R) := by
  intro i j hij
  have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  unfold collisionKernel
  apply div_le_div_of_nonneg_left hR.le
  · positivity
  · apply mul_le_mul <;> first | positivity | linarith

/-- Pointwise telescoping form, valid even at gap zero. -/
theorem collisionKernel_eq_sub {R : ℝ} (hR : 0 < R) (k : ℕ) :
    collisionKernel R k = R / (R + (k : ℝ)) - R / (R + (k : ℝ) + 1) := by
  have h₁ : 0 < R + (k : ℝ) := by positivity
  have h₂ : 0 < R + (k : ℝ) + 1 := by positivity
  unfold collisionKernel
  field_simp [h₁.ne', h₂.ne']
  ring

/-- Exact finite normalization; no infinite-series value is imported. -/
theorem sum_collisionKernel {R : ℝ} (hR : 0 < R) (K : ℕ) :
    (∑ k ∈ Icc 1 K, collisionKernel R k) =
      R / (R + 1) - R / (R + (K : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ K + 1), ih, collisionKernel_eq_sub hR]
      have hcast : R + ((K + 1 : ℕ) : ℝ) = R + (K : ℝ) + 1 := by
        push_cast
        ring
      rw [hcast]
      ring

theorem sum_collisionKernel_le_one {R : ℝ} (hR : 0 < R) (K : ℕ) :
    (∑ k ∈ Icc 1 K, collisionKernel R k) ≤ 1 := by
  rw [sum_collisionKernel hR]
  have htail : 0 ≤ R / (R + (K : ℝ) + 1) := by positivity
  have hfirst : R / (R + 1) ≤ 1 := by
    apply (div_le_one (by positivity : 0 < R + 1)).mpr
    linarith
  linarith

/-- Increasing the positive width by one costs at most a factor of two.
The statement also holds at gap zero and for `0 < R < 1`. -/
theorem collisionKernel_shift_le {R : ℝ} (hR : 0 < R) (k : ℕ) :
    collisionKernel R k ≤ 2 * collisionKernel (R + 1) k := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hnum : R * (R + (k : ℝ) + 2) ≤ 2 * (R + 1) * (R + (k : ℝ)) := by
    nlinarith [sq_nonneg R, mul_nonneg hR.le hk]
  have hm := mul_le_mul_of_nonneg_right hnum
    (by positivity : 0 ≤ R + (k : ℝ) + 1)
  unfold collisionKernel
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  convert hm using 1 <;> ring

/-- The fully established summation contract of the EPS endpoint. -/
theorem weighted_kernel_sum : weightedKernelSum := by
  intro w _hw L hL hprefix R hR K
  have hab := sum_Icc_mul_le_of_prefix_le w (collisionKernel R) L
    (collisionKernel_nonneg hR) (collisionKernel_antitone hR) hprefix K
  have hnorm := mul_le_mul_of_nonneg_left (sum_collisionKernel_le_one hR K) hL
  exact hab.trans (by simpa only [mul_one] using hnorm)

/-- A local Gaussian envelope is converted into the exactly normalized
rational kernel with a fixed explicit constant. -/
theorem gaussian_le_collisionKernel {R c : ℝ} (hR : 1 ≤ R)
    (hc : 0 < c) (hc1 : c ≤ 1) (k : ℕ) :
    Real.exp (-(c * (k : ℝ) ^ 2 / R ^ 2)) / R ≤
      (4 / c) * collisionKernel R k := by
  have hR0 : 0 < R := by linarith
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  let t : ℝ := c * (k : ℝ) ^ 2 / R ^ 2
  let d : ℝ := (R + (k : ℝ)) * (R + (k : ℝ) + 1)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hden : d ≤ 4 * (R ^ 2 + (k : ℝ) ^ 2) := by
    have hsum : 0 ≤ (R + (k : ℝ)) * (R + (k : ℝ) - 1) :=
      mul_nonneg (by positivity) (by linarith)
    dsimp only [d]
    nlinarith [sq_nonneg (R - (k : ℝ))]
  have hexp : R ^ 2 + c * (k : ℝ) ^ 2 ≤ R ^ 2 * Real.exp t := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (sq_nonneg R)
    have heq : R ^ 2 * (t + 1) = R ^ 2 + c * (k : ℝ) ^ 2 := by
      dsimp only [t]
      field_simp [hR0.ne']
      ring
    rw [heq] at hh
    exact hh
  have hcpow : c * R ^ 2 ≤ R ^ 2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (sq_nonneg R)
  have hcross : c * d ≤ (4 * R ^ 2) * Real.exp t := by
    calc
      c * d ≤ c * (4 * (R ^ 2 + (k : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hden hc.le
      _ ≤ 4 * (R ^ 2 + c * (k : ℝ) ^ 2) := by nlinarith
      _ ≤ 4 * (R ^ 2 * Real.exp t) := by nlinarith [hexp]
      _ = _ := by ring
  have hdiv : c * d / Real.exp t ≤ 4 * R ^ 2 :=
    (div_le_iff₀ (Real.exp_pos t)).mpr hcross
  have hnum : Real.exp (-t) * (c * d) ≤ (4 * R) * R := by
    calc
      Real.exp (-t) * (c * d) = c * d / Real.exp t := by
        rw [Real.exp_neg]
        ring
      _ ≤ (4 * R) * R := by nlinarith [hdiv]
  have hquot := (div_le_div_iff₀ hR0 (mul_pos hc hd)).mpr hnum
  change Real.exp (-t) / R ≤ (4 / c) * (R / d)
  calc
    Real.exp (-t) / R ≤ (4 * R) / (c * d) := hquot
    _ = (4 / c) * (R / d) := by ring

/-- The fixed width `R+1` is handled without asymptotic equivalence. -/
theorem gaussian_le_collisionKernel_add_one {R c : ℝ} (hR : 1 ≤ R)
    (hc : 0 < c) (hc1 : c ≤ 1) (k : ℕ) :
    Real.exp (-(c * (k : ℝ) ^ 2 / R ^ 2)) / R ≤
      (8 / c) * collisionKernel (R + 1) k := by
  have hR0 : 0 < R := by linarith
  calc
    _ ≤ (4 / c) * collisionKernel R k := gaussian_le_collisionKernel hR hc hc1 k
    _ ≤ (4 / c) * (2 * collisionKernel (R + 1) k) :=
      mul_le_mul_of_nonneg_left (collisionKernel_shift_le hR0 k) (by positivity)
    _ = _ := by ring

/-- Connection to exactly the prescribed EPS width `sqrt(log log x)+1`.
The sole size hypothesis is explicitly `1 ≤ log log x`. -/
theorem gaussian_le_collisionKernel_epsScale {x c : ℝ}
    (hx : 1 ≤ Real.log (Real.log x)) (hc : 0 < c) (hc1 : c ≤ 1) (k : ℕ) :
    Real.exp (-(c * (k : ℝ) ^ 2 / Real.log (Real.log x))) /
        Real.sqrt (Real.log (Real.log x)) ≤
      (8 / c) * collisionKernel (epsScale x) k := by
  have hx0 : 0 ≤ Real.log (Real.log x) := by linarith
  have hR : 1 ≤ Real.sqrt (Real.log (Real.log x)) := Real.one_le_sqrt.mpr hx
  simpa only [epsScale, Real.sq_sqrt hx0] using
    gaussian_le_collisionKernel_add_one hR hc hc1 k

/-- Uniform finite summation of a Gaussian envelope against a weight
with linear prefix means; the constant depends on neither `R` nor `K`. -/
theorem weighted_gauss_sum (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (L : ℝ) (hL : 0 ≤ L)
    (hprefix : ∀ K : ℕ, (∑ k ∈ Icc 1 K, w k) ≤ L * (K : ℝ))
    {R c : ℝ} (hR : 1 ≤ R) (hc : 0 < c) (hc1 : c ≤ 1) (K : ℕ) :
    (∑ k ∈ Icc 1 K, w k * (Real.exp (-(c * (k : ℝ) ^ 2 / R ^ 2)) / R)) ≤
      (4 / c) * L := by
  have hR0 : 0 < R := by linarith
  calc
    (∑ k ∈ Icc 1 K, w k * (Real.exp (-(c * (k : ℝ) ^ 2 / R ^ 2)) / R)) ≤
        ∑ k ∈ Icc 1 K, (4 / c) * (w k * collisionKernel R k) := by
      apply sum_le_sum
      intro k _hk
      have hh := mul_le_mul_of_nonneg_left (gaussian_le_collisionKernel hR hc hc1 k) (hw k)
      convert hh using 1 <;> ring
    _ = (4 / c) * (∑ k ∈ Icc 1 K, w k * collisionKernel R k) := by rw [mul_sum]
    _ ≤ (4 / c) * L :=
      mul_le_mul_of_nonneg_left (weighted_kernel_sum w hw L hL hprefix R hR0 K)
        (by positivity)

#check @LambertDigits.Pairs.EqualValues.weighted_kernel_sum
#check @LambertDigits.Pairs.EqualValues.gaussian_le_collisionKernel_epsScale
#print axioms weighted_kernel_sum
#print axioms gaussian_le_collisionKernel_epsScale

end LambertDigits.Pairs.EqualValues
