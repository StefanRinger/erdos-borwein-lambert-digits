import LambertDigits.Divisors.MomentClosure

/-! # Fixed dilations of the whole-divisor-tail moment

A divisor ka of n supplies the divisor a of the same n. This gives a
pointwise tail domination before any finite mean is taken.
-/

noncomputable section
open Finset Filter LambertDigits.Divisors
open scoped Classical BigOperators Topology

namespace LambertDigits.Primes.Shifted

/-- Coefficients supported on the k-fold dilation of the original indices. -/
def dilateCoefficient (k : ℕ) (c : ℕ → ℤ) (n : ℕ) : ℤ :=
  if k ∣ n then c (n/k) else 0

/-- `cor:pisot-prime-shifts`: every tail of the fixed dilated
coefficient sequence is bounded by the original tail at the divided cutoff. -/
theorem positiveDivisorTail_dilate_le {k : ℕ} (hk : 0 < k)
    (c : ℕ → ℤ) (R n : ℕ) :
    positiveDivisorTail (dilateCoefficient k c) R n ≤ positiveDivisorTail c (R/k) n := by
  let D := n.divisors.filter (fun a => k ∣ a)
  let g : ℕ → ℝ := fun a => if R/k < a then |(c a : ℝ)| else 0
  have hinj : ∀ a ∈ D, ∀ b ∈ D, a/k=b/k → a=b := by
    intro a ha b hb he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have hh := congrArg (fun z : ℕ => k*z) he
    simpa only [Nat.mul_div_cancel' ha', Nat.mul_div_cancel' hb'] using hh
  have hsub : D.image (fun a => a/k) ⊆ n.divisors := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    have hbdiv := (mem_filter.mp hb).1
    have hkb := (mem_filter.mp hb).2
    apply Nat.mem_divisors.mpr
    exact ⟨(Nat.div_dvd_of_dvd hkb).trans (Nat.dvd_of_mem_divisors hbdiv),
      (Nat.mem_divisors.mp hbdiv).2⟩
  have heq : positiveDivisorTail (dilateCoefficient k c) R n = ∑ a ∈ D, g (a/k) := by
    rw [positiveDivisorTail]
    dsimp only [D]
    rw [sum_filter]
    apply sum_congr rfl
    intro a ha
    by_cases hka : k ∣ a
    · have hcut : R < a ↔ R/k < a/k := by
        rw [Nat.div_lt_iff_lt_mul hk, Nat.div_mul_cancel hka]
      simp only [dilateCoefficient, if_pos hka, g, hcut]
    · simp [dilateCoefficient, hka]
  calc
    _ = ∑ a ∈ D, g (a/k) := heq
    _ = ∑ a ∈ D.image (fun a => a/k), g a := (sum_image hinj).symm
    _ ≤ ∑ a ∈ n.divisors, g a := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [g]; split_ifs <;> positivity)
    _ = _ := rfl

/-- `cor:pisot-prime-shifts`: fixed positive dilations preserve
the entire moment condition with the same exponent. -/
theorem HasLargeDivisorMoment.dilate {c : ℕ → ℤ} {α : ℝ}
    (hc : HasLargeDivisorMoment c α) (hα : 0 ≤ α) {k : ℕ} (hk : 0 < k) :
    HasLargeDivisorMoment (dilateCoefficient k c) α := by
  obtain ⟨t, ht, hmean⟩ := hc
  have hdiv : Tendsto (fun R : ℕ => R/k) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop (b*k)] with R hR
    exact (Nat.le_div_iff_mul_le hk).mpr hR
  refine ⟨fun R => t (R/k), ht.comp hdiv, ?_⟩
  intro R N
  exact (sum_le_sum (fun n hn => Real.rpow_le_rpow (positiveDivisorTail_nonneg _ R n)
    (positiveDivisorTail_dilate_le hk c R n) hα)).trans (hmean (R/k) N)

/-- `cor:pisot-prime-shifts`: subtraction also preserves the
common fractional moment condition. -/
theorem HasLargeDivisorMoment.sub {c d : ℕ → ℤ} {α : ℝ}
    (hc : HasLargeDivisorMoment c α) (hd : HasLargeDivisorMoment d α)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    HasLargeDivisorMoment (fun a => c a-d a) α := by
  have hh := hc.add (hd.int_mul hα (-1)) hα hα1
  simpa only [neg_one_mul, sub_eq_add_neg] using hh

#print axioms positiveDivisorTail_dilate_le
#print axioms HasLargeDivisorMoment.dilate
#print axioms HasLargeDivisorMoment.sub

end LambertDigits.Primes.Shifted
