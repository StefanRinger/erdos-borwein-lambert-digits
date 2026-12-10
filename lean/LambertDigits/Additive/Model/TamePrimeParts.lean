import LambertDigits.Additive.Model.Arithmetic
import LambertDigits.Arithmetic.Model.Array

/-! # General additive prime parts and the tame codegree

The large prime-power contributions to f(A/d) are independent of d
for d <= D. The small contribution is bounded by C times the existing
small Omega sum. The general plus-list geometry from LambertDigits.Arithmetic.Model is
instantiated directly.

The prime values f(p)=1 are not yet needed here: additivity and the
concrete local C-bound suffice for every statement.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

def smallPrimeContribution (f : ℕ → ℕ) (D n : ℕ) : ℕ :=
  ∑ p ∈ LambertDigits.Arithmetic.Model.smallPrimeFactors D n, f (p ^ n.factorization p)

def largePrimeContribution (f : ℕ → ℕ) (D n : ℕ) : ℕ :=
  ∑ p ∈ LambertDigits.Arithmetic.Model.largePrimeFactors D n, f (p ^ n.factorization p)

def modelKappa (f : ℕ → ℕ) (A : ℕ → ℕ) (d t : ℕ) : ℕ :=
  f (A t / d)

/-- The total prime-factor count is monotone on divisors. -/
theorem cardFactors_div_le {A d : ℕ} (hA : A ≠ 0) (hdA : d ∣ A) :
    ArithmeticFunction.cardFactors (A / d) ≤ ArithmeticFunction.cardFactors A := by
  have hmul : d * (A / d) = A := Nat.mul_div_cancel' hdA
  have hprod : d * (A / d) ≠ 0 := by rwa [hmul]
  have h := ArithmeticFunction.cardFactors_mul
    (left_ne_zero_of_mul hprod) (right_ne_zero_of_mul hprod)
  rw [hmul] at h
  omega

/-- A divisor smaller than p does not change the p-adic valuation. -/
theorem factorization_div_eq_of_lt {A d p : ℕ}
    (hdA : d ∣ A) (hdp : d < p) :
    (A / d).factorization p = A.factorization p := by
  rw [Nat.factorization_div hdA, Finsupp.tsub_apply,
    Nat.factorization_eq_zero_of_lt hdp, Nat.sub_zero]

theorem additive.eq_large_add_small_prime_contribution {f : ℕ → ℕ}
    (hf : additive f) (D : ℕ) {n : ℕ} (hn : n ≠ 0) :
    f n = largePrimeContribution f D n + smallPrimeContribution f D n := by
  rw [additive.eq_sum_primePowers hf hn]
  simpa only [largePrimeContribution, smallPrimeContribution,
    LambertDigits.Arithmetic.Model.largePrimeFactors, LambertDigits.Arithmetic.Model.smallPrimeFactors, not_lt] using
    (Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => D < p)
      (fun p => f (p ^ n.factorization p))).symm

theorem large_prime_contribution_div_eq (f : ℕ → ℕ) {D A d : ℕ}
    (hA : A ≠ 0) (hd : 0 < d) (hdA : d ∣ A) (hdD : d ≤ D) :
    largePrimeContribution f D (A / d) = largePrimeContribution f D A := by
  unfold largePrimeContribution
  rw [LambertDigits.Arithmetic.Model.large_prime_factors_div hA hd hdA hdD]
  apply Finset.sum_congr rfl
  intro p hp
  rw [factorization_div_eq_of_lt hdA (lt_of_le_of_lt hdD (mem_filter.mp hp).2)]

/-- The large summand depends only on A; d occurs only in the small one. -/
theorem additive.div_split {f : ℕ → ℕ} (hf : additive f) {D A d : ℕ}
    (hA : A ≠ 0) (hd : 0 < d) (hdA : d ∣ A) (hdD : d ≤ D) :
    f (A / d) = largePrimeContribution f D A + smallPrimeContribution f D (A / d) := by
  have hquot : A / d ≠ 0 := by
    intro h
    apply hA
    calc
      A = d * (A / d) := (Nat.mul_div_cancel' hdA).symm
      _ = 0 := by rw [h, mul_zero]
  rw [additive.eq_large_add_small_prime_contribution hf D hquot,
    large_prime_contribution_div_eq f hA hd hdA hdD]

/-- The local bound suffices; additivity is unnecessary for this sum. -/
theorem small_prime_contribution_div_le {f : ℕ → ℕ} {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {D A d : ℕ} (hA : A ≠ 0) (hdA : d ∣ A) :
    smallPrimeContribution f D (A / d) ≤ C * LambertDigits.Arithmetic.Model.smallOmega D A := by
  have hquot : A / d ≠ 0 := by
    intro h
    apply hA
    calc
      A = d * (A / d) := (Nat.mul_div_cancel' hdA).symm
      _ = 0 := by rw [h, mul_zero]
  have hsub := LambertDigits.Arithmetic.Model.small_prime_factors_div_subset (D := D) hA hdA
  calc
    smallPrimeContribution f D (A / d) ≤
        ∑ p ∈ LambertDigits.Arithmetic.Model.smallPrimeFactors D (A / d), C * A.factorization p := by
      apply Finset.sum_le_sum
      intro p hp
      have hpn := (mem_filter.mp hp).1
      have hprime := Nat.prime_of_mem_primeFactors hpn
      have hv := hprime.factorization_pos_of_dvd hquot
        (Nat.dvd_of_mem_primeFactors hpn)
      refine (hC p _ hprime hv).trans (Nat.mul_le_mul_left C ?_)
      rw [Nat.factorization_div hdA, Finsupp.tsub_apply]
      exact Nat.sub_le _ _
    _ ≤ ∑ p ∈ LambertDigits.Arithmetic.Model.smallPrimeFactors D A, C * A.factorization p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ = C * LambertDigits.Arithmetic.Model.smallOmega D A := by
      simp only [LambertDigits.Arithmetic.Model.smallOmega, Finset.mul_sum]

theorem model_kappa_le {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (A : ℕ → ℕ) {d t : ℕ} (hA : A t ≠ 0) (hdA : d ∣ A t) :
    modelKappa f A d t ≤ C * ArithmeticFunction.cardFactors (A t) := by
  have hquot : A t / d ≠ 0 := by
    intro h
    apply hA
    calc
      A t = d * (A t / d) := (Nat.mul_div_cancel' hdA).symm
      _ = 0 := by rw [h, mul_zero]
  exact (additive.le_mul_cardFactors hf hC hquot).trans
    (Nat.mul_le_mul_left C (cardFactors_div_le hA hdA))

/-- The existing hypothetical plus codegree, with constant C*.
-/
theorem tame_hypothetical_codegree {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {ds full : Finset ℕ} {D : ℕ}
    (hpos : ∀ d ∈ ds, 0 < d) (hbound : ∀ d ∈ ds, d ≤ D)
    {x₀ ell L s t t' y y' m₁ B₁ : ℕ} {gut : Prop}
    (A : ℕ → ℕ) (hA : ∀ v, A v ≠ 0)
    (hdA : ∀ d ∈ ds, ∀ v, d ∣ s + v → d ∣ A v) (htt' : t ≠ t') :
    ((LambertDigits.Arithmetic.Model.rawTargetList ds x₀ ell L s (modelKappa f A)
      (LambertDigits.Arithmetic.Model.arithRetained gut full D s m₁ B₁ A) t y) ∩
     (LambertDigits.Arithmetic.Model.rawTargetList ds x₀ ell L s (modelKappa f A)
      (LambertDigits.Arithmetic.Model.arithRetained gut full D s m₁ B₁ A) t' y')).card ≤
        2 * (C * B₁) + 1 := by
  apply LambertDigits.Arithmetic.Model.hypothetical_codegree hpos htt'
    (fun v => largePrimeContribution f D (A v))
    (fun d v => smallPrimeContribution f D (A v / d))
  · intro d hd v _ hdv
    exact additive.div_split hf (hA v) (hpos d hd) (hdA d hd v hdv) (hbound d hd)
  · intro d hd v hv hdv
    exact (small_prime_contribution_div_le hC (hA v) (hdA d hd v hdv)).trans
      (Nat.mul_le_mul_left C hv.2.2)

#print axioms cardFactors_div_le
#print axioms additive.div_split
#print axioms small_prime_contribution_div_le
#print axioms model_kappa_le
#print axioms tame_hypothetical_codegree

end LambertDigits.Additive.Model
