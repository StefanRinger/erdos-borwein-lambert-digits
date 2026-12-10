import LambertDigits.Additive.Model.Arithmetic

/-! # Logarithmic source range under a given prime-power bound

The existing theorem `LambertDigits.Arithmetic.Model.two_pow_totalFactors_le` already concerns
Omega with multiplicities. Its proof compares the product of prime
powers with the product of the corresponding powers of two. Here this
gives the bound for f and its plus collisions.

The constant C and its local bound are explicit parameters. The statements
use neither f(p)=1 nor an analytic import.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

/-- The already established product comparison for Omega, with multiplicities. -/
theorem two_pow_cardFactors_le {n : ℕ} (hn : n ≠ 0) :
    2 ^ ArithmeticFunction.cardFactors n ≤ n :=
  LambertDigits.Arithmetic.Model.two_pow_totalFactors_le hn

theorem cardFactors_le_natLog {n : ℕ} (hn : n ≠ 0) :
    ArithmeticFunction.cardFactors n ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by decide) (two_pow_cardFactors_le hn)

theorem additive.le_mul_natLog {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {n : ℕ} (hn : n ≠ 0) : f n ≤ C * Nat.log 2 n :=
  (additive.le_mul_cardFactors hf hC hn).trans
    (Nat.mul_le_mul_left C (cardFactors_le_natLog hn))

theorem additive.le_mul_natLog_of_le {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {n N : ℕ} (hn : n ≠ 0) (hnN : n ≤ N) : f n ≤ C * Nat.log 2 N :=
  (additive.le_mul_natLog hf hC hn).trans
    (Nat.mul_le_mul_left C (Nat.log_mono_right hnN))

/-- With the plus sign, the source distance is controlled by the
value at the earlier source. Additivity is not required here. -/
theorem plus_collision_sub_le {f : ℕ → ℕ} {p q : ℕ}
    (heq : shift f p = shift f q) : q - p ≤ f p := by
  unfold shift at heq
  omega

theorem plus_collision_sub_le_mul_natLog {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {p q N : ℕ} (hp : 1 ≤ p) (hpN : p ≤ N)
    (heq : shift f p = shift f q) : q - p ≤ C * Nat.log 2 N :=
  (plus_collision_sub_le heq).trans
    (additive.le_mul_natLog_of_le hf hC (by omega) hpN)

theorem plus_collision_displacement_le {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {p q N : ℕ} (hp : 1 ≤ p) (hpN : p ≤ N)
    (heq : shift f p = shift f q) : q ≤ p + C * Nat.log 2 N := by
  have h := plus_collision_sub_le_mul_natLog hf hC hp hpN heq
  omega

/-- Any later partners of a positive source p<=N lie in an interval
with at most C*log_2(N) integer positions. -/
theorem later_plus_partners_card_le {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (S : Finset ℕ) (N p : ℕ) (hp : 1 ≤ p) (hpN : p ≤ N) :
    (S.filter (fun q => p < q ∧ shift f p = shift f q)).card ≤
      C * Nat.log 2 N := by
  have hsub : S.filter (fun q => p < q ∧ shift f p = shift f q) ⊆
      Ioc p (p + C * Nat.log 2 N) := by
    intro q hq
    obtain ⟨_hqS, hpq, heq⟩ := mem_filter.mp hq
    exact mem_Ioc.mpr ⟨hpq, plus_collision_displacement_le hf hC hp hpN heq⟩
  exact (card_le_card hsub).trans (by simp)

/-- The same finite partner count in the opposite order; only the
potential earlier sources must lie below N. -/
theorem earlier_plus_partners_card_le {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    (S : Finset ℕ) (N q : ℕ) (hS : ∀ p ∈ S, 1 ≤ p ∧ p ≤ N) :
    (S.filter (fun p => p < q ∧ shift f p = shift f q)).card ≤
      C * Nat.log 2 N := by
  have hsub : S.filter (fun p => p < q ∧ shift f p = shift f q) ⊆
      Ico (q - C * Nat.log 2 N) q := by
    intro p hp
    obtain ⟨hpS, hpq, heq⟩ := mem_filter.mp hp
    have h := plus_collision_sub_le_mul_natLog hf hC (hS p hpS).1 (hS p hpS).2 heq
    exact mem_Ico.mpr ⟨by omega, hpq⟩
  exact (card_le_card hsub).trans (by simp only [Nat.card_Ico]; omega)

/-- All sources of a height m<=N lie in the logarithmic terminal interval. -/
theorem H_le_mul_natLog_add_one {f : ℕ → ℕ} (hf : additive f) {C : ℕ}
    (hC : ∀ p v : ℕ, p.Prime → 1 ≤ v → f (p ^ v) ≤ C * v)
    {N m : ℕ} (hmN : m ≤ N) : H f m ≤ C * Nat.log 2 N + 1 := by
  have hsub : (Icc 1 m).filter (fun n => shift f n = m) ⊆
      Icc (m - C * Nat.log 2 N) m := by
    intro n hn
    obtain ⟨hnm, heq⟩ := mem_filter.mp hn
    have hn1 := (mem_Icc.mp hnm).1
    have hnm' := (mem_Icc.mp hnm).2
    have hbound := additive.le_mul_natLog_of_le hf hC (by omega : n ≠ 0)
      (hnm'.trans hmN)
    unfold shift at heq
    exact mem_Icc.mpr ⟨by omega, hnm'⟩
  exact (card_le_card hsub).trans (by simp only [Nat.card_Icc]; omega)

#print axioms two_pow_cardFactors_le
#print axioms cardFactors_le_natLog
#check @additive.le_mul_natLog
#print axioms additive.le_mul_natLog
#check @later_plus_partners_card_le
#print axioms later_plus_partners_card_le
#print axioms earlier_plus_partners_card_le
#check @H_le_mul_natLog_add_one
#print axioms H_le_mul_natLog_add_one

end LambertDigits.Additive.Model
