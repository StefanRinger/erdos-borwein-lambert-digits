import LambertDigits.Certificates.PureExcessDensities

/-!
# Uniform physical-cell residue counts

The error is uniform in the initial class and its phase offset. Thus the
general target square moment can be evaluated on the original output
interval without changing any dilation parameter.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Certificates
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

theorem periodic_filter_Ico_error (P : ℕ → Prop) {q A B : ℕ} (hq : 0 < q)
    (hp : Function.Periodic P q) (hAB : A ≤ B) :
    |(((Ico A B).filter P).card : ℝ) -
      ((B : ℝ)-A)*((Nat.count P q : ℝ)/q)| ≤ 2*q := by
  have hpartition : (range B).filter P =
      (range A).filter P ∪ (Ico A B).filter P := by
    ext n
    simp only [mem_filter,mem_range,mem_union,mem_Ico]
    by_cases hn : P n <;> simp only [hn,and_true,and_false,or_false,false_or]
    omega
  have hdis : Disjoint ((range A).filter P) ((Ico A B).filter P) := by
    apply disjoint_left.mpr
    intro n hn hn'
    have h₁ := mem_range.mp (mem_filter.mp hn).1
    have h₂ := (mem_Ico.mp (mem_filter.mp hn').1).1
    omega
  have hcard : Nat.count P B = Nat.count P A + ((Ico A B).filter P).card := by
    simp only [Nat.count_eq_card_filter_range,hpartition,card_union_of_disjoint hdis]
  have hA := LambertDigits.Digits.Laws.periodic_count_error P hq hp A
  have hB := LambertDigits.Digits.Laws.periodic_count_error P hq hp B
  have hc : (Nat.count P B : ℝ) = (Nat.count P A : ℝ) + ((Ico A B).filter P).card := by
    exact_mod_cast hcard
  rcases abs_le.mp hA with ⟨hA₀,hA₁⟩
  rcases abs_le.mp hB with ⟨hB₀,hB₁⟩
  apply abs_le.mpr
  constructor <;> nlinarith

theorem periodic_filter_Ico_one_error (P : ℕ → Prop) {q A B : ℕ} (hq : 0 < q)
    (hp : Function.Periodic P q) (hcount : Nat.count P q = 1) (hAB : A ≤ B) :
    |(((Ico A B).filter P).card : ℝ)-((B : ℝ)-A)/q| ≤ 2*q := by
  have hh := periodic_filter_Ico_error P hq hp hAB
  rw [hcount,Nat.cast_one] at hh
  simpa only [mul_one_div] using hh

theorem congruence_count_period {q : ℕ} (hq : 0 < q) (ζ : ℤ) :
    Nat.count (fun n : ℕ => Int.ModEq (q : ℤ) n ζ) q = 1 := by
  let ρ : ℕ := (ζ % (q : ℤ)).toNat
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hρZ : (ρ : ℤ) = ζ % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have hρ : ρ < q := by
    exact_mod_cast (show (ρ : ℤ) < q by rw [hρZ]; exact Int.emod_lt_of_pos _ hqZ)
  have heq : (range q).filter (fun n : ℕ => Int.ModEq (q : ℤ) n ζ) = {ρ} := by
    ext n
    simp only [mem_filter,mem_range,mem_singleton]
    constructor
    · rintro ⟨hn,hm⟩
      have hnZ : (n : ℤ) < q := by exact_mod_cast hn
      have hh : (n : ℤ) = ζ % (q : ℤ) := by
        simpa only [Int.ModEq,Int.emod_eq_of_lt (Nat.cast_nonneg n) hnZ] using hm
      exact_mod_cast hh.trans hρZ.symm
    · rintro rfl
      refine ⟨hρ,?_⟩
      change (ρ : ℤ) % q = ζ % (q : ℤ)
      rw [hρZ,Int.emod_emod]
  rw [Nat.count_eq_card_filter_range,heq,card_singleton]

theorem congruence_filter_Ioc_error {q A B : ℕ} (hq : 0 < q) (hAB : A ≤ B) (ζ : ℤ) :
    |(((Ioc A B).filter (fun n : ℕ => Int.ModEq (q : ℤ) n ζ)).card : ℝ) -
      ((B : ℝ)-A)/q| ≤ 2*q := by
  have hp : Function.Periodic (fun n : ℕ => Int.ModEq (q : ℤ) n ζ) q := by
    intro n
    simp only [Nat.cast_add,Int.ModEq,Int.add_emod_right]
  have hcount : @Nat.count (fun n : ℕ => Int.ModEq (q : ℤ) n ζ)
      (fun n => Classical.propDecidable _) q = 1 := by
    convert congruence_count_period hq ζ using 1
    exact congrArg (fun inst : DecidablePred (fun n : ℕ => Int.ModEq (q : ℤ) n ζ) =>
      @Nat.count (fun n : ℕ => Int.ModEq (q : ℤ) n ζ) inst q) (Subsingleton.elim _ _)
  have hh := periodic_filter_Ico_one_error (fun n : ℕ => Int.ModEq (q : ℤ) n ζ)
    hq hp hcount (Nat.succ_le_succ hAB)
  have heq : Ico (A+1) (B+1) = Ioc A B := by
    ext n
    simp only [mem_Ico,mem_Ioc]
    omega
  rw [heq] at hh
  have hab : ((B.succ : ℕ) : ℝ) - A.succ = (B : ℝ)-A := by push_cast; ring
  simp only [hab] at hh
  convert hh using 1 <;> congr 3
  exact congrArg Finset.card (by ext n; simp)

theorem weighted_congruence_Ioc_error {q A B : ℕ} (hq : 0 < q) (hAB : A ≤ B)
    (ζ : ℤ) (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    |(∑ n ∈ Ioc A B, if Int.ModEq (q : ℤ) n ζ then lam^2 else 0)-
      ((B : ℝ)-A)/q*lam^2| ≤ 2*q := by
  have hc := congruence_filter_Ioc_error hq hAB ζ
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← sub_mul, abs_mul,
    abs_of_nonneg (sq_nonneg lam)]
  calc
    _ ≤ (2*(q : ℝ))*lam^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg lam)
    _ ≤ 2*q := by
      have hsq : lam^2 ≤ 1 := by nlinarith
      nlinarith [show (0 : ℝ) ≤ q by positivity]

end LambertDigits.Certificates

#print axioms LambertDigits.Certificates.congruence_filter_Ioc_error
