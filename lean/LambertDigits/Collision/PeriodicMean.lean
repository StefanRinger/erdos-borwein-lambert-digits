import LambertDigits.Collision.PeriodicMarks

/-!
# Dyadic source averages of a fixed periodic predicate

The period error is O(q/u) and holds
simultaneously for every gap, since all associated predicates have
the same fixed period q and values in {0,1}.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Collision

set_option backward.isDefEq.respectTransparency false

private theorem indicator_Ioc_eq_count_sub (P : ℕ → Prop) {a b : ℕ} (hab : a ≤ b) :
    (∑ n ∈ Ioc a b, if P n then (1 : ℝ) else 0) =
      (Nat.count (fun n => P (n + 1)) b : ℝ) - Nat.count (fun n => P (n + 1)) a := by
  have hpos (N : ℕ) : (∑ n ∈ Ioc 0 N, if P n then (1 : ℝ) else 0) =
      (Nat.count (fun n => P (n + 1)) N : ℝ) := by
    have hI : Ioc 0 N = Icc 1 N := by
      ext n
      simp only [mem_Ioc, mem_Icc]
      omega
    rw [hI, sum_boole, LambertDigits.Digits.Laws.card_positive_filter_eq_count_shift]
  have hd : Disjoint (Ioc 0 a) (Ioc a b) := by
    apply disjoint_left.mpr
    intro n hn hm
    have h₁ := mem_Ioc.mp hn
    have h₂ := mem_Ioc.mp hm
    omega
  have hu : Ioc 0 a ∪ Ioc a b = Ioc 0 b := Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab
  have hs := sum_union (f := fun n => if P n then (1 : ℝ) else 0) hd
  rw [hu, hpos, hpos] at hs
  linarith

/-- Quantitative and uniform in the predicate when the period is shared. -/
theorem dyadic_periodic_mean_error (P : ℕ → Prop) {q : ℕ} (hq : 0 < q)
    (hper : Function.Periodic P q) {u : ℝ} (hu : 1 ≤ u) :
    |(∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, if P n then (1 : ℝ) else 0) / u -
      (Nat.count (fun n => P (n + 1)) q : ℝ) / q| ≤ (2 * (q : ℝ) + 1) / u := by
  have hup : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let P₁ : ℕ → Prop := fun n => P (n + 1)
  let m : ℝ := (Nat.count P₁ q : ℝ) / q
  have hper₁ : Function.Periodic P₁ q := by
    intro n
    simpa only [P₁, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hper (n + 1)
  have hm0 : 0 ≤ m := by dsimp only [m]; positivity
  have hm1 : m ≤ 1 := by
    apply (div_le_one hqR).mpr
    exact_mod_cast (Nat.count_le P₁ : Nat.count P₁ q ≤ q)
  have h₁ := LambertDigits.Digits.Laws.periodic_count_error P₁ hq hper₁ ⌊u⌋₊
  have h₂ := LambertDigits.Digits.Laws.periodic_count_error P₁ hq hper₁ ⌊2 * u⌋₊
  change |(Nat.count P₁ ⌊u⌋₊ : ℝ) - (⌊u⌋₊ : ℝ) * m| ≤ (q : ℝ) at h₁
  change |(Nat.count P₁ ⌊2 * u⌋₊ : ℝ) - (⌊2 * u⌋₊ : ℝ) * m| ≤ (q : ℝ) at h₂
  have hfloor : |((⌊2 * u⌋₊ : ℝ) - (⌊u⌋₊ : ℝ)) - u| ≤ 1 := by
    have hlow₁ := Nat.lt_floor_add_one u
    have hlow₂ := Nat.lt_floor_add_one (2 * u)
    have hupp₁ := Nat.floor_le hup.le
    have hupp₂ := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * u)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hthird : |(((⌊2 * u⌋₊ : ℝ) - (⌊u⌋₊ : ℝ)) - u) * m| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hm0]
    exact (mul_le_mul_of_nonneg_right hfloor hm0).trans (by simpa only [one_mul] using hm1)
  have hcount := indicator_Ioc_eq_count_sub P (Nat.floor_mono (by linarith : u ≤ 2 * u))
  have hsubabs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  have hraw : |(∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, if P n then (1 : ℝ) else 0) - u * m| ≤
      2 * (q : ℝ) + 1 := by
    calc
      _ = |((Nat.count P₁ ⌊2 * u⌋₊ : ℝ) - (⌊2 * u⌋₊ : ℝ) * m) -
          ((Nat.count P₁ ⌊u⌋₊ : ℝ) - (⌊u⌋₊ : ℝ) * m) +
          (((⌊2 * u⌋₊ : ℝ) - (⌊u⌋₊ : ℝ)) - u) * m| := by
        rw [hcount]
        congr 1
        dsimp only [P₁]
        ring
      _ ≤ |(Nat.count P₁ ⌊2 * u⌋₊ : ℝ) - (⌊2 * u⌋₊ : ℝ) * m| +
          |(Nat.count P₁ ⌊u⌋₊ : ℝ) - (⌊u⌋₊ : ℝ) * m| +
          |(((⌊2 * u⌋₊ : ℝ) - (⌊u⌋₊ : ℝ)) - u) * m| :=
        (abs_add_le _ _).trans (add_le_add (hsubabs _ _) le_rfl)
      _ ≤ (q : ℝ) + q + 1 := add_le_add (add_le_add h₂ h₁) hthird
      _ = _ := by ring
  change |(∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, if P n then (1 : ℝ) else 0) / u - m| ≤ _
  have he : (∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, if P n then (1 : ℝ) else 0) / u - m =
      ((∑ n ∈ Ioc ⌊u⌋₊ ⌊2 * u⌋₊, if P n then (1 : ℝ) else 0) - u * m) / u := by
    field_simp [hup.ne']
  rw [he, abs_div, abs_of_pos hup]
  exact div_le_div_of_nonneg_right hraw hup.le

/-- The full period average of the actual fixed pair predicate. -/
def periodicPairClassDensity (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R) (b : ℕ) : ℝ :=
  (Nat.count (fun n => LambertDigits.Digits.Laws.periodicMark K (n + 1) % 2 ^ R = γ.val.val ∧
    LambertDigits.Digits.Laws.periodicMark K (n + 1 + b) % 2 ^ R = γ.val.val)
      (LambertDigits.Digits.Laws.markPeriod K) : ℝ) / (LambertDigits.Digits.Laws.markPeriod K : ℝ)

theorem periodicPairMarkAverage_density_error (K R : ℕ) (γ : LambertDigits.Digits.Laws.OddResidue R)
    (b : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    |periodicPairMarkAverage K R γ b u - periodicPairClassDensity K R γ b| ≤
      (2 * (LambertDigits.Digits.Laws.markPeriod K : ℝ) + 1) / u := by
  let P : ℕ → Prop := fun n =>
    LambertDigits.Digits.Laws.periodicMark K n % 2 ^ R = γ.val.val ∧
      LambertDigits.Digits.Laws.periodicMark K (n + b) % 2 ^ R = γ.val.val
  have hper : Function.Periodic P (LambertDigits.Digits.Laws.markPeriod K) := by
    intro n
    dsimp only [P]
    rw [LambertDigits.Digits.Laws.periodicMark_periodic K n,
      show n + LambertDigits.Digits.Laws.markPeriod K + b = (n + b) + LambertDigits.Digits.Laws.markPeriod K by omega,
      LambertDigits.Digits.Laws.periodicMark_periodic K (n + b)]
  have hi (n : ℕ) : periodicPairMarkIndicator K R γ b n =
      (@ite ℝ (P n) (Classical.propDecidable _) 1 0) := by
    by_cases hn : P n
    · simp only [P] at hn
      simp only [periodicPairMarkIndicator, P, if_pos hn]
    · simp only [P] at hn
      simp only [periodicPairMarkIndicator, P, if_neg hn]
  have hc : Nat.count (fun n => LambertDigits.Digits.Laws.periodicMark K (n + 1) % 2 ^ R = γ.val.val ∧
      LambertDigits.Digits.Laws.periodicMark K (n + 1 + b) % 2 ^ R = γ.val.val) (LambertDigits.Digits.Laws.markPeriod K) =
      @Nat.count (fun n => P (n + 1)) (fun n => Classical.propDecidable _)
        (LambertDigits.Digits.Laws.markPeriod K) := by
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    ext n
    simp only [mem_filter, P]
  have hh := dyadic_periodic_mean_error P (LambertDigits.Digits.Laws.markPeriod_pos K) hper hu
  unfold periodicPairMarkAverage periodicPairClassDensity
  simp_rw [hi]
  rw [hc]
  exact hh

#print axioms dyadic_periodic_mean_error
#print axioms periodicPairMarkAverage_density_error

end LambertDigits.Collision
