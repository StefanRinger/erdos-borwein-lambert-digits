import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The elementary Diophantine input for Section

The two-logarithm lower bound is a named proposition, never an axiom.
Its literature source is Baker--Wüstholz, Logarithmic forms and group
varieties, J. reine angew. Math. 442 (1993), 19--62, p. 20, as cited by
the manuscript at X:type.  All deductions from that input are proved here.
The existential contract does not assert formalized computability of C.
-/

noncomputable section
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

def MultiplicativelyIndependent (a B : ℕ) : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → a ^ p ≠ B ^ q

def logRatio (a B : ℕ) : ℝ := Real.log (B : ℝ) / Real.log (a : ℝ)

def logarithmicHeight (p : ℤ) (q : ℕ) : ℝ := max (max |(p : ℝ)| (q : ℝ)) 2

/-- The exact approximation inequality X:type, with all integer numerators. -/
def HasFiniteType (α : ℝ) : Prop :=
  ∃ κ c₀ : ℝ, 2 ≤ κ ∧ 0 < c₀ ∧
    ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q|

/-- The only literature input: a uniform lower bound for every nonzero
linear form in the two fixed real logarithms. -/
def BakerTwoLogs : Prop :=
  ∀ a B : ℕ, 2 ≤ a → 2 ≤ B →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
        (q : ℝ) * Real.log (B : ℝ) - (p : ℝ) * Real.log (a : ℝ) ≠ 0 →
        logarithmicHeight p q ^ (-C) ≤
          |(q : ℝ) * Real.log (B : ℝ) - (p : ℝ) * Real.log (a : ℝ)|

theorem logRatio_pos {a B : ℕ} (ha : 2 ≤ a) (hB : 2 ≤ B) :
    0 < logRatio a B := by
  unfold logRatio
  exact div_pos (Real.log_pos (by exact_mod_cast (show 1 < B by omega)))
    (Real.log_pos (by exact_mod_cast (show 1 < a by omega)))

theorem logRatio_eq_fraction_iff {a B p q : ℕ}
    (ha : 2 ≤ a) (hB : 2 ≤ B) (hq : 0 < q) :
    logRatio a B = (p : ℝ) / q ↔ B ^ q = a ^ p := by
  have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hBR : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hloga : Real.log (a : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < a by omega))).ne'
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold logRatio
  constructor
  · intro h
    have hmul := (div_eq_div_iff hloga hqR).mp h
    have hlogs : Real.log ((B : ℝ) ^ q) = Real.log ((a : ℝ) ^ p) := by
      rw [Real.log_pow, Real.log_pow]
      nlinarith
    have hpowers := Real.log_injOn_pos (pow_pos hBR q) (pow_pos haR p) hlogs
    exact_mod_cast hpowers
  · intro h
    have hreal : (B : ℝ) ^ q = (a : ℝ) ^ p := by exact_mod_cast h
    have hlogs := congrArg Real.log hreal
    rw [Real.log_pow, Real.log_pow] at hlogs
    apply (div_eq_div_iff hloga hqR).mpr
    nlinarith

/-- Irrationality follows elementarily from independence; Baker is not used. -/
theorem irrational_logRatio_iff {a B : ℕ} (ha : 2 ≤ a) (hB : 2 ≤ B) :
    Irrational (logRatio a B) ↔ MultiplicativelyIndependent a B := by
  constructor
  · intro hirr p q hp hq heq
    have h := (logRatio_eq_fraction_iff ha hB hq).mpr heq.symm
    exact hirr.ne_rational (p : ℤ) (q : ℤ) (by simpa only [Int.cast_natCast] using h)
  · intro hind
    change ¬∃ z : ℚ, (z : ℝ) = logRatio a B
    rintro ⟨z, hz⟩
    have hzR : (0 : ℝ) < z := by rw [hz]; exact logRatio_pos ha hB
    have hzpos : (0 : ℚ) < z := Rat.cast_pos.mp hzR
    have hnum : 0 < z.num := Rat.num_pos.mpr hzpos
    have hnumEq : ((z.num.toNat : ℕ) : ℤ) = z.num := Int.toNat_of_nonneg hnum.le
    have hnumR : (z.num.toNat : ℝ) = (z.num : ℝ) := by exact_mod_cast hnumEq
    have hratio : logRatio a B = (z.num.toNat : ℝ) / z.den := by
      rw [← hz, Rat.cast_def, hnumR]
    have hpowers := (logRatio_eq_fraction_iff ha hB z.den_pos).mp hratio
    exact hind z.num.toNat z.den (by omega) z.den_pos hpowers.symm

theorem linearForm_ne_zero {a B : ℕ} (ha : 2 ≤ a) (hB : 2 ≤ B)
    (hind : MultiplicativelyIndependent a B) (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) * Real.log (B : ℝ) - (p : ℝ) * Real.log (a : ℝ) ≠ 0 := by
  have hloga : Real.log (a : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < a by omega))).ne'
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  intro hzero
  have hratio : logRatio a B = (p : ℝ) / q := by
    unfold logRatio
    apply (div_eq_div_iff hloga hqR).mpr
    nlinarith
  exact ((irrational_logRatio_iff ha hB).mpr hind).ne_rational p (q : ℤ)
    (by simpa only [Int.cast_natCast] using hratio)

theorem HasFiniteType.irrational {α : ℝ} (h : HasFiniteType α) : Irrational α := by
  obtain ⟨κ, c₀, hκ, hc₀, htype⟩ := h
  change ¬∃ z : ℚ, (z : ℝ) = α
  rintro ⟨z, hz⟩
  have hq : 1 ≤ z.den := by have := z.den_pos; omega
  have hqR : (0 : ℝ) < z.den := by exact_mod_cast z.den_pos
  have hbound := htype z.num z.den hq
  have hrat : α = (z.num : ℝ) / z.den := by rw [← hz, Rat.cast_def]
  rw [hrat, sub_self, abs_zero] at hbound
  exact (not_le_of_gt (mul_pos hc₀ (Real.rpow_pos_of_pos hqR (-κ)))) hbound

lemma logarithmicHeight_pos (p : ℤ) (q : ℕ) : 0 < logarithmicHeight p q := by
  unfold logarithmicHeight
  exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)

/-- The exact height comparison used in the near-rational case. -/
theorem logarithmicHeight_le_scale_mul {α : ℝ} (hα : 0 ≤ α)
    (p : ℤ) {q : ℕ} (hq : 1 ≤ q) (hnear : |α - (p : ℝ) / q| < 1) :
    logarithmicHeight p q ≤ max 2 (1 + α) * (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have habs := abs_lt.mp hnear
  have hpquot : |(p : ℝ) / q| ≤ 1 + α := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_div, abs_of_pos hqR] at hpquot
  have hp := (div_le_iff₀ hqR).mp hpquot
  have hA2 : (2 : ℝ) ≤ max 2 (1 + α) := le_max_left _ _
  have hAα : 1 + α ≤ max 2 (1 + α) := le_max_right _ _
  unfold logarithmicHeight
  apply max_le
  · apply max_le
    · exact hp.trans (mul_le_mul_of_nonneg_right hAα hqR.le)
    · nlinarith
  · nlinarith

theorem linearForm_abs_eq {a B : ℕ} (ha : 2 ≤ a)
    (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    |(q : ℝ) * Real.log (B : ℝ) - (p : ℝ) * Real.log (a : ℝ)| =
      ((q : ℝ) * Real.log (a : ℝ)) * |logRatio a B - (p : ℝ) / q| := by
  have hloga : 0 < Real.log (a : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have heq : ((q : ℝ) * Real.log (a : ℝ)) * (logRatio a B - (p : ℝ) / q) =
      (q : ℝ) * Real.log (B : ℝ) - (p : ℝ) * Real.log (a : ℝ) := by
    unfold logRatio
    field_simp
  rw [← heq, abs_mul, abs_of_pos (mul_pos hqR hloga)]

/-- The precise A, kappa and c0 printed after X:type. No new approximation
assumption is used in this elementary conversion. -/
theorem finiteType_bound_of_linearForm_bound {a B : ℕ}
    (ha : 2 ≤ a) (hB : 2 ≤ B) {C : ℝ} (hC : 0 ≤ C)
    (hlin : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      logarithmicHeight p q ^ (-C) ≤
        |(q : ℝ) * Real.log (B : ℝ) - (p : ℝ) * Real.log (a : ℝ)|) :
    let α := logRatio a B
    let A := max 2 (1 + α)
    let κ := max 2 (C + 1)
    let c₀ := min 1 (A ^ (-C) / Real.log (a : ℝ))
    2 ≤ κ ∧ 0 < c₀ ∧
      ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
        c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q| := by
  let α := logRatio a B
  let A : ℝ := max 2 (1 + α)
  let κ : ℝ := max 2 (C + 1)
  let c₀ : ℝ := min 1 (A ^ (-C) / Real.log (a : ℝ))
  change 2 ≤ κ ∧ 0 < c₀ ∧ ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
    c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q|
  have hα : 0 < α := logRatio_pos ha hB
  have hA2 : 2 ≤ A := le_max_left _ _
  have hA : 0 < A := by linarith
  have hκ2 : 2 ≤ κ := le_max_left _ _
  have hκC : C + 1 ≤ κ := le_max_right _ _
  have hloga : 0 < Real.log (a : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have hc₀ : 0 < c₀ := lt_min (by norm_num) (div_pos (Real.rpow_pos_of_pos hA _) hloga)
  have hc₀1 : c₀ ≤ 1 := min_le_left _ _
  have hc₀A : c₀ ≤ A ^ (-C) / Real.log (a : ℝ) := min_le_right _ _
  refine ⟨hκ2, hc₀, ?_⟩
  intro p q hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqR : (0 : ℝ) < q := by linarith
  by_cases hfar : 1 ≤ |α - (p : ℝ) / q|
  · have hpow : (q : ℝ) ^ (-κ) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le hq1 (show -κ ≤ 0 by linarith)
      simpa only [Real.rpow_zero] using h
    calc
      _ ≤ c₀ * 1 := mul_le_mul_of_nonneg_left hpow hc₀.le
      _ = c₀ := mul_one _
      _ ≤ 1 := hc₀1
      _ ≤ _ := hfar
  · have hnear : |α - (p : ℝ) / q| < 1 := lt_of_not_ge hfar
    have hheight : logarithmicHeight p q ≤ A * (q : ℝ) :=
      logarithmicHeight_le_scale_mul hα.le p hq hnear
    have hraw : (A * (q : ℝ)) ^ (-C) ≤
        ((q : ℝ) * Real.log (a : ℝ)) * |α - (p : ℝ) / q| := by
      calc
        _ ≤ logarithmicHeight p q ^ (-C) :=
          Real.rpow_le_rpow_of_nonpos (logarithmicHeight_pos p q) hheight (by linarith)
        _ ≤ _ := by simpa only [linearForm_abs_eq ha p hq] using hlin p q hq
    have hnorm : (A * (q : ℝ)) ^ (-C) / ((q : ℝ) * Real.log (a : ℝ)) ≤
        |α - (p : ℝ) / q| := by
      apply (div_le_iff₀ (mul_pos hqR hloga)).mpr
      nlinarith
    have hqpow : (q : ℝ) ^ (-(C + 1)) = (q : ℝ) ^ (-C) / (q : ℝ) := by
      rw [show -(C + 1) = -C - 1 by ring, Real.rpow_sub hqR, Real.rpow_one]
    have hrewrite : (A * (q : ℝ)) ^ (-C) / ((q : ℝ) * Real.log (a : ℝ)) =
        (A ^ (-C) / Real.log (a : ℝ)) * (q : ℝ) ^ (-(C + 1)) := by
      rw [Real.mul_rpow hA.le hqR.le, hqpow]
      field_simp
    have hpow := Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg hκC)
    calc
      _ ≤ c₀ * (q : ℝ) ^ (-(C + 1)) := mul_le_mul_of_nonneg_left hpow hc₀.le
      _ ≤ (A ^ (-C) / Real.log (a : ℝ)) * (q : ℝ) ^ (-(C + 1)) :=
        mul_le_mul_of_nonneg_right hc₀A (Real.rpow_nonneg hqR.le _)
      _ = (A * (q : ℝ)) ^ (-C) / ((q : ℝ) * Real.log (a : ℝ)) := hrewrite.symm
      _ ≤ _ := hnorm

/-- X:type follows under exactly the named two-logarithm literature input. -/
theorem finiteType_of_Baker (hBaker : BakerTwoLogs) {a B : ℕ}
    (ha : 2 ≤ a) (hB : 2 ≤ B) (hind : MultiplicativelyIndependent a B) :
    HasFiniteType (logRatio a B) := by
  obtain ⟨C, hC, hlin⟩ := hBaker a B ha hB
  have h := finiteType_bound_of_linearForm_bound ha hB hC
    (fun p q hq => hlin p q hq (linearForm_ne_zero ha hB hind p hq))
  exact ⟨max 2 (C + 1),
    min 1 ((max 2 (1 + logRatio a B)) ^ (-C) / Real.log (a : ℝ)), h⟩

/-- Mathlib's reduced rational Dirichlet approximation, expressed with the
paper's integer numerator and positive natural denominator. -/
theorem exists_reduced_approximation (α : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ p : ℤ, ∃ q : ℕ,
      0 < q ∧ q ≤ Q ∧ p.natAbs.Coprime q ∧
      |α - (p : ℝ) / q| ≤ 1 / ((q : ℝ) * Q) := by
  obtain ⟨z, happ, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ
  have hqR : (0 : ℝ) < z.den := by exact_mod_cast z.den_pos
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  refine ⟨z.num, z.den, z.den_pos, hden, z.reduced, ?_⟩
  calc
    _ = |α - (z : ℝ)| := by rw [Rat.cast_def]
    _ ≤ 1 / (((Q : ℝ) + 1) * z.den) := happ
    _ ≤ _ := one_div_le_one_div_of_le (mul_pos hqR hQR) (by nlinarith)

/-- The exact lower bound for the reduced Dirichlet denominator obtained
from X:type.  Both q and Q are the actual positive integers. -/
theorem denominator_lower_bound {α κ c₀ : ℝ}
    (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q|)
    {p : ℤ} {q Q : ℕ} (hq : 1 ≤ q) (hQ : 1 ≤ Q)
    (happ : |α - (p : ℝ) / q| ≤ 1 / ((q : ℝ) * Q)) :
    (c₀ * (Q : ℝ)) ^ (1 / (κ - 1)) ≤ (q : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hQR : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hkpos : 0 < κ - 1 := by linarith
  have hsmall := (htype p q hq).trans happ
  have hclear := (le_div_iff₀ (mul_pos hqR hQR)).mp hsmall
  have hm := mul_le_mul_of_nonneg_right hclear (Real.rpow_nonneg hqR.le κ)
  have hcancel : (q : ℝ) ^ (-κ) * (q : ℝ) ^ κ = 1 := by
    rw [← Real.rpow_add hqR]
    simp only [neg_add_cancel, Real.rpow_zero]
  have hleft : (c₀ * (q : ℝ) ^ (-κ) * ((q : ℝ) * Q)) * (q : ℝ) ^ κ =
      c₀ * (Q : ℝ) * (q : ℝ) := by
    calc
      _ = (c₀ * (Q : ℝ) * (q : ℝ)) * ((q : ℝ) ^ (-κ) * (q : ℝ) ^ κ) := by ring
      _ = _ := by rw [hcancel, mul_one]
  rw [hleft, one_mul] at hm
  have hb : c₀ * (Q : ℝ) ≤ (q : ℝ) ^ (κ - 1) := by
    rw [Real.rpow_sub hqR, Real.rpow_one]
    exact (le_div_iff₀ hqR).mpr hm
  have hpow := Real.rpow_le_rpow (mul_nonneg hc₀.le hQR.le) hb
    (show 0 ≤ 1 / (κ - 1) by positivity)
  have hright : ((q : ℝ) ^ (κ - 1)) ^ (1 / (κ - 1)) = (q : ℝ) := by
    rw [← Real.rpow_mul hqR.le]
    have hcancel' : (κ - 1) * (1 / (κ - 1)) = (1 : ℝ) := by field_simp
    rw [hcancel', Real.rpow_one]
  rwa [hright] at hpow

/-- The numerator, denominator, coprimality and both quantitative bounds
belong to one and the same Dirichlet approximation. -/
theorem exists_reduced_approximation_with_lower {α κ c₀ : ℝ}
    (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ q : ℕ, 1 ≤ q →
      c₀ * (q : ℝ) ^ (-κ) ≤ |α - (p : ℝ) / q|)
    {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ p : ℤ, ∃ q : ℕ,
      1 ≤ q ∧ q ≤ Q ∧ p.natAbs.Coprime q ∧
      |α - (p : ℝ) / q| ≤ 1 / ((q : ℝ) * Q) ∧
      (c₀ * (Q : ℝ)) ^ (1 / (κ - 1)) ≤ (q : ℝ) := by
  obtain ⟨p, q, hqpos, hqQ, hcop, happ⟩ :=
    exists_reduced_approximation α (by omega : 0 < Q)
  have hq : 1 ≤ q := by omega
  exact ⟨p, q, hq, hqQ, hcop, happ, denominator_lower_bound hκ hc₀ htype hq hQ happ⟩

#print axioms irrational_logRatio_iff
#print axioms finiteType_bound_of_linearForm_bound
#print axioms finiteType_of_Baker
#print axioms exists_reduced_approximation
#print axioms denominator_lower_bound
#print axioms exists_reduced_approximation_with_lower

end LambertDigits.Resonance.Geometry.Converse
