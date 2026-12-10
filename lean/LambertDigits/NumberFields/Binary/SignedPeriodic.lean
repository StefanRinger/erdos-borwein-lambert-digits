import LambertDigits.NumberFields.Binary.Law.SourceDecomposition
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Algebra.Group.Units.Equiv

/-! # The exact zero mean of signed periodic local marks

In Case II, a fixed small-prime part is extracted by
`gcd n N`. Multiplication by a unit modulo `2*q*N` preserves that part and
parity, and multiplies its remaining character by the unit character. Thus
every bounded weight depending on the local part and parity has zero signed
period mean. This argument includes even conductors and zero local marks.
-/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Binary

/-- A common period retains parity, the local part, and the character quotient. -/
def signedPeriod (q N : ℕ) : ℕ := 2 * q * N

instance signedPeriod_neZero (q N : ℕ) [NeZero q] [NeZero N] :
    NeZero (signedPeriod q N) := ⟨by unfold signedPeriod; exact Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (NeZero.ne q)) (NeZero.ne N)⟩

/-- The signed local test, for an arbitrary weight of the local part and parity. -/
def gcdSignedTest (q N : ℕ) (χ : DirichletCharacter ℂ q)
    (W : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  W (Nat.gcd n N) (n % 2) * χ ((n / Nat.gcd n N : ℕ) : ZMod q)

lemma signedPeriod_pos {q N : ℕ} (hq : 0 < q) (hN : 0 < N) :
    0 < signedPeriod q N := by unfold signedPeriod; positivity
lemma two_dvd_signedPeriod (q N : ℕ) : 2 ∣ signedPeriod q N := by
  unfold signedPeriod; exact dvd_mul_of_dvd_left (dvd_mul_right 2 q) N
lemma level_dvd_signedPeriod (q N : ℕ) : q ∣ signedPeriod q N := by
  unfold signedPeriod; exact dvd_mul_of_dvd_left (dvd_mul_left q 2) N
lemma local_dvd_signedPeriod (q N : ℕ) : N ∣ signedPeriod q N := by
  unfold signedPeriod; exact dvd_mul_left N (2 * q)
lemma quotientLevel_dvd_signedPeriod {q N A : ℕ} (hA : A ∣ N) :
    q * A ∣ signedPeriod q N := by
  unfold signedPeriod
  exact (Nat.mul_dvd_mul_left q hA).trans (by
    refine ⟨2, ?_⟩; ring)

/-- Removing the same nonzero divisor preserves the correctly enlarged modulus. -/
lemma quotient_modEq {q A m n : ℕ} (hA : 0 < A) (hm : A ∣ m) (hn : A ∣ n)
    (heq : m ≡ n [MOD q * A]) : m / A ≡ n / A [MOD q] := by
  apply Nat.ModEq.mul_right_cancel' hA.ne'
  simpa only [Nat.div_mul_cancel hm, Nat.div_mul_cancel hn] using heq

/-- Congruence modulo the full period preserves the actual signed test. -/
theorem gcdSignedTest_eq_of_modEq {q N : ℕ} (hN : 0 < N)
    (χ : DirichletCharacter ℂ q) (W : ℕ → ℕ → ℂ) {m n : ℕ}
    (h : m ≡ n [MOD signedPeriod q N]) :
    gcdSignedTest q N χ W m = gcdSignedTest q N χ W n := by
  have hg : Nat.gcd m N = Nat.gcd n N :=
    (h.of_dvd (local_dvd_signedPeriod q N)).gcd_eq
  have hp : m % 2 = n % 2 := h.of_dvd (two_dvd_signedPeriod q N)
  have hdiv : Nat.gcd n N ∣ m := by rw [← hg]; exact Nat.gcd_dvd_left m N
  have hr := quotient_modEq (Nat.gcd_pos_of_pos_right n hN) hdiv
    (Nat.gcd_dvd_left n N)
    (h.of_dvd (quotientLevel_dvd_signedPeriod (Nat.gcd_dvd_right n N)))
  unfold gcdSignedTest
  rw [hg, hp, (ZMod.natCast_eq_natCast_iff _ _ q).mpr hr]

theorem gcdSignedTest_periodic {q N : ℕ} (hN : 0 < N)
    (χ : DirichletCharacter ℂ q) (W : ℕ → ℕ → ℂ) :
    Function.Periodic (gcdSignedTest q N χ W) (signedPeriod q N) := by
  intro n
  apply gcdSignedTest_eq_of_modEq hN
  simp [Nat.ModEq]

/-- Unit multiplication preserves the local divisor and parity. -/
theorem gcdSignedTest_mul {q N : ℕ} (hN : 0 < N)
    (χ : DirichletCharacter ℂ q) (W : ℕ → ℕ → ℂ) (u n : ℕ)
    (hu : u.Coprime (signedPeriod q N)) :
    gcdSignedTest q N χ W (u * n) =
      χ (u : ZMod q) * gcdSignedTest q N χ W n := by
  have hcop := hu.of_dvd_right (local_dvd_signedPeriod q N)
  have hg : Nat.gcd (u * n) N = Nat.gcd n N := by
    simpa only [Nat.gcd_comm] using hcop.gcd_mul_left_cancel_right n
  have ho : u % 2 = 1 := Nat.odd_iff.mp
    ((hu.of_dvd_right (two_dvd_signedPeriod q N)).odd_of_right)
  have hp : (u * n) % 2 = n % 2 := by rw [Nat.mul_mod, ho, one_mul, Nat.mod_mod]
  have hquot : u * n / Nat.gcd n N = u * (n / Nat.gcd n N) :=
    Nat.mul_div_assoc u (Nat.gcd_dvd_left n N)
  unfold gcdSignedTest
  rw [hg, hp, hquot, Nat.cast_mul, map_mul]
  ring

/-- The period sum of every nonprincipal signed local test vanishes exactly. -/
theorem gcdSignedTest_period_sum_eq_zero {q N : ℕ} [NeZero q] [NeZero N]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (W : ℕ → ℕ → ℂ) :
    (∑ z : ZMod (signedPeriod q N), gcdSignedTest q N χ W z.val) = 0 := by
  have hN := NeZero.pos N
  let ψ := χ.changeLevel (level_dvd_signedPeriod q N)
  have hψ : ψ ≠ 1 := by
    intro he
    exact hχ ((DirichletCharacter.changeLevel_eq_one_iff _).mp he)
  obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hψ
  have hcop : u.val.val.Coprime (signedPeriod q N) :=
    (ZMod.isUnit_iff_coprime _ _).mp (by simpa using u.isUnit)
  have hχu : ψ u = χ (u.val.val : ZMod q) := by
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
    rw [ZMod.cast_eq_val]
  have hcov (z : ZMod (signedPeriod q N)) :
      gcdSignedTest q N χ W ((u : ZMod (signedPeriod q N)) * z).val =
        ψ u * gcdSignedTest q N χ W z.val := by
    rw [hχu]
    have he : ((u : ZMod (signedPeriod q N)) * z).val ≡ u.val.val * z.val
        [MOD signedPeriod q N] := by simp [Nat.ModEq, ZMod.val_mul]
    rw [gcdSignedTest_eq_of_modEq hN χ W he]
    exact gcdSignedTest_mul hN χ W _ _ hcop
  have hs := Equiv.sum_comp (Units.mulLeft u)
    (fun z : ZMod (signedPeriod q N) => gcdSignedTest q N χ W z.val)
  change (∑ z : ZMod (signedPeriod q N),
    gcdSignedTest q N χ W ((u : ZMod (signedPeriod q N)) * z).val) = _ at hs
  simp_rw [hcov] at hs
  rw [← Finset.mul_sum] at hs
  have hz : (ψ u - 1) * (∑ z : ZMod (signedPeriod q N),
      gcdSignedTest q N χ W z.val) = 0 := by linear_combination hs
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hu)

/-- Uniform boundedness is retained by the exact signed periodic test. -/
theorem norm_gcdSignedTest_le_one {q N : ℕ} (χ : DirichletCharacter ℂ q)
    (W : ℕ → ℕ → ℂ) (hW : ∀ a b, ‖W a b‖ ≤ 1) (n : ℕ) :
    ‖gcdSignedTest q N χ W n‖ ≤ 1 := by
  rw [gcdSignedTest, norm_mul]
  exact (mul_le_mul (hW _ _) (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

#print axioms gcdSignedTest_period_sum_eq_zero
#print axioms gcdSignedTest_periodic
end LambertDigits.NumberFields.Binary
