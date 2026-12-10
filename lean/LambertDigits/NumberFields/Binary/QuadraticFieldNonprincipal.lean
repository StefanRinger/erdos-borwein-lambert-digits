import LambertDigits.Partial.QuadraticFieldCharacter
import LambertDigits.NumberFields.Ideals.MomentsExceptions
import LambertDigits.Resonance.ZeroBlocks.Coefficients
import LambertDigits.Applications.Classical.IdealsMertens

/-! # The nonprincipal character of an actual quadratic field

The character constructed from the quadratic minimal polynomial is
nonprincipal: otherwise almost every prime would split, contradicting
the already proved split-prime Mertens coefficient one half.
-/
noncomputable section
open Filter Finset LambertDigits.Applications.Classical
open scoped Classical Topology NumberField
namespace LambertDigits.NumberFields.Binary

/-- The coefficient of an actual harmonic prime asymptotic is unique. -/
theorem activeMertens_coefficient_unique (P : Set ℕ) {a b : ℝ}
    (ha : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P a) (hb : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P b) : a = b := by
  obtain ⟨C, hC, hc⟩ := ha
  obtain ⟨D, hD, hd⟩ := hb
  by_contra hne
  have hab : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have ht : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  obtain ⟨x, hxC, hxD, hx⟩ := (hc.and (hd.and
    ((tendsto_atTop.1 ht) ((C + D + 1) / |a - b|)))).exists
  have he : |(a - b) * Real.log (Real.log x)| ≤ C + D := by
    calc
      _ = |(LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x - b * Real.log (Real.log x)) -
          (LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x - a * Real.log (Real.log x))| := by
            congr 1; ring
      _ ≤ |LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x - b * Real.log (Real.log x)| +
          |LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x - a * Real.log (Real.log x)| := abs_sub _ _
      _ ≤ C + D := by linarith
  have hlog : 0 ≤ Real.log (Real.log x) := (by positivity : 0 ≤ (C + D + 1) / |a - b|).trans hx
  rw [abs_mul, abs_of_nonneg hlog] at he
  have hmul := (div_le_iff₀ hab).mp hx
  nlinarith

/-- Any character detecting the large split primes of a quadratic field
is nonprincipal, including characters whose modulus is not primitive. -/
theorem quadratic_split_character_nonprincipal
    (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (hdegree : Module.finrank ℚ K = 2) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (B : ℝ)
    (hsplit : ∀ p : ℕ, p.Prime → B < (p : ℝ) →
      (p ∈ idealCompletelySplitPrimes K ↔ χ (p : ZMod q) = 1)) : χ ≠ 1 := by
  intro hχ
  let M : ℕ := ⌈max B q⌉₊ + 1
  have hout (p : Nat.Primes) (hp : (p : ℕ) ∉ range M) :
      (p : ℕ) ∈ idealCompletelySplitPrimes K ↔ (p : ℕ) ∈ {r : ℕ | r.Prime} := by
    have hpM : M ≤ (p : ℕ) := by simpa only [mem_range, not_lt] using hp
    have hceil : max B (q : ℝ) < M := by
      have hc : max B (q : ℝ) ≤ (⌈max B (q : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      dsimp [M]
      push_cast
      linarith
    have hBp : B < ((p : ℕ) : ℝ) := (le_max_left _ _).trans_lt (hceil.trans_le (by exact_mod_cast hpM))
    have hqp : q < (p : ℕ) := by
      have hh : (q : ℝ) < ((p : ℕ) : ℝ) := (le_max_right B (q : ℝ)).trans_lt
        (hceil.trans_le (by exact_mod_cast hpM))
      exact_mod_cast hh
    have hcop : (p : ℕ).Coprime q := p.property.coprime_iff_not_dvd.mpr
      (fun h => (not_le_of_gt hqp) (Nat.le_of_dvd hq h))
    have hc : χ ((p : ℕ) : ZMod q) = 1 := by
      rw [hχ]
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hcop)
    simp only [Set.mem_setOf_eq, p.property, iff_true]
    exact (hsplit p p.property hBp).mpr hc
  have hm := LambertDigits.NumberFields.Ideals.primeAbelBound_finite_change
    (idealCompletelySplitPrimes K) {p : ℕ | p.Prime} (range M)
    (1 / (Module.finrank ℚ K : ℝ)) hout (idealCompletelySplitPrimes_primeAbelBound K)
  have he := activeMertens_coefficient_unique {p : ℕ | p.Prime}
    (activeMertens_of_primeAbelBound _ _ hm) LambertDigits.Resonance.ZeroBlocks.activeMertens_all_primes
  rw [hdegree] at he
  norm_num at he

/-- The actual quadratic field supplies a nonprincipal real character
and its complete large-prime splitting law, without an extra hypothesis. -/
theorem exists_nonprincipal_quadratic_field_character
    (K : Type*) [Field K] [NumberField K] (hdegree : Module.finrank ℚ K = 2) :
    ∃ q : ℕ, 0 < q ∧ ∃ χ : DirichletCharacter ℂ q,
      χ.IsQuadratic ∧ χ ≠ 1 ∧ ∃ B : ℝ, ∀ p : ℕ, p.Prime → B < (p : ℝ) →
        (p ∈ idealCompletelySplitPrimes K ↔ χ (p : ZMod q) = 1) := by
  letI : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := hdegree }
  obtain ⟨q, hq, χ, hquad, B, hsplit⟩ := LambertDigits.Partial.existsQuadraticFieldCharacter K hdegree
  exact ⟨q, hq, χ, hquad, quadratic_split_character_nonprincipal K hdegree hq χ B hsplit, B, hsplit⟩

#print axioms quadratic_split_character_nonprincipal
#print axioms exists_nonprincipal_quadratic_field_character
end LambertDigits.NumberFields.Binary
