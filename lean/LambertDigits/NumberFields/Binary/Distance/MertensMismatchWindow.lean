import LambertDigits.NumberFields.Binary.Distance.RealMismatch
import LambertDigits.NumberFields.Binary.Distance.Scales

/-! # A genuine positive Mertens subclass in the common mismatch window

Case IV. A fixed positive subclass contributes a fixed
positive fraction of lambda in the literal common prime window. Both
endpoints are independent of the character chosen later.
-/
noncomputable section
open Filter Finset
open scoped Classical Topology BigOperators
namespace LambertDigits.NumberFields.Binary.Distance

/-- The selected primes in the actual half-open reciprocal window. -/
def primeSetWindow (P : Set ℕ) (Q U : ℝ) : Finset ℕ :=
  (⌊U⌋₊).primesLE.filter (fun p : ℕ => Q < (p : ℝ) ∧ p ∈ P)

/-- Its literal harmonic mass. -/
def primeSetWindowMass (P : Set ℕ) (Q U : ℝ) : ℝ :=
  ∑ p ∈ primeSetWindow P Q U, (p : ℝ)⁻¹

theorem primeSetWindowMass_eq_sub (P : Set ℕ) {Q U : ℝ} (hQ : 0 ≤ Q) (hQU : Q ≤ U) :
    primeSetWindowMass P Q U = LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P U -
      LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P Q := by
  have hsub : (⌊Q⌋₊).primesLE.filter (fun p => p ∈ P) ⊆
      (⌊U⌋₊).primesLE.filter (fun p => p ∈ P) := by
    intro p hp
    exact mem_filter.mpr ⟨Nat.primesLE_mono (Nat.floor_mono hQU) (mem_filter.mp hp).1,
      (mem_filter.mp hp).2⟩
  have hset : primeSetWindow P Q U = (⌊U⌋₊).primesLE.filter (fun p => p ∈ P) \
      (⌊Q⌋₊).primesLE.filter (fun p => p ∈ P) := by
    apply Finset.ext
    intro p
    rw [Finset.mem_sdiff]
    simp only [primeSetWindow, mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hpb, hp⟩, hQp, hP⟩
      refine ⟨⟨⟨hpb, hp⟩, hP⟩, ?_⟩
      rintro ⟨⟨hpQ, _⟩, _⟩
      exact (not_le_of_gt hQp) ((Nat.le_floor_iff hQ).mp hpQ)
    · rintro ⟨⟨⟨hpb, hp⟩, hP⟩, hnot⟩
      refine ⟨⟨hpb, hp⟩, lt_of_not_ge ?_, hP⟩
      intro hpQ
      exact hnot ⟨⟨(Nat.le_floor_iff hQ).mpr hpQ, hp⟩, hP⟩
  rw [primeSetWindowMass, hset, sum_sdiff_eq_sub hsub]
  rfl

/-- The true common window has a positive linear mass for every fixed positive class. -/
theorem positive_mertens_small_window (P : Set ℕ) {κ : ℝ} (hκ : 0 < κ)
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P κ) :
    ∀ᶠ X : ℝ in atTop,
      (κ / 16) * LambertDigits.Collision.lambda X ≤
        primeSetWindowMass P (LambertDigits.PrimeInputs.modulusBound X) (LambertDigits.PrimeInputs.smallUpperBound X) := by
  obtain ⟨C, hC, hM⟩ := hM
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hM
  filter_upwards [LambertDigits.PrimeInputs.modulus_bound_tendsto.eventually_ge_atTop Y,
    LambertDigits.PrimeInputs.small_upper_bound_tendsto.eventually_ge_atTop Y,
    LambertDigits.Collision.lambda_tendsto.eventually_ge_atTop (32 * C / κ),
    LambertDigits.Collision.lambda_tendsto.eventually_gt_atTop 0,
    eventually_gt_atTop (1 : ℝ), eventually_small_log_length_lower]
    with X hQ hU hlarge hl hX hlength
  have hQU := LambertDigits.PrimeInputs.modulus_bound_le_small_upper_bound hX hl.le
  have hQ0 : 0 ≤ LambertDigits.PrimeInputs.modulusBound X :=
    Real.rpow_nonneg (Real.log_pos hX).le _
  rw [primeSetWindowMass_eq_sub P hQ0 hQU]
  have hupper := (abs_le.mp (hY (LambertDigits.PrimeInputs.modulusBound X) hQ)).2
  have hlower := (abs_le.mp (hY (LambertDigits.PrimeInputs.smallUpperBound X) hU)).1
  have hCscale := (div_le_iff₀ hκ).mp hlarge
  have hκlength := mul_le_mul_of_nonneg_left hlength hκ.le
  nlinarith

/-- A nonzero quadratic value different from the actual parity sign is its negative. -/
theorem quadratic_mismatch_eq_neg {q p : ℕ} (hq : 0 < q) (hp : p.Prime) (hpq : q < p)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (j : ℕ)
    (hne : χ (p : ZMod q) ≠ (-1 : ℂ) ^ j) :
    χ (p : ZMod q) = -((-1 : ℂ) ^ j) := by
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr
    (fun hd => (not_le_of_gt hpq) (Nat.le_of_dvd hq hd))
  have hnz : χ (p : ZMod q) ≠ 0 := MulChar.apply_ne_zero_iff.mpr
    ((ZMod.isUnit_iff_coprime _ _).mpr hcop)
  rcases Nat.even_or_odd j with he | ho
  · rw [he.neg_one_pow] at hne ⊢
    exact ((hχ (p : ZMod q)).resolve_left hnz).resolve_left hne
  · rw [ho.neg_one_pow] at hne ⊢
    simpa only [neg_neg] using ((hχ (p : ZMod q)).resolve_left hnz).resolve_right hne

#print axioms positive_mertens_small_window
#print axioms quadratic_mismatch_eq_neg
end LambertDigits.NumberFields.Binary.Distance
