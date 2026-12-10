import LambertDigits.Partial.CharacterPrimeWindows
import LambertDigits.NumberFields.Galois.PrimeWindow

/-! # Character-case consequences of the already available bounded prime block -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace LambertDigits.Partial
set_option backward.isDefEq.respectTransparency false

/-- Paper: def:half-character-case (Definition E.17), the actual
long prime block consumed from the existing prime-only input. -/
def characterBlockPrimes (X : ℝ) : Finset ℕ :=
  (⌊X⌋₊).primesLE.filter (fun p : ℕ => LambertDigits.PrimeInputs.blockLowerBound X < (p : ℝ))

/-- Paper: def:half-character-case (Definition E.17), the untwisted
character reciprocal sum on the literal long prime block. -/
def characterPrimeBlock {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) : ℂ :=
  ∑ p ∈ characterBlockPrimes X, star (χ (p : ZMod q)) / (p : ℂ)

/-- Paper: def:half-character-case (Definition E.17), the actual
minus-set mass on the same long prime block. -/
def characterMinusBlock {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℝ) : ℝ :=
  ∑ p ∈ characterBlockPrimes X, characterMinusTerm χ p

/-- Paper: def:half-character-case (Definition E.17), every prime
in the growing block is eventually coprime to a fixed positive modulus. -/
theorem characterBlockEventuallyCoprime {q : ℕ} (hq : 0 < q) :
    ∀ᶠ X : ℝ in atTop, ∀ p ∈ characterBlockPrimes X, p.Coprime q := by
  filter_upwards [LambertDigits.PrimeInputs.block_lower_bound_tendsto.eventually_ge_atTop (q : ℝ)]
    with X hX
  intro p hp
  obtain ⟨hpprime, hpgt⟩ := mem_filter.mp hp
  have hqp : q < p := by exact_mod_cast hX.trans_lt hpgt
  exact Nat.coprime_of_lt_prime hq.ne' hqp (Nat.mem_primesLE.mp hpprime).2

/-- Paper: def:half-character-case (Definition E.17), exact
agreement of the active indicator sum with the existing Mertens window. -/
theorem characterBlockActiveMass (P : Set ℕ) (X : ℝ) :
    (∑ p ∈ characterBlockPrimes X, primeSetReciprocalTerm P p) =
      LambertDigits.NumberFields.Galois.activeWindowMass P (LambertDigits.PrimeInputs.blockLowerBound X) X := by
  unfold LambertDigits.NumberFields.Galois.activeWindowMass LambertDigits.NumberFields.Galois.activeWindow
  rw [sum_filter]
  apply sum_congr rfl
  intro p hp
  have hprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  simp only [primeSetReciprocalTerm, hprime, true_and]

/-- Paper: def:half-character-case (Definition E.17), a bounded
nonprincipal real-character prime block forces divergence of the actual
minus-set mass. The block bound is the existing prime-only input at t=0. -/
theorem characterMinusBlockTendstoOfBoundedTwist {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)
    (hbound : ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, ‖characterPrimeBlock χ X‖ ≤ C) :
    Tendsto (characterMinusBlock χ) atTop atTop := by
  obtain ⟨C, hC⟩ := hbound
  apply tendsto_atTop.mpr
  intro M
  filter_upwards [characterBlockEventuallyCoprime hq, hC,
    LambertDigits.PrimeInputs.eventually_block_primeWindow_lower,
    LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop (16 * M + 8 * C)]
    with X hcop hnorm hmass hlarge
  have hid : characterPrimeBlock χ X =
      ((LambertDigits.Arithmetic.Model.primeWindow (LambertDigits.PrimeInputs.blockLowerBound X) X -
        2 * characterMinusBlock χ X : ℝ) : ℂ) :=
    realCharacterPrimeWindowIdentity χ hχ (characterBlockPrimes X)
      (fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2) hcop
  rw [hid, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hupper := (abs_le.mp hnorm).2
  nlinarith

/-- Paper: def:half-character-case (Definition E.17), the minus
primes of a real character with the existing bounded prime-twist input
have divergent reciprocal mass. -/
theorem characterMinusNotSummableOfBoundedTwist {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)
    (hbound : ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, ‖characterPrimeBlock χ X‖ ≤ C) :
    ¬ Summable (characterMinusTerm χ) := by
  intro hs
  have hupper (X : ℝ) : characterMinusBlock χ X ≤ ∑' p, characterMinusTerm χ p := by
    apply hs.sum_le_tsum
    intro p hp
    unfold characterMinusTerm primeSetReciprocalTerm
    split_ifs <;> positivity
  obtain ⟨X, hX⟩ :=
    (characterMinusBlockTendstoOfBoundedTwist hq χ hχ hbound).eventually_gt_atTop
      (∑' p, characterMinusTerm χ p) |>.exists
  exact (not_lt_of_ge (hupper X)) hX

/-- Paper: def:half-character-case (Definition E.17), the exact
active Mertens coefficient is one half when its real-character mismatch
is summable and the existing prime-only twist block is bounded. -/
theorem characterDensityHalfOfBoundedTwist {P : Set ℕ} {κ : ℝ}
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P κ) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic)
    (hs : Summable (characterMismatchTerm P χ))
    (hbound : ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, ‖characterPrimeBlock χ X‖ ≤ C) :
    κ = 1 / 2 := by
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨D, Y, hD, hY, hactive⟩ := LambertDigits.NumberFields.Galois.activeMertens_window hM
  obtain ⟨Z, hZ, hfull⟩ := LambertDigits.Arithmetic.Model.mertens_window_threshold 1 zero_lt_one
  let T := ∑' p, characterMismatchTerm P χ p
  by_contra hhalf
  have hbias : 0 < |1 - 2 * κ| := by
    apply abs_pos.mpr
    intro hz
    apply hhalf
    linarith
  have hevent : ∀ᶠ X : ℝ in atTop, False := by
    filter_upwards [characterBlockEventuallyCoprime hq, hC,
      LambertDigits.PrimeInputs.block_lower_bound_tendsto.eventually_ge_atTop (max Y Z),
      eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_ge_atTop 0,
      LambertDigits.PrimeInputs.lambda_tendsto.eventually_gt_atTop
        ((4 * (C + 2 * T + 1 + 2 * D)) / |1 - 2 * κ|)]
      with X hcop hnorm hcut hX hlog hlam hlarge
    have hord : LambertDigits.PrimeInputs.blockLowerBound X ≤ X :=
      LambertDigits.PrimeInputs.exp_log_rpow_le_self (zero_lt_one.trans hX) hlog (by norm_num)
    have hlogWindow : Real.log (Real.log X) -
        Real.log (Real.log (LambertDigits.PrimeInputs.blockLowerBound X)) = LambertDigits.Collision.lambda X / 4 := by
      rw [LambertDigits.PrimeInputs.blockLowerBound, LambertDigits.PrimeInputs.log_log_exp_log_rpow hX]
      unfold LambertDigits.Collision.lambda
      ring
    have hfullX := hfull _ _ ((le_max_right Y Z).trans hcut) hord
    have hactiveX := hactive _ _ ((le_max_left Y Z).trans hcut) hord
    rw [hlogWindow] at hfullX hactiveX
    have himbalance := LambertDigits.NumberFields.Galois.imbalance_error (by positivity : 0 ≤ LambertDigits.Collision.lambda X / 4)
      hfullX hactiveX
    have hfinite := realCharacterActiveImbalanceBound P χ hχ hs (characterBlockPrimes X)
      (fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2) hcop
    rw [characterBlockActiveMass] at hfinite
    change |LambertDigits.Arithmetic.Model.primeWindow (LambertDigits.PrimeInputs.blockLowerBound X) X -
      2 * LambertDigits.NumberFields.Galois.activeWindowMass P (LambertDigits.PrimeInputs.blockLowerBound X) X| ≤
      ‖characterPrimeBlock χ X‖ + 2 * T at hfinite
    have hfinal := himbalance.trans (hfinite.trans (add_le_add hnorm (le_refl (2 * T))))
    have hstrict := (div_lt_iff₀ hbias).mp hlarge
    nlinarith
  obtain ⟨X, hX⟩ := hevent.exists
  exact hX

end LambertDigits.Partial
