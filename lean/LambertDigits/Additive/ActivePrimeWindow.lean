import LambertDigits.Additive.ActiveModulus
import LambertDigits.Pisot.Transfer.ActiveScaleWindow

/-! # The genuine rounded active prime window

The existing general logarithmic window-loss theorem is reused. The only
additional finite loss is the possible prime at the rounded lower endpoint.
-/
noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
namespace LambertDigits.Additive.Active

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual rounded active prime window. -/
def primeWindow (w : ℕ → ℕ) (Y : ℝ) : Finset ℕ :=
  LambertDigits.Pisot.Transfer.activeWindowPrimes (fun p => (w p : ℤ))
    (primeCutoff w Y : ℝ) (windowUpper w Y)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual active window mean. -/
def windowMass (w : ℕ → ℕ) (Y : ℝ) : ℝ :=
  ∑ p ∈ primeWindow w Y, (p : ℝ)⁻¹

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the original initial two is removed exactly. -/
theorem activeIndicatorMass (w : ℕ → ℕ) (Y : ℝ) :
    LambertDigits.Pisot.Transfer.activeMass (fun p => (w p : ℤ)) Y = 2 + activeScale w Y := by
  have hfilter : (⌊Y⌋₊).primesLE.filter (fun p => (w p : ℤ) ≠ 0) =
      (⌊Y⌋₊).primesLE.filter (fun p => p ∈ primeSet w) := by
    ext p
    constructor
    · intro hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp'.1, Nat.prime_of_mem_primesLE hp'.1,
        by exact_mod_cast hp'.2⟩
    · intro hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp'.1, by exact_mod_cast hp'.2.2⟩
  simp only [LambertDigits.Pisot.Transfer.activeMass,LambertDigits.Pisot.Transfer.activePrimes,activeScale,
    LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum,hfilter]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), rounding the lower cutoff removes at most one unit of reciprocal mass. -/
theorem activeWindowRoundingLoss (f : ℕ → ℤ) {L U : ℝ} (hU : 0 ≤ U) :
    0 ≤ LambertDigits.Pisot.Transfer.activeWindowMass f L U -
      LambertDigits.Pisot.Transfer.activeWindowMass f (⌈L⌉₊ : ℝ) U ∧
    LambertDigits.Pisot.Transfer.activeWindowMass f L U -
      LambertDigits.Pisot.Transfer.activeWindowMass f (⌈L⌉₊ : ℝ) U ≤ 1 := by
  let A := LambertDigits.Pisot.Transfer.activeWindowPrimes f L U
  let B := LambertDigits.Pisot.Transfer.activeWindowPrimes f (⌈L⌉₊ : ℝ) U
  have hsub : B ⊆ A := by
    intro p hp
    obtain ⟨hpP,hpU,hpL,hpf⟩ := (LambertDigits.Pisot.Transfer.mem_active_window_primes hU p).mp hp
    exact (LambertDigits.Pisot.Transfer.mem_active_window_primes hU p).mpr
      ⟨hpP,hpU,(Nat.le_ceil L).trans_lt hpL,hpf⟩
  have hdiff : A \ B ⊆ {⌈L⌉₊} := by
    intro p hp
    obtain ⟨hpA,hpB⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpP,hpU,hpL,hpf⟩ := (LambertDigits.Pisot.Transfer.mem_active_window_primes hU p).mp hpA
    have hceil : ⌈L⌉₊ ≤ p := Nat.ceil_le.mpr hpL.le
    have hupper : (p : ℝ) ≤ (⌈L⌉₊ : ℝ) := by
      by_contra hn
      exact hpB ((LambertDigits.Pisot.Transfer.mem_active_window_primes hU p).mpr
        ⟨hpP,hpU,lt_of_not_ge hn,hpf⟩)
    have hpceil : p ≤ ⌈L⌉₊ := by exact_mod_cast hupper
    exact Finset.mem_singleton.mpr (Nat.le_antisymm hpceil hceil)
  have hmass : LambertDigits.Pisot.Transfer.activeWindowMass f L U -
      LambertDigits.Pisot.Transfer.activeWindowMass f (⌈L⌉₊ : ℝ) U =
        ∑ p ∈ A \ B, (p : ℝ)⁻¹ := by
    exact (Finset.sum_sdiff_eq_sub hsub).symm
  rw [hmass]
  constructor
  · exact Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))
  · calc
      (∑ p ∈ A \ B, (p : ℝ)⁻¹) ≤ ∑ _p ∈ A \ B, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpP := ((LambertDigits.Pisot.Transfer.mem_active_window_primes hU p).mp
          (Finset.mem_sdiff.mp hp).1).1
        exact inv_le_one_of_one_le₀ (by exact_mod_cast hpP.one_le)
      _ = ((A \ B).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast (Finset.card_le_card hdiff)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the true window is nonnegative. -/
theorem windowMassNonneg (w : ℕ → ℕ) (Y : ℝ) : 0 ≤ windowMass w Y :=
  Finset.sum_nonneg (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg p))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), literal prime-window membership. -/
theorem memPrimeWindow {w : ℕ → ℕ} {Y : ℝ} (hY : 0 ≤ Y) (p : ℕ) :
    p ∈ primeWindow w Y ↔ p.Prime ∧ primeCutoff w Y < p ∧
      (p : ℝ) ≤ windowUpper w Y ∧ w p ≠ 0 := by
  have hU : 0 ≤ windowUpper w Y :=
    Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hY) _
  rw [primeWindow,LambertDigits.Pisot.Transfer.mem_active_window_primes hU]
  constructor
  · rintro ⟨hpP,hpU,hpL,hpf⟩
    exact ⟨hpP,by exact_mod_cast hpL,hpU,by exact_mod_cast hpf⟩
  · rintro ⟨hpP,hpL,hpU,hpf⟩
    exact ⟨hpP,hpU,by exact_mod_cast hpL,by exact_mod_cast hpf⟩

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), every genuine window prime is coprime to Q. -/
theorem windowPrimeCoprimeModulus {w : ℕ → ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    {p : ℕ} (hp : p ∈ primeWindow w Y) : p.Coprime (modulus w Y) := by
  have hp' := (memPrimeWindow hY p).mp hp
  exact primeCoprimeModulus hp'.1 hp'.2.1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the existing analytic loss theorem applied to the literal active window once its explicit geometry holds. -/
theorem activeWindowLossOfGeometry :
    ∃ K X₀ : ℝ, 0 < K ∧ 2 ≤ X₀ ∧
      ∀ (w : ℕ → ℕ) (Y : ℝ),
        1 < activeScale w Y → 1 < Y →
        X₀ ≤ activeScale w Y ^ 12 → X₀ ≤ windowUpper w Y →
        activeScale w Y ^ 12 ≤ windowUpper w Y → windowUpper w Y ≤ Y →
        0 ≤ activeScale w Y - windowMass w Y ∧
        activeScale w Y - windowMass w Y ≤ 16 * Real.log (activeScale w Y) + K := by
  obtain ⟨K,X₀,hK,hX₀,hbound⟩ := LambertDigits.Pisot.Transfer.exists_active_window_loss_log_bound
  refine ⟨K+1,X₀,by linarith,hX₀,?_⟩
  intro w Y hξ hY hXL hXU hLU hUY
  have hY0 : 0 < Y := lt_trans zero_lt_one hY
  have hN0 := sampleScalePos (w := w) hY0
  have hU0 : 0 ≤ windowUpper w Y := (Real.rpow_pos_of_pos hN0 _).le
  have hbound' := hbound (fun p => (w p : ℤ)) (activeScale w Y) (sampleScale w Y) Y
    hξ hY (outputScaleLeSample hY0.le) hXL hXU hLU hUY
  rw [activeIndicatorMass] at hbound'
  change 2 + activeScale w Y - 2 -
    LambertDigits.Pisot.Transfer.activeWindowMass (fun p => (w p : ℤ)) (activeScale w Y ^ 12)
      (windowUpper w Y) ≤ 16 * Real.log (activeScale w Y) + K at hbound'
  have hround := activeWindowRoundingLoss (fun p => (w p : ℤ))
    (L := activeScale w Y ^ 12) hU0
  have hsubset : primeWindow w Y ⊆ LambertDigits.Pisot.Transfer.activePrimes (fun p => (w p : ℤ)) Y := by
    intro p hp
    have hp' := (memPrimeWindow hY0.le p).mp hp
    exact (LambertDigits.Pisot.Transfer.mem_active_primes hY0.le p).mpr
      ⟨hp'.1,hp'.2.2.1.trans hUY,by exact_mod_cast hp'.2.2.2⟩
  have hupper : windowMass w Y ≤ activeScale w Y := by
    have h : (∑ p ∈ primeWindow w Y, (p : ℝ)⁻¹) ≤
        ∑ p ∈ LambertDigits.Pisot.Transfer.activePrimes (fun p => (w p : ℤ)) Y, (p : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))
    have he := activeIndicatorMass w Y
    dsimp only [LambertDigits.Pisot.Transfer.activeMass] at he
    dsimp only [windowMass]
    linarith
  change 0 ≤ activeScale w Y - windowMass w Y ∧ _
  constructor
  · linarith
  · have hroundBound := hround.2
    change LambertDigits.Pisot.Transfer.activeWindowMass (fun p => (w p : ℤ)) (activeScale w Y ^ 12)
      (windowUpper w Y) - windowMass w Y ≤ 1 at hroundBound
    linarith

end LambertDigits.Additive.Active
#print axioms LambertDigits.Additive.Active.activeWindowRoundingLoss
#print axioms LambertDigits.Additive.Active.activeWindowLossOfGeometry
