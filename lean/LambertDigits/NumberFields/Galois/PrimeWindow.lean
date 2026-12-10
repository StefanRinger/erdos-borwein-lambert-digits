import LambertDigits.NumberFields.Galois.BlockInequality
import LambertDigits.NumberFields.Galois.CorrelationData
import LambertDigits.PrimeInputs.PrimeSmallHeight

/-! # Mertens masses for arbitrary active subsets of primes -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.NumberFields.Galois

def activeWindow (P : Set ℕ) (a b : ℝ) : Finset ℕ :=
  ((⌊b⌋₊).primesLE.filter (fun p : ℕ => a < (p : ℝ))).filter (fun p => p ∈ P)

def activeWindowMass (P : Set ℕ) (a b : ℝ) : ℝ :=
  ∑ p ∈ activeWindow P a b, (p : ℝ)⁻¹

/-- Exact endpoint difference, including when the window is empty. -/
theorem activeWindowMass_eq_sub (P : Set ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    activeWindowMass P a b =
      LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P b -
        LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P a := by
  have hsub : (⌊a⌋₊).primesLE.filter (fun p => p ∈ P) ⊆
      (⌊b⌋₊).primesLE.filter (fun p => p ∈ P) := by
    intro p hp
    exact mem_filter.mpr ⟨Nat.primesLE_mono (Nat.floor_mono hab)
      (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have heq : activeWindow P a b =
      (⌊b⌋₊).primesLE.filter (fun p => p ∈ P) \
        (⌊a⌋₊).primesLE.filter (fun p => p ∈ P) := by
    ext p : 1
    simp only [activeWindow, Finset.mem_sdiff, Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨hpb, hp⟩, hap⟩, hpP⟩
      refine ⟨⟨⟨hpb, hp⟩, hpP⟩, ?_⟩
      rintro ⟨⟨hpa, _⟩, _⟩
      exact (not_le_of_gt hap) ((Nat.le_floor_iff ha).mp hpa)
    · rintro ⟨⟨⟨hpb, hp⟩, hpP⟩, hpa⟩
      refine ⟨⟨⟨hpb, hp⟩, lt_of_not_ge ?_⟩, hpP⟩
      intro hap
      exact hpa ⟨⟨(Nat.le_floor_iff ha).mpr hap, hp⟩, hpP⟩
  rw [activeWindowMass, heq, sum_sdiff_eq_sub hsub]
  rfl

/-- Subtraction only doubles the additive error. -/
theorem activeWindowMass_error {P : Set ℕ} {κ C a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hMa : |LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P a - κ * Real.log (Real.log a)| ≤ C)
    (hMb : |LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P b - κ * Real.log (Real.log b)| ≤ C) :
    |activeWindowMass P a b - κ * (Real.log (Real.log b) - Real.log (Real.log a))| ≤
      2 * C := by
  rw [activeWindowMass_eq_sub P ha hab]
  calc
    _ = |(LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P b - κ * Real.log (Real.log b)) -
        (LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P a - κ * Real.log (Real.log a))| := by
      congr 1
      ring
    _ ≤ |LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P b - κ * Real.log (Real.log b)| +
        |LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P a - κ * Real.log (Real.log a)| := abs_sub _ _
    _ ≤ 2 * C := by linarith

theorem activeMertens_window {P : Set ℕ} {κ : ℝ}
    (hM : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P κ) :
    ∃ C Y₀ : ℝ, 0 ≤ C ∧ 1 ≤ Y₀ ∧ ∀ a b : ℝ, Y₀ ≤ a → a ≤ b →
      |activeWindowMass P a b - κ * (Real.log (Real.log b) - Real.log (Real.log a))| ≤ C := by
  obtain ⟨C, hC, hM⟩ := hM
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hM
  refine ⟨2 * C, max 1 Y₀, by positivity, le_max_left _ _, ?_⟩
  intro a b ha hab
  have ha0 : 0 ≤ a := zero_le_one.trans ((le_max_left _ _).trans ha)
  have hYa : Y₀ ≤ a := (le_max_right _ _).trans ha
  exact activeWindowMass_error ha0 hab (hY₀ a hYa) (hY₀ b (hYa.trans hab))

/-- The linear mass difference inherits exactly the factor |1−2κ|. -/
theorem imbalance_error {m a κ L E F : ℝ}
    (hL : 0 ≤ L) (hm : |m - L| ≤ E) (ha : |a - κ * L| ≤ F) :
    |1 - 2 * κ| * L - (E + 2 * F) ≤ |m - 2 * a| := by
  have hdiff : |(1 - 2 * κ) * L - (m - 2 * a)| ≤ E + 2 * F := by
    calc
      _ = |-(m - L) + 2 * (a - κ * L)| := by congr 1; ring
      _ ≤ |-(m - L)| + |2 * (a - κ * L)| := abs_add_le _ _
      _ = |m - L| + 2 * |a - κ * L| := by rw [abs_neg, abs_mul]; norm_num
      _ ≤ E + 2 * F := by gcongr
  have htri := abs_add_le ((1 - 2 * κ) * L - (m - 2 * a)) (m - 2 * a)
  rw [sub_add_cancel, abs_mul, abs_of_nonneg hL] at htri
  linarith

theorem primeWindow_partial_distance {P : Set ℕ} {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, ‖g n‖ ≤ 1) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t θ a b Z : ℝ) (hbZ : b ≤ Z)
    (hprime : ∀ p : ℕ, p.Prime → a < (p : ℝ) → (p : ℝ) ≤ b →
      g p = if p ∈ P then LambertDigits.Collision.ePhase θ else 1) :
    |LambertDigits.Arithmetic.Model.primeWindow a b - 2 * activeWindowMass P a b| -
      ‖LambertDigits.PrimeInputs.primeBlockSum χ t a b‖ ≤ LambertDigits.PrimeInputs.distanceSquare g χ t Z := by
  let S := (⌊b⌋₊).primesLE.filter (fun p : ℕ => a < (p : ℝ))
  have hS : S ⊆ (⌊Z⌋₊).primesLE :=
    fun p hp => Nat.primesLE_mono (Nat.floor_mono hbZ) (mem_filter.mp hp).1
  have hvalues : ∀ p ∈ S, g p = if p ∈ P then LambertDigits.Collision.ePhase θ else 1 := by
    intro p hp
    obtain ⟨hpb, hap⟩ := mem_filter.mp hp
    obtain ⟨hpb, hp⟩ := Nat.mem_primesLE.mp hpb
    exact hprime p hp hap ((Nat.le_floor_iff' hp.ne_zero).mp hpb)
  have hsplit := sum_filter_add_sum_filter_not S (fun p => p ∈ P)
    (fun p : ℕ => (p : ℝ)⁻¹)
  have hcomplement : (∑ p ∈ S.filter (fun p => p ∉ P), (p : ℝ)⁻¹) =
      LambertDigits.Arithmetic.Model.primeWindow a b - activeWindowMass P a b := by
    change activeWindowMass P a b +
      (∑ p ∈ S.filter (fun p => p ∉ P), (p : ℝ)⁻¹) =
        LambertDigits.Arithmetic.Model.primeWindow a b at hsplit
    linarith
  have hblock := prime_partial_block_inequality S P χ t θ hvalues
  change LambertDigits.Arithmetic.Model.primeWindow a b - ‖LambertDigits.PrimeInputs.primeBlockSum χ t a b‖ -
    2 * min (activeWindowMass P a b)
      (∑ p ∈ S.filter (fun p => p ∉ P), (p : ℝ)⁻¹) ≤ _ at hblock
  rw [hcomplement] at hblock
  have heq : LambertDigits.Arithmetic.Model.primeWindow a b - ‖LambertDigits.PrimeInputs.primeBlockSum χ t a b‖ -
      2 * min (activeWindowMass P a b)
        (LambertDigits.Arithmetic.Model.primeWindow a b - activeWindowMass P a b) =
      |LambertDigits.Arithmetic.Model.primeWindow a b - 2 * activeWindowMass P a b| -
        ‖LambertDigits.PrimeInputs.primeBlockSum χ t a b‖ := by
    rw [← mass_sub_two_min]
    ring
  rw [heq] at hblock
  exact hblock.trans (LambertDigits.PrimeInputs.sum_distance_summand_le_distance_square hg χ t Z S hS)

#print axioms activeMertens_window
#print axioms imbalance_error
#print axioms primeWindow_partial_distance

end LambertDigits.NumberFields.Galois
