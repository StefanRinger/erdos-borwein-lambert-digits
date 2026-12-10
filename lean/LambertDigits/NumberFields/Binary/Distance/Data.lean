import LambertDigits.Resonance.ZeroBlocks.Definitions
import LambertDigits.Arithmetic.Model.Mertens
import LambertDigits.NumberFields.Binary.Distance.PolynomialGeometry

/-! # Exact finite prime classes for the binary distance argument

the classes partition the actual primes, including
the zero-exponent class. Finite exceptional primes may remain in their
actual classes because the Mertens hypothesis is unchanged by them.
-/
noncomputable section
open Filter Finset
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Binary.Distance

/-- Actual prime exponents and their harmonic class densities. -/
structure ExponentPrimeData (m : ℕ) where
  color : ℕ → Fin (m + 1)
  density : Fin (m + 1) → ℝ
  density_nonneg : ∀ j, 0 ≤ density j
  density_total : (∑ j, density j) = 1
  mertens : ∀ j, LambertDigits.Resonance.ZeroBlocks.ActiveMertens {p | p.Prime ∧ color p = j} (density j)

variable {m : ℕ}
namespace ExponentPrimeData
variable (d : ExponentPrimeData m)

/-- The literal finite prime window `(a,b]`. -/
def window (a b : ℝ) : Finset ℕ :=
  (⌊b⌋₊).primesLE.filter (fun p : ℕ => a < (p : ℝ))

/-- The genuine reciprocal mass of one exponent class in a window. -/
def windowMass (a b : ℝ) (j : Fin (m + 1)) : ℝ :=
  ∑ p ∈ (window a b).filter (fun p => d.color p = j), (p : ℝ)⁻¹

/-- Exact first-prime phases on the prescribed range; no values are
assigned to the exceptional small primes. -/
def PrimeValues (A X : ℝ) (g : ℕ → ℂ) (θ : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → LambertDigits.Collision.lambda X ^ A < (p : ℝ) → (p : ℝ) ≤ X ^ (2 : ℕ) →
    g p = LambertDigits.Collision.ePhase (θ * ((d.color p).val : ℝ))

theorem windowMass_nonneg (a b : ℝ) (j : Fin (m + 1)) : 0 ≤ d.windowMass a b j := by
  apply sum_nonneg
  intro p _
  positivity

theorem sum_windowMass (a b : ℝ) : (∑ j, d.windowMass a b j) = LambertDigits.Arithmetic.Model.primeWindow a b := by
  exact sum_fiberwise (window a b) d.color (fun p => (p : ℝ)⁻¹)

/-- Regrouping the actual finite prime-phase sum loses no class information. -/
theorem window_phase_sum (a b θ : ℝ) :
    (∑ p ∈ window a b, ((p : ℝ)⁻¹ : ℂ) *
      LambertDigits.Collision.ePhase (θ * ((d.color p).val : ℝ))) =
      ∑ j : Fin (m + 1), (d.windowMass a b j : ℂ) *
        LambertDigits.Collision.ePhase (θ * (j.val : ℝ)) := by
  rw [← sum_fiberwise (window a b) d.color]
  apply sum_congr rfl
  intro j _
  rw [windowMass, Complex.ofReal_sum, sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]
  push_cast
  rfl

/-- At each cutoff the Mertens class sum is the literal filtered sum. -/
theorem reciprocal_eq (x : ℝ) (j : Fin (m + 1)) :
    LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum {p | p.Prime ∧ d.color p = j} x =
      ∑ p ∈ (⌊x⌋₊).primesLE.filter (fun p => d.color p = j), (p : ℝ)⁻¹ := by
  unfold LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum
  congr 1
  ext p
  simp only [mem_filter, Nat.mem_primesLE, Set.mem_setOf_eq]
  tauto

/-- Exact subtraction of the two actual class reciprocal sums. -/
theorem windowMass_eq_sub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (j : Fin (m + 1)) :
    d.windowMass a b j =
      LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum {p | p.Prime ∧ d.color p = j} b -
      LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum {p | p.Prime ∧ d.color p = j} a := by
  rw [d.reciprocal_eq, d.reciprocal_eq]
  have hsub : (⌊a⌋₊).primesLE.filter (fun p => d.color p = j) ⊆
      (⌊b⌋₊).primesLE.filter (fun p => d.color p = j) := by
    intro p hp
    exact mem_filter.mpr ⟨Nat.primesLE_mono (Nat.floor_mono hab) (mem_filter.mp hp).1,
      (mem_filter.mp hp).2⟩
  have hset : (window a b).filter (fun p => d.color p = j) =
      (⌊b⌋₊).primesLE.filter (fun p => d.color p = j) \
        (⌊a⌋₊).primesLE.filter (fun p => d.color p = j) := by
    apply Finset.ext
    intro p
    rw [Finset.mem_sdiff]
    simp only [window, Finset.mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨hpb, hp⟩, hap⟩, hc⟩
      refine ⟨⟨⟨hpb, hp⟩, hc⟩, ?_⟩
      rintro ⟨⟨hpa, _⟩, _⟩
      exact (not_le_of_gt hap) ((Nat.le_floor_iff ha).mp hpa)
    · rintro ⟨⟨⟨hpb, hp⟩, hc⟩, hpa⟩
      refine ⟨⟨⟨hpb, hp⟩, lt_of_not_ge ?_⟩, hc⟩
      intro hap
      exact hpa ⟨⟨(Nat.le_floor_iff ha).mpr hap, hp⟩, hc⟩
  rw [windowMass, hset, sum_sdiff_eq_sub hsub]

/-- One uniform additive error and threshold work for every exponent class. -/
theorem exists_window_error :
    ∃ C Y : ℝ, 0 ≤ C ∧ 1 ≤ Y ∧ ∀ a b : ℝ, Y ≤ a → a ≤ b →
      ∀ j, |d.windowMass a b j - d.density j *
        (Real.log (Real.log b) - Real.log (Real.log a))| ≤ C := by
  choose C hC hM using d.mertens
  have hall : ∀ᶠ x : ℝ in atTop, ∀ j,
      |LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum {p | p.Prime ∧ d.color p = j} x -
        d.density j * Real.log (Real.log x)| ≤ C j := by
    exact (Filter.eventually_all.mpr hM)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hall
  refine ⟨2 * ∑ j, C j, max 1 Y, mul_nonneg (by norm_num) (sum_nonneg (fun j _ => hC j)), le_max_left _ _, ?_⟩
  intro a b ha hab j
  have ha0 : 0 ≤ a := zero_le_one.trans ((le_max_left _ _).trans ha)
  have hYa : Y ≤ a := (le_max_right _ _).trans ha
  have hMa := hY a hYa j
  have hMb := hY b (hYa.trans hab) j
  have hCj : C j ≤ ∑ j, C j := single_le_sum (fun k _ => hC k) (mem_univ j)
  rw [d.windowMass_eq_sub a b ha0 hab j]
  calc
    _ = |(LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum {p | p.Prime ∧ d.color p = j} b -
          d.density j * Real.log (Real.log b)) -
        (LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum {p | p.Prime ∧ d.color p = j} a -
          d.density j * Real.log (Real.log a))| := by congr 1; ring
    _ ≤ _ := abs_sub _ _
    _ ≤ 2 * ∑ j, C j := by linarith

end ExponentPrimeData
end LambertDigits.NumberFields.Binary.Distance
