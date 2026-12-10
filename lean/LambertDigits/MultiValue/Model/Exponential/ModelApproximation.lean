import LambertDigits.MultiValue.Model.Exponential.Model
import LambertDigits.Sieve.PrimeClasses
import LambertDigits.Sieve.SmallAtomsProof
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.ModelComparison

/-! # The full multivalue count model

The construction uses the existing finite-color prime model. The same
coupling compares all classes at once, so the error is `4 / xi^4`
without a factor for the number of classes. This file identifies the
literal class-filtered counts and their full independent Poisson law.
-/

noncomputable section
open Finset Filter Real
open LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.ZeroBlocks
open scoped Classical Topology BigOperators
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.MultiValue.Model.Exponential.ModelData

variable {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a} (C : ModelData d)

/-- the union of all active primes in the actual window.
-/
def allPrimes (Y : ℕ) : Finset ℕ := activePrimeWindow d.P₀ (C.w Y) (C.z Y)

/-- every prime in one class belongs to the full window.
-/
theorem primes_subset_allPrimes (Y : ℕ) (b : Fin rank) :
    C.primes Y b ⊆ C.allPrimes Y := by
  intro p hp
  obtain ⟨hpp, hclass, hlo, hhi⟩ :=
    (mem_activePrimeWindow (d.P b) (C.w Y) p (C.z Y)).mp hp
  exact (mem_activePrimeWindow d.P₀ (C.w Y) p (C.z Y)).mpr
    ⟨hpp, ⟨b, hclass⟩, hlo, hhi⟩

/-- each active prime has its unique original class.
The choice is made only on the finite active window.
-/
def primeColor (Y : ℕ) (p : ↥(C.allPrimes Y)) : Fin rank :=
  Classical.choose
    ((mem_activePrimeWindow d.P₀ (C.w Y) p.val (C.z Y)).mp p.property).2.1

/-- the selected class really contains the prime.
-/
theorem primeColor_mem (Y : ℕ) (p : ↥(C.allPrimes Y)) :
    p.val ∈ d.P (C.primeColor Y p) :=
  Classical.choose_spec
    ((mem_activePrimeWindow d.P₀ (C.w Y) p.val (C.z Y)).mp p.property).2.1

/-- disjointness identifies each color with the literal
class filter, including classes with no primes in the window.
-/
theorem primeColor_eq_iff (Y : ℕ) (p : ↥(C.allPrimes Y)) (b : Fin rank) :
    C.primeColor Y p = b ↔ p.val ∈ C.primes Y b := by
  constructor
  · intro h
    obtain ⟨hpp, _, hlo, hhi⟩ :=
      (mem_activePrimeWindow d.P₀ (C.w Y) p.val (C.z Y)).mp p.property
    apply (mem_activePrimeWindow (d.P b) (C.w Y) p.val (C.z Y)).mpr
    exact ⟨hpp, h ▸ C.primeColor_mem Y p, hlo, hhi⟩
  · intro hp
    exact d.class_unique (C.primeColor_mem Y p)
      ((mem_activePrimeWindow (d.P b) (C.w Y) p.val (C.z Y)).mp hp).2.1

/-- the reversed equality is convenient for the
existing colored-prime summation formula.
-/
theorem eq_primeColor_iff (Y : ℕ) (p : ↥(C.allPrimes Y)) (b : Fin rank) :
    b = C.primeColor Y p ↔ p.val ∈ C.primes Y b := by
  rw [eq_comm, C.primeColor_eq_iff]

/-- filtering the full window by a class recovers it.
-/
theorem filter_allPrimes_class (Y : ℕ) (b : Fin rank) :
    (C.allPrimes Y).filter (fun p => p ∈ C.primes Y b) = C.primes Y b := by
  ext p
  simp only [mem_filter]
  exact ⟨And.right, fun hp => ⟨C.primes_subset_allPrimes Y b hp, hp⟩⟩

/-- the generic colored mean is the actual class mean.
-/
theorem colorMean_eq_mean (Y : ℕ) (b : Fin rank) :
    LambertDigits.Sieve.PrimeClasses.colorMean (C.allPrimes Y) (C.primeColor Y) b =
      C.mean Y b := by
  unfold LambertDigits.Sieve.PrimeClasses.colorMean
  simp_rw [C.eq_primeColor_iff]
  rw [Finset.sum_coe_sort (C.allPrimes Y)
    (fun p : ℕ => if p ∈ C.primes Y b then (p : ℝ)⁻¹ else 0),
    ← Finset.sum_filter, C.filter_allPrimes_class]
  rfl

/-- the original natural-shift coordinates and the actual
finite offset coordinates agree without adding or removing a class.
-/
def colorCoordinateEquiv (Y : ℕ) :
    (↥(range (C.D Y * (C.J Y + 1) + 1)) × Fin rank) ≃
      (C.ReadOffset Y × Fin rank) where
  toFun tb := (⟨tb.1.val, mem_range.mp tb.1.property⟩, tb.2)
  invFun tb := (⟨tb.1.val, mem_range.mpr tb.1.isLt⟩, tb.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- an exact bijection of complete count vectors.
-/
def colorVectorEquiv (Y : ℕ) :
    ((↥(range (C.D Y * (C.J Y + 1) + 1)) × Fin rank) → ℕ) ≃ C.Source Y where
  toFun v tb := v (⟨tb.1.val, mem_range.mpr tb.1.isLt⟩, tb.2)
  invFun v tb := v (⟨tb.1.val, mem_range.mp tb.1.property⟩, tb.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- the actual class-filtered counts are exactly the
existing full colored-prime counts under the coordinate bijection.
-/
theorem counts_eq_colorVector (Y n : ℕ) :
    C.counts Y n = C.colorVectorEquiv Y
      (LambertDigits.Sieve.PrimeClasses.colorCount
        (range (C.D Y * (C.J Y + 1) + 1)) (C.allPrimes Y) (C.primeColor Y) n) := by
  funext tb
  dsimp only [counts, colorVectorEquiv, Equiv.coe_fn_mk,
    LambertDigits.Sieve.PrimeClasses.colorCount, LambertDigits.Sieve.PrimeClasses.colorSum,
    LambertDigits.Arithmetic.Model.ModelImport.primePatterns]
  simp_rw [C.eq_primeColor_iff]
  rw [Finset.sum_coe_sort (C.allPrimes Y)
    (fun p : ℕ => if p ∈ C.primes Y tb.2 then
      (if p ∣ n + (tb.1 : ℕ) then (1 : ℕ) else 0) else 0),
    ← Finset.sum_filter, C.filter_allPrimes_class,
    ← Finset.sum_filter]
  simp

/-- the arithmetic AP mass is exactly the image of the
uniform original integer source, with no change of residue convention.
-/
theorem apLaw_colorVector (Y : ℕ) (s : Fin (C.Q Y))
    (hS : (LambertDigits.Arithmetic.Model.ModelImport.probe (C.scale Y : ℝ) (C.Q Y) s).Nonempty)
    (v : (↥(range (C.D Y * (C.J Y + 1) + 1)) × Fin rank) → ℕ) :
    apLaw (C.counts Y) (C.scale Y) (C.Q Y) s.val (C.colorVectorEquiv Y v) =
      ((LambertDigits.Arithmetic.Model.DiscreteDistribution.uniformFinsetLaw
        (LambertDigits.Arithmetic.Model.ModelImport.probe (C.scale Y : ℝ) (C.Q Y) s) hS).image
        (LambertDigits.Sieve.PrimeClasses.colorCount
          (range (C.D Y * (C.J Y + 1) + 1)) (C.allPrimes Y) (C.primeColor Y))).mass v := by
  rw [LambertDigits.Arithmetic.Model.DiscreteDistribution.uniform_finset_law_image_mass,
    LambertDigits.Resonance.Geometry.Converse.ModelComparison.probe_eq_apClass]
  unfold apLaw
  congr 2
  apply congrArg Finset.card
  ext n
  simp only [mem_filter, C.counts_eq_colorVector,
    (C.colorVectorEquiv Y).injective.eq_iff]

/-- all class means and all independent Poisson
coordinates are preserved under the exact count-vector bijection.
-/
theorem reference_colorVector (Y : ℕ)
    (v : (↥(range (C.D Y * (C.J Y + 1) + 1)) × Fin rank) → ℕ) :
    C.reference Y (C.colorVectorEquiv Y v) =
      (LambertDigits.Sieve.PrimeClasses.colorPoissonLaw
        (range (C.D Y * (C.J Y + 1) + 1)) (C.allPrimes Y) (C.primeColor Y)).mass v := by
  change (∏ tb : C.ReadOffset Y × Fin rank,
      LambertDigits.Digits.Foundation.PoissonCells.poissonWeight (C.mean Y tb.2)
        (C.colorVectorEquiv Y v tb)) =
    ∏ tb : ↥(range (C.D Y * (C.J Y + 1) + 1)) × Fin rank,
      LambertDigits.Arithmetic.Model.PaperParameter.poissonMass
        (LambertDigits.Sieve.PrimeClasses.colorMean (C.allPrimes Y) (C.primeColor Y) tb.2) (v tb)
  simp_rw [C.colorMean_eq_mean]
  have h := (C.colorCoordinateEquiv Y).prod_comp
    (fun tb : C.ReadOffset Y × Fin rank =>
      LambertDigits.Digits.Foundation.PoissonCells.poissonWeight (C.mean Y tb.2) (C.colorVectorEquiv Y v tb))
  simpa only [colorCoordinateEquiv, colorVectorEquiv, Equiv.coe_fn_mk,
    LambertDigits.Digits.Foundation.PoissonCells.poissonWeight, LambertDigits.Arithmetic.Model.PaperParameter.poissonMass] using h.symm

/-- total variation is unchanged by the complete
colored coordinate identification.
-/
theorem countableTV_eq_coloredTV (Y : ℕ) (s : Fin (C.Q Y))
    (hS : (LambertDigits.Arithmetic.Model.ModelImport.probe (C.scale Y : ℝ) (C.Q Y) s).Nonempty) :
    countableTV (apLaw (C.counts Y) (C.scale Y) (C.Q Y) s.val) (C.reference Y) =
      ((LambertDigits.Arithmetic.Model.DiscreteDistribution.uniformFinsetLaw
        (LambertDigits.Arithmetic.Model.ModelImport.probe (C.scale Y : ℝ) (C.Q Y) s) hS).image
        (LambertDigits.Sieve.PrimeClasses.colorCount
          (range (C.D Y * (C.J Y + 1) + 1)) (C.allPrimes Y) (C.primeColor Y))).totalvariation
        (LambertDigits.Sieve.PrimeClasses.colorPoissonLaw
          (range (C.D Y * (C.J Y + 1) + 1)) (C.allPrimes Y) (C.primeColor Y)) := by
  unfold countableTV LambertDigits.Arithmetic.Model.DiscreteDistribution.totalvariation
  congr 1
  rw [← (C.colorVectorEquiv Y).tsum_eq (fun x =>
    |apLaw (C.counts Y) (C.scale Y) (C.Q Y) s.val x - C.reference Y x|)]
  apply tsum_congr
  intro v
  rw [C.apLaw_colorVector Y s hS, C.reference_colorVector]

/-- uniform comparison of the actual full count vector.
The thresholds are chosen before the number and contents of prime classes.
-/
theorem fullVectorModel_bound_uniform :
    ∃ N₀ xi₀ : ℝ, 4 ≤ N₀ ∧ 2 ≤ xi₀ ∧
      ∀ {rank : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a}
        (C : ModelData d) (Y : ℕ) (xi : ℝ),
        N₀ ≤ (C.scale Y : ℝ) → xi₀ ≤ xi →
        xi ≤ 2 * log (log (C.scale Y : ℝ)) →
        0 < C.Q Y → (C.Q Y : ℝ) ≤ (C.scale Y : ℝ) ^ (1 / 8 : ℝ) →
        ((C.D Y * (C.J Y + 1) + 1 : ℕ) : ℝ) ≤ xi ^ (3 : ℕ) →
        (∀ p ∈ C.allPrimes Y, p.Prime ∧ xi ^ (12 : ℕ) < (p : ℝ) ∧
          (p : ℝ) ≤ (C.scale Y : ℝ) ^ ((xi ^ (4 : ℕ))⁻¹) ∧ p.Coprime (C.Q Y)) →
        ∀ s : Fin (C.Q Y),
          countableTV (apLaw (C.counts Y) (C.scale Y) (C.Q Y) s.val)
            (C.reference Y) ≤ 4 / xi ^ (4 : ℕ) := by
  obtain ⟨N₀, xi₀, hN₀, hxi₀, hmodel⟩ :=
    LambertDigits.Sieve.PrimeClasses.prime_poisson_tv_uniform_of_small_atoms LambertDigits.Sieve.small_atoms_uniform
  refine ⟨N₀, xi₀, hN₀, hxi₀, ?_⟩
  intro rank a d C Y xi hN hxi hlog hQ hQN hR hP s
  have hS : (LambertDigits.Arithmetic.Model.ModelImport.probe (C.scale Y : ℝ) (C.Q Y) s).Nonempty :=
    LambertDigits.Arithmetic.Model.initial_class_nonempty hQ
      (LambertDigits.Arithmetic.Model.two_mul_modulus_le_of_eighth (hN₀.trans hN) hQN)
  rw [C.countableTV_eq_coloredTV Y s hS]
  apply (LambertDigits.Sieve.PrimeClasses.color_tv_le_prime_tv (C.scale Y : ℝ) (C.Q Y)
    (range (C.D Y * (C.J Y + 1) + 1)) (C.allPrimes Y) s hS (C.primeColor Y)).trans
  apply hmodel (C.scale Y : ℝ) xi hN hxi hlog (C.Q Y) hQ hQN
    (range (C.D Y * (C.J Y + 1) + 1)) (C.allPrimes Y) ?_ ?_ hP s hS
  · simpa only [card_range] using hR
  · intro t ht u hu
    have htR : (t : ℝ) < (C.D Y * (C.J Y + 1) + 1 : ℕ) := by
      exact_mod_cast mem_range.mp ht
    have huR : (u : ℝ) < (C.D Y * (C.J Y + 1) + 1 : ℕ) := by
      exact_mod_cast mem_range.mp hu
    have ht0 := Nat.cast_nonneg t (α := ℝ)
    have hu0 := Nat.cast_nonneg u (α := ℝ)
    have hxi2 : 2 ≤ xi := hxi₀.trans hxi
    have hpow : xi ^ (3 : ℕ) < xi ^ (12 : ℕ) :=
      pow_lt_pow_right₀ (by linarith) (by decide)
    exact (abs_lt.mpr ⟨by linarith, by linarith⟩).trans (hR.trans_lt hpow)

end LambertDigits.MultiValue.Model.Exponential.ModelData
