import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Coefficient classes and the actual real number

Paper: Section, `Coefficient classes`, and Section 6.1, `lem:zero:support`.
The value at zero is irrelevant: the paper's coefficients are indexed by
positive integers. Exceptional local factors are included at valuation zero.

`supportDensity` is the representation-independent lower natural density.
The assertion that it is a genuine density and equals `eulerSupportDensity`
is a theorem about these classes, not part of their definition.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Resonance.ZeroBlocks

/-- The active-prime reciprocal sum, with a real upper bound. -/
def activePrimeReciprocalSum (P : Set ℕ) (x : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ (⌊x⌋₊).primesLE.filter (fun p => p ∈ P), (p : ℝ)⁻¹

/-- The exact asymptotic active-prime hypothesis `class:active-mertens`.
The constant in the bounded error is independent of the real cutoff. -/
def ActiveMertens (P : Set ℕ) (κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
    |activePrimeReciprocalSum P x - κ * Real.log (Real.log x)| ≤ C

/-- Local data for the unextended coefficient class `𝓜_a`. -/
structure MData (a : ℕ) where
  two_le_a : 2 ≤ a
  G : ℕ → ℕ
  G_zero : G 0 = 1
  G_one : G 1 = a
  K : ℝ
  two_le_K : 2 ≤ K
  growth : ∀ v : ℕ, (G v : ℝ) ≤ K ^ v

/-- Product over the positive integer's prime factorization. -/
def MData.coeff {a : ℕ} (d : MData a) (n : ℕ) : ℤ :=
  ∏ p ∈ n.factorization.support, (d.G (n.factorization p) : ℤ)

/-- Membership in `𝓜_a`, ignoring the unused coefficient at zero. -/
def IsM (a : ℕ) (g : ℕ → ℤ) : Prop :=
  ∃ d : MData a, ∀ n : ℕ, 0 < n → g n = d.coeff n

/-- Local data for `𝓜_a*`, including its active-prime hypothesis.
Outside `S₀`, the factors are natural numbers; only the finitely many
exceptional `H` factors may have signs. -/
structure MStarData (a : ℕ) where
  two_le_a : 2 ≤ a
  S₀ : Finset ℕ
  S₀_prime : ∀ p ∈ S₀, Nat.Prime p
  P₀ : Set ℕ
  P₀_prime : ∀ p ∈ P₀, Nat.Prime p
  P₀_disjoint : ∀ p ∈ P₀, p ∉ S₀
  G : ℕ → ℕ → ℕ
  H : ℕ → ℕ → ℤ
  G_zero : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → G p 0 = 1
  G_one_active : ∀ p ∈ P₀, G p 1 = a
  G_one_inactive : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → p ∉ P₀ → G p 1 = 1
  H_zero : ∀ p ∈ S₀, H p 0 ≠ 0
  K : ℝ
  two_le_K : 2 ≤ K
  C : ℕ → ℝ
  one_le_C : ∀ p ∈ S₀, 1 ≤ C p
  G_growth : ∀ p : ℕ, Nat.Prime p → p ∉ S₀ → ∀ v : ℕ, (G p v : ℝ) ≤ K ^ v
  H_growth : ∀ p ∈ S₀, ∀ v : ℕ, |(H p v : ℝ)| ≤ C p * K ^ v
  κ₀ : ℝ
  κ₀_pos : 0 < κ₀
  active_mertens : ActiveMertens P₀ κ₀

/-- The combined local factor `F_p`: exceptional `H_p` or ordinary `G_p`. -/
def MStarData.localFactor {a : ℕ} (d : MStarData a) (p v : ℕ) : ℤ :=
  if p ∈ d.S₀ then d.H p v else (d.G p v : ℤ)

/-- Exceptional factors include the primes not dividing `n`, hence `H_p(0)`.
The second product runs only over nonexceptional primes dividing `n`. -/
def MStarData.coeff {a : ℕ} (d : MStarData a) (n : ℕ) : ℤ :=
  (∏ p ∈ d.S₀, d.H p (n.factorization p)) *
    ∏ p ∈ n.factorization.support \ d.S₀, (d.G p (n.factorization p) : ℤ)

/-- Membership in the extended class, with the paper's full local data. -/
def IsMStar (a : ℕ) (g : ℕ → ℤ) : Prop :=
  ∃ d : MStarData a, ∀ n : ℕ, 0 < n → g n = d.coeff n

/-- The actual real number, indexed by positive integers exactly as in the paper. -/
def seriesValue (B : ℕ) (g : ℕ → ℤ) : ℝ :=
  ∑' n : ℕ+, (g (n : ℕ) : ℝ) / (B : ℝ) ^ (n : ℕ)

/-- Natural support proportions; the convention at `N=0` is immaterial. -/
def supportProportion (g : ℕ → ℤ) (N : ℕ) : ℝ := by
  classical
  exact (((Ioc 0 N).filter (fun n => g n ≠ 0)).card : ℝ) / (N : ℝ)

/-- Representation-independent lower natural support density.
Its equality to the Euler product and existence of the natural density
are the substantive content of `lem:zero:support`. -/
def supportDensity (g : ℕ → ℤ) : ℝ :=
  Filter.liminf (supportProportion g) atTop

/-- Local Euler factor in `lem:zero:support`. -/
def localSupportFactor {a : ℕ} (d : MStarData a) (p : ℕ) : ℝ :=
  (1 - (p : ℝ)⁻¹) *
    ∑' v : ℕ, if d.localFactor p v ≠ 0 then ((p : ℝ)⁻¹) ^ v else 0

/-- The paper's support-density Euler product, kept separate from convergence. -/
def eulerSupportDensity {a : ℕ} (d : MStarData a) : ℝ :=
  ∏' p : Nat.Primes, localSupportFactor d (p : ℕ)

/-- Distance to the nearest integer, including both sides of the unit interval. -/
def nearestIntDist (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

/-- Dyadic frequency in `(N,2N]`, with denominator `N` as in `thm:zero`. -/
def dyadicFrequency (P : ℕ → Prop) (N : ℕ) : ℝ := by
  classical
  exact (((Ioc N (2 * N)).filter P).card : ℝ) / (N : ℝ)

/-- Lower dyadic frequency, taking the lower limit over integer scales. -/
def lowerFrequency (P : ℕ → Prop) : ℝ :=
  Filter.liminf (dyadicFrequency P) atTop

/-- The two-sided event in Theorem.
-/
def zeroEvent (B : ℕ) (α : ℝ) (L n : ℕ) : Prop :=
  nearestIntDist ((B : ℝ) ^ n * α) < ((B : ℝ) ^ L)⁻¹

/-- Its one-sided variant for nonnegative coefficients. -/
def oneSidedEvent (B : ℕ) (α : ℝ) (L n : ℕ) : Prop :=
  Int.fract ((B : ℝ) ^ n * α) < ((B : ℝ) ^ L)⁻¹

theorem supportProportion_nonneg (g : ℕ → ℤ) (N : ℕ) :
    0 ≤ supportProportion g N := by
  unfold supportProportion
  positivity

theorem supportProportion_le_one (g : ℕ → ℤ) (N : ℕ) :
    supportProportion g N ≤ 1 := by
  classical
  by_cases hN : N = 0
  · simp [supportProportion, hN]
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  apply (div_le_one hNr).mpr
  have hcard : ((Ioc 0 N).filter (fun n => g n ≠ 0)).card ≤ N := by
    simpa using card_filter_le (Ioc 0 N) (fun n => g n ≠ 0)
  exact_mod_cast hcard

/-- The lower support density is nonnegative, without any class hypothesis. -/
theorem supportDensity_nonneg (g : ℕ → ℤ) : 0 ≤ supportDensity g := by
  apply le_liminf_of_le
    (isCoboundedUnder_ge_of_le atTop (supportProportion_le_one g))
  exact Eventually.of_forall (supportProportion_nonneg g)

/-- The support-density bound used in the `B ≥ 3` consequence needs no
unproved Euler-product or natural-density assertion. -/
theorem supportDensity_le_one (g : ℕ → ℤ) : supportDensity g ≤ 1 := by
  exact liminf_le_of_frequently_le
    (Eventually.of_forall (supportProportion_le_one g)).frequently
    (isBoundedUnder_of ⟨0, supportProportion_nonneg g⟩)

theorem dyadicFrequency_nonneg (P : ℕ → Prop) (N : ℕ) :
    0 ≤ dyadicFrequency P N := by
  unfold dyadicFrequency
  positivity

theorem dyadicFrequency_le_one (P : ℕ → Prop) (N : ℕ) :
    dyadicFrequency P N ≤ 1 := by
  classical
  by_cases hN : N = 0
  · simp [dyadicFrequency, hN]
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  apply (div_le_one hNr).mpr
  have hcard : (Ioc N (2 * N)).card = N := by
    simp only [Nat.card_Ioc]
    omega
  exact_mod_cast ((card_filter_le (Ioc N (2 * N)) P).trans_eq hcard)

theorem lowerFrequency_nonneg (P : ℕ → Prop) : 0 ≤ lowerFrequency P := by
  apply le_liminf_of_le
    (isCoboundedUnder_ge_of_le atTop (dyadicFrequency_le_one P))
  exact Eventually.of_forall (dyadicFrequency_nonneg P)

theorem lowerFrequency_le_one (P : ℕ → Prop) : lowerFrequency P ≤ 1 := by
  exact liminf_le_of_frequently_le
    (Eventually.of_forall (dyadicFrequency_le_one P)).frequently
    (isBoundedUnder_of ⟨0, dyadicFrequency_nonneg P⟩)

theorem dyadicFrequency_mono {P Q : ℕ → Prop} (hPQ : ∀ n, P n → Q n) (N : ℕ) :
    dyadicFrequency P N ≤ dyadicFrequency Q N := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcard : ((Ioc N (2 * N)).filter P).card ≤ ((Ioc N (2 * N)).filter Q).card := by
    apply card_le_card
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1, hPQ n (mem_filter.mp hn).2⟩
  exact_mod_cast hcard

/-- Monotonicity is stated for the actual event, not a surrogate digit law. -/
theorem lowerFrequency_mono {P Q : ℕ → Prop} (hPQ : ∀ n, P n → Q n) :
    lowerFrequency P ≤ lowerFrequency Q := by
  exact liminf_le_liminf (Eventually.of_forall (dyadicFrequency_mono hPQ))
    (isBoundedUnder_of ⟨0, dyadicFrequency_nonneg P⟩)
    (isCoboundedUnder_ge_of_le atTop (dyadicFrequency_le_one Q))

theorem supportProportion_congr {g h : ℕ → ℤ}
    (hgh : ∀ n : ℕ, 0 < n → g n = h n) (N : ℕ) :
    supportProportion g N = supportProportion h N := by
  classical
  have hf : (Ioc 0 N).filter (fun n => g n ≠ 0) =
      (Ioc 0 N).filter (fun n => h n ≠ 0) := by
    apply filter_congr
    intro n hn
    rw [hgh n (mem_Ioc.mp hn).1]
  simp only [supportProportion, hf]

theorem supportDensity_congr {g h : ℕ → ℤ}
    (hgh : ∀ n : ℕ, 0 < n → g n = h n) : supportDensity g = supportDensity h := by
  unfold supportDensity
  congr 1
  funext N
  exact supportProportion_congr hgh N

theorem seriesValue_congr (B : ℕ) {g h : ℕ → ℤ}
    (hgh : ∀ n : ℕ, 0 < n → g n = h n) : seriesValue B g = seriesValue B h := by
  apply tsum_congr
  intro n
  rw [hgh n n.pos]

theorem supportProportion_eq_one_of_nonzero {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n ≠ 0) {N : ℕ} (hN : 0 < N) :
    supportProportion g N = 1 := by
  classical
  have hf : (Ioc 0 N).filter (fun n => g n ≠ 0) = Ioc 0 N := by
    apply filter_eq_self.mpr
    intro n hn
    exact hg n (mem_Ioc.mp hn).1
  simp only [supportProportion, hf, Nat.card_Ioc, Nat.sub_zero]
  exact div_self (by exact_mod_cast Nat.ne_of_gt hN)

/-- Full support gives an actual density, not only a lower-density bound. -/
theorem tendsto_supportProportion_of_nonzero {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n ≠ 0) :
    Tendsto (supportProportion g) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (supportProportion_eq_one_of_nonzero hg hN).symm

theorem supportDensity_eq_one_of_nonzero {g : ℕ → ℤ}
    (hg : ∀ n : ℕ, 0 < n → g n ≠ 0) : supportDensity g = 1 :=
  (tendsto_supportProportion_of_nonzero hg).liminf_eq

#print axioms supportDensity_nonneg
#print axioms supportDensity_le_one
#print axioms lowerFrequency_mono
#print axioms seriesValue_congr

end LambertDigits.Resonance.ZeroBlocks
