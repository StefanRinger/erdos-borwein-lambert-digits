
import LambertDigits.Foundations.Canonical.PrimeInputs.Assumptions
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Minimal hypothesis `H*`, sharper threshold `H*_min`, and modular subhypotheses

This module defines the two minimal forms of the logarithmic correlation
hypothesis (`HStar` as a direct interface to the manuscript for Theorem
and all pure circle laws, and `hStarMin` as the sharpest analytic minimal
threshold), together with the basic objects and named subhypotheses of our
fixed-`J` Pilatte and MRT approach.

No declaration postulates an axiom, and no proof uses `sorry`.
-/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace LambertDigits.Correlation.Logarithmic

/-- Logarithmically averaged two-point correlation with `W = 1`, `b = 0`,
without an exceptional set. -/
def logCorrelation (g₁ g₂ : ℕ → ℂ) (h : ℕ) (Z : ℝ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, g₁ (n + h) * g₂ n / (n : ℂ)) / (Real.log Z : ℂ)

/-- Prime-value condition for pure local data (`P₀ = ℙ`, conjugate prime values):
for every prime `λ_Z^A < p ≤ 2Z`, one has `g₁(p) = e(ϑ)` and `g₂(p) = e(-ϑ)`.
Values at `p ≤ λ_Z^A` and at higher prime powers are unrestricted within the unit disk. -/
def purePrimeValuePair (A Z : ℝ) (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ) : Prop :=
  LambertDigits.Collision.OneBoundedMultiplicative g₁ ∧
  LambertDigits.Collision.OneBoundedMultiplicative g₂ ∧
  ∀ p : ℕ, p.Prime → (LambertDigits.Collision.lambda Z) ^ A < (p : ℝ) →
    (p : ℝ) ≤ 2 * Z →
      g₁ p = LambertDigits.Collision.ePhase ϑ ∧ g₂ p = LambertDigits.Collision.ePhase (-ϑ)

/-- **Direct-interface minimal hypothesis `H*`:** specialization of `(H_log)`
to all primes (`P₀ = ℙ`, `κ₀ = 1`). By Appendix ("The signed dilation
contract"), this suffices without any parameter changes for Theorem
(`E(2)`, `Q₂`), all pure circle and digit laws (`thm:res-digits`, `thm:binhit`,
`cor:bindigits`), Theorem (`B = 2`), Theorem 4.1(ii) (`thm:additive-shift`(ii)),
and Corollary `cor:eps-almost-all`.
-/
def hStar : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε →
    ∃ Z₀ : ℝ, Real.exp (Real.exp 1) ≤ Z₀ ∧
      ∀ Z : ℝ, Z₀ ≤ Z →
        ∀ (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ),
          purePrimeValuePair A Z g₁ g₂ ϑ →
          LambertDigits.Collision.distanceOfIntegers
            ((1 / 2 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ)) ϑ →
          ∀ h : ℕ, 1 ≤ h → h ≤ ⌈2 * (LambertDigits.Collision.lambda Z) ^ (2 : ℕ)⌉₊ →
            ‖logCorrelation g₁ g₂ h Z‖ ≤ ε / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ)

/-- **Sharper analytic minimal threshold `H*_min`:** reduces the shift range
to `⌈C₁ √(λ log λ)⌉` (two-sided Chernoff and Poisson tails) and the frequency
threshold to `(log λ)⁻³` (`L₀ = (log λ)³` instead of `λ^(1/4)`).
It lies exactly a factor `√(log λ)` beyond Helfgott–Radziwiłł (`O(λ^(-1/2))`)
and is reached by the fixed-`J` Pilatte approach already at `J = 2`. -/
def hStarMin : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ C₁ : ℝ, 1 ≤ C₁ → ∀ ε : ℝ, 0 < ε →
    ∃ Z₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) ≤ Z₀ ∧
      ∀ Z : ℝ, Z₀ ≤ Z →
        ∀ (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ),
          purePrimeValuePair A Z g₁ g₂ ϑ →
          LambertDigits.Collision.distanceOfIntegers
            ((Real.log (LambertDigits.Collision.lambda Z)) ^ (-3 : ℤ)) ϑ →
          ∀ h : ℕ, 1 ≤ h →
            h ≤ ⌈C₁ * Real.sqrt (LambertDigits.Collision.lambda Z *
              Real.log (LambertDigits.Collision.lambda Z))⌉₊ →
            ‖logCorrelation g₁ g₂ h Z‖ ≤
              ε / Real.sqrt (LambertDigits.Collision.lambda Z *
                Real.log (LambertDigits.Collision.lambda Z))

/-- Prime distance with an arbitrary fixed prefactor `ρ > 0` in the frequency
threshold `ρ · λ_X^(-1/4)`. This allows passage to smaller scales `X < Z`
(for example, with `ρ = 1/4` from `(1/2) λ_Z^(-1/4)`). It follows directly
from the three prime-number blocks already proved unconditionally
(`LambertDigits.Primes.SiegelWalfisz` + `LambertDigits.Primes.ShortSums`).
-/
def primeDistanceFactor : Prop :=
  ∀ ρ : ℝ, 0 < ρ →
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ A : ℝ, 1 ≤ A → ∃ X₀ : ℝ, Real.exp (Real.exp 1) ≤ X₀ ∧
        ∀ X : ℝ, X₀ ≤ X → ∀ (g : ℕ → ℂ) (ϑ : ℝ),
          LambertDigits.Collision.OneBoundedMultiplicative g →
          (∀ p : ℕ, p.Prime → (LambertDigits.Collision.lambda X) ^ A < (p : ℝ) →
            (p : ℝ) ≤ X ^ (2 : ℕ) → g p = LambertDigits.Collision.ePhase ϑ) →
          LambertDigits.Collision.distanceOfIntegers
            (ρ * (LambertDigits.Collision.lambda X) ^ (-1 / 4 : ℝ)) ϑ →
          c₁ * Real.sqrt (LambertDigits.Collision.lambda X) ≤
            LambertDigits.PrimeInputs.M g (X ^ (2 : ℕ)) (LambertDigits.PrimeInputs.modulusBound X)

/-! ## Basic objects of the fixed-`J` Pilatte and MRT approach -/

/-- A system of `J` pairwise disjoint finite prime bands in `(H₀, H)`
with Pilatte's separation condition `p₁⋯pᵢ < p_{i+1}^{1/10}` and total product `< H`. -/
structure BandSystem (J : ℕ) where
  H₀ : ℝ
  H : ℝ
  bands : Fin J → Finset ℕ
  hH₀ : 2 ≤ H₀
  hH : H₀ < H
  prime : ∀ j p, p ∈ bands j → p.Prime
  range : ∀ j p, p ∈ bands j → H₀ < (p : ℝ) ∧ (p : ℝ) < H
  disjoint : ∀ i j, i ≠ j → Disjoint (bands i) (bands j)
  productLt : ∀ f : Fin J → ℕ, (∀ j, f j ∈ bands j) →
    ((∏ j : Fin J, f j : ℕ) : ℝ) < H
  separation : ∀ f : Fin J → ℕ, (∀ j, f j ∈ bands j) →
    ∀ i : Fin J, ∀ hi : i.val + 1 < J,
      ((∏ j : Fin J, if j.val ≤ i.val then f j else 1 : ℕ) : ℝ) ^ (10 : ℕ) <
        (f ⟨i.val + 1, hi⟩ : ℝ)

namespace BandSystem

variable {J : ℕ} (B : BandSystem J)

/-- Harmonic mass `Vⱼ = ∑_{p ∈ 𝒫ⱼ} 1/p` of a single band. -/
def mass (j : Fin J) : ℝ :=
  ∑ p ∈ B.bands j, (1 : ℝ) / (p : ℝ)

/-- Total harmonic mass `W_𝒟 = ∏ⱼ Vⱼ`. -/
def assemblyMass : ℝ :=
  ∏ j : Fin J, B.mass j

/-- Union `𝒫 = ⨆ⱼ 𝒫ⱼ` of all band primes. -/
def allPrimes : Finset ℕ :=
  Finset.univ.biUnion B.bands

/-- Set of prime tuples `𝒫₁ × ⋯ × 𝒫_J`. -/
def tuple : Finset (Fin J → ℕ) :=
  Fintype.piFinset B.bands

/-- Product `d(f) = ∏ⱼ f(j)` of a tuple. -/
def prodVal (_B : BandSystem J) (f : Fin J → ℕ) : ℕ :=
  ∏ j : Fin J, f j

/-- Partial product `∏_{j ∈ T} f(j)` on a subset `T ⊆ Fin J`. -/
def partialProd (_B : BandSystem J) (T : Finset (Fin J)) (f : Fin J → ℕ) : ℕ :=
  ∏ j ∈ T, f j

/-- Partial mass `∏_{j ∈ T} Vⱼ`. -/
def partialMass (T : Finset (Fin J)) : ℝ :=
  ∏ j ∈ T, B.mass j

/-- Harmonic masses lie in the band `[V/2, 2V]`. -/
def balanced (V : ℝ) : Prop :=
  0 < V ∧ ∀ j : Fin J, V / 2 ≤ B.mass j ∧ B.mass j ≤ 2 * V

/-- Number of prime factors of `m` in the `j`-th band `𝒫ⱼ`. -/
def omegaBand (j : Fin J) (m : ℕ) : ℕ :=
  ((B.bands j).filter (fun p => p ∣ m)).card

/-- Degree majorant `D(m) = ∏ⱼ (ω_{𝒫ⱼ}(m) + Vⱼ)` for row and column sums. -/
def degreeMajorant (m : ℕ) : ℝ :=
  ∏ j : Fin J, ((B.omegaBand j m : ℝ) + B.mass j)

end BandSystem

/-- Centered edge weight `∏ⱼ (1_{pⱼ ∣ m} - 1/pⱼ)`. -/
def centeringWeight {J : ℕ} (f : Fin J → ℕ) (m : ℕ) : ℝ :=
  ∏ j : Fin J, ((if f j ∣ m then (1 : ℝ) else 0) - 1 / (f j : ℝ))

/-- Uncentered dyadic correlation sum `S₁^(h)(N)`. -/
def S1 {J : ℕ} (B : BandSystem J) (g₁ g₂ : ℕ → ℂ) (h N : ℕ) : ℂ :=
  ∑ f ∈ B.tuple,
    ∑ m ∈ (Finset.Ioc N (2 * N)).filter (fun m => B.prodVal f ∣ m),
      g₂ m * g₁ (m + B.prodVal f * h)

/-- Centered dyadic correlation sum `S₂^(h)(N)`. -/
def S2 {J : ℕ} (B : BandSystem J) (g₁ g₂ : ℕ → ℂ) (h N : ℕ) : ℂ :=
  ∑ f ∈ B.tuple,
    ∑ m ∈ Finset.Ioc N (2 * N),
      (centeringWeight f m : ℂ) * g₂ m * g₁ (m + B.prodVal f * h)

/-- Centered `h = 1` bilinear form on an arbitrary discrete interval
`Ioc a (a + L)`: the target object after the block-CRT shift reduction. -/
def s2Interval {J : ℕ} (B : BandSystem J) (g₁ g₂ : ℕ → ℂ) (a L : ℕ) : ℂ :=
  ∑ f ∈ B.tuple,
    ∑ q ∈ Finset.Ioc a (a + L),
      (centeringWeight f q : ℂ) * g₂ q * g₁ (q + B.prodVal f)

/-- Unconditioned subset sum `E_T^(h)(M)` from the centering identity. -/
def unconditionalSum {J : ℕ} (B : BandSystem J) (T : Finset (Fin J))
    (g₁ g₂ : ℕ → ℂ) (h M : ℕ) : ℂ :=
  ∑ f ∈ Fintype.piFinset (fun j : T => B.bands j.1),
    (1 / ((∏ j : T, f j : ℕ) : ℂ)) *
      ∑ m ∈ Finset.Ioc M (2 * M),
        g₂ m * g₁ (m + (∏ j : T, f j) * h)

/-- Bipartite directed centered bilinear form on a vertex set `X ⊆ Ioc a (a + L)`. -/
def directedForm {J : ℕ} (B : BandSystem J) (X : Finset ℕ) (u v : ℕ → ℂ) : ℂ :=
  ∑ q ∈ X, ∑ f ∈ B.tuple,
    if q + B.prodVal f ∈ X then
      (centeringWeight f q : ℂ) * u q * v (q + B.prodVal f)
    else 0

/-! ## Named analytic subhypotheses (remaining inputs from the literature) -/

/-- **Subhypothesis 1 (`mrtShortInterval`):** Matomäki–Radziwiłł–Tao (2015,
*Algebra & Number Theory*, Theorem). The term is used only in
the uncentering module, where `log M ≥ λ^{-5} e^λ` holds.)
-/
def mrtShortInterval : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (g : ℕ → ℂ), LambertDigits.Collision.OneBoundedMultiplicative g →
      ∀ (M L : ℝ), Real.exp (Real.exp 1) ≤ L → 4 * L ≤ M →
        let Q := min ((Real.log M) ^ (1 / 125 : ℝ)) ((Real.log L) ^ (5 : ℕ))
        ∀ α : ℝ,
          (∫ x in Set.Icc (M - L) (2 * M),
            ‖∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x + L⌋₊,
              g m * LambertDigits.Collision.ePhase (α * (m : ℝ))‖) / (M * L) ≤
            C * (Real.log (Real.log L) / Real.log L +
                 (Real.log M) ^ (-1 / 6000 : ℝ) +
                 Real.exp (-LambertDigits.PrimeInputs.M g M Q / 20) * (1 + LambertDigits.PrimeInputs.M g M Q))

/-- **Subhypothesis 2 (`additiveFourfoldMoment`):** classical two-dimensional
Selberg and Brun upper-bound sieves for the fourth moment (additive energy)
of the prime-product exponential sum on a separated dyadic box.
Independent of `g₁, g₂, ϑ, Z`. -/
def additiveFourfoldMoment : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∃ C : ℝ, 0 < C ∧
    ∀ (P : Fin t → ℝ) (B : Fin t → Finset ℕ),
      (∀ j, 4 ≤ P j) →
      (∀ j p, p ∈ B j → p.Prime ∧ P j < (p : ℝ) ∧ (p : ℝ) ≤ 2 * P j) →
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
      (∀ i : Fin t, ∀ hi : i.val + 1 < t,
        (∏ j : Fin t, if j.val ≤ i.val then 2 * P j else 1) ^ (10 : ℕ) <
          P ⟨i.val + 1, hi⟩) →
      ∀ h : ℕ, 1 ≤ h →
        ∫ α in Set.Icc (0 : ℝ) 1,
          ‖∑ f ∈ Fintype.piFinset B,
            (1 / ((∏ j : Fin t, f j : ℕ) : ℂ)) *
              LambertDigits.Collision.ePhase
                (α * (((∏ j : Fin t, f j : ℕ) * h : ℕ) : ℝ))‖ ^ (4 : ℕ) ≤
          C * ∏ j : Fin t, (1 / (P j * (Real.log (P j)) ^ (4 : ℕ)))

/-- **Subhypothesis 3 (`bipartiteSpectralBound`):** Pilatte (JAMS 2026,
Proposition) in the `h = 1` bipartite form on an arbitrary discrete
interval `Ioc a (a + L)` with `log L ≥ (log H)^{2.001}`. The shift `h > 1`
and the exceptional-set estimate on `Ioc a (a + L) \ X` are proved entirely
in Lean (`BlockCRT`, the bipartite-spectrum module).
-/
def bipartiteSpectralBound : Prop :=
  ∃ C_S c_S C_X c_X H_min : ℝ,
    0 < C_S ∧ 0 < c_S ∧ 0 < C_X ∧ 0 < c_X ∧ 16 ≤ H_min ∧
    ∀ (J : ℕ) (B : BandSystem J) (V : ℝ),
      1 ≤ J → H_min ≤ B.H → B.balanced V →
      ∀ (a L : ℕ), 1 ≤ L →
        (Real.log B.H) ^ (2001 / 1000 : ℝ) ≤ Real.log (L : ℝ) →
        ∃ X : Finset ℕ, X ⊆ Finset.Ioc a (a + L) ∧
          (((Finset.Ioc a (a + L) \ X).card : ℝ)) ≤
            C_X * Real.exp (-c_X * (J : ℝ) * V) * (L : ℝ) ∧
          ∀ (u v : ℕ → ℂ),
            ‖directedForm B X u v‖ ≤
              C_S * Real.exp (c_S * (J : ℝ)) * V ^ ((J : ℝ) / 2) *
                Real.sqrt (∑ q ∈ X, ‖u q‖ ^ (2 : ℕ)) *
                Real.sqrt (∑ q ∈ X, ‖v q‖ ^ (2 : ℕ))

/-- Auxiliary contract for the internal reduction in the uncentering step
(proved in the uncentering module from `mrtShortInterval`,
`additiveFourfoldMoment`, and `PrimeDistanceHalf`, and removed from the target theorem). -/
def uncenteringBound (J : ℕ) : Prop :=
  ∀ (A ε : ℝ), 1 ≤ A → 0 < ε →
    ∃ C_E c_E : ℝ, 0 < C_E ∧ 0 < c_E ∧
      ∀ (Z : ℝ) (B : BandSystem J) (V : ℝ),
        Real.exp (Real.exp 1) ≤ Z →
        B.balanced V →
        (LambertDigits.Collision.lambda Z) ^ A < B.H₀ →
        B.H ≤ 2 * Z →
        ∀ (g₁ g₂ : ℕ → ℂ) (ϑ : ℝ),
          purePrimeValuePair A Z g₁ g₂ ϑ →
          LambertDigits.Collision.distanceOfIntegers
            ((1 / 2 : ℝ) * (LambertDigits.Collision.lambda Z) ^ (-1 / 4 : ℝ)) ϑ →
          ∀ (h N : ℕ), 1 ≤ h → (h : ℝ) < B.H₀ →
            Z ^ ((LambertDigits.Collision.lambda Z) ^ (-4 : ℤ)) ≤ (N : ℝ) → (N : ℝ) ≤ Z →
            ‖S1 B g₁ g₂ h N - S2 B g₁ g₂ h N‖ ≤
              (ε / (LambertDigits.Collision.lambda Z) ^ (2 : ℕ)) * B.assemblyMass * (N : ℝ)

end LambertDigits.Correlation.Logarithmic
