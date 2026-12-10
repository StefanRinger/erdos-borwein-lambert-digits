
import LambertDigits.Applications.Extensions.CharacterOriginalData
import LambertDigits.Pairs.Arithmetic.CountingWindowCharacteristic
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceLower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

noncomputable section
open Finset Filter LambertDigits.Poisson.Hits
open scoped BigOperators Classical Topology NNReal
namespace LambertDigits.Applications.Extensions

/-- Paper: rem:res-partial-scope (Remark G.5), the four positive
offsets 1,2,3,4 in the original centered marked vector, all in class one.
-/
def modFourCoordinate (j : Fin 4) : Fin ((2 * (1 * 4)) * ((2 ^ 1) ^ 1)) :=
  finProdFinEquiv
    ((⟨j.val + 4, by have := j.isLt; omega⟩ : Fin (2 * (1 * 4))),
      (⟨1, by norm_num⟩ : Fin ((2 ^ 1) ^ 1)))

/-- Paper: rem:res-partial-scope (Remark G.5), these are four distinct
coordinates of the full actual source process.
-/
theorem modFourCoordinateInjective : Function.Injective modFourCoordinate := by
  intro j k hjk
  unfold modFourCoordinate at hjk
  have hp := finProdFinEquiv.injective hjk
  have hv := congrArg (fun p : Fin (2 * (1 * 4)) × Fin ((2 ^ 1) ^ 1) => p.1.val) hp
  apply Fin.ext
  dsimp only [Fin.val_mk] at hv
  omega

/-- Paper: rem:res-partial-scope (Remark G.5), exact projection to
the literal original N_{j+1,0,1}(m); no limiting identification is used.
-/
theorem modFourCoordinateCount (hAbel : ModFourPrimeAbelBound) (m : ℕ) (j : Fin 4) :
    LambertDigits.Pairs.Arithmetic.centeredMarkedCounts (modFourPureData hAbel) 1 1 4 m (modFourCoordinate j) =
      LambertDigits.Pairs.Arithmetic.paperCellCount (modFourPureData hAbel) 1 1 m j.val 0
        (modFourUnitClass 1 (by norm_num)) := by
  rw [LambertDigits.Pairs.Arithmetic.paperCellCount_eq_physical (modFourPureData hAbel)
    1 1 m j.val (by norm_num) 0 (modFourUnitClass 1 (by norm_num))]
  simp only [LambertDigits.Pairs.Arithmetic.centeredMarkedCounts, modFourCoordinate, Equiv.symm_apply_apply]
  congr 1 <;>
    simp [LambertDigits.NumberFields.Galois.CAPWindow.offset, modFourUnitClass, Nat.cast_add] <;> ring

/-- Paper: rem:res-partial-scope (Remark G.5), every selected
coordinate has the exact Poisson intensity one in every source phase.
-/
theorem modFourCoordinateRate (hAbel : ModFourPrimeAbelBound) (ψ : ℕ) (j : Fin 4) :
    LambertDigits.Pairs.Arithmetic.centeredMarkedRates (modFourPureData hAbel) 1 1 4 ψ (modFourCoordinate j) = 1 := by
  apply Subtype.ext
  change (LambertDigits.Pairs.Arithmetic.centeredMarkedRates (modFourPureData hAbel)
    1 1 4 ψ (modFourCoordinate j) : ℝ) = 1
  rw [LambertDigits.Pairs.Arithmetic.centeredMarkedRatesAt]
  simp only [modFourCoordinate, Equiv.symm_apply_apply]
  rw [modFourClassDensityHalf hAbel 1 (by norm_num) _
    ((modFourPureData hAbel).phaseIndex_lt _)]
  norm_num

/-- Paper: rem:res-partial-scope (Remark G.5), the actual centered
count vector has an exact zero among its four selected coordinates.
-/
theorem modFourCoordinateZero (hAbel : ModFourPrimeAbelBound) (m : ℕ) :
    ∃ j : Fin 4, LambertDigits.Pairs.Arithmetic.centeredMarkedCounts (modFourPureData hAbel)
      1 1 4 m (modFourCoordinate j) = 0 := by
  obtain ⟨j, hj⟩ := modFourOriginalFourWindowHasZero hAbel 1 (by norm_num) m
  exact ⟨j, (modFourCoordinateCount hAbel m j).trans hj⟩

/-- One of the sixteen real Fourier directions used in the contradiction. -/
def modFourSubsetDirection (S : Finset (Fin 4))
    (i : Fin ((2 * (1 * 4)) * ((2 ^ 1) ^ 1))) : ℝ :=
  if i ∈ S.image modFourCoordinate then Real.pi else 0

/-- The finite Fourier polynomial for four simultaneously odd
counts. In particular it vanishes as soon as one count is zero. -/
def modFourCoordinateProduct
    (v : Fin ((2 * (1 * 4)) * ((2 ^ 1) ^ 1)) → ℕ) : ℂ :=
  ∏ j : Fin 4, (1 - LambertDigits.Digits.Laws.expI (Real.pi * (v (modFourCoordinate j) : ℝ)))

/-- Exact restriction of a full-vector character to a chosen subset
of the four original coordinates. -/
theorem modFourSubsetCharacter (S : Finset (Fin 4))
    (v : Fin ((2 * (1 * 4)) * ((2 ^ 1) ^ 1)) → ℕ) :
    windowVectorTest (modFourSubsetDirection S) v =
      ∏ j ∈ S, LambertDigits.Digits.Laws.expI (Real.pi * (v (modFourCoordinate j) : ℝ)) := by
  have hs : (∑ i, modFourSubsetDirection S i * (v i : ℝ)) =
      ∑ j ∈ S, Real.pi * (v (modFourCoordinate j) : ℝ) := by
    calc
      (∑ i, modFourSubsetDirection S i * (v i : ℝ)) =
          ∑ i ∈ S.image modFourCoordinate, Real.pi * (v i : ℝ) := by
        simp only [modFourSubsetDirection, ite_mul, zero_mul, Finset.sum_ite_mem_eq]
      _ = ∑ j ∈ S, Real.pi * (v (modFourCoordinate j) : ℝ) :=
        Finset.sum_image (fun _ _ _ _ h => modFourCoordinateInjective h)
  unfold windowVectorTest
  rw [hs]
  simp only [LambertDigits.Digits.Laws.expI, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

/-- Paper: rem:res-partial-scope (Remark G.5), a polynomial of exactly
sixteen available joint character tests, with no extra probabilistic input.
-/
theorem modFourProductExpansion
    (v : Fin ((2 * (1 * 4)) * ((2 ^ 1) ^ 1)) → ℕ) :
    modFourCoordinateProduct v =
      ∑ S ∈ (univ : Finset (Fin 4)).powerset,
        (-1 : ℂ) ^ S.card * windowVectorTest (modFourSubsetDirection S) v := by
  have h := Finset.prod_sub (fun _ : Fin 4 => (1 : ℂ))
    (fun j => LambertDigits.Digits.Laws.expI (Real.pi * (v (modFourCoordinate j) : ℝ))) univ
  simpa only [modFourCoordinateProduct, prod_const_one, mul_one,
    modFourSubsetCharacter] using h

/-- Paper: rem:res-partial-scope (Remark G.5), the full original
source vector makes the Fourier polynomial exactly zero at every center.
-/
theorem modFourProductZero (hAbel : ModFourPrimeAbelBound) (m : ℕ) :
    modFourCoordinateProduct
      (LambertDigits.Pairs.Arithmetic.centeredMarkedCounts (modFourPureData hAbel) 1 1 4 m) = 0 := by
  obtain ⟨j, hj⟩ := modFourCoordinateZero hAbel m
  apply Finset.prod_eq_zero (mem_univ j)
  simp [hj]

/-- The chosen nonzero Fourier angle evaluates to minus one. -/
theorem modFourExpPi : LambertDigits.Digits.Laws.expI Real.pi = -1 := by
  simpa only [LambertDigits.Digits.Laws.expI] using Complex.exp_pi_mul_I

/-- Paper: rem:res-partial-scope (Remark G.5), exact value of each
one of the sixteen target joint Poisson characters.
-/
theorem modFourSubsetPoisson (hAbel : ModFourPrimeAbelBound)
    (ψ : ℕ) (S : Finset (Fin 4)) :
    poissonVectorCF (LambertDigits.Pairs.Arithmetic.centeredMarkedRates (modFourPureData hAbel) 1 1 4 ψ)
      (modFourSubsetDirection S) = (Complex.exp (-2)) ^ S.card := by
  have hterm (i : Fin ((2 * (1 * 4)) * ((2 ^ 1) ^ 1))) :
      Complex.exp ((LambertDigits.Pairs.Arithmetic.centeredMarkedRates (modFourPureData hAbel) 1 1 4 ψ i : ℂ) *
        (LambertDigits.Digits.Laws.expI (modFourSubsetDirection S i) - 1)) =
      if i ∈ S.image modFourCoordinate then Complex.exp (-2) else 1 := by
    by_cases hi : i ∈ S.image modFourCoordinate
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      have hj' : modFourCoordinate j ∈ S.image modFourCoordinate := mem_image.mpr ⟨j, hj, rfl⟩
      rw [modFourCoordinateRate]
      norm_num [modFourSubsetDirection, hj', modFourExpPi]
    · simp [modFourSubsetDirection, hi]
  unfold poissonVectorCF
  simp_rw [hterm]
  rw [Finset.prod_ite_mem_eq, Finset.prod_const,
    Finset.card_image_of_injective S modFourCoordinateInjective]

/-- The target polynomial has a strictly nonzero value. -/
theorem modFourTargetNonzero : ((1 : ℂ) - Complex.exp (-2)) ^ 4 ≠ 0 := by
  apply pow_ne_zero
  intro hz
  have he : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hre := congrArg Complex.re hz
  norm_num [Complex.exp_re] at hre
  linarith

/-- The sixteen target values sum to the positive four-factor
Poisson expression, without assuming independent original coordinates. -/
theorem modFourTargetExpansion :
    (∑ S ∈ (univ : Finset (Fin 4)).powerset,
      (-1 : ℂ) ^ S.card * (Complex.exp (-2)) ^ S.card) =
      ((1 : ℂ) - Complex.exp (-2)) ^ 4 := by
  have h := Finset.prod_sub (fun _ : Fin 4 => (1 : ℂ))
    (fun _ => Complex.exp (-2)) univ
  simpa only [prod_const_one, mul_one, prod_const, card_univ, Fintype.card_fin] using h.symm

/-- Paper: rem:res-partial-scope (Remark G.5), exact cancellation of
the sixteen actual phase means on every real scale.
-/
theorem modFourPhasePolynomialZero (hAbel : ModFourPrimeAbelBound) (ψ : ℕ) (Y : ℝ) :
    (∑ S ∈ (univ : Finset (Fin 4)).powerset,
      (-1 : ℂ) ^ S.card *
        LambertDigits.Pairs.Arithmetic.centeredMarkedPhaseMean (modFourPureData hAbel) 1 1 4 ψ
          (modFourSubsetDirection S) Y) = 0 := by
  let c : ℂ := (LambertDigits.Binary.phasePeriod 1 2 : ℂ) / (Y : ℂ)
  calc
    (∑ S ∈ (univ : Finset (Fin 4)).powerset,
      (-1 : ℂ) ^ S.card *
        LambertDigits.Pairs.Arithmetic.centeredMarkedPhaseMean (modFourPureData hAbel) 1 1 4 ψ
          (modFourSubsetDirection S) Y) =
      c * ∑ m ∈ LambertDigits.Binary.phasePositions (LambertDigits.Binary.phasePeriod 1 2) ψ Y,
        ∑ S ∈ (univ : Finset (Fin 4)).powerset,
          (-1 : ℂ) ^ S.card * windowVectorTest (modFourSubsetDirection S)
            (LambertDigits.Pairs.Arithmetic.centeredMarkedCounts (modFourPureData hAbel) 1 1 4 m) := by
      unfold LambertDigits.Pairs.Arithmetic.centeredMarkedPhaseMean LambertDigits.Pairs.Arithmetic.centeredMarkedTest
      dsimp only [c]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro S hS
      ring
    _ = c * ∑ m ∈ LambertDigits.Binary.phasePositions (LambertDigits.Binary.phasePeriod 1 2) ψ Y,
        modFourCoordinateProduct
          (LambertDigits.Pairs.Arithmetic.centeredMarkedCounts (modFourPureData hAbel) 1 1 4 m) := by
      simp only [modFourProductExpansion]
    _ = 0 := by simp only [modFourProductZero, sum_const_zero, mul_zero]

end LambertDigits.Applications.Extensions

#print axioms LambertDigits.Applications.Extensions.modFourCoordinateInjective
#print axioms LambertDigits.Applications.Extensions.modFourCoordinateCount
#print axioms LambertDigits.Applications.Extensions.modFourCoordinateRate
#print axioms LambertDigits.Applications.Extensions.modFourCoordinateZero
#print axioms LambertDigits.Applications.Extensions.modFourSubsetCharacter
#print axioms LambertDigits.Applications.Extensions.modFourProductExpansion
#print axioms LambertDigits.Applications.Extensions.modFourProductZero
#print axioms LambertDigits.Applications.Extensions.modFourExpPi
#print axioms LambertDigits.Applications.Extensions.modFourSubsetPoisson
#print axioms LambertDigits.Applications.Extensions.modFourTargetNonzero
#print axioms LambertDigits.Applications.Extensions.modFourTargetExpansion
#print axioms LambertDigits.Applications.Extensions.modFourPhasePolynomialZero
