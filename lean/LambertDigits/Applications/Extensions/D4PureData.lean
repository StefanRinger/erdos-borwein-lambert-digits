import LambertDigits.Applications.Extensions.CarryPhaseDensities
import LambertDigits.Binary.PureModel
import Mathlib.Data.Nat.Choose.Bounds

/-! Actual pure data for the original d4 coefficients.
All global identifications are on positive indices, exactly as required
by the original series and natural-density source. -/

noncomputable section
open Finset Filter LambertDigits.Binary LambertDigits.Applications.Classical
open scoped Classical BigOperators Topology
namespace LambertDigits.Applications.Extensions
set_option backward.isDefEq.respectTransparency false

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the pure-data
adapter keeps the actual original local four-divisor coefficient. -/
theorem d4ActualLocalFactor (p v : ℕ) :
    d4Data.localFactor p v = (Nat.multichoose 4 v : ℤ) := by
  simp [GeneralLocalData.localFactor, d4Data, generalDataOfM, orderedDivisorData]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), local purity
is the actual two-adic factorization and odd complement. -/
theorem d4PureLocalFactor (v : ℕ) :
    (Nat.multichoose 4 v : ℤ) =
      (2 : ℤ) ^ d4LocalExponent v * (d4LocalUnit v : ℤ) := by
  exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self (Nat.multichoose 4 v) 2).symm

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the original
local exponent has a true linear bound. -/
theorem d4PureLocalExponentLe (v : ℕ) : d4LocalExponent v ≤ 2 * v := by
  apply Nat.factorization_le_of_le_pow
  have h := orderedDivisor_multichoose_le (by norm_num : 1 ≤ 4) v
  simpa only [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] using h

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the actual
local factor has polynomial growth of degree three. -/
theorem d4PureLocalPolynomial (v : ℕ) :
    Nat.multichoose 4 v ≤ (v + 1) ^ 3 := by
  rw [Nat.multichoose_eq, show 4 + v - 1 = v + 3 by omega,
    Nat.choose_symm_of_eq_add (show v + 3 = v + 3 from rfl)]
  simpa only [show v + 3 + 1 - 3 = v + 1 by omega] using
    Nat.choose_le_sub_pow (v + 3) 3

/-- Paper: prop:carry-phase-d4 (Proposition D.2), genuine pure
local data with c=2,t=2 for the unchanged original d4 record. -/
def d4PureData : PureLocalData (c := 2) (t := 2) d4Data where
  e := fun _ v => d4LocalExponent v
  u := fun _ v => (d4LocalUnit v : ℤ)
  factor := by
    intro p hp v
    rw [d4ActualLocalFactor]
    exact d4PureLocalFactor v
  zero := by
    intro p hp v hz
    rw [d4ActualLocalFactor] at hz
    have hn : Nat.multichoose 4 v = 0 := by exact_mod_cast hz
    exact False.elim ((d4LocalPositive v).ne' hn)
  unit := by
    intro p hp v hne
    simpa only [Int.natAbs_natCast, d4LocalUnit] using
      (Nat.coprime_ordCompl Nat.prime_two (d4LocalPositive v).ne').symm
  ordinary_zero := by
    intro p hp hnot
    simp [d4LocalExponent, d4LocalUnit]
  ordinary_one := by
    intro p hp hnot
    exact ⟨d4LocalExponentOne, by exact_mod_cast d4LocalUnitOne⟩
  C := 4
  one_le_C := by norm_num
  exponent_ordinary := by
    intro p hp hnot v
    have h : (d4LocalExponent v : ℝ) ≤ 2 * v := by
      exact_mod_cast d4PureLocalExponentLe v
    nlinarith [show (0 : ℝ) ≤ v from Nat.cast_nonneg v]
  exponent_exceptional := by
    intro p hp v
    simp [d4Data, generalDataOfM] at hp
  unit_growth := by
    intro p hp v
    have hlocal : (d4LocalUnit v : ℝ) ≤ (1 + (v : ℝ)) ^ 3 := by
      exact_mod_cast (by simpa only [d4LocalUnit, Nat.add_comm v 1] using
        (Nat.ordCompl_le (Nat.multichoose 4 v) 2).trans (d4PureLocalPolynomial v))
    have hbase : (1 : ℝ) ≤ 1 + v := by
      linarith [show (0 : ℝ) ≤ v from Nat.cast_nonneg v]
    have hpow : (1 + (v : ℝ)) ^ 3 ≤ (1 + (v : ℝ)) ^ 4 :=
      pow_le_pow_right₀ hbase (by norm_num)
    have hfour : (1 + (v : ℝ)) ^ 4 ≤ 4 * (1 + (v : ℝ)) ^ 4 :=
      le_mul_of_one_le_left (by positivity) (by norm_num)
    change |((d4LocalUnit v : ℤ) : ℝ)| ≤
      (4 : ℝ) * (1 + (v : ℝ)) ^ ((4 : ℕ) : ℝ)
    simpa only [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ d4LocalUnit v from Nat.cast_nonneg _),
      Real.rpow_natCast] using hlocal.trans (hpow.trans hfour)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the pure
exponent is exactly the original coefficient's two-adic valuation. -/
theorem d4PureExponent (n : ℕ) (hn : 0 < n) :
    d4PureData.exponent n = d4Exponent n := by
  simpa only [PureLocalData.exponent, d4PureData, d4Data, generalDataOfM,
    sum_empty, sdiff_empty, zero_add] using (d4ExponentPrimeSum n hn).symm

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the pure
unit mark is exactly the original positive coefficient's odd part. -/
theorem d4PureUnitMark (n : ℕ) (hn : 0 < n) :
    d4PureData.unitMark n = (d4UnitMark n : ℤ) := by
  have he : d4UnitMark n = ∏ p ∈ n.factorization.support,
      d4LocalUnit (n.factorization p) := by
    change ordCompl[2] (orderedDivisorCount 4 n) = _
    rw [orderedDivisorCount_factorization (by norm_num : 1 ≤ 4) hn,
      d4OddPartProduct]
    rfl
  simp only [PureLocalData.unitMark, d4PureData, d4Data, generalDataOfM,
    prod_empty, sdiff_empty, one_mul]
  exact_mod_cast he.symm

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the positive
original coefficients have strictly positive true unit marks. -/
theorem d4UnitMarkPositive (n : ℕ) (hn : 0 < n) : 0 < d4UnitMark n := by
  have hcount : 0 < orderedDivisorCount 4 n := by
    rw [orderedDivisorCount_factorization (by norm_num : 1 ≤ 4) hn]
    exact prod_pos (fun p hp => d4LocalPositive _)
  exact Nat.ordCompl_pos 2 hcount.ne'

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the positive
original unit marks are genuinely coprime to two. -/
theorem d4UnitMarkCoprime (n : ℕ) (hn : 0 < n) : Nat.Coprime (d4UnitMark n) 2 := by
  have hcount : 0 < orderedDivisorCount 4 n := by
    rw [orderedDivisorCount_factorization (by norm_num : 1 ≤ 4) hn]
    exact prod_pos (fun p hp => d4LocalPositive _)
  exact (Nat.coprime_ordCompl Nat.prime_two hcount.ne').symm

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the pure
Poisson rates use exactly the previously proved original natural
mark/source-phase densities, with no replaced random mark. -/
theorem d4PureMarkDensity (u a : ℕ) :
    pureMarkDensity d4PureData 1 (u : ℤ) (a : ℤ) = d4MarkDensity u a := by
  unfold pureMarkDensity d4MarkDensity
  apply LambertDigits.Resonance.ZeroBlocks.supportDensity_congr
  intro n hn
  rw [d4PureUnitMark n hn, d4PureExponent n hn]
  simp only [Nat.cast_inj, Nat.cast_one, Nat.cast_ofNat, one_mul]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the signed pure
index uses the same original density after the literal modulo-two phase
is converted to its canonical natural representative. -/
theorem d4PureMarkDensityModulo (u : ℕ) (φ : ℤ) :
    pureMarkDensity d4PureData 1 (u : ℤ) φ =
      d4MarkDensity u (φ % 2).toNat := by
  have hφ : (((φ % 2).toNat : ℤ) % 2) = φ % 2 := by omega
  unfold pureMarkDensity d4MarkDensity
  apply LambertDigits.Resonance.ZeroBlocks.supportDensity_congr
  intro n hn
  rw [d4PureUnitMark n hn, d4PureExponent n hn]
  simp only [Nat.cast_inj, Nat.cast_one, Nat.cast_ofNat, one_mul, hφ]

/-- Paper: prop:carry-phase-d4 (Proposition D.2), no zero or
negative signed mark has mass in the original positive d4 model. -/
theorem d4PureMarkDensityNonpositive (u φ : ℤ) (hu : u ≤ 0) :
    pureMarkDensity d4PureData 1 u φ = 0 := by
  unfold pureMarkDensity
  calc
    _ = LambertDigits.Resonance.ZeroBlocks.supportDensity (fun _ : ℕ => (0 : ℤ)) := by
      apply LambertDigits.Resonance.ZeroBlocks.supportDensity_congr
      intro n hn
      have hunit : 0 < d4PureData.unitMark n := by
        rw [d4PureUnitMark n hn]
        exact_mod_cast d4UnitMarkPositive n hn
      have hne : d4PureData.unitMark n ≠ u := ne_of_gt (lt_of_le_of_lt hu hunit)
      simp [hne]
    _ = 0 := by
      unfold LambertDigits.Resonance.ZeroBlocks.supportDensity
      have hzero : LambertDigits.Resonance.ZeroBlocks.supportProportion (fun _ : ℕ => (0 : ℤ)) =
          fun _ => (0 : ℝ) := by
        funext N
        simp [LambertDigits.Resonance.ZeroBlocks.supportProportion]
      rw [hzero]
      simp

/-- Paper: prop:carry-phase-d4 (Proposition D.2), every actual
even-mark fibre has zero mass; the surviving Poisson jumps are odd. -/
theorem d4MarkDensityZeroOfNotCoprime (u a : ℕ) (hu : ¬Nat.Coprime u 2) :
    d4MarkDensity u a = 0 := by
  rw [← d4PureMarkDensity]
  by_cases huZero : u = 0
  · subst u
    exact d4PureMarkDensityNonpositive 0 a (by omega)
  · exact pureMarkDensity_eq_zero_of_not_coprime d4PureData
      (by norm_num) 1 (by norm_num [phasePeriod]) u a
      (by exact_mod_cast huZero) (by simpa only [Int.natAbs_natCast] using hu)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), the actual original
mark law is supported on odd positive integers, including exclusion of zero. -/
theorem d4MarkDensityZeroOfNotOdd (u a : ℕ) (hu : ¬Odd u) :
    d4MarkDensity u a = 0 :=
  d4MarkDensityZeroOfNotCoprime u a (by simpa only [Nat.coprime_two_right] using hu)

/-- Paper: prop:carry-phase-d4 (Proposition D.2), complete
agreement with the genuine pure Poisson model after all carries. -/
theorem d4PureCircleAgreement (ψ : ℕ) :
    proxyCircleMeasure (r := 1) d4Data ψ =
      pureCircleMeasure (r := 1) d4PureData ψ :=
  proxyCircleMeasure_eq_pureCircleMeasure d4PureData
    (by norm_num) (by norm_num) (by norm_num) ψ

end LambertDigits.Applications.Extensions
