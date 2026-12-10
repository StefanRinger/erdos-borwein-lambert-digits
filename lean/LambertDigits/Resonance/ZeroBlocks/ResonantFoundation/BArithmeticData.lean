import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.APAverage
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.ArithmeticBounds
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.SmallAdditiveProfile
import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.LocalAtoms

/-! # Theorem's literal arithmetic-progression data

The families are product-truncated exact cardinality families, with the
cardinality forced by the actual capped small-prime residue profile.
Both omega and Omega use the same construction.  Their decomposition and
the deterministic large-prime cutoff are proved from arithmetic.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

def bExponent (total : Bool) (n : ℕ) : ℕ :=
  if total then ArithmeticFunction.cardFactors n else ArithmeticFunction.cardDistinctFactors n

def bSmall (total : Bool) (T : ℕ) (e : ℕ → ℕ) (a j : ℕ) : ℕ :=
  if total then cappedSmallTotalCount T e (a + j) else cappedSmallDistinctCount T e (a + j)

def bTarget (total : Bool) (T : ℕ) (e : ℕ → ℕ) (a R j : ℕ) : ℕ :=
  2 * j - R - bSmall total T e a j

def bRegular (T : ℕ) (e : ℕ → ℕ) (J : Finset ℕ) (n : ℕ) : Prop :=
  ∀ j ∈ J, regularAbove (n + j) T ∧ NoSmallOverflow T e (n + j)

noncomputable def bAPData (total : Bool) (N Q a : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (J : Finset ℕ) (T z R : ℕ) (e : ℕ → ℕ) (cut : ℝ)
    (hspan : ∀ i ∈ J, ∀ j ∈ J, max i j - min i j ≤ T) : ArithmeticSieveData :=
  apSieveData N Q a hQ hN J (middleWindow T z)
    (fun j => truncatedCardFamily (middleWindow T z) (bTarget total T e a R j) cut)
    (fun _p hp => middleWindow_prime hp)
    (fun _j _hj _d hd => (mem_truncatedCardFamily.mp hd).1)
    (fun _p hp i hi j hj => (hspan i hi j hj).trans_lt
      (mem_Ioc.mp (mem_filter.mp hp).1).1)

theorem bAPData_sample (total : Bool) (N Q a : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (J : Finset ℕ) (T z R : ℕ) (e : ℕ → ℕ) (cut : ℝ)
    (hspan : ∀ i ∈ J, ∀ j ∈ J, max i j - min i j ≤ T) :
    (bAPData total N Q a hQ hN J T z R e cut hspan).sample = apClass N Q a := rfl

theorem bAPData_level (total : Bool) (N Q a : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (J : Finset ℕ) (T z R : ℕ) (e : ℕ → ℕ) (cut : ℝ)
    (hspan : ∀ i ∈ J, ∀ j ∈ J, max i j - min i j ≤ T)
    (htame : ∀ j ∈ J, R + bSmall total T e a j ≤ 2 * j) :
    let D := bAPData total N Q a hQ hN J T z R e cut hspan
    ∀ j ∈ D.shifts, ∀ d ∈ D.family j,
      bSmall total T e a j + d.card + R = 2 * j := by
  dsimp only [bAPData, apSieveData]
  intro j hj d hd
  have hc := (mem_truncatedCardFamily.mp hd).2.1
  have ht := htame j hj
  unfold bTarget at hc
  omega

theorem bAPData_split (total : Bool) (N Q a : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (J : Finset ℕ) (T z R : ℕ) (e : ℕ → ℕ) (cut : ℝ)
    (hspan : ∀ i ∈ J, ∀ j ∈ J, max i j - min i j ≤ T)
    (hmodulus : SmallPrimeModulus T e Q) (hTz : T ≤ z) :
    let D := bAPData total N Q a hQ hN J T z R e cut hspan
    ∀ n ∈ D.sample, bRegular T e J n → ∀ j ∈ D.shifts, ∀ d ∈ D.family j,
      D.core n j = some d → bExponent total (n + j) =
        bSmall total T e a j + d.card + (farFactors (n + j) z).card := by
  dsimp only
  intro n hn hreg j hj d hd hcore
  have hnAP : n ∈ apClass N Q a := hn
  have hnint := mem_Ioc.mp (mem_filter.mp hnAP).1
  have hmod : Nat.ModEq Q n a := (mem_filter.mp hnAP).2
  have hnj : n + j ≠ 0 := by omega
  have hjJ : j ∈ J := hj
  have hregj := hreg j hjJ
  change exactCore (middleWindow T z) (n + j) = some d at hcore
  cases total with
  | false =>
      exact omega_split_on_progression hnj hmodulus hmod hregj.2 hTz hregj.1 hcore
  | true =>
      exact Omega_split_on_progression hnj hmodulus hmod hregj.2 hTz hregj.1 hcore

theorem bAPData_far_bound (total : Bool) (N Q a : ℕ) (hQ : 0 < Q) (hN : 2 * Q ≤ N)
    (J : Finset ℕ) (T z R : ℕ) (e : ℕ → ℕ) (cut : ℝ)
    (hspan : ∀ i ∈ J, ∀ j ∈ J, max i j - min i j ≤ T)
    (Y : ℕ) (hsize : ∀ j ∈ J, 2 * N + j ≤ Y ^ 2) :
    let D := bAPData total N Q a hQ hN J T z R e cut hspan
    ∀ n ∈ D.sample, ∀ j ∈ D.shifts,
      (farFactors (n + j) z).card ≤ 1 + primeCountIn (middleWindow z Y) (n + j) := by
  dsimp only
  intro n hn j hj
  have hnAP : n ∈ apClass N Q a := hn
  have hnint := mem_Ioc.mp (mem_filter.mp hnAP).1
  have hjJ : j ∈ J := hj
  apply farFactors_card_le_medium_plus_one
  · omega
  · exact (Nat.add_le_add_right hnint.2 j).trans (hsize j hjJ)

theorem two_pow_bExponent_le (total : Bool) {n : ℕ} (hn : n ≠ 0) :
    2 ^ bExponent total n ≤ n := by
  cases total
  · exact two_pow_omega_le hn
  · exact two_pow_Omega_le hn

end LambertDigits.Digits.Foundation.Resonant
