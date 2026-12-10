import LambertDigits.Foundations.Canonical.LambertDigits.Examples.Poisson.Poisson

/-! # Section: joint candidates, coarse record, and mean gain

The definitions use the literal parameters and complete blocks of
Section. The gain calculation applies to every actual joint source
with the specified individual Poisson marginals. Neither the remainder
nor the original number is made independent of the model counts.
-/

noncomputable section
open Finset Real Filter LambertDigits.Foundations.Entropy LambertDigits.Foundations.Entropy.ExampleParameters
open scoped Classical Topology

namespace LambertDigits.Examples.Poisson.Poisson

set_option backward.isDefEq.respectTransparency false

/-- Exactly the finite offset alphabet [0,D(ell+H0+1)]. -/
def offsetCount (Y : ℝ) : ℕ := D Y * (ell Y + H0 Y + 1) + 1

theorem offset_count_pos (Y : ℝ) : 0 < offsetCount Y := Nat.zero_lt_succ _

theorem offset_count_covers (Y : ℝ) : D Y * (ell Y + 1) ≤ offsetCount Y := by
  have h := Nat.mul_le_mul_left (D Y) (show ell Y + 1 ≤ ell Y + H0 Y + 1 by omega)
  unfold offsetCount
  omega

/-- The original first rough candidates, encoded without loss as model coordinates. -/
def candidates (Y : ℝ) (s : Fin (frameworkModulus (D Y))) : Finset (Fin (offsetCount Y)) :=
  candidatesModelField (D := D Y) (offset_count_pos Y)
    (H0 Y) (k Y (mu Y)) (L0 Y) (blockCount Y) s.val

/-- The arithmetic reading matrix up to the actual truncation length. -/
def readMatrix (Y : ℝ) (s : Fin (frameworkModulus (D Y))) :
    ↥(dilations (D Y)) → Fin (offsetCount Y) → ℝ :=
  readCoeff (D Y) (ell Y + H0 Y) (offsetCount Y) s.val

/-- The genuine Poisson coarse record: none at retained central pivots,
and the revealed count elsewhere. The remainder is not sampled with it. -/
def record (Y : ℝ) (s : Fin (frameworkModulus (D Y)))
    (z : Fin (offsetCount Y) → ℕ) : Fin (offsetCount Y) → Option ℕ :=
  poissonCoarseRecord (mu Y) (nu Y) (candidates Y s) z

/-- A bit gain depending only on the observed record. -/
def recordGain (Y : ℝ) (e : Fin (offsetCount Y) → Option ℕ) : ℝ :=
  poissonRecordGain (mu Y) e

theorem candidates_eventually :
    ∀ᶠ Y : ℝ in atTop,
      ((dilations (D Y)).card : ℝ) * (blockCount Y : ℝ) *
          (1 - 1 / ((L0 Y : ℝ) * Roughness.rho (frameworkPrimes (D Y)))) ≤
        (∑ s : Fin (frameworkModulus (D Y)), ((candidates Y s).card : ℝ)) /
          (frameworkModulus (D Y) : ℝ) := by
  filter_upwards [L0_tendsto.eventually_gt_atTop 0, boundaries_fit] with Y hL hfit
  exact candidates_mean hL
    (full_blocks_fits (H0 Y) (k Y (mu Y)) (L0 Y) (ell Y) hfit)
    (offset_count_pos Y) (offset_count_covers Y)

/-- The joint counts are averaged under their actual source.
Only the Poisson marginals of the concrete candidates are required. -/
theorem record_gain_mean {Ω : Type*} {Y : ℝ}
    (hL : 0 < L0 Y) (hfit : H0 Y + L0 Y ≤ ell Y)
    (hμ : 36 ≤ mu Y) (hν : 1 ≤ nu Y)
    (p : Fin (frameworkModulus (D Y)) → Ω → ℝ) (hs : ∀ s, HasSum (p s) 1)
    (Z : Fin (frameworkModulus (D Y)) → Ω → Fin (offsetCount Y) → ℕ)
    (hZ : ∀ s, ∀ i ∈ candidates Y s, ∀ n,
      LambertDigits.Digits.Foundation.EntropyTransfer.weightedPushforward (p s) (fun ω => Z s ω i) n =
        LambertDigits.Digits.Foundation.PoissonCells.poissonWeight (mu Y) n) :
    ((dilations (D Y)).card : ℝ) * (blockCount Y : ℝ) *
        (1 - 1 / ((L0 Y : ℝ) * Roughness.rho (frameworkPrimes (D Y)))) *
        (1 - 1 / nu Y ^ 2) * logb 2 (sqrt (mu Y) / 6) ≤
      (∑ s : Fin (frameworkModulus (D Y)), ∑' ω, p s ω *
        recordGain Y (record Y s (Z s ω))) / (frameworkModulus (D Y) : ℝ) := by
  have hK := candidates_mean hL
    (full_blocks_fits (H0 Y) (k Y (mu Y)) (L0 Y) (ell Y) hfit)
    (offset_count_pos Y) (offset_count_covers Y)
  simpa only [recordGain, record, poisson_record_gain_from_counters, blockCount] using
    poisson_pivot_gain_mean (framework_modulus_pos (D Y)) p hs Z (candidates Y)
      hμ hν hZ hK

/-- The finite calculation is exactly the four-factor expression
from the entropy estimate. No asymptotic factor is replaced. -/
theorem normalized_gain {Y : ℝ} (hL : 0 < L0 Y) (hell : 0 < ell Y) :
    (((dilations (D Y)).card : ℝ) * (ell Y : ℝ)) * gainAssemblyFactor Y =
      ((dilations (D Y)).card : ℝ) * (blockCount Y : ℝ) *
        (1 - 1 / ((L0 Y : ℝ) * Roughness.rho (frameworkPrimes (D Y)))) *
        (1 - 1 / nu Y ^ 2) * logb 2 (sqrt (mu Y) / 6) := by
  have hk : 0 < k Y (mu Y) := by unfold k; omega
  have hk0 : (k Y (mu Y) : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hell0 : (ell Y : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hell)
  unfold gainAssemblyFactor
  calc
    _ = (((dilations (D Y)).card : ℝ) * (blockCount Y : ℝ) *
        (1 - 1 / ((L0 Y : ℝ) * Roughness.rho (frameworkPrimes (D Y)))) *
        (1 - 1 / nu Y ^ 2) * logb 2 (sqrt (mu Y) / 6)) *
        ((ell Y : ℝ) / ell Y) * ((k Y (mu Y) : ℝ) / k Y (mu Y)) := by ring
    _ = _ := by rw [div_self hell0, div_self hk0, mul_one, mul_one]

/-- The genuine mean record gain is eventually at least M ell
times the concrete factor from the paper that tends to one. -/
theorem record_gain_eventually {Ω : Type*} :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (p : Fin (frameworkModulus (D Y)) → Ω → ℝ) (hs : ∀ s, HasSum (p s) 1)
        (Z : Fin (frameworkModulus (D Y)) → Ω → Fin (offsetCount Y) → ℕ),
      (∀ s, ∀ i ∈ candidates Y s, ∀ n,
        LambertDigits.Digits.Foundation.EntropyTransfer.weightedPushforward (p s) (fun ω => Z s ω i) n =
          LambertDigits.Digits.Foundation.PoissonCells.poissonWeight (mu Y) n) →
      (((dilations (D Y)).card : ℝ) * (ell Y : ℝ)) * gainAssemblyFactor Y ≤
        (∑ s : Fin (frameworkModulus (D Y)), ∑' ω, p s ω *
          recordGain Y (record Y s (Z s ω))) / (frameworkModulus (D Y) : ℝ) := by
  filter_upwards [L0_tendsto.eventually_gt_atTop 0, ell_tendsto.eventually_gt_atTop 0,
    boundaries_fit, mu_tendsto.eventually_ge_atTop 36,
    nu_tendsto.eventually_ge_atTop 1] with Y hL hell hfit hμ hν
  intro p hs Z hZ
  rw [normalized_gain hL hell]
  exact record_gain_mean hL hfit hμ hν p hs Z hZ

theorem record_gain_nonneg_eventually :
    ∀ᶠ Y : ℝ in atTop, ∀ e, 0 ≤ recordGain Y e := by
  filter_upwards [mu_tendsto.eventually_ge_atTop 36] with Y hμ e
  exact poisson_record_gain_nonneg hμ e

/-- All geometric hypotheses are discharged for the paper's parameters.
The remainder argument V is still an arbitrary deterministic translation. -/
theorem digit_atom_eventually {W : Type} :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (s : Fin (frameworkModulus (D Y))) (V : W → ↥(dilations (D Y)) → ℝ)
        (w : W) (x : ↥(dilations (D Y)) → Fin (ell Y) → ℕ)
        (e : Fin (offsetCount Y) → Option ℕ),
      imageMass (poissonReferenceProduct (I := Fin (offsetCount Y)) (mu Y) (mu_nonneg Y)).mass
        (fun z => ((fun d => modelDigitsName 2 (ell Y)
          (V w d + ∑ i, readMatrix Y s d i * (z i : ℝ))), record Y s z)) (x, e) ≤
      LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass
        (poissonReferenceProduct (I := Fin (offsetCount Y)) (mu Y) (mu_nonneg Y)).mass
        {z | record Y s z = e} * (2 : ℝ) ^ (-recordGain Y e) := by
  filter_upwards [L0_tendsto.eventually_gt_atTop 0,
    ell_tendsto.eventually_ge_atTop 1, lambda_tendsto.eventually_gt_atTop 0,
    boundaries_fit, mu_tendsto.eventually_ge_atTop 1,
    nu_tendsto.eventually_ge_atTop 2, pivot_numerics_eventually]
    with Y hL hell hlam hfit hμ hν hnum
  intro s V w x e
  have hH0 : 0 < H0 Y := Nat.ceil_pos.mpr
    (div_pos (mul_pos (by norm_num) hlam) (log_pos one_lt_two))
  exact candidates_digit_atom hL
    (full_blocks_fits (H0 Y) (k Y (mu Y)) (L0 Y) (ell Y) hfit)
    (offset_count_pos Y) (offset_count_covers Y) hH0 hell (Nat.le_add_right _ _)
    hμ hν hnum.1 hnum.2 V w x e

/-- The complete concrete atom bound on every actual coupling
with the correct joint model law. The fixed remainder may come
from exactly the same source. -/
theorem digit_atom_coupled_eventually {Ω : Type*} {W : Type} :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (s : Fin (frameworkModulus (D Y))) (p : Ω → ℝ) (hs : Summable p)
        (Z : Ω → Fin (offsetCount Y) → ℕ),
      LambertDigits.Digits.Foundation.EntropyTransfer.weightedPushforward p Z =
        (poissonReferenceProduct (I := Fin (offsetCount Y)) (mu Y) (mu_nonneg Y)).mass →
      ∀ (V : W → ↥(dilations (D Y)) → ℝ) (w : W)
        (x : ↥(dilations (D Y)) → Fin (ell Y) → ℕ)
        (e : Fin (offsetCount Y) → Option ℕ),
      (∑' ω, if (fun d => modelDigitsName 2 (ell Y)
          (V w d + ∑ i, readMatrix Y s d i * (Z ω i : ℝ))) = x ∧
          record Y s (Z ω) = e then p ω else 0) ≤
        (∑' ω, if record Y s (Z ω) = e then p ω else 0) *
          (2 : ℝ) ^ (-recordGain Y e) := by
  filter_upwards [digit_atom_eventually (W := W)] with Y hY
  intro s p hs Z hZ V w x e
  have hcap := atom_bound_source_law p hs Z _ hZ
    (fun z d => modelDigitsName 2 (ell Y)
      (V w d + ∑ i, readMatrix Y s d i * (z i : ℝ)))
    (record Y s) (recordGain Y) (by
      intro a e
      have hmodel := hY s V w a e
      simp only [imageMass, Prod.mk.injEq, LambertDigits.Digits.Foundation.EntropyTransfer.weightedEventMass,
        Set.indicator, Set.mem_setOf_eq] at hmodel
      convert hmodel using 1 <;> congr <;> funext z <;> split_ifs <;> rfl) x e
  convert hcap using 1 <;> congr <;> funext ω <;> split_ifs <;> rfl

#print axioms candidates_eventually
#print axioms record_gain_mean
#print axioms normalized_gain
#print axioms record_gain_eventually
#print axioms record_gain_nonneg_eventually
#print axioms digit_atom_eventually
#print axioms digit_atom_coupled_eventually

end LambertDigits.Examples.Poisson.Poisson
