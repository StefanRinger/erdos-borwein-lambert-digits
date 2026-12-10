import LambertDigits.Foundations.Canonical.Binary.ProxyFourier
import LambertDigits.Binary.ProxyWindowData

/-!
# The actual finite label inside both sides of the collision comparison

A positive representative makes the label periodic at the unused argument
zero. On every actual source it equals its retained valuation configuration
and source phase. Thus the artificial-unit Fourier indicator and the
periodic source indicator are proved to be the same concrete weight.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyClasses
open LambertDigits.Collision FiniteEncoding ProxyFourier ProxyCollisionKernel

def classIndicator (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (n : ℕ) : ℝ :=
  if periodicFiniteLabel sites S₀ k t n = (x, ξ.val) then 1 else 0

theorem classIndicator_boolean (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (n : ℕ) :
    classIndicator sites S₀ k t x ξ n = 0 ∨ classIndicator sites S₀ k t x ξ n = 1 := by
  unfold classIndicator
  split_ifs <;> simp

theorem classIndicator_nonneg (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (n : ℕ) :
    0 ≤ classIndicator sites S₀ k t x ξ n := by
  unfold classIndicator
  split_ifs <;> norm_num

theorem classIndicator_le_one (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (n : ℕ) :
    classIndicator sites S₀ k t x ξ n ≤ 1 := by
  unfold classIndicator
  split_ifs <;> norm_num

theorem classIndicator_periodic (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) :
    Function.Periodic (classIndicator sites S₀ k t x ξ) (t * valuationPeriod sites k) := by
  intro n
  unfold classIndicator
  rw [show t * valuationPeriod sites k = finiteLabelPeriod sites k t from rfl,
    periodicFiniteLabel_periodic sites S₀ k t n]

theorem periodicFiniteLabel_sourcePhase (sites S₀ : Finset ℕ) (k t n : ℕ) :
    (periodicFiniteLabel sites S₀ k t n).2 = n % t := by
  have hd : t ∣ finiteLabelPeriod sites k t := dvd_mul_right t _
  have hh : Nat.ModEq (finiteLabelPeriod sites k t)
      (n % finiteLabelPeriod sites k t + finiteLabelPeriod sites k t) n := by
    simp [Nat.ModEq]
  exact hh.of_dvd hd

theorem classIndicator_sourcePhase (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (n : ℕ)
    (hn : classIndicator sites S₀ k t x ξ n ≠ 0) : n % t = ξ.val := by
  have he : periodicFiniteLabel sites S₀ k t n = (x, ξ.val) := by
    by_contra h
    exact hn (by simp [classIndicator, h])
  have hh := congrArg Prod.snd he
  rwa [periodicFiniteLabel_sourcePhase] at hh

theorem classIndicator_source {sites S₀ : Finset ℕ} {k t : ℕ}
    (hprime : ∀ p ∈ sites, Nat.Prime p)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) {n : ℕ} (hn : 0 < n) :
    classIndicator sites S₀ k t x ξ n =
      if finiteValuationConfig sites S₀ k n = x ∧ n % t = ξ.val then 1 else 0 := by
  have ht : 0 < t := Nat.zero_lt_of_lt ξ.isLt
  simp only [classIndicator, periodicFiniteLabel_eq_source ht hprime hn,
    finiteValuationLabel, Prod.mk.injEq]

theorem classIndicator_mean {a : ℕ} (d : GeneralLocalData a)
    {sites : Finset ℕ} {k t : ℕ} (hprime : ∀ p ∈ sites, Nat.Prime p)
    (x : FiniteValuationConfig sites d.S₀ k) (ξ : Fin t) :
    LambertDigits.Arithmetic.Model.residueAverage (t * valuationPeriod sites k)
      (classIndicator sites d.S₀ k t x ξ) = finiteProxyDensity d sites k t (x, ξ) := by
  have ht : 0 < t := Nat.zero_lt_of_lt ξ.isLt
  change LambertDigits.Arithmetic.Model.residueAverage (finiteLabelPeriod sites k t)
    (fun n => if periodicFiniteLabel sites d.S₀ k t n = (x, ξ.val) then 1 else 0) = _
  have hh := (positiveLabelFrequency_eq_periodMean
    (periodicFiniteLabel sites d.S₀ k t) (fun z => z = (x, ξ.val))
      (periodicFiniteLabel_periodic sites d.S₀ k t)).symm.trans
    (periodicFiniteLabel_frequency_eq ht hprime (fun z => z = (x, ξ.val))
      (finiteLabelPeriod sites k t))
  calc
    _ = LambertDigits.Arithmetic.Model.residueAverage (finiteLabelPeriod sites k t)
        (fun n => @ite ℝ (periodicFiniteLabel sites d.S₀ k t n = (x, ξ.val))
          (Classical.propDecidable _) 1 0) := by
      apply congrArg (LambertDigits.Arithmetic.Model.residueAverage (finiteLabelPeriod sites k t))
      funext n
      by_cases he : periodicFiniteLabel sites d.S₀ k t n = (x, ξ.val) <;> simp [he]
    _ = _ := hh

def classPairWeight (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (q n : ℕ) : ℂ :=
  (classIndicator sites S₀ k t x ξ n : ℂ) *
    (classIndicator sites S₀ k t x ξ (n + t * q) : ℂ)

theorem classPairWeight_bound (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (q n : ℕ) :
    ‖classPairWeight sites S₀ k t x ξ q n‖ ≤ 1 := by
  rw [classPairWeight, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (classIndicator_nonneg _ _ _ _ _ _ _),
    abs_of_nonneg (classIndicator_nonneg _ _ _ _ _ _ _)]
  exact mul_le_one₀ (classIndicator_le_one _ _ _ _ _ _ _)
    (classIndicator_nonneg _ _ _ _ _ _ _) (classIndicator_le_one _ _ _ _ _ _ _)

theorem classPairWeight_periodic (sites S₀ : Finset ℕ) (k t : ℕ)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (q : ℕ) :
    Function.Periodic (classPairWeight sites S₀ k t x ξ q) (t * valuationPeriod sites k) := by
  intro n
  unfold classPairWeight
  rw [classIndicator_periodic sites S₀ k t x ξ n,
    show n + t * valuationPeriod sites k + t * q =
      (n + t * q) + t * valuationPeriod sites k by omega,
    classIndicator_periodic sites S₀ k t x ξ (n + t * q)]

theorem pairWeight_eq_classPairWeight {sites S₀ : Finset ℕ} {k c t : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 2 ≤ c)
    (hprime : ∀ p ∈ sites, Nat.Prime p)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (q : ℕ) {n : ℕ} (hn : 0 < n) :
    pairWeight tags (configurationUnit tags tags.bound x) (configurationUnit tags tags.bound x)
      t ξ.val (t * q) n = classPairWeight sites S₀ k t x ξ q n := by
  have hmod : ((n : ℤ) % t = (ξ.val : ℤ) % t) ↔ n % t = ξ.val := by
    rw [← Int.natCast_mod, ← Int.natCast_mod, Int.natCast_inj,
      Nat.mod_eq_of_lt ξ.isLt]
  rw [pairWeight_eq, codeClassIndicator_eq_configuration tags hc,
    codeClassIndicator_eq_configuration tags hc]
  unfold classPairWeight
  rw [classIndicator_source hprime x ξ hn,
    classIndicator_source hprime x ξ (show 0 < n + t * q by omega)]
  simp only [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod, hmod]
  by_cases hp : n % t = ξ.val <;>
    by_cases ha : finiteValuationConfig sites S₀ k n = x <;>
    by_cases hb : finiteValuationConfig sites S₀ k (n + t * q) = x <;>
    simp [hp, ha, hb]

theorem kernelSum_classPair_eq {sites S₀ : Finset ℕ} {k c t : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 2 ≤ c)
    (hprime : ∀ p ∈ sites, Nat.Prime p)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (X u : ℝ) (S : Finset ℕ) :
    kernelSum X u S (fun q => t * q)
      (fun q => pairWeight tags (configurationUnit tags tags.bound x)
        (configurationUnit tags tags.bound x) t ξ.val (t * q)) =
      kernelSum X u S (fun q => t * q) (classPairWeight sites S₀ k t x ξ) := by
  unfold kernelSum kernelMean sourcesMean
  apply sum_congr rfl
  intro q hq
  congr 1
  apply sum_congr rfl
  intro n hn
  have hn0 : 0 < n := by have hh := (mem_Ioc.mp hn).1; omega
  dsimp only
  rw [pairWeight_eq_classPairWeight tags hc hprime x ξ q hn0]

theorem classKernel_model_uniform (hModell : LambertDigits.Arithmetic.Model.modelLemma26Uniform)
    {sites S₀ : Finset ℕ} {k c t : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 2 ≤ c)
    (hprime : ∀ p ∈ sites, Nat.Prime p)
    (x : FiniteValuationConfig sites S₀ k) (ξ : Fin t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (Real.sqrt X) X,
      ‖kernelSum X u (Icc 1 (H X / t)) (fun q => t * q)
        (fun q => pairWeight tags (configurationUnit tags tags.bound x)
          (configurationUnit tags tags.bound x) t ξ.val (t * q)) -
        modelKernelSum X u (Icc 1 (H X / t)) (classPairWeight sites S₀ k t x ξ)‖ ≤ ε := by
  have ht : 0 < t := Nat.zero_lt_of_lt ξ.isLt
  have hL : 0 < t * valuationPeriod sites k := Nat.mul_pos ht (valuationPeriod_pos k hprime)
  filter_upwards [kernelSum_uniform hModell hL ε hε] with X hX
  intro u hu
  rw [kernelSum_classPair_eq tags hc hprime]
  apply hX u hu (Icc 1 (H X / t)) (by simpa using Nat.div_le_self (H X) t)
    (fun q => t * q)
  · intro q hq
    have hq' := mem_Icc.mp hq
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ht.ne' (by omega)),
      (Nat.mul_le_mul_left t hq'.2).trans (Nat.mul_div_le _ _)⟩
  · intro q hq n
    exact classPairWeight_bound sites S₀ k t x ξ q n
  · intro q hq
    exact classPairWeight_periodic sites S₀ k t x ξ q

#print axioms pairWeight_eq_classPairWeight
#print axioms classIndicator_mean
#print axioms classKernel_model_uniform

end LambertDigits.Binary.ProxyClasses
