import LambertDigits.Binary.ProxyIntegerWindow
import LambertDigits.Binary.ProxyWindowSources

/-!
# The binary finite-window contract from the actual signed-offset tests

This adapter removes the auxiliary enumeration of offsets and the unique
binary subcell. It preserves the q/Y normalization and the original finite
source labels in the public hitting-law statement.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology NNReal

namespace LambertDigits.Binary.ProxyFiniteWindow
open LambertDigits.Digits.Laws ProxyPhaseCharacteristic ProxyIntegerWindow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

@[simp] theorem phasePeriod_one (t : ℕ) : phasePeriod 1 t = t := by
  simp only [phasePeriod, Nat.gcd_one_left, Nat.div_one]

def finsetTest {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k : ℕ)
    (hq : 0 < q) (J : Finset ℤ) (θ : J → FiniteProxyLabel d sites k q → ℝ) (m : ℕ) : ℂ :=
  phaseChar (∑ j : J, ∑ γ : FiniteProxyLabel d sites k q,
    θ j γ * (allCount d sites k hq ((m : ℤ) + j.val) γ : ℝ))

def finsetPhaseTest {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k : ℕ)
    (hq : 0 < q) (J : Finset ℤ) (θ : J → FiniteProxyLabel d sites k q → ℝ)
    (ψ m : ℕ) : ℂ := if m % q = ψ then finsetTest d sites k hq J θ m else 0

def finsetLimit {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k : ℕ)
    (J : Finset ℤ) (θ : J → FiniteProxyLabel d sites k q → ℝ) (ψ : ℕ) : ℂ :=
  Complex.exp (∑ j : J, ∑ γ : FiniteProxyLabel d sites k q,
    (if Int.ModEq (q : ℤ) ((ψ : ℤ) + j.val) γ.2.val then
      ((q : ℝ) * finiteProxyDensity d sites k q γ : ℂ) else 0) * (phaseChar (θ j γ) - 1))

theorem finset_phase_scale_tendsto {a q : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k : ℕ) (hq : 0 < q) {l : Filter ℝ} (hl : l ≤ atTop)
    (hrect : ∀ (R : ℕ), 0 < R →
      ∀ θ : Fin R → FiniteProxyLabel d sites k q → ℝ, ∀ ψ : Fin q,
        Tendsto (scaleMean (phaseTest d sites k hq θ ψ.val)) l
          (𝓝 (rectangleLimit d sites k θ ψ.val / (q : ℂ))))
    (J : Finset ℤ) (θ : J → FiniteProxyLabel d sites k q → ℝ) (ψ : Fin q) :
    Tendsto (scaleMean (finsetPhaseTest d sites k hq J θ ψ.val)) l
      (𝓝 (finsetLimit d sites k J θ ψ.val / (q : ℂ))) := by
  let e := (Fintype.equivFin J).symm
  let ρ : Fin (Fintype.card J) → ℤ := fun i => (e i).val
  have hρ : Function.Injective ρ := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  have hh := integer_phase_scale_tendsto d sites k hq hl hrect ρ hρ (fun i => θ (e i)) ψ
  have htest (m : ℕ) : integerPhaseTest d sites k hq ρ (fun i => θ (e i)) ψ.val m =
      finsetPhaseTest d sites k hq J θ ψ.val m := by
    unfold integerPhaseTest finsetPhaseTest integerTest finsetTest
    congr 2
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hlimit : integerLimit d sites k ρ (fun i => θ (e i)) ψ.val =
      finsetLimit d sites k J θ ψ.val := by
    unfold integerLimit finsetLimit
    congr 1
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [funext htest, hlimit] at hh
  exact hh

/-- Pure arithmetic simplification of the unique subcell in base c^1. -/
theorem binary_rate_congruence (t ψ : ℕ) (j : ℤ) (ξ : ℕ) :
    Int.ModEq (t : ℤ) ((0 : ℤ) - (1 : ℤ) * ((ψ : ℤ) + j)) (-(1 : ℤ) * ξ) ↔
      Int.ModEq (t : ℤ) ((ψ : ℤ) + j) ξ := by
  simp only [one_mul, zero_sub, neg_mul, one_mul]
  constructor
  · intro h
    simpa only [neg_neg] using h.neg
  · intro h
    exact h.neg

/-- The actual rectangle law implies all finite marked windows on the
same full-density set; no additional circle-law assumption is introduced. -/
theorem finiteProxyHittingLaw_binary_of_rectangles {c t : ℕ}
    (d : GeneralLocalData (c ^ t)) (sites : Finset ℕ) (k : ℕ) (ht : 0 < t)
    {Ys : Set ℝ} (hYs : LogFullScaleSet Ys)
    (hrect : ∀ (R : ℕ), 0 < R →
      ∀ θ : Fin R → FiniteProxyLabel d sites k t → ℝ, ∀ ψ : Fin t,
        Tendsto (scaleMean (phaseTest d sites k ht θ ψ.val)) (atTop ⊓ 𝓟 Ys)
          (𝓝 (rectangleLimit d sites k θ ψ.val / (t : ℂ)))) :
    FiniteProxyHittingLaw (r := 1) d sites k := by
  unfold FiniteProxyHittingLaw finiteProxyWindowMean finiteProxyWindowArgument
    finiteProxyCount finiteProxyWindowLimit finiteProxyRate
  generalize hperiod : phasePeriod 1 t = q
  have hqt : q = t := hperiod.symm.trans (phasePeriod_one t)
  clear hperiod
  subst q
  simp only [Fin.sum_univ_one, Fin.val_zero,
    Nat.cast_one, Nat.cast_zero]
  refine ⟨Ys, hYs, ?_⟩
  intro ψ hψ J θ
  let θ₀ : J → FiniteProxyLabel d sites k t → ℝ := fun j γ => θ j 0 γ
  have hh := (finset_phase_scale_tendsto d sites k ht
    (inf_le_left : atTop ⊓ 𝓟 Ys ≤ atTop) hrect J θ₀ ⟨ψ, hψ⟩).const_mul (t : ℂ)
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hcancel : (t : ℂ) * (finsetLimit d sites k J θ₀ ψ / (t : ℂ)) =
      finsetLimit d sites k J θ₀ ψ := by field_simp
  rw [hcancel] at hh
  have hcount (m : ℕ) (j : J) (γ : FiniteProxyLabel d sites k t) :
      Nat.card {n : ℕ // 0 < n ∧ proxyHeight 1 t n = (m : ℤ) + j.val ∧
        proxySubcell 1 t n = 0 ∧ finiteProxyLabelHolds d sites k t n γ} =
      allCount d sites k ht ((m : ℤ) + j.val) γ := by
    unfold allCount
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro n
    simp only [proxySubcell, Nat.mod_one, true_and,
      finiteProxyLabelHolds_iff d sites k ht]
  have hrate (j : J) (γ : FiniteProxyLabel d sites k t) :
      ((if Int.ModEq (t : ℤ) ((0 : ℤ) - 1 * ((ψ : ℤ) + j.val)) (-1 * γ.2.val)
        then Real.toNNReal ((t : ℝ) / 1 * finiteProxyDensity d sites k t γ) else 0 : ℝ≥0) : ℂ) =
      (if Int.ModEq (t : ℤ) ((ψ : ℤ) + j.val) γ.2.val then
        ((t : ℝ) * finiteProxyDensity d sites k t γ : ℂ) else 0) := by
    simp only [binary_rate_congruence]
    split_ifs
    · simp only [div_one,
        Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) (finiteProxyDensity_nonneg _ _ _ _ _)),
        Complex.ofReal_mul, Complex.ofReal_natCast]
    · rfl
  have hmean (Y : ℝ) :
      (t : ℂ) / (Y : ℂ) * ∑ m ∈ phasePositions t ψ Y,
        phaseChar (∑ j : J, ∑ γ : FiniteProxyLabel d sites k t,
          θ j 0 γ * (allCount d sites k ht ((m : ℤ) + j.val) γ : ℝ)) =
      (t : ℂ) * scaleMean (finsetPhaseTest d sites k ht J θ₀ ψ) Y := by
    unfold scaleMean finsetPhaseTest finsetTest phasePositions
    rw [sum_filter]
    simp only [θ₀, ite_mul, zero_mul]
    ring
  simp only [hcount, hrate]
  simpa only [← hmean, finsetLimit, θ₀] using hh

#print axioms finset_phase_scale_tendsto
#print axioms finiteProxyHittingLaw_binary_of_rectangles

end LambertDigits.Binary.ProxyFiniteWindow
