import LambertDigits.Binary.ProxyCharacterData
import LambertDigits.Binary.ProxyWindowData
import LambertDigits.Poisson.Hits.VectorSelection

/-!
# Literal signed offset windows with the original phase

A fixed positive translation embeds every finite signed pattern in a
positive rectangle. Both the source counters and the conditioning phase
are transported exactly. The existing bounded-translation theorem keeps
the original filter of good scales.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyIntegerWindow
open LambertDigits.Poisson.Hits LambertDigits.Digits.Laws ProxyPhaseCharacteristic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (hq : 0 < q)

def integerTest {v : ℕ} (ρ : Fin v → ℤ)
    (θ : Fin v → FiniteProxyLabel d sites k₀ q → ℝ) (m : ℕ) : ℂ :=
  phaseChar (∑ j, ∑ γ : FiniteProxyLabel d sites k₀ q,
    θ j γ * (allCount d sites k₀ hq ((m : ℤ) + ρ j) γ : ℝ))

def integerPhaseTest {v : ℕ} (ρ : Fin v → ℤ)
    (θ : Fin v → FiniteProxyLabel d sites k₀ q → ℝ) (ψ m : ℕ) : ℂ :=
  if m % q = ψ then integerTest d sites k₀ hq ρ θ m else 0

def integerLimit {v : ℕ} (ρ : Fin v → ℤ)
    (θ : Fin v → FiniteProxyLabel d sites k₀ q → ℝ) (ψ : ℕ) : ℂ :=
  Complex.exp (∑ j, ∑ γ : FiniteProxyLabel d sites k₀ q,
    (if Int.ModEq (q : ℤ) ((ψ : ℤ) + ρ j) γ.2.val then
      ((q : ℝ) * finiteProxyDensity d sites k₀ q γ : ℂ) else 0) * (phaseChar (θ j γ) - 1))

/-- Every finite Poisson target is a characteristic value of norm at most one. -/
theorem integerLimit_norm_le {v : ℕ} (ρ : Fin v → ℤ)
    (θ : Fin v → FiniteProxyLabel d sites k₀ q → ℝ) (ψ : ℕ) :
    ‖integerLimit d sites k₀ ρ θ ψ‖ ≤ 1 := by
  unfold integerLimit
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  rw [Complex.re_sum]
  apply sum_nonpos
  intro j hj
  rw [Complex.re_sum]
  apply sum_nonpos
  intro γ hγ
  split_ifs
  · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      zero_mul, mul_zero, sub_zero, zero_add, add_zero]
    apply mul_nonpos_of_nonneg_of_nonpos
    · exact mul_nonneg (Nat.cast_nonneg _) (finiteProxyDensity_nonneg d sites k₀ q γ)
    · have hh := Complex.re_le_norm (phaseChar (θ j γ))
      rw [norm_phaseChar] at hh
      linarith
  · simp

def liftTheta {v R : ℕ} (e : Fin v ↪ Fin R)
    (θ : Fin v → FiniteProxyLabel d sites k₀ q → ℝ) :
    Fin R → FiniteProxyLabel d sites k₀ q → ℝ :=
  fun j γ => selectionParameter e (fun i => θ i γ) j

theorem rectangleTest_lift {v R : ℕ} (ρ : Fin v → ℤ)
    (θ : Fin v → FiniteProxyLabel d sites k₀ q → ℝ) (s : ℕ) (e : Fin v ↪ Fin R)
    (he : ∀ j, (s : ℤ) + ρ j = ((e j).val : ℤ) + 1) (m : ℕ) :
    rectangleTest d sites k₀ hq (liftTheta d sites k₀ e θ) m =
      integerTest d sites k₀ hq ρ θ (m + s) := by
  unfold rectangleTest integerTest liftTheta
  congr 1
  rw [sum_comm]
  simp_rw [sum_selection_parameter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro γ hγ
  congr 2
  congr 1
  have hh := he i
  push_cast
  omega

/-- There is a unique original phase before the fixed translation. -/
theorem exists_phase_before_shift (hq : 0 < q) (s : ℕ) (ψ : Fin q) :
    ∃ χ : Fin q, ∀ m : ℕ, (m + s) % q = ψ.val ↔ m % q = χ.val := by
  let χ : Fin q := ⟨(ψ.val + (q - s % q)) % q, Nat.mod_lt _ hq⟩
  have hc : (χ.val + s) % q = ψ.val := by
    have he : ψ.val + (q - s % q) + s % q = ψ.val + q := by
      have hh := Nat.mod_lt s hq
      omega
    calc
      _ = (ψ.val + (q - s % q) + s % q) % q := by
        simp only [χ, Nat.add_mod, Nat.mod_mod]
      _ = (ψ.val + q) % q := by rw [he]
      _ = ψ.val := by simp only [Nat.add_mod_right, Nat.mod_eq_of_lt ψ.isLt]
  refine ⟨χ, ?_⟩
  intro m
  constructor
  · intro hm
    have hh : Nat.ModEq q (m + s) (χ.val + s) := hm.trans hc.symm
    have hz := Nat.ModEq.add_right_cancel' s hh
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt χ.isLt] using hz
  · intro hm
    have hh : Nat.ModEq q m χ.val := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt χ.isLt] using hm
    have hz := (hh.add_right s).trans
      (show Nat.ModEq q (χ.val + s) ψ.val from by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt ψ.isLt] using hc)
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt ψ.isLt] using hz

theorem shifted_phase_modEq (s : ℕ) (ψ χ : Fin q)
    (hphase : ∀ m : ℕ, (m + s) % q = ψ.val ↔ m % q = χ.val) :
    Int.ModEq (q : ℤ) ((χ.val + s : ℕ) : ℤ) (ψ.val : ℤ) := by
  apply Int.natCast_modEq_iff.mpr
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt ψ.isLt] using
    (hphase χ.val).mpr (Nat.mod_eq_of_lt χ.isLt)

theorem rectangleLimit_lift_of_modEq {v R : ℕ} (ρ : Fin v → ℤ)
    (θ : Fin v → FiniteProxyLabel d sites k₀ q → ℝ) (s : ℕ) (e : Fin v ↪ Fin R)
    (he : ∀ j, (s : ℤ) + ρ j = ((e j).val : ℤ) + 1)
    (ψ χ : ℕ) (hc : Int.ModEq (q : ℤ) ((χ + s : ℕ) : ℤ) (ψ : ℤ)) :
    rectangleLimit d sites k₀ (liftTheta d sites k₀ e θ) χ =
      integerLimit d sites k₀ ρ θ ψ := by
  have hcond (i : Fin v) (γ : FiniteProxyLabel d sites k₀ q) :
      γ.2.val = (χ + (e i).val + 1) % q ↔
        Int.ModEq (q : ℤ) ((ψ : ℤ) + ρ i) γ.2.val := by
    have hg : Int.ModEq (q : ℤ) ((χ + (e i).val + 1 : ℕ) : ℤ)
        ((ψ : ℤ) + ρ i) := by
      have hh := hc.add_right (ρ i)
      convert hh using 1
      push_cast
      have hh := he i
      omega
    constructor
    · intro h
      have hz : Int.ModEq (q : ℤ) ((χ + (e i).val + 1 : ℕ) : ℤ) γ.2.val := by
        apply Int.natCast_modEq_iff.mpr
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt γ.2.isLt] using h.symm
      exact hg.symm.trans hz
    · intro h
      have hz := Int.natCast_modEq_iff.mp (hg.trans h)
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt γ.2.isLt] using hz.symm
  unfold rectangleLimit integerLimit
  congr 1
  calc
    _ = ∑ j ∈ univ.image e, ∑ γ : FiniteProxyLabel d sites k₀ q,
        (if γ.2.val = (χ + j.val + 1) % q then
          ((q : ℝ) * finiteProxyDensity d sites k₀ q γ : ℂ) else 0) *
            (phaseChar (liftTheta d sites k₀ e θ j γ) - 1) := by
      symm
      apply sum_subset (subset_univ _)
      intro j hj hnot
      have hz (γ : FiniteProxyLabel d sites k₀ q) : liftTheta d sites k₀ e θ j γ = 0 :=
        selection_parameter_outside e (fun i => θ i γ) j hnot
      simp only [hz, phaseChar_zero, sub_self, mul_zero, sum_const_zero]
    _ = _ := by
      rw [sum_image e.injective.injOn]
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro γ hγ
      simp only [liftTheta, selection_parameter_image, hcond]

theorem rectangleLimit_lift {v R : ℕ} (ρ : Fin v → ℤ)
    (θ : Fin v → FiniteProxyLabel d sites k₀ q → ℝ) (s : ℕ) (e : Fin v ↪ Fin R)
    (he : ∀ j, (s : ℤ) + ρ j = ((e j).val : ℤ) + 1)
    (ψ χ : Fin q) (hphase : ∀ m : ℕ, (m + s) % q = ψ.val ↔ m % q = χ.val) :
    rectangleLimit d sites k₀ (liftTheta d sites k₀ e θ) χ.val =
      integerLimit d sites k₀ ρ θ ψ.val :=
  rectangleLimit_lift_of_modEq d sites k₀ ρ θ s e he ψ.val χ.val
    (shifted_phase_modEq s ψ χ hphase)

/-- Arbitrary finite distinct signed offsets retain the same phasewise
limit on exactly the same filter as the rectangle law. -/
theorem integer_phase_scale_tendsto {l : Filter ℝ} (hl : l ≤ atTop)
    (hrect : ∀ (R : ℕ), 0 < R →
      ∀ θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ, ∀ ψ : Fin q,
        Tendsto (scaleMean (phaseTest d sites k₀ hq θ ψ.val)) l
          (𝓝 (rectangleLimit d sites k₀ θ ψ.val / (q : ℂ))))
    {v : ℕ} (ρ : Fin v → ℤ) (hρ : Function.Injective ρ)
    (θ : Fin v → FiniteProxyLabel d sites k₀ q → ℝ) (ψ : Fin q) :
    Tendsto (scaleMean (integerPhaseTest d sites k₀ hq ρ θ ψ.val)) l
      (𝓝 (integerLimit d sites k₀ ρ θ ψ.val / (q : ℂ))) := by
  obtain ⟨s, R, hR, e, he⟩ := exists_shifted_window_embedding ρ hρ
  obtain ⟨χ, hphase⟩ := exists_phase_before_shift hq s ψ
  have hn (m : ℕ) : ‖integerPhaseTest d sites k₀ hq ρ θ ψ.val m‖ ≤ 1 := by
    unfold integerPhaseTest integerTest
    split_ifs <;> simp
  apply scales_limit_of_shift _ hn hl s
  have hf : (fun m => integerPhaseTest d sites k₀ hq ρ θ ψ.val (m + s)) =
      phaseTest d sites k₀ hq (liftTheta d sites k₀ e θ) χ.val := by
    funext m
    unfold integerPhaseTest phaseTest
    simp only [hphase m, rectangleTest_lift d sites k₀ hq ρ θ s e he m]
  rw [hf, ← rectangleLimit_lift d sites k₀ ρ θ s e he ψ χ hphase]
  exact hrect R (by omega) (liftTheta d sites k₀ e θ) χ

#print axioms rectangleTest_lift
#print axioms rectangleLimit_lift
#print axioms integer_phase_scale_tendsto

end LambertDigits.Binary.ProxyIntegerWindow
