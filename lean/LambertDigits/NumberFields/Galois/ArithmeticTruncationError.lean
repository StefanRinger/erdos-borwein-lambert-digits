import LambertDigits.NumberFields.Galois.ActiveTypeIdentity
import LambertDigits.Binary.TypeMass
import LambertDigits.Binary.FourierTruncation

/-!
# Fourier error of the actual partially active series prefixes

The interchange of the time and source sums and the D*-moment are used
unchanged from the existing resonance development. Only the exact active
height identity and the uniform budget of the capped local data are new.
-/

noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Binary
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem active_source_orbit_budget (r : ℕ) (hr : 1 ≤ r) (h : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P k : ℕ) (hk : 1 ≤ k),
      (∀ p ∈ d.factors.S₀, p ≤ P) → ∀ n : ℕ, 0 < n →
      let w := d.activeCutDifference r (phasePeriod r t) P.primesLE k hk n
      Summable (fun j : ℤ => ‖LambertDigits.Digits.Laws.phaseChar
        ((h : ℝ) * (((c ^ r : ℕ) : ℝ) ^ j * w)) - 1‖) ∧
      (∑' j : ℤ, ‖LambertDigits.Digits.Laws.phaseChar
        ((h : ℝ) * (((c ^ r : ℕ) : ℝ) ^ j * w)) - 1‖) ≤
          if badType P k n then K * dStar d.factors.S₀ n else 0 := by
  obtain ⟨K, hK, hbound⟩ := d.exists_active_type_orbit_budget r hr h
  refine ⟨K, hK, ?_⟩
  intro P k hk hS n hn
  by_cases hb : badType P k n
  · let ρ : Fin r := ⟨d.activeTypeSubcell r n, Nat.mod_lt _ (by omega)⟩
    let T := sourceType d.factors.compensated (phasePeriod r t) n
    have hp : ∀ p ∈ T.1.support, Nat.Prime p :=
      fun p hpm => sourceType_support_prime d.factors.compensated (phasePeriod r t) n hpm
    have hdata := hbound P.primesLE k hk ρ T hp
    have htype : sourceType (d.cut P.primesLE k hk).factors.compensated
        (phasePeriod r t) n = T := rfl
    dsimp only [activeCutDifference, activeTypeWeight]
    rw [htype, if_pos hb]
    convert hdata using 1
    rw [typeHeight_sourceType]
    rfl
  · have hw := d.activeCutDifference_eq_zero r (phasePeriod r t) hk hn hS hb
    simp only [hw, mul_zero, LambertDigits.Digits.Laws.phaseChar_zero, sub_self, norm_zero,
      summable_zero, tsum_zero, if_neg hb, le_refl, and_self]

/-- Uniform in both cutoffs and in every finite time window. -/
theorem exists_active_arithmetic_prefix_budget (r : ℕ) (hr : 1 ≤ r) (h : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P k N : ℕ) (hk : 1 ≤ k),
      (∀ p ∈ d.factors.S₀, p ≤ P) → ∀ M : Finset ℕ,
      (∑ m ∈ M,
        ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ) ^ m *
          ∑ n ∈ Ioc 0 N, (d.factors.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n) -
         LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c ^ r : ℕ) : ℝ) ^ m *
          ∑ n ∈ Ioc 0 N, ((d.cut P.primesLE k hk).factors.coeff n : ℝ) /
            ((c ^ r : ℕ) : ℝ) ^ n)‖) ≤
      K * (N : ℝ) * Real.sqrt (dStarMomentConstant d.factors.S₀ * badTypeError P k) := by
  obtain ⟨K, hK, horbit⟩ := d.active_source_orbit_budget r hr h
  refine ⟨K, hK, ?_⟩
  intro P k N hk hS M
  have hB : 2 ≤ c ^ r := d.two_le_c.trans (Nat.le_self_pow (by omega) c)
  have hp := finite_window_fourier_error_le_budget hB h M (Ioc 0 N)
    (fun n => (d.factors.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n)
    (fun n => ((d.cut P.primesLE k hk).factors.coeff n : ℝ) / ((c ^ r : ℕ) : ℝ) ^ n)
    (d.activeTypeHeight r) (d.activeCutDifference r (phasePeriod r t) P.primesLE k hk)
    (fun n => if badType P k n then K * dStar d.factors.S₀ n else 0)
    (fun n _ => d.activeType_difference_identity r (phasePeriod r t) _ k hk n)
    (fun n hn => (horbit P k hk hS n (mem_Ioc.mp hn).1).1)
    (fun n hn => (horbit P k hk hS n (mem_Ioc.mp hn).1).2)
  apply hp.trans
  have hm : (∑ n ∈ (Ioc 0 N).filter (badType P k), (dStar d.factors.S₀ n : ℝ)) ≤
      (N : ℝ) * Real.sqrt (dStarMomentConstant d.factors.S₀ * badTypeError P k) := by
    by_cases hN : N = 0
    · simp [hN]
    · have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
      simpa only [mul_comm] using (div_le_iff₀ hNr).mp
        (badType_dStar_prefix_mean_le d.factors.S₀ P k N)
  calc
    _ = K * ∑ n ∈ (Ioc 0 N).filter (badType P k), (dStar d.factors.S₀ n : ℝ) := by
      simp only [sum_filter, mul_sum, mul_ite, mul_zero]
    _ ≤ K * ((N : ℝ) * Real.sqrt (dStarMomentConstant d.factors.S₀ * badTypeError P k)) :=
      mul_le_mul_of_nonneg_left hm hK
    _ = _ := by ring

#print axioms active_source_orbit_budget
#print axioms exists_active_arithmetic_prefix_budget
end LambertDigits.NumberFields.Galois.PartiallyActiveData
