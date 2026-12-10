

import LambertDigits.Partial.ActiveWindowApproximation
import LambertDigits.Partial.CAPWindowPhase

/-! # The original q/Y normalization of the complete CAP windows -/
noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Binary LambertDigits.Digits.Laws
variable {c t : ℕ} (d : PartiallyActiveData c t)

def capWindowPhaseTest (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (r L ψ : ℕ) (h : ℤ) (J m : ℕ) : ℂ :=
  if m % phasePeriod r t = ψ then
    phaseChar ((h : ℝ) * d.capWindowArgument sites k hk r L J m) else 0

theorem capWindowPhaseTest_norm_le (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (r L ψ : ℕ) (h : ℤ) (J m : ℕ) :
    ‖d.capWindowPhaseTest sites k hk r L ψ h J m‖ ≤ 1 := by
  unfold capWindowPhaseTest
  split_ifs <;> simp only [norm_phaseChar, norm_zero] <;> norm_num

/-- Exact finite identity, including the actual dyadic endpoints. -/
theorem capFourierWindowMean_eq_scaleMean (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (r L ψ : ℕ) (h : ℤ) (J : ℕ) (Y : ℝ) :
    d.capFourierWindowMean sites k hk r L ψ h J Y =
      (phasePeriod r t : ℂ) *
        scaleMean (d.capWindowPhaseTest sites k hk r L ψ h J) Y := by
  unfold capFourierWindowMean scaleMean capWindowPhaseTest phasePositions
  rw [sum_filter]
  ring

theorem capFourierWindowMean_tendsto_of_phaseTest
    (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (r L ψ : ℕ) (h : ℤ) (J : ℕ) {l : Filter ℝ}
    (hlimit : Tendsto (scaleMean (d.capWindowPhaseTest sites k hk r L ψ h J)) l
      (𝓝 (CAPWindow.windowExp t r c L ψ
        (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h J /
          (phasePeriod r t : ℂ)))) :
    Tendsto (d.capFourierWindowMean sites k hk r L ψ h J) l
      (𝓝 (CAPWindow.windowExp t r c L ψ
        (fun ξ : Fin L => d.capSourceWeight sites k hk ξ.val) h J)) := by
  have hq : (phasePeriod r t : ℂ) ≠ 0 := by
    exact_mod_cast (phasePeriod_pos (r := r) d.one_le_t).ne'
  have hh := hlimit.const_mul (phasePeriod r t : ℂ)
  rw [mul_div_cancel₀ _ hq] at hh
  exact hh.congr (fun Y => (d.capFourierWindowMean_eq_scaleMean sites k hk r L ψ h J Y).symm)

#print axioms capFourierWindowMean_eq_scaleMean
#print axioms capFourierWindowMean_tendsto_of_phaseTest
end LambertDigits.NumberFields.Galois.PartiallyActiveData
