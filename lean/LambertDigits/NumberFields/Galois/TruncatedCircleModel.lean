import LambertDigits.NumberFields.Galois.ModelContinuity
import LambertDigits.NumberFields.Galois.ResonanceCircleModel
import LambertDigits.NumberFields.Galois.TruncatedData

/-! The actual capped circle distributions converge to the full model. -/

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open LambertDigits.Binary
variable {c t : ℕ} (d : PartiallyActiveData c t)

def diagonalCut (n : ℕ) : PartiallyActiveData c t :=
  d.cut (n + 1).primesLE (2 * (n + 1)) (by omega)

theorem diagonalCut_typeWeight_eventually (T : LocalType)
    (hp : ∀ p ∈ T.1.support, Nat.Prime p) :
    ∀ᶠ n : ℕ in atTop,
      typeWeight (d.diagonalCut n).fullyActiveFactors T = typeWeight d.fullyActiveFactors T := by
  filter_upwards [eventually_ge_atTop
    (max (T.1.support.sup id) ((d.factors.S₀ ∪ T.1.support).sup (fun p => T.1 p)))] with n hn
  have hv (p : ℕ) (hpm : p ∈ d.factors.S₀ ∪ T.1.support) : T.1 p ≤ 2 * (n + 1) := by
    have hb := (Finset.le_sup (f := fun p => T.1 p) hpm).trans ((le_max_right _ _).trans hn)
    omega
  have hs (p : ℕ) (hpm : p ∈ T.1.support) : p ∈ (n + 1).primesLE := by
    apply Nat.mem_primesLE.mpr
    have hpn : p ≤ n := (Finset.le_sup (f := id) hpm).trans ((le_max_left _ _).trans hn)
    exact ⟨by omega, hp p hpm⟩
  unfold typeWeight
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro p hpm
    change ((d.factors.H p (min (T.1 p) (2 * (n + 1))) : ℤ) : ℚ) / _ = _
    rw [min_eq_left (hv p (mem_union.mpr (Or.inl hpm)))]
    rfl
  · apply prod_congr rfl
    intro p hpm
    change (if 2 ≤ T.1 p then
      ((if T.1 p = 1 then (c ^ t : ℕ) else
        d.factors.G p (min (T.1 p) (if p ∈ (n + 1).primesLE then 2 * (n + 1) else 1)) : ℤ) : ℚ) /
          ((c ^ t : ℕ) : ℚ) else 1) = _
    rw [if_pos (hs p (Finset.mem_sdiff.mp hpm).1),
      min_eq_left (hv p (mem_union.mpr (Or.inr (Finset.mem_sdiff.mp hpm).1)))]
    rfl

theorem circleLaw_eq_proxyLaw {r : ℕ} (hr : 1 ≤ r) (ψ : ℕ) :
    d.circleLaw r ψ = proxyCircleLaw (r := r) d.fullyActiveFactors ψ := by
  apply Subtype.ext
  exact d.circleMeasure_eq_proxy hr ψ

theorem diagonalCut_circleLaw_tendsto (r : ℕ) (hr : 1 ≤ r) (ψ : ℕ) :
    Tendsto (fun n : ℕ => (d.diagonalCut n).circleLaw r ψ) atTop
      (𝓝 (d.circleLaw r ψ)) := by
  have hh := proxy_model_family_tendsto d.fullyActiveFactors
    (fun n => (d.diagonalCut n).fullyActiveFactors) d.two_le_c r hr d.one_le_t
    (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    d.diagonalCut_typeWeight_eventually ψ
  simpa only [d.circleLaw_eq_proxyLaw hr,
    circleLaw_eq_proxyLaw _ hr] using hh

#print axioms diagonalCut_typeWeight_eventually
#print axioms diagonalCut_circleLaw_tendsto
end LambertDigits.NumberFields.Galois.PartiallyActiveData
