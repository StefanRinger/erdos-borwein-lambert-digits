

import LambertDigits.Partial.ActiveLowUniform

/-!
# The actual low-frequency collision kernel of a periodic class

For source gaps t*q, the actual exponent difference is divided by t.
The periodic class retains its actual density δ; the limit is t*δ²/2
and does not depend on the active prime density.
-/

noncomputable section
open Finset Filter Real LambertDigits.Arithmetic.Model LambertDigits.Collision LambertDigits.Binary
open LambertDigits.Binary.FiniteAutocorrelation
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Galois.PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem active_classes_kernel_uniform {M : ℕ} [NeZero M]
    (f : ℕ → ℝ) (hper : Function.Periodic f (t * M))
    (hf : ∀ n, f n = 0 ∨ f n = 1) (ξ : Fin t)
    (hphase : ∀ n, f n ≠ 0 → n % t = ξ.val) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u ∈ Set.Icc (sqrt X) X,
      ‖d.activeKernelSum X u (Icc 1 (scaledCollisionCutoff t X)) (fun q => t * q)
        (fun q n => (f n : ℂ) * (f (n + t * q) : ℂ)) -
        (((t : ℝ) * (residueAverage (t * M) f) ^ 2 : ℝ) : ℂ) / 2‖ ≤ ε := by
  have ht : 0 < t := d.one_le_t
  have hQ : 0 < t * M := Nat.mul_pos ht (Nat.pos_of_ne_zero (NeZero.ne M))
  filter_upwards [d.active_kernel_sum_uniform hQ (ε / 2) (half_pos hε),
    active_model_kernel_sum_classes_uniform f ht hper hf ξ hphase (ε / 2) (half_pos hε)]
    with X hTransfer hModell
  intro u hu
  have hcard : (Icc 1 (scaledCollisionCutoff t X)).card ≤ H X := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel, scaledCollisionCutoff] using
      Nat.div_le_self (H X) t
  have hgap : ∀ q ∈ Icc 1 (scaledCollisionCutoff t X),
      1 ≤ t * q ∧ t * q ≤ H X := by
    intro q hq
    have hq' := mem_Icc.mp hq
    refine ⟨Nat.mul_pos ht hq'.1, ?_⟩
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le ht).mp hq'.2
  have hweights : ∀ q ∈ Icc 1 (scaledCollisionCutoff t X),
      ∀ n, ‖(f n : ℂ) * (f (n + t * q) : ℂ)‖ ≤ 1 := by
    intro q hq n
    rcases hf n with h₁ | h₁ <;> rcases hf (n + t * q) with h₂ | h₂ <;>
      norm_num [h₁, h₂]
  have hperiod : ∀ q ∈ Icc 1 (scaledCollisionCutoff t X),
      Function.Periodic (fun n => (f n : ℂ) * (f (n + t * q) : ℂ)) (t * M) := by
    intro q hq n
    dsimp only
    rw [hper n]
    congr 1
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      congrArg (fun x : ℝ => (x : ℂ)) (hper (n + t * q))
  have hT := hTransfer u hu _ hcard (fun q => t * q) hgap _ hweights hperiod
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hT (hModell d.factors.P₀ u hu)).trans_eq (by ring))

end LambertDigits.NumberFields.Galois.PartiallyActiveData

#print axioms LambertDigits.NumberFields.Galois.PartiallyActiveData.active_classes_kernel_uniform
