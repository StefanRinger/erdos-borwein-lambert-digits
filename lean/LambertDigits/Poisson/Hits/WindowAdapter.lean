import LambertDigits.Poisson.Hits.KernelAdapter
import LambertDigits.Poisson.Hits.Window
import LambertDigits.Arithmetic.Model.MinusModelField

/-! # The concrete minus array with a direct S-W window scheme -/

noncomputable section
open scoped BigOperators Classical
open Finset Filter

namespace LambertDigits.Poisson.Hits
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray

/-- The existing coupled minus array in the LambertDigits.Probability data type.
-/
def minusKernelField (Y eta : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    LambertDigits.Probability.ReadField (Fin (Q Y)) (J Y eta) (k Y) :=
  arithToKernel (MinusArray.kernelField Y eta gut K)

theorem minus_kernel_field_geometry (Y eta : ℝ) (heta : eta ≤ 1 / 2)
    (hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    LambertDigits.Probability.Geometry (minusKernelField Y eta gut K) (I Y eta) (codegree Y) (mStar Y)
      (arrayMultiplicity Y eta gut) :=
  arith_to_kernel_geometry (MinusArray.kernel_field_geometry Y eta heta hdQ gut K)

/-- Every fixed window size satisfies the density condition at all
sufficiently large real scales. -/
theorem minus_window_width_eventually (R : ℕ) :
    ∀ᶠ Y : ℝ in atTop, 2 * R ≤ ell Y - x0 Y := by
  have hr := (tendsto_order.mp x0_div_ell_tendsto).2 (1 / 2) (by norm_num)
  filter_upwards [hr, ell_tendsto.eventually_ge_atTop (4 * R + 1)]
    with Y hratio hell
  have hepos : (0 : ℝ) < ell Y := by exact_mod_cast (by omega : 0 < ell Y)
  have hxR : (2 : ℝ) * x0 Y < ell Y := by
    have hx := (div_lt_iff₀ hepos).mp hratio
    linarith
  have hx : 2 * x0 Y < ell Y := by exact_mod_cast hxR
  omega

/-- Exactly the windows used in Proposition, without a core contract.
-/
def minusKernelWindowScheme (Y eta : ℝ) (R : ℕ) (hR : 0 < R)
    (hbreit : 2 * R ≤ ell Y - x0 Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    LambertDigits.Probability.WindowScheme (minusKernelField Y eta gut K) R (1 / 2) R :=
  minusWindowScheme (words Y eta) (x0 Y) (ell Y) R (LPrime Y) (k Y)
    hR hbreit (fun _ hd => dilations_pos hd)
    Fin.val (kappa Y) (retained Y gut) (minusKernelField Y eta gut K) (fun _ _ => rfl)

@[simp] theorem minus_kernel_window_scheme_family (Y eta : ℝ) (R : ℕ) (hR : 0 < R)
    (hbreit : 2 * R ≤ ell Y - x0 Y)
    (gut : Fin (Q Y) → Prop) (K : ∀ s : Fin (Q Y), ModelCoupling Y s)
    (s : Fin (Q Y)) :
    (minusKernelWindowScheme Y eta R hR hbreit gut K).window s =
      windowFamily (words Y eta) (x0 Y) (ell Y) R := rfl

@[simp] theorem minus_kernel_field_initial_weights (Y eta : ℝ) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) (s : Fin (Q Y)) :
    (minusKernelField Y eta gut K).π s = initialWeight Y s := rfl

#print axioms minus_kernel_field_geometry
#print axioms minus_window_width_eventually
#print axioms minusKernelWindowScheme

end LambertDigits.Poisson.Hits
