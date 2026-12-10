import LambertDigits.Poisson.Hits.MarksField
import LambertDigits.Poisson.Hits.Window
import LambertDigits.Poisson.Hits.KernelAdapter

/-!
# Marked windows at the concrete τ field

Every window start `(d,x)` is retained and carries all `R · G`
coordinates of heights and marks. Initial classes have the same windows
even when the deletion mask makes all their lists empty.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Poisson.Hits.TauArray
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray
set_option backward.isDefEq.respectTransparency false

/-- The pure height field serves only for geometric window transport.
It has the same raw laws and the same v₂(τ) shift. -/
def heightsField (Y η : ℝ) (gut : Fin (Q Y) → Prop)
    (p : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (p s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    LambertDigits.Arithmetic.Model.ReadField (Fin (Q Y)) (J Y η) (k Y) :=
  readFieldFromDiscreteLaws (initialDistribution Y) p q
    (heightsList Y η gut)
    (fun s i => minusAdmissibleLists (words Y η) (x0 Y) (ell Y) (LPrime Y)
      s.val (kappa Y s) (retained Y gut s) i.val)
    (fun s i y => mem_minus_admissible_lists_iff.mpr ⟨y, rfl⟩) hll

/-- The R height cells of a τ window satisfy the unmarked scheme. -/
def heightsWindowScheme (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (hbreit : 2 * R ≤ ell Y - x0 Y) (gut : Fin (Q Y) → Prop)
    (p : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (p s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    LambertDigits.Probability.WindowScheme (arithToKernel (heightsField Y η gut p q hll)) R (1 / 2) R :=
  minusWindowScheme (words Y η) (x0 Y) (ell Y) R (LPrime Y) (k Y)
    (by omega) hbreit (fun _ hd => dilations_pos hd) Fin.val (kappa Y)
    (retained Y gut) (arithToKernel (heightsField Y η gut p q hll)) (fun _ _ => rfl)

/-- The full marked family is a directly usable S-W scheme.
Both conditions concern every hypothetical list. -/
def windowScheme (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (hbreit : 2 * R ≤ ell Y - x0 Y) (gut : Fin (Q Y) → Prop)
    (p : Fin (Q Y) → DiscreteDistribution (Fin (k Y) → ℕ))
    (q : Fin (Q Y) → Fin (k Y) → DiscreteDistribution ℕ)
    (hll : ∀ s x, (p s).mass x ≠ 0 → ∀ i, (q s i).mass (x i) ≠ 0) :
    LambertDigits.Probability.WindowScheme (arithToKernel (field Y η R hR gut p q hll))
      (R * G R) ((1 / 2 : ℝ) / G R) R := by
  apply windowSchemeWithMarks (arithToKernel (heightsField Y η gut p q hll))
    (arithToKernel (field Y η R hR gut p q hll))
    (heightsWindowScheme Y η R hR hbreit gut p q hll) (G_pos R hR)
  · intro s i z hz
    obtain ⟨y, rfl⟩ := (mem_admissible_iff Y η R hR gut s i z).mp hz
    rw [list_projection]
    exact mem_minus_admissible_lists_iff.mpr ⟨y, rfl⟩
  · intro s i z hz
    obtain ⟨y, rfl⟩ := (mem_admissible_iff Y η R hR gut s i z).mp hz
    exact list_proj_inj_on Y η R hR gut s i y

/-- The scheme for the actual model couplings and remainder variables. -/
def kernelWindowScheme (Y η : ℝ) (R : ℕ) (hR : 1 ≤ R)
    (hbreit : 2 * R ≤ ell Y - x0 Y) (gut : Fin (Q Y) → Prop)
    (K : ∀ s : Fin (Q Y), ModelCoupling Y s) :
    LambertDigits.Probability.WindowScheme (arithToKernel (kernelField Y η R hR gut K))
      (R * G R) ((1 / 2 : ℝ) / G R) R :=
  windowScheme Y η R hR hbreit gut _ _ _

#print axioms windowScheme
#print axioms kernelWindowScheme

end LambertDigits.Poisson.Hits.TauArray
