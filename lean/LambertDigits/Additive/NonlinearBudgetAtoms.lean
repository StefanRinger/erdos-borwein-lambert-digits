import LambertDigits.Additive.NonlinearReadingField
import LambertDigits.Additive.ColoredPhaseFieldAtoms

/-! # Exact Poisson reference and nonlinear reference-fibre transport

The product appearing here is the proved S-B reference marginal.  The
actual arithmetic remainder in the joint budget is still dependent.
-/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Additive.Model
open LambertDigits.Sieve.PrimeClasses
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
The one-positive-colour Omega reference is exactly the Poisson law with the actual window mean,
including the unused zero colour of the full original colour vector. -/
theorem omegaColorPoissonLaw (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hC : ∀ p ∈ P, omega p ≤ 1) :
    weightedColorPoissonLaw omega 1 P hC=
      poissonDistribution (ModelImport.mean P) (mean_nonneg P) := by
  have hcolor (p : P) : valueColor omega 1 P hC p=(1 : Fin 2) := by
    apply Fin.ext
    exact omega_class.prime p (hP p p.property)
  have hmean : colorMean P (valueColor omega 1 P hC) (1 : Fin 2)=ModelImport.mean P := by
    unfold colorMean ModelImport.mean
    simp only [hcolor,ite_true,one_div]
    exact sum_coe_sort P (fun p : ℕ => (p : ℝ)⁻¹)
  have hsum : (fun z : Fin 2 → ℕ => ∑ b : Fin 2, b.val*z b)=fun z => z 1 := by
    funext z
    simp [Fin.sum_univ_succ]
  unfold weightedColorPoissonLaw
  rw [hsum,product_law_image_coordinate]
  congr 1

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
A bounded arithmetic remainder transports a uniform shifted nonlinear
Poisson-fibre cap through its true reference marginal. -/
theorem nonlinearSumReferenceAtomLe (p q : DiscreteDistribution ℕ)
    (transform : ℕ → ℕ) (small cap : ℕ)
    (hcap : ∀ r : ℕ, cap < r → q.mass r=0) {eta : ℝ}
    (hatom : ∀ r : ℕ, r ≤ cap → ∀ b : ℕ,
      (p.image (fun z => transform (z+r+small))).mass b ≤ eta)
    (b : ℕ) :
    ((p.product q).image (fun zr : ℕ×ℕ => transform (zr.1+zr.2+small))).mass b ≤ eta := by
  let f : ℕ×ℕ → ℝ := fun zr =>
    if transform (zr.1+zr.2+small)=b then p.mass zr.1*q.mass zr.2 else 0
  have hs : Summable f :=
    (fiber_summable (p.product q) (fun zr => transform (zr.1+zr.2+small)) b).congr
      (fun zr => by
        by_cases h : transform (zr.1+zr.2+small)=b <;>
          simp only [f,h,ite_true,ite_false,product_mass])
  have hf (r : ℕ) : (∑' z, f (z,r)) ≤ eta*q.mass r := by
    have he : (∑' z, f (z,r))=
        (p.image (fun z => transform (z+r+small))).mass b*q.mass r := by
      rw [image_mass,←tsum_mul_right]
      apply tsum_congr
      intro z
      by_cases h : transform (z+r+small)=b <;> simp only [f,h,ite_true,ite_false,zero_mul]
    rw [he]
    by_cases hr : r ≤ cap
    · exact mul_le_mul_of_nonneg_right (hatom r hr b) (q.nonneg r)
    · rw [hcap r (by omega),mul_zero,mul_zero]
  calc
    _ = ∑' zr, f zr := by
      rw [image_mass]
      apply tsum_congr
      intro zr
      by_cases h : transform (zr.1+zr.2+small)=b <;>
        simp only [f,h,ite_true,ite_false,product_mass]
    _ = ∑' r, ∑' z, f (z,r) := hs.tsum_prod.trans hs.tsum_comm.symm
    _ ≤ ∑' r, eta*q.mass r :=
      Summable.tsum_le_tsum hf hs.prod_symm.prod (q.sum.summable.mul_left eta)
    _ = eta := by rw [tsum_mul_left,q.sum.tsum_eq,mul_one]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
The genuine scalar nonlinear reference image is exactly the Poisson
factor convolved with its actual original-source remainder marginal. -/
theorem nonlinearOmegaReferenceImage (transform : ℕ → ℕ) (cap small : ℕ)
    (upper : ℝ) (T P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hC : ∀ p ∈ P, omega p ≤ 1) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor omega 1 P hC) a)
    (read : Offset T → Prop) (i : Fin T.card) :
    (((coloredBudgetData omega 1 cap upper T P hC K read).q i).image
      (fun y => transform (y+small)))=
    (((poissonDistribution (ModelImport.mean P) (mean_nonneg P)).product
      ((coloredBudgetData omega 1 cap upper T P hC K read).W i)).image
      (fun zr : ℕ×ℕ => transform (zr.1+zr.2+small))) := by
  change (((weightedColorPoissonLaw omega 1 P hC).product
      ((coloredBudgetData omega 1 cap upper T P hC K read).W i)).image
      (fun zr : ℕ×ℕ => zr.1+zr.2)).image (fun y => transform (y+small))= _
  rw [image_composition,omegaColorPoissonLaw P hP hC]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)).
An actual shifted Poisson-fibre estimate transfers to the genuine scalar
reference law, with the original capped rest still present. -/
theorem nonlinearOmegaReferenceAtomLe (transform : ℕ → ℕ) (cap small : ℕ)
    (upper : ℝ) (T P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hC : ∀ p ∈ P, omega p ≤ 1) {N ξ : ℝ} {Q : ℕ} {a : Fin Q}
    (K : ColorModelCoupling N ξ Q T P (valueColor omega 1 P hC) a)
    (read : Offset T → Prop) (i : Fin T.card) {eta : ℝ}
    (hatom : ∀ r : ℕ, r ≤ cap → ∀ b : ℕ,
      ((poissonDistribution (ModelImport.mean P) (mean_nonneg P)).image
        (fun z => transform (z+r+small))).mass b ≤ eta) (b : ℕ) :
    (((coloredBudgetData omega 1 cap upper T P hC K read).q i).image
      (fun y => transform (y+small))).mass b ≤ eta := by
  rw [nonlinearOmegaReferenceImage transform cap small upper T P hP hC K read i]
  exact nonlinearSumReferenceAtomLe _ _ transform small cap
    (fun r hr => coloredBudgetRestSupport omega 1 cap upper T P hC K read i r
      (by simpa only [one_mul] using hr)) hatom b

end LambertDigits.Additive
