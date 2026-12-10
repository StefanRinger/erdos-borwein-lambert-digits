import LambertDigits.Profiles.Adaptive.PositiveFiberTransportRows

/-! # The real Poisson-record fiber and unconditional joint atom cap

Only the original count-model reference is conditioned on its own record.
The arithmetic remainder is a fixed observable parameter, never an
independent coordinate or a conditioning event in the coupled source.
-/
noncomputable section
open Finset Real Filter LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Digits.Foundation.Pivot
open scoped Classical Topology BigOperators
namespace LambertDigits.Profiles.Adaptive.PositiveTower
open LambertDigits.Foundations.Entropy
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Paper: prop:positive (Proposition F.32).
The already verified record-fiber bijection transports all hidden counts,
including empty rows; the new ingredient is only their nonlinear image law.
-/
theorem imagePoissonFiberAtomBound {D J : Type} [Fintype D]
    {μ χ : ℝ} (hμ : 0 < μ) (hχ : 2 ≤ χ)
    (F : D → CentralImageFamily μ χ hμ hχ)
    (e : I → Option ℕ) (js : D → List ℕ)
    (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length))
    {B : ℕ} (hB : 2 ≤ B) {R : ℝ} (hR : 0 ≤ R)
    {q θ gap : ℝ} {k L0 H0 ell : ℕ}
    (hsep : ∀ d, (js d).Pairwise (fun j t => j + k < t))
    (hword : ∀ d j, j ∈ js d → j + L0 ≤ ell)
    (hmin : ∀ d j, j ∈ js d → H0 ≤ j)
    (hwidth : ∀ d j, j ∈ js d →
      ((F d).summand j).upper - ((F d).summand j).lower ≤ R * baseWeight B j)
    (hconcentration : ∀ d j, j ∈ js d →
      IntervalConcentration ((F d).summand j) (q * baseWeight B j) ((F d).summand j).cap)
    (hcap : ∀ d j, j ∈ js d → ((F d).summand j).cap = θ)
    (hnum : baseWeight B L0 + 2 * R * baseWeight B k < q)
    (hsize : 2 * R * baseWeight B H0 < gap) (hgap : 0 < gap)
    (a b : D → J → ℝ) (hlen : ∀ d c, b d c - a d c ≤ baseWeight B ell)
    (htarget : ∀ d c c', c ≠ c' → b d c + gap ≤ a d c' ∨ b d c' + gap ≤ a d c)
    (σ : D → ℝ) (E : Set (I → ℕ))
    (hE : ∀ z : poissonFiberValue μ χ e, z.1 ∈ E →
      ∀ d, σ d + imageListSum (F d) (js d)
        (poissonFiberRowsEquiv μ χ e js κ z d) ∈ ⋃ c, Set.Icc (a d c) (b d c)) :
    weightedEventMass (poissonFiberReference hμ hχ e).mass E ≤
      θ ^ (∑ d, (js d).length) := by
  rw [poisson_fiber_reference_event]
  let eqv := poissonFiberRowsEquiv μ χ e js κ
  have hfinite : (∑ z : poissonFiberValue μ χ e,
      if z.1 ∈ E then (poissonFiberReference hμ hχ e).mass z.1 else 0) ≤
    ∑ z : poissonFiberValue μ χ e,
      if ∀ d, σ d + imageListSum (F d) (js d) (eqv z d) ∈ ⋃ c, Set.Icc (a d c) (b d c)
      then centralRowsMass μ χ js (eqv z) else 0 := by
    apply sum_le_sum
    intro z _
    by_cases hz : z.1 ∈ E
    · have ht : ∀ d, σ d + imageListSum (F d) (js d) (eqv z d) ∈
          ⋃ c, Set.Icc (a d c) (b d c) := hE z hz
      simp only [hz, ht, forall_true_iff, if_true]
      exact le_of_eq (poisson_fiber_rows_mass hμ hχ e js κ z)
    · simp only [hz, if_false]
      split_ifs
      · exact prod_nonneg (fun d _ => central_lists_mass_nonneg hμ hχ (js d) (eqv z d))
      · exact le_rfl
  have hreindex := Fintype.sum_equiv eqv
    (fun z => if ∀ d, σ d + imageListSum (F d) (js d) (eqv z d) ∈ ⋃ c, Set.Icc (a d c) (b d c)
      then centralRowsMass μ χ js (eqv z) else 0)
    (fun z => if ∀ d, σ d + imageListSum (F d) (js d) (z d) ∈ ⋃ c, Set.Icc (a d c) (b d c)
      then centralRowsMass μ χ js z else 0) (fun _ => rfl)
  rw [hreindex] at hfinite
  exact hfinite.trans (imageRowsAtomBound hμ hχ F js hB hR hsep hword hmin hwidth
    hconcentration hcap hnum hsize hgap a b hlen htarget σ)

/-- Paper: prop:positive (Proposition F.32).
Gain in bits for the actual per-pivot cap θ.
-/
def pivotGainBits (θ : ℝ) (P : ℕ) : ℝ := (P : ℝ) * logb 2 (1 / θ)

/-- Paper: prop:positive (Proposition F.32), nonnegative actual bit gain.
-/
theorem pivotGainBitsNonneg {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (P : ℕ) :
    0 ≤ pivotGainBits θ P := by
  have hinv : 1 ≤ 1 / θ := (le_div_iff₀ hθ).mpr (by simpa using hθ1)
  exact mul_nonneg (Nat.cast_nonneg P) (Real.logb_nonneg one_lt_two hinv)

/-- Paper: prop:positive (Proposition F.32), exact conversion of the cap into bits.
-/
theorem pivotGainBitsPower {θ : ℝ} (hθ : 0 < θ) (P : ℕ) :
    θ ^ P = (2 : ℝ) ^ (-pivotGainBits θ P) := by
  unfold pivotGainBits
  rw [one_div, Real.logb_inv]
  have he : -((P : ℝ) * -logb 2 θ) = logb 2 θ * (P : ℝ) := by ring
  rw [he, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hθ]

/-- Paper: prop:positive (Proposition F.32).
Joint word/record atom bound under the actual unconditional model marginal.
The rest w is an arbitrary fixed parameter, and K may be instantiated with a
set depending on that fixed parameter. No independence involving W is assumed.
-/
theorem imagePoissonRecordAtomBound {D J : Type} [Fintype D]
    {W C : Type*} [DecidableEq C]
    {μ χ : ℝ} (hμ : 0 < μ) (hχ : 2 ≤ χ)
    (K : Finset I) (X : W → (I → ℕ) → C) (w : W) (x : C)
    (F : D → CentralImageFamily μ χ hμ hχ)
    (e : I → Option ℕ) (js : D → List ℕ)
    (κ : hiddenCoordinate e ≃ (Σ d, Fin (js d).length))
    {B : ℕ} (hB : 2 ≤ B) {R : ℝ} (hR : 0 ≤ R)
    {q θ gap : ℝ} (hθ : 0 < θ) {k L0 H0 ell : ℕ}
    (hsep : ∀ d, (js d).Pairwise (fun j t => j + k < t))
    (hword : ∀ d j, j ∈ js d → j + L0 ≤ ell)
    (hmin : ∀ d j, j ∈ js d → H0 ≤ j)
    (hwidth : ∀ d j, j ∈ js d →
      ((F d).summand j).upper - ((F d).summand j).lower ≤ R * baseWeight B j)
    (hconcentration : ∀ d j, j ∈ js d →
      IntervalConcentration ((F d).summand j) (q * baseWeight B j) ((F d).summand j).cap)
    (hcap : ∀ d j, j ∈ js d → ((F d).summand j).cap = θ)
    (hnum : baseWeight B L0 + 2 * R * baseWeight B k < q)
    (hsize : 2 * R * baseWeight B H0 < gap) (hgap : 0 < gap)
    (a b : D → J → ℝ) (hlen : ∀ d c, b d c - a d c ≤ baseWeight B ell)
    (htarget : ∀ d c c', c ≠ c' → b d c + gap ≤ a d c' ∨ b d c' + gap ≤ a d c)
    (σ : D → ℝ)
    (hX : ∀ z : poissonFiberValue μ χ e, X w z.1 = x →
      ∀ d, σ d + imageListSum (F d) (js d)
        (poissonFiberRowsEquiv μ χ e js κ z d) ∈ ⋃ c, Set.Icc (a d c) (b d c)) :
    weightedEventMass (poissonReferenceProduct (I := I) μ hμ.le).mass
      {z | X w z = x ∧ poissonCoarseRecord μ χ K z = e} ≤
      weightedEventMass (poissonReferenceProduct (I := I) μ hμ.le).mass
        {z | poissonCoarseRecord μ χ K z = e} *
          (2 : ℝ) ^ (-pivotGainBits θ (Fintype.card (hiddenCoordinate e))) := by
  have hP : Fintype.card (hiddenCoordinate e) = ∑ d, (js d).length := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr κ
  rw [hP]
  apply poisson_coarse_record_atom_of_reference hμ hχ K X w x e
  rw [← pivotGainBitsPower hθ]
  exact imagePoissonFiberAtomBound hμ hχ F e js κ hB hR hsep hword hmin hwidth hconcentration hcap
    hnum hsize hgap a b hlen htarget σ {z | X w z = x} hX

end LambertDigits.Profiles.Adaptive.PositiveTower
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.imagePoissonFiberAtomBound
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.pivotGainBitsNonneg
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.pivotGainBitsPower
#print axioms LambertDigits.Profiles.Adaptive.PositiveTower.imagePoissonRecordAtomBound
