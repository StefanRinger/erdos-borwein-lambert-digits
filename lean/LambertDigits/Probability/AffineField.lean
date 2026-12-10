import LambertDigits.Probability.AffineGeometry
import LambertDigits.Probability.ProjectionInjective

/-! A common reading-field adapter for the affine and permutation counterexamples. -/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability
variable (q : ℕ) [Fact q.Prime]

/-- An arbitrary actual site law in the affine list geometry;
the reference is always the product of uniform site values. -/
def affineSourceField (P : Law (Fin q → Fin q)) : SourceField Unit (Fin q) (q * q) q where
  pi := fun _ => 1
  admissible := fun _ _ => univ
  A := fun _ => affineList q
  P := fun _ => P.mass
  q := fun _ _ _ => 1 / (q : ℝ)
  pi_nonneg := by intro s; norm_num
  pi_sum := by simp
  P_nonneg := fun _ => P.nonneg
  P_sum := fun _ => P.sum_eq_one
  pAdmissible := by intro s x hx i; exact mem_univ _
  q_nonneg := by intro s i z; positivity
  q_sum := by
    intro s i
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
    simp [hq]
  qAdmissible := by intro s i z hz; exact False.elim (hz (mem_univ _))
  P_ll_q := by
    intro s x hx i
    exact one_div_ne_zero (by exact_mod_cast (Fact.out : q.Prime).ne_zero)

def affineField (P : Law (Fin q → Fin q)) : ReadField Unit (q * q) q :=
  (affineSourceField q P).projection

variable (P : Law (Fin q → Fin q))

/-- I=J=q², m*=q, and the hypothetical co-degree is bounded by exactly one. -/
theorem affine_field_geometry :
    Geometry (affineField q P) (q * q) 1 q (fun _ _ => q) := by
  apply (affineSourceField q P).projection_geometry
  · intro s i z hz
    exact le_of_eq (affine_list_card q i z)
  · intro s
    simp
  · intro s i
    exact le_rfl
  · intro s i j hij z hz w hw
    exact le_of_eq (affine_list_inter_card q i j hij z w)
  · exact le_rfl

/-- The full count law is exactly the image of the original site source. -/
theorem affine_field_counter_test (f : (Fin (q * q) → ℝ) → ℝ) :
    expectation ((affineField q P).P ()) (fun y => f (N y)) =
      expectation P.mass (fun x => f (N (affinePath q x))) := by
  exact (affineSourceField q P).projection_counter_law () f

/-- Positive image paths have an actual preimage of positive mass. -/
theorem affine_field_support (y : path (q * q) q) (hy : (affineField q P).P () y ≠ 0) :
    ∃ x, P.mass x ≠ 0 ∧ affinePath q x = y := by
  exact image_weight_ne_zero_preimage P.mass (coordinates_image (affineList q)) y hy

/-- The pair balance is independent of the actual site law. -/
theorem affine_field_p2 : (affineField q P).P2 = (q : ℝ) * ((q : ℝ) - 1) := by
  simp only [ReadField.P2, Finset.univ_unique, Finset.sum_singleton]
  rw [show (affineField q P).π () = 1 from rfl, one_mul, ← expectation_sum]
  rw [affine_field_counter_test q P (fun v => ∑ a, v a * (v a - 1))]
  simp only [affine_pair_count, expectation_constant]

/-- Each path has exactly q² incidences. -/
theorem affine_sum_n (x : Fin q → Fin q) :
    (∑ a, N (affinePath q x) a) = (q * q : ℕ) := by
  rw [sum_N]
  simp [affinePath]

/-- The actual mean cell count is one for every site law. -/
theorem affine_field_b : (affineField q P).b = 1 := by
  simp only [ReadField.b, Finset.univ_unique, Finset.sum_singleton]
  rw [show (affineField q P).π () = 1 from rfl, one_mul, ← expectation_sum]
  rw [affine_field_counter_test q P (fun v => ∑ a, v a)]
  simp only [affine_sum_n, expectation_constant]
  have hq0 : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  exact div_self (by exact_mod_cast (Nat.mul_ne_zero hq0 hq0))

/-- The unique hypothetical site value hitting the specified cell. -/
def affineCellValue (i : Fin q) (a : Fin (q * q)) : Fin q :=
  (affineCoordinate q).symm
    (affineCoordinate q (finProdFinEquiv.symm a).2 +
      affineCoordinate q (finProdFinEquiv.symm a).1 * affineCoordinate q i)

@[simp] theorem affine_list_mem_iff_value (i z : Fin q) (a : Fin (q * q)) :
    a ∈ affineList q i z ↔ z = affineCellValue q i a := by
  obtain ⟨⟨d, x⟩, rfl⟩ := finProdFinEquiv.surjective a
  rw [affine_list_mem]
  simp only [affineCellValue, Equiv.symm_apply_apply]
  rw [← (affineCoordinate q).injective.eq_iff]
  simp only [Equiv.apply_symm_apply]
  exact eq_sub_iff_add_eq.trans eq_comm

/-- Every reference hit mass is exactly 1/q. -/
theorem affine_field_reference_hits (i : Fin q) (a : Fin (q * q)) :
    (affineField q P).referenceHits () i a = 1 / (q : ℝ) := by
  change (affineSourceField q P).projection.referenceHits () i a = _
  rw [(affineSourceField q P).projection_reference_hits]
  simp [affineSourceField, affine_list_mem_iff_value]

/-- Uniform individual site values suffice for cell mean one;
independence is not required. -/
theorem affine_field_mean_one
    (hmarg : ∀ i z : Fin q, expectation P.mass (fun x => if x i = z then 1 else 0) = 1 / (q : ℝ))
    (a : Fin (q * q)) : expectation ((affineField q P).P ()) (fun y => N y a) = 1 := by
  rw [affine_field_counter_test q P (fun v => v a)]
  simp only [N, hits, affinePath, affine_list_mem_iff_value, expectation_sum, hmarg]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  simp [hq]

/-- The exact budget, since all affine site encodings are injective. -/
theorem affine_field_kbar :
    (affineField q P).Kbar = kl P.mass (fun _ => ∏ _ : Fin q, 1 / (q : ℝ)) := by
  have h := (affineSourceField q P).projection_k_eq_of_injective () (affine_list_injective q)
  change (∑ s : Unit, (affineField q P).π s * (affineField q P).K s) = _
  simpa only [Finset.univ_unique, Finset.sum_singleton,
    affineField, SourceField.projection, affineSourceField, one_mul] using h

/-- The exact square sum for the actual prefix filtration. -/
theorem affine_field_s2 : (affineField q P).S2 = rawS2 P.mass (affineList q) := by
  have h := (affineSourceField q P).projection_s2_at_eq_of_injective () (affine_list_injective q)
  change (∑ s : Unit, (affineField q P).π s * (affineField q P).s2At s) = _
  simpa only [Finset.univ_unique, Finset.sum_singleton,
    affineField, SourceField.projection, affineSourceField, one_mul] using h

/-- On a permutation support, every zero-row cell is hit exactly once with certainty. -/
theorem affine_field_zero_row_one
    (hperm : ∀ x, P.mass x ≠ 0 → Function.Bijective x)
    (a : Fin q) (y : path (q * q) q) (hy : (affineField q P).P () y ≠ 0) :
    N y (finProdFinEquiv (affineZero q, a)) = 1 := by
  obtain ⟨x, hx, rfl⟩ := affine_field_support q P y hy
  exact affine_zero_row_hit_count q x (hperm x hx) a

#print axioms affine_field_geometry
#print axioms affine_field_p2
#print axioms affine_field_b
#print axioms affine_field_s2
end LambertDigits.Probability
