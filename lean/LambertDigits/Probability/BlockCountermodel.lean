import LambertDigits.Probability.BlockField
import LambertDigits.Probability.PermutationSource

/-! # The counterexample from permuting whole cell blocks

Here q sites read a uniform permutation of q blocks,
each with m cell copies. Distinct realized lists are disjoint.
Nevertheless the hypothetical co-degree is m, since both sites could
read the same admissible block value. All balances belong to the
required reading field.
-/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

/-- The concrete probabilistic reading field of the block-copy counterexample. -/
def blockCountermodel (q m : ℕ) (hq : 0 < q) : ReadField Unit (q * m) q :=
  blockField m (permutationLaw q) hq

variable {q m : ℕ} (hq : 0 < q)

theorem block_countermodel_geometry (hm : 0 < m) :
    Geometry (blockCountermodel q m hq) (q * m) m m (fun _ _ => m) :=
  block_field_geometry (permutationLaw q) hq hm

theorem block_countermodel_n_one (y : path (q * m) q)
    (hy : (blockCountermodel q m hq).P () y ≠ 0) (a : Fin (q * m)) : N y a = 1 :=
  block_field_n_one (permutationLaw q) hq
    (fun x hx => (permutation_law_ne_zero_iff q x).mp hx) y hy a

theorem block_countermodel_mean_one (a : Fin (q * m)) :
    expectation ((blockCountermodel q m hq).P ()) (fun y => N y a) = 1 :=
  block_field_mean_one (permutationLaw q) hq
    (fun x hx => (permutation_law_ne_zero_iff q x).mp hx) a

theorem block_countermodel_empty_zero : (blockCountermodel q m hq).empty = 0 :=
  block_field_empty_zero (permutationLaw q) hq
    (fun x hx => (permutation_law_ne_zero_iff q x).mp hx)

theorem block_countermodel_p2_zero : (blockCountermodel q m hq).P2 = 0 :=
  block_field_p2_zero (permutationLaw q) hq
    (fun x hx => (permutation_law_ne_zero_iff q x).mp hx)

theorem block_countermodel_b_one (hm : 0 < m) : (blockCountermodel q m hq).b = 1 :=
  block_field_b_one (permutationLaw q) hq hm
    (fun x hx => (permutation_law_ne_zero_iff q x).mp hx)

theorem block_countermodel_flambda_one :
    (blockCountermodel q m hq).Flambda (fun _ _ => 1) = (q * m : ℕ) := by
  simp only [ReadField.Flambda, Finset.univ_unique, Finset.sum_singleton, one_mul]
  rw [show (blockCountermodel q m hq).π () = 1 from rfl, one_mul]
  simp only [block_countermodel_mean_one hq]
  simp

theorem block_countermodel_qlambda_one :
    (blockCountermodel q m hq).Qlambda (fun _ _ => 1) = (q * m : ℕ) := by
  simp only [ReadField.Qlambda, Finset.univ_unique, Finset.sum_singleton, one_pow]
  rw [show (blockCountermodel q m hq).π () = 1 from rfl, one_mul]
  simp

/-- The exact original entropy budget; no budget under a tilt is asserted. -/
theorem block_countermodel_kbar (hm : 0 < m) :
    (blockCountermodel q m hq).Kbar = (q : ℝ) * Real.log q - Real.log (q.factorial : ℝ) := by
  rw [show (blockCountermodel q m hq).Kbar =
      kl (permutationLaw q).mass (fun _ => ∏ _ : Fin q, 1 / (q : ℝ)) from
    block_field_kbar (permutationLaw q) hq hm]
  exact permutation_KL hq

theorem block_countermodel_reference_hits (i : Fin q) (a : Fin (q * m)) :
    (blockCountermodel q m hq).referenceHits () i a = 1 / (q : ℝ) :=
  block_field_reference_hits (permutationLaw q) hq i a

/-- A co-degree using only realized lists would be zero. -/
theorem block_countermodel_realized_codegree_zero (y : path (q * m) q)
    (hy : (blockCountermodel q m hq).P () y ≠ 0) (i j : Fin q) (hij : i ≠ j) :
    (y i ∩ y j).card = 0 :=
  block_field_realized_codegree_zero (permutationLaw q) hq
    (fun x hx => (permutation_law_ne_zero_iff q x).mp hx) y hy i j hij

/-- The hypothetical co-degree actually required cannot be smaller than m. -/
theorem block_countermodel_hypothetical_codegree_lower_value (hq2 : 2 ≤ q)
    {I c mStar : ℕ} {sizes : Unit → Fin q → ℕ}
    (G : Geometry (blockCountermodel q m hq) I c mStar sizes) : m ≤ c :=
  block_field_hypothetical_codegree_lower_value (permutationLaw q) hq hq2 G

/-- With at least two sites and two copies, c=1 explicitly fails as an
admissible geometry assumption despite realized disjointness. -/
theorem block_countermodel_no_hypothetical_one (hq2 : 2 ≤ q) (hm2 : 2 ≤ m)
    (I mStar : ℕ) (sizes : Unit → Fin q → ℕ) :
    ¬ Geometry (blockCountermodel q m hq) I 1 mStar sizes := by
  intro G
  have h := block_countermodel_hypothetical_codegree_lower_value hq hq2 G
  omega

/-- The void fraction contradicts every strictly positive error-free void lower value. -/
theorem block_countermodel_void_lower_exp :
    (blockCountermodel q m hq).empty < Real.exp (-1) := by
  rw [block_countermodel_empty_zero hq]
  exact Real.exp_pos _

#print axioms block_countermodel_kbar
#print axioms block_countermodel_empty_zero
#print axioms block_countermodel_no_hypothetical_one
end LambertDigits.Probability
