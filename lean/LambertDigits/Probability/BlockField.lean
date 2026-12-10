import LambertDigits.Probability.BlockLists

/-!
# Whole cell blocks as the required reading field

The common site source remains a parameter. The counterexample subsequently
instantiates it with the uniform permutation. Statements about actual
permutation supports and hypothetical lists are explicitly separated.
-/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

/-- An arbitrary normalized source with q values, encoded as m-fold cell blocks. -/
def blockSourceField {q : ℕ} (m : ℕ) (P : Law (Fin q → Fin q)) (hq : 0 < q) :
    SourceField Unit (Fin q) (q * m) q where
  pi := fun _ => 1
  admissible := fun _ _ => univ
  A := fun _ _ => blockList q m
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
    have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    simp [hqr]
  qAdmissible := by intro s i z hz; exact False.elim (hz (mem_univ _))
  P_ll_q := by
    intro s x hx i
    exact one_div_ne_zero (by exact_mod_cast hq.ne')

/-- The block reading field has exactly J=q*m cells and q sites. -/
def blockField {q : ℕ} (m : ℕ) (P : Law (Fin q → Fin q)) (hq : 0 < q) :
    ReadField Unit (q * m) q := (blockSourceField m P hq).projection

variable {q m : ℕ} (P : Law (Fin q → Fin q)) (hq : 0 < q)

/-- The hypothetical co-degree and maximum list size are both m. -/
theorem block_field_geometry (hm : 0 < m) :
    Geometry (blockField m P hq) (q * m) m m (fun _ _ => m) := by
  apply (blockSourceField m P hq).projection_geometry
  · intro s i z hz
    exact le_of_eq (block_list_card q m z)
  · intro s
    simp
  · intro s i
    exact le_rfl
  · intro s i j hij z hz z' hz'
    exact (Finset.card_le_card (Finset.inter_subset_left)).trans_eq (block_list_card q m z)
  · exact hm

/-- An arbitrary positive image atom has an actual raw sequence. -/
theorem block_field_support (y : path (q * m) q) (hy : (blockField m P hq).P () y ≠ 0) :
    ∃ x, P.mass x ≠ 0 ∧ blockPath x = y := by
  exact image_weight_ne_zero_preimage P.mass (coordinates_image (fun _ => blockList q m)) y hy

/-- The counts are deterministically one on a permutation support. -/
theorem block_field_n_one
    (hperm : ∀ x, P.mass x ≠ 0 → Function.Bijective x)
    (y : path (q * m) q) (hy : (blockField m P hq).P () y ≠ 0) (a : Fin (q * m)) :
    N y a = 1 := by
  obtain ⟨x, hx, rfl⟩ := block_field_support P hq y hy
  exact block_n_one x (hperm x hx) a

/-- All count functionals have the common point distribution at the all-ones vector. -/
theorem block_field_counter_test
    (hperm : ∀ x, P.mass x ≠ 0 → Function.Bijective x)
    (f : (Fin (q * m) → ℝ) → ℝ) :
    expectation ((blockField m P hq).P ()) (fun y => f (N y)) = f (fun _ => 1) := by
  change expectation ((blockSourceField m P hq).projection.P ()) (fun y => f (N y)) = _
  rw [(blockSourceField m P hq).projection_counter_law () f]
  calc
    _ = expectation P.mass (fun _ => f (fun _ => 1)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : P.mass x = 0
      · simp [hx, blockSourceField]
      · have hn : (blockSourceField m P hq).sourceN () x = (fun _ => 1) := by
          funext a
          exact block_n_one x (hperm x hx) a
        change P.mass x * f ((blockSourceField m P hq).sourceN () x) = _
        rw [hn]
    _ = _ := expectation_constant P _

theorem block_field_mean_one
    (hperm : ∀ x, P.mass x ≠ 0 → Function.Bijective x) (a : Fin (q * m)) :
    expectation ((blockField m P hq).P ()) (fun y => N y a) = 1 :=
  block_field_counter_test P hq hperm (fun v => v a)

theorem block_field_empty_zero
    (hperm : ∀ x, P.mass x ≠ 0 → Function.Bijective x) :
    (blockField m P hq).empty = 0 := by
  have h : ∀ a : Fin (q * m), expectation ((blockField m P hq).P ())
      (fun y => if N y a = 0 then 1 else 0) = 0 := by
    intro a
    simpa using block_field_counter_test P hq hperm (fun v => if v a = 0 then 1 else 0)
  simp [ReadField.empty, h]

theorem block_field_p2_zero
    (hperm : ∀ x, P.mass x ≠ 0 → Function.Bijective x) :
    (blockField m P hq).P2 = 0 := by
  have h : ∀ a : Fin (q * m), expectation ((blockField m P hq).P ())
      (fun y => N y a * (N y a - 1)) = 0 := by
    intro a
    simpa using block_field_counter_test P hq hperm (fun v => v a * (v a - 1))
  simp [ReadField.P2, h]

theorem block_field_b_one (hm : 0 < m)
    (hperm : ∀ x, P.mass x ≠ 0 → Function.Bijective x) :
    (blockField m P hq).b = 1 := by
  have hJ : (q * m : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hq hm).ne'
  simp only [ReadField.b, Finset.univ_unique, Finset.sum_singleton]
  rw [show (blockField m P hq).π () = 1 from rfl, one_mul]
  simp only [block_field_mean_one P hq hperm, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast (Nat.mul_pos hq hm).ne')

/-- The distinct actually realized lists have intersection size zero. -/
theorem block_field_realized_codegree_zero
    (hperm : ∀ x, P.mass x ≠ 0 → Function.Bijective x)
    (y : path (q * m) q) (hy : (blockField m P hq).P () y ≠ 0)
    (i j : Fin q) (hij : i ≠ j) : (y i ∩ y j).card = 0 := by
  obtain ⟨x, hx, rfl⟩ := block_field_support P hq y hy
  rw [block_realized_intersections_empty x (hperm x hx).1 i j hij]
  rfl

/-- No smaller hypothetical co-degree is possible as soon as there are two sites. -/
theorem block_field_hypothetical_codegree_lower_value (hq2 : 2 ≤ q)
    {I c mStar : ℕ} {sizes : Unit → Fin q → ℕ}
    (G : Geometry (blockField m P hq) I c mStar sizes) : m ≤ c := by
  let i : Fin q := ⟨0, by omega⟩
  let j : Fin q := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hh := congrArg Fin.val h
    norm_num [i, j] at hh
  have hz (t : Fin q) : blockList q m i ∈ (blockField m P hq).admissible () t := by
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  simpa using G.codegree () i j hij (blockList q m i) (hz i) (blockList q m i) (hz j)

/-- The reference hits each cell copy with the same small mass 1/q. -/
theorem block_field_reference_hits (i : Fin q) (a : Fin (q * m)) :
    (blockField m P hq).referenceHits () i a = 1 / (q : ℝ) := by
  change (blockSourceField m P hq).projection.referenceHits () i a = _
  rw [(blockSourceField m P hq).projection_reference_hits]
  simp [blockSourceField, mem_block_list]

/-- The actual KL budget is preserved exactly when there is at least one cell copy. -/
theorem block_field_kbar (hm : 0 < m) :
    (blockField m P hq).Kbar = kl P.mass (fun x => ∏ _ : Fin q, 1 / (q : ℝ)) := by
  have h := (blockSourceField m P hq).projection_k_eq_of_injective ()
    (fun _ => block_list_injective hm)
  change (∑ s : Unit, (blockField m P hq).π s * (blockField m P hq).K s) = _
  simpa only [Finset.univ_unique, Finset.sum_singleton,
    blockField, SourceField.projection, blockSourceField, one_mul] using h

/-- The conditional square sum is likewise preserved exactly by the injective block encoding. -/
theorem block_field_s2 (hm : 0 < m) :
    (blockField m P hq).S2 = rawS2 P.mass (fun _ => blockList q m) := by
  have h := (blockSourceField m P hq).projection_s2_at_eq_of_injective ()
    (fun _ => block_list_injective hm)
  change (∑ s : Unit, (blockField m P hq).π s * (blockField m P hq).s2At s) = _
  simpa only [Finset.univ_unique, Finset.sum_singleton,
    blockField, SourceField.projection, blockSourceField, one_mul] using h

#print axioms block_field_empty_zero
#print axioms block_field_hypothetical_codegree_lower_value
#print axioms block_field_s2
end LambertDigits.Probability
