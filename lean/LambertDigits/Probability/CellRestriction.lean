import LambertDigits.Probability.ProjectionData
import LambertDigits.Probability.WindowInterface

/-! # Cell subfamilies fixed in advance with their own exact cell count

Paper 3.3, Theorem: an injection `Fin J' ↪ Fin J` determined by `s`
selects the cells. Every target list is pulled back. The output is a new
reading field with cell count `J'`; its denominator is actually `J'`.
Conditional rates are recomputed in its coarser list filtration.
Equality of compensators is explicitly not asserted.
-/

noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

/-- The pulled-back list of selected cells, reindexed by `Fin J'`. -/
def cellsList {J J' : ℕ} (e : Fin J' ↪ Fin J) (z : targetList J) : targetList J' :=
  univ.filter fun a => e a ∈ z

@[simp] theorem mem_cells_list {J J' : ℕ} (e : Fin J' ↪ Fin J)
    (z : targetList J) (a : Fin J') : a ∈ cellsList e z ↔ e a ∈ z := by
  simp [cellsList]

@[simp] theorem cells_list_inter {J J' : ℕ} (e : Fin J' ↪ Fin J)
    (z w : targetList J) : cellsList e (z ∩ w) = cellsList e z ∩ cellsList e w := by
  ext a
  simp

theorem cells_list_card_le {J J' : ℕ} (e : Fin J' ↪ Fin J) (z : targetList J) :
    (cellsList e z).card ≤ z.card := by
  apply Finset.card_le_card_of_injOn e
  · intro a ha
    exact (mem_cells_list e z a).mp ha
  · intro a _ b _ hab
    exact e.injective hab

/-- Nonnegative sums over selected cells are at most the full sum. -/
theorem sum_embedding_le_sum {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ a, f (e a)) ≤ ∑ b, f b := by
  calc
    _ = ∑ b ∈ univ.image e, f b := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact e.injective hab
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun b _ _ => hf b)

/-- Every subfamily fixed in advance with exactly the same cardinality
can be indexed in the required form. No s-dependent denominator is chosen. -/
def cellEmbedding {S : Type*} {J J' : ℕ} (U : S → targetList J)
    (hU : ∀ s, (U s).card = J') (s : S) : Fin J' ↪ Fin J where
  toFun a := ((Finset.equivFinOfCardEq (hU s)).symm a).val
  inj' := by
    intro a b hab
    apply (Finset.equivFinOfCardEq (hU s)).symm.injective
    exact Subtype.ext hab

@[simp] theorem cell_embedding_image {S : Type*} {J J' : ℕ}
    (U : S → targetList J) (hU : ∀ s, (U s).card = J') (s : S) :
    univ.image (cellEmbedding U hU s) = U s := by
  ext a
  constructor
  · intro ha
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact ((Finset.equivFinOfCardEq (hU s)).symm b).property
  · intro ha
    let b := Finset.equivFinOfCardEq (hU s) ⟨a, ha⟩
    refine Finset.mem_image.mpr ⟨b, mem_univ _, ?_⟩
    change (((Finset.equivFinOfCardEq (hU s)).symm
      ((Finset.equivFinOfCardEq (hU s)) ⟨a, ha⟩)).val) = a
    simp

theorem sum_cell_embedding {S : Type*} {J J' : ℕ}
    (U : S → targetList J) (hU : ∀ s, (U s).card = J') (s : S) (f : Fin J → ℝ) :
    (∑ a, f (cellEmbedding U hU s a)) = ∑ a ∈ U s, f a := by
  rw [← cell_embedding_image U hU s, Finset.sum_image]
  intro a _ b _ hab
  exact (cellEmbedding U hU s).injective hab

namespace ReadField
variable {S : Type*} [Fintype S] {J J' k : ℕ} (F : ReadField S J k)

/-- The original list alphabet is the finite source for cell projection. -/
def cellSource (e : S → Fin J' ↪ Fin J) : SourceField S (targetList J) J' k where
  pi := F.π
  admissible := F.admissible
  A := fun s _ z => cellsList (e s) z
  P := F.P
  q := F.q
  pi_nonneg := F.π_nonneg
  pi_sum := F.π_sum
  P_nonneg := F.P_nonneg
  P_sum := F.P_sum
  pAdmissible := F.pAdmissible
  q_nonneg := F.q_nonneg
  q_sum := F.q_assembly
  qAdmissible := F.qAdmissible
  P_ll_q := F.P_ll_q

/-- The exact new cell count, independent of s, appears in the type. -/
def cellRestriction (e : S → Fin J' ↪ Fin J) : ReadField S J' k :=
  (F.cellSource e).projection

@[simp] theorem cell_restriction_pi (e : S → Fin J' ↪ Fin J) (s : S) :
    (F.cellRestriction e).π s = F.π s := rfl

@[simp] theorem cell_source_n (e : S → Fin J' ↪ Fin J) (s : S)
    (x : path J k) (a : Fin J') : (F.cellSource e).sourceN s x a = N x (e s a) := by
  simp [SourceField.sourceN, cellSource, N, hits]

/-- The full count law on the subfamily is preserved. -/
theorem cell_restriction_counter_law (e : S → Fin J' ↪ Fin J) (s : S)
    (h : (Fin J' → ℝ) → ℝ) :
    expectation ((F.cellRestriction e).P s) (fun y => h (N y)) =
      expectation (F.P s) (fun x => h (fun a => N x (e s a))) := by
  change expectation ((F.cellSource e).projection.P s) (fun y => h (N y)) = _
  rw [(F.cellSource e).projection_counter_law]
  apply congrArg (expectation (F.P s))
  funext x
  exact congrArg h (funext (fun a => F.cell_source_n e s x a))

/-- The reference hit mass of the selected cell is exactly the same. -/
theorem cell_restriction_reference_hits (e : S → Fin J' ↪ Fin J)
    (s : S) (i : Fin k) (a : Fin J') :
    (F.cellRestriction e).referenceHits s i a = F.referenceHits s i (e s a) := by
  rw [cellRestriction, SourceField.projection_reference_hits, F.reference_hits_eq]
  simp [cellSource]

theorem cell_restriction_small_reference (e : S → Fin J' ↪ Fin J) {eta : ℝ}
    (hq : F.smallReference eta) : (F.cellRestriction e).smallReference eta := by
  intro s i a
  rw [F.cell_restriction_reference_hits]
  exact hq s i (e s a)

theorem cell_restriction_k_le (e : S → Fin J' ↪ Fin J) (s : S) :
    (F.cellRestriction e).K s ≤ F.K s :=
  (F.cellSource e).projection_k_le s

theorem cell_restriction_kbar_le (e : S → Fin J' ↪ Fin J) :
    (F.cellRestriction e).Kbar ≤ F.Kbar :=
  (F.cellSource e).projection_kbar_le

/-- The new conditional square error is at most the original error on selected
cells; the change of conditioning is not treated as an equality. -/
theorem cell_restriction_s2_at_partial_le (e : S → Fin J' ↪ Fin J) (s : S) :
    (F.cellRestriction e).s2At s ≤ ∑ a : Fin J',
      ∑ i : Fin k, expectation (F.P s) (fun x =>
        (conditionalExpectation (F.P s) i.val (fun y => hits y i (e s a)) x) ^ 2) := by
  simpa [cellRestriction, rawS2, cellSource, hits] using (F.cellSource e).projection_s2_at_le s

theorem cell_restriction_s2_at_le (e : S → Fin J' ↪ Fin J) (s : S) :
    (F.cellRestriction e).s2At s ≤ F.s2At s := by
  apply (F.cell_restriction_s2_at_partial_le e s).trans
  rw [F.s2_at_eq_raw_s2]
  simpa [rawS2, hits] using sum_embedding_le_sum (e s)
    (fun a => ∑ i : Fin k, expectation (F.P s) (fun x =>
      (conditionalExpectation (F.P s) i.val (fun y => hits y i a) x)^2))
    (fun a => Finset.sum_nonneg fun i _ =>
      expectation_nonneg (F.P_nonneg s) (fun x => sq_nonneg _))

theorem cell_restriction_s2_le (e : S → Fin J' ↪ Fin J) :
    (F.cellRestriction e).S2 ≤ F.S2 := by
  apply Finset.sum_le_sum
  intro s _
  exact mul_le_mul_of_nonneg_left (F.cell_restriction_s2_at_le e s) (F.π_nonneg s)

/-- The hypothetical geometry remains valid with the same upper bounds. -/
theorem cell_restriction_geometry (e : S → Fin J' ↪ Fin J)
    {I c mStar : ℕ} {m : S → Fin k → ℕ} (G : Geometry F I c mStar m) :
    Geometry (F.cellRestriction e) I c mStar m := by
  apply (F.cellSource e).projection_geometry
  · intro s i z hz
    exact (cells_list_card_le (e s) z).trans (G.list s i z hz)
  · exact G.sum
  · exact G.single
  · intro s i j hij z hz w hw
    change (cellsList (e s) z ∩ cellsList (e s) w).card ≤ c
    rw [← cells_list_inter]
    exact (cells_list_card_le (e s) (z ∩ w)).trans (G.codegree s i j hij z hz w hw)
  · exact G.c_pos

/-- The exact new normalization of the actual mean intensity. -/
theorem cell_restriction_b (e : S → Fin J' ↪ Fin J) :
    (F.cellRestriction e).b =
      (∑ s, F.π s * ∑ a : Fin J', expectation (F.P s) (fun x => N x (e s a))) / J' := by
  unfold b
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact F.cell_restriction_counter_law e s (fun v => v a)

/-- The exact new void fraction; no original denominator J remains hidden. -/
theorem cell_restriction_empty (e : S → Fin J' ↪ Fin J) :
    (F.cellRestriction e).empty =
      (∑ s, F.π s * ∑ a : Fin J', expectation (F.P s)
        (fun x => if N x (e s a) = 0 then 1 else 0)) / J' := by
  unfold empty
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact F.cell_restriction_counter_law e s (fun v => if v a = 0 then 1 else 0)

theorem cell_restriction_p2 (e : S → Fin J' ↪ Fin J) :
    (F.cellRestriction e).P2 =
      ∑ s, F.π s * ∑ a : Fin J', expectation (F.P s)
        (fun x => N x (e s a) * (N x (e s a) - 1)) := by
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  exact F.cell_restriction_counter_law e s (fun v => v a * (v a - 1))

theorem cell_restriction_flambda (e : S → Fin J' ↪ Fin J) (lam : S → Fin J' → ℝ) :
    (F.cellRestriction e).Flambda lam =
      ∑ s, F.π s * ∑ a : Fin J', lam s a *
        expectation (F.P s) (fun x => N x (e s a)) := by
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [F.cell_restriction_counter_law e s (fun v => v a)]

@[simp] theorem cell_restriction_qlambda (e : S → Fin J' ↪ Fin J) (lam : S → Fin J' → ℝ) :
    (F.cellRestriction e).Qlambda lam = ∑ s, F.π s * ∑ a, (lam s a)^2 := rfl

/-- The DV bound does not increase under cell projection. -/
theorem cell_restriction_dv_le (e : S → Fin J' ↪ Fin J) (I c : ℕ)
    {A : ℝ} (hA : 0 ≤ A) : (F.cellRestriction e).DV I c A ≤ F.DV I c A := by
  have hk := F.cell_restriction_kbar_le e
  have hfirst := mul_le_mul_of_nonneg_left hk (show (0 : ℝ) ≤ c by positivity)
  have harg := mul_le_mul_of_nonneg_left hk (show (0 : ℝ) ≤ (c : ℝ) * A * I by positivity)
  have hroot := Real.sqrt_le_sqrt harg
  unfold DV
  linarith

/-- The finite collision lower value on a subfamily fixed in advance.
Here errors are still bounded by the original total errors; for a limit
conclusion they must be divided by the new cell count J'. -/
theorem cell_restriction_collision_lower_value (e : S → Fin J' ↪ Fin J)
    {I c mStar : ℕ} {m : S → Fin k → ℕ} (G : Geometry F I c mStar m)
    (hJ' : 0 < J') {A L : ℝ} (lam : S → Fin J' → ℝ)
    (hlam0 : ∀ s a, 0 ≤ lam s a) (hlamL : ∀ s a, lam s a ≤ L)
    (hA : L + 1 < A) :
    2 * (∑ s, F.π s * ∑ a, lam s a * expectation (F.P s) (fun x => N x (e s a))) -
      (∑ s, F.π s * ∑ a, (lam s a)^2) - F.S2 - 2 * F.DV I c A ≤
      ∑ s, F.π s * ∑ a, expectation (F.P s)
        (fun x => N x (e s a) * (N x (e s a) - 1)) := by
  have hL := (F.cellRestriction e).target_bound_nonneg hJ' lam hlam0 hlamL
  have h := (F.cellRestriction e).collision_lower_value (F.cell_restriction_geometry e G)
    hJ' lam hlam0 hlamL hA
  rw [F.cell_restriction_p2, F.cell_restriction_flambda, F.cell_restriction_qlambda] at h
  have hs := F.cell_restriction_s2_le e
  have hd := F.cell_restriction_dv_le e I c (show 0 ≤ A by linarith)
  linarith

#print axioms cell_restriction_collision_lower_value

#print axioms cellRestriction
#print axioms cell_restriction_geometry
#print axioms cell_restriction_counter_law
#print axioms cell_restriction_kbar_le
#print axioms cell_restriction_s2_le
#print axioms cell_restriction_empty
end ReadField
end LambertDigits.Probability
