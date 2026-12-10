import LambertDigits.MultiValue.Model.Exponential.RealGlobalCharts
import LambertDigits.MultiValue.Model.Exponential.RealTower
import LambertDigits.Resonance.Geometry.Converse.TowerRemainder

/-! # Exact lower tails for real-size towers

The construction separates selected real sizes by more than `k` and
retains reserves more than `H` below the current card. The following
finite sums are the actual hidden row contribution, uniformly over all
full-card assignments. Empty and completed cells have already opened.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Resonance.Geometry.Converse
open scoped Classical

/-- The selected-card contribution is bounded by the literal real-power
geometric series with ratio `a ^ (-k)`. -/
theorem real_selected_list_tail_le {ι : Type*} {a ρmax k : ℝ}
    (ha : 1 < a) (hρ : 0 ≤ ρmax) (hk : 0 < k) (size : ι → ℝ) (ρ : ι → ℝ)
    (l : List ι) (hgap : l.Pairwise (fun x y => size y + k ≤ size x))
    (hρmax : ∀ v ∈ l, ρ v ≤ ρmax) (s₀ : ℝ)
    (hbelow : ∀ v ∈ l, size v + k ≤ s₀) :
    (l.map (fun v => ρ v * a ^ size v)).sum ≤
      ρmax * a ^ s₀ * (a ^ (-k) / (1 - a ^ (-k))) := by
  have ha₀ : 0 < a := by linarith
  let r : ℝ := a ^ (-k)
  have hr : 0 ≤ r := (Real.rpow_pos_of_pos ha₀ _).le
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg ha (by linarith)
  change (l.map _).sum ≤ ρmax * a ^ s₀ * (r / (1 - r))
  induction l generalizing s₀ with
  | nil => simp only [List.map_nil, List.sum_nil]; positivity
  | cons v l ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hgap
    have ht := ih htail (fun u hu => hρmax u (List.mem_cons_of_mem _ hu)) (size v) hhead
    have hv := mul_le_mul_of_nonneg_right (hρmax v (by simp))
      (Real.rpow_pos_of_pos ha₀ (size v)).le
    have hpow : a ^ size v ≤ a ^ s₀ * r := by
      have hvb := hbelow v (by simp)
      calc
        _ ≤ a ^ (s₀ - k) := Real.rpow_le_rpow_of_exponent_le ha.le (by linarith)
        _ = _ := by rw [sub_eq_add_neg, Real.rpow_add ha₀]
    simp only [List.map_cons, List.sum_cons]
    calc
      _ ≤ ρmax * a ^ size v + ρmax * a ^ size v * (r / (1 - r)) := add_le_add hv ht
      _ = ρmax * a ^ size v / (1 - r) := by
        field_simp [show 1 - r ≠ 0 by linarith]
        <;> ring
      _ ≤ (ρmax * (a ^ s₀ * r)) / (1 - r) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hρ) (by linarith)
      _ = _ := by ring

/-- The retained reserve is charged only by its actual cardinality. -/
theorem real_reserve_tower_tail_le {ι : Type*} [DecidableEq ι]
    {a ρmax : ℝ} (ha : 1 < a) (hρ : 0 ≤ ρmax)
    (s₀ H : ℝ) (T : Finset ι) (size : ι → ℝ) (ρ : ι → ℝ)
    (hsize : ∀ i ∈ T, size i ≤ s₀ - H)
    (hρmax : ∀ i ∈ T, ρ i ≤ ρmax) :
    (∑ i ∈ T, ρ i * a ^ size i) ≤
      ρmax * a ^ s₀ * ((T.card : ℝ) * a ^ (-H)) := by
  have ha₀ : 0 < a := by linarith
  calc
    (∑ i ∈ T, ρ i * a ^ size i) ≤ ∑ _i ∈ T, ρmax * a ^ (s₀ - H) := by
      apply sum_le_sum
      intro i hi
      exact (mul_le_mul_of_nonneg_right (hρmax i hi) (Real.rpow_pos_of_pos ha₀ _).le).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha.le (hsize i hi)) hρ)
    _ = ρmax * a ^ s₀ * ((T.card : ℝ) * a ^ (-H)) := by
      rw [sum_const, nsmul_eq_mul, sub_eq_add_neg, Real.rpow_add ha₀]
      ring

namespace RealCellSelection

variable {J D : Type*} [Fintype J] [DecidableEq J] [DecidableEq D]
  {A : J → Type*} [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]
  (S : RealCellSelection A) (owner : J → D)

def laterRow (i : Fin S.ordered.length) : List (TowerCard A) :=
  (S.ordered.drop (i.val + 1)).filter (fun v => owner v.1 = owner (S.ordered.get i).1)

def rowReserve (i : Fin S.ordered.length) : Finset (TowerCard A) :=
  towerRowCards A owner (owner (S.ordered.get i).1) ∩
    activeReserveCards S.ordered S.reserve i

theorem laterRow_nodup (i : Fin S.ordered.length) : (S.laterRow owner i).Nodup :=
  S.ordered_nodup.drop.filter _

/-- Correction and the generic prefix protocol give an exact
partition into later selected cards and reserves of unfinished cells.
-/
theorem hidden_partition (i : Fin S.ordered.length) :
    towerHiddenCards A owner (S.opened i) (S.ordered.get i) =
      (S.laterRow owner i).toFinset ∪ S.rowReserve owner i := by
  rw [opened, towerHiddenCards_eq_later_union_reserve owner S.ordered S.reserve
    S.ordered_nodup (fun c u hu hr =>
      disjoint_left.mp (S.selected_reserve_disjoint c) ((S.mem_ordered _).mp hu) hr) i.2]
  ext v
  simp only [rowReserve, laterRow, mem_inter, mem_union, List.mem_toFinset,
    List.mem_filter, decide_eq_true_eq]
  simp only [towerRowCards, mem_filter, mem_univ, true_and]
  tauto

theorem hidden_partition_disjoint (i : Fin S.ordered.length) :
    Disjoint (S.laterRow owner i).toFinset (S.rowReserve owner i) := by
  apply disjoint_left.mpr
  intro v hv hr
  have hl := List.mem_of_mem_drop (List.mem_filter.mp (List.mem_toFinset.mp hv)).1
  have hres := (mem_filter.mp (mem_inter.mp hr).2).2.2
  exact disjoint_left.mp (S.selected_reserve_disjoint v.1) ((S.mem_ordered _).mp hl) hres

theorem remaining_size_le (i : Fin S.ordered.length) {v : TowerCard A}
    (hv : v ∈ S.ordered.drop i.val) : S.sizeOf v ≤ S.sizeOf (S.ordered.get i) := by
  obtain ⟨n, hn, he⟩ := List.mem_drop_iff_getElem.mp hv
  have hh := S.ordered_pairwise_le.rel_get_of_le
    (a := i) (b := ⟨i.val + n, by omega⟩)
    (show i ≤ (⟨i.val + n, by omega⟩ : Fin S.ordered.length) by change i.val ≤ i.val + n; omega)
  simpa only [List.get_eq_getElem, he] using hh

theorem rowReserve_size_lt (i : Fin S.ordered.length) {v : TowerCard A}
    (hv : v ∈ S.rowReserve owner i) :
    S.sizeOf v < S.sizeOf (S.ordered.get i) - S.H := by
  obtain ⟨⟨u, hu⟩, hvres⟩ := (mem_filter.mp (mem_inter.mp hv).2).2
  have hul := (mem_remainingSelected _ _ _ _).mp hu
  have hus := (S.mem_ordered _).mp (List.mem_of_mem_drop hul)
  have hg := S.reserve_gap hus hvres
  have hle := S.remaining_size_le i hul
  change S.size v.1 v.2 < S.size v.1 u - S.H at hg
  change S.size v.1 u ≤ S.sizeOf (S.ordered.get i) at hle
  exact hg.trans_le (sub_le_sub_right hle _)

variable (hgrid : ∀ c, (S.H : ℤ) ∣ S.base c)
  (hbase : ∀ c d, owner c = owner d → S.base c = S.base d → c = d)

include hgrid hbase

theorem laterRow_pairwise_gap (i : Fin S.ordered.length) :
    (S.laterRow owner i).Pairwise
      (fun x y => S.sizeOf y + S.k ≤ S.sizeOf x) := by
  have hp := ((S.ordered_pairwise_row_gap owner hgrid hbase).drop
    (i := i.val + 1)).filter (fun v => decide (owner v.1 = owner (S.ordered.get i).1))
  change (S.laterRow owner i).Pairwise _ at hp
  apply hp.imp_of_mem
  intro x y hx hy hxy
  have hxrow := of_decide_eq_true (List.mem_filter.mp hx).2
  have hyrow := of_decide_eq_true (List.mem_filter.mp hy).2
  exact (hxy (hxrow.trans hyrow.symm)).le

theorem laterRow_below (i : Fin S.ordered.length) {v : TowerCard A}
    (hv : v ∈ S.laterRow owner i) :
    S.sizeOf v + S.k ≤ S.sizeOf (S.ordered.get i) := by
  obtain ⟨hv, hrow⟩ := List.mem_filter.mp hv
  obtain ⟨n, hn, he⟩ := List.mem_drop_iff_getElem.mp hv
  have hh := (S.ordered_pairwise_row_gap owner hgrid hbase).rel_get_of_lt
    (a := i) (b := ⟨i.val + 1 + n, by omega⟩)
    (show i < (⟨i.val + 1 + n, by omega⟩ : Fin S.ordered.length) by
      change i.val < i.val + 1 + n
      omega)
  simp only [List.get_eq_getElem, he] at hh
  exact (hh (of_decide_eq_true hrow).symm).le

/-- the actual hidden row remainder has the stated
geometric plus reserve bound, uniformly over all full-card assignments.
-/
theorem hidden_value_le {a ρmax : ℝ} (ha : 1 < a) (hρmax : 0 ≤ ρmax)
    (ρ : ∀ c, A c → ℝ) (hρ : ∀ c u, ρ c u ≤ ρmax)
    (i : Fin S.ordered.length) (σ : CellPermutations A)
    (N : ℕ) (hN : (S.rowReserve owner i).card ≤ N) :
    realTowerHiddenValue A owner a S.sizeOf ρ (S.opened i) (S.ordered.get i) σ ≤
      ρmax * a ^ S.sizeOf (S.ordered.get i) *
        (a ^ (-S.k) / (1 - a ^ (-S.k)) + (N : ℝ) * a ^ (-(S.H : ℝ))) := by
  have ha₀ : 0 < a := by linarith
  let termρ : TowerCard A → ℝ := fun v => ρ v.1 (σ v.1 v.2)
  have hselected := real_selected_list_tail_le ha hρmax S.k_pos S.sizeOf termρ
    (S.laterRow owner i) (S.laterRow_pairwise_gap owner hgrid hbase i)
    (fun v hv => hρ _ _) (S.sizeOf (S.ordered.get i))
    (fun v hv => S.laterRow_below owner hgrid hbase i hv)
  have hreserve := real_reserve_tower_tail_le ha hρmax (S.sizeOf (S.ordered.get i)) S.H
    (S.rowReserve owner i) S.sizeOf termρ
    (fun v hv => (S.rowReserve_size_lt owner i hv).le) (fun v hv => hρ _ _)
  have hNreal : ((S.rowReserve owner i).card : ℝ) ≤ N := by exact_mod_cast hN
  have hreserve' : (∑ v ∈ S.rowReserve owner i, termρ v * a ^ S.sizeOf v) ≤
      ρmax * a ^ S.sizeOf (S.ordered.get i) * ((N : ℝ) * a ^ (-(S.H : ℝ))) :=
    hreserve.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hNreal (Real.rpow_pos_of_pos ha₀ _).le) (by positivity))
  unfold realTowerHiddenValue
  rw [S.hidden_partition owner i, sum_union (S.hidden_partition_disjoint owner i)]
  have hterm : realTowerCardTerm A a S.sizeOf ρ σ = fun v => termρ v * a ^ S.sizeOf v := by
    funext v
    unfold realTowerCardTerm termρ
    ring
  rw [hterm, List.sum_toFinset _ (S.laterRow_nodup owner i)]
  exact (add_le_add hselected hreserve').trans_eq (by ring)

end RealCellSelection

#print axioms real_selected_list_tail_le
#print axioms real_reserve_tower_tail_le
#print axioms RealCellSelection.hidden_partition
#print axioms RealCellSelection.hidden_value_le

end LambertDigits.MultiValue.Model.Exponential
