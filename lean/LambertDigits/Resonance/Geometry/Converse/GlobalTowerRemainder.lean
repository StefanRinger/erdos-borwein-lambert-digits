import LambertDigits.Resonance.Geometry.Converse.GlobalCharts
import LambertDigits.Resonance.Geometry.Converse.TowerRemainder

/-! The exact hidden row remainder of the global selected-card protocol. -/

noncomputable section
open Finset LambertDigits.Digits.Foundation.PoissonCells
open scoped Classical

namespace LambertDigits.Resonance.Geometry.Converse

set_option backward.isDefEq.respectTransparency false

theorem selected_list_tail_le {ι : Type*} {a ρmax : ℝ}
    (ha : 1 < a) (hρ : 0 ≤ ρmax) (k : ℕ) (height : ι → ℤ) (ρ : ι → ℝ)
    (l : List ι) (hgap : l.Pairwise (fun x y => height y + (k : ℤ) + 1 ≤ height x))
    (hρmax : ∀ v ∈ l, ρ v ≤ ρmax) (q₀ : ℤ)
    (hbelow : ∀ v ∈ l, height v + (k : ℤ) + 1 ≤ q₀) :
    (l.map (fun v => ρ v * a ^ height v)).sum ≤
      ρmax * a ^ q₀ * (a ^ (-((k + 1 : ℕ) : ℤ)) /
        (1 - a ^ (-((k + 1 : ℕ) : ℤ)))) := by
  have ha₀ : 0 < a := by linarith
  let r : ℝ := a ^ (-((k + 1 : ℕ) : ℤ))
  have hr : 0 ≤ r := (zpow_pos ha₀ _).le
  have hr₁ : r < 1 := zpow_lt_one_of_neg₀ ha (by omega)
  change (l.map _).sum ≤ ρmax * a ^ q₀ * (r / (1 - r))
  induction l generalizing q₀ with
  | nil => simp only [List.map_nil, List.sum_nil]; positivity
  | cons v l ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hgap
    have ht := ih htail (fun u hu => hρmax u (List.mem_cons_of_mem _ hu)) (height v) hhead
    have hv := mul_le_mul_of_nonneg_right (hρmax v (by simp)) (zpow_pos ha₀ (height v)).le
    have hpow : a ^ height v ≤ a ^ q₀ * r := by
      have hvb := hbelow v (by simp)
      calc
        _ ≤ a ^ (q₀ - ((k + 1 : ℕ) : ℤ)) := zpow_le_zpow_right₀ ha.le (by omega)
        _ = _ := by rw [sub_eq_add_neg, zpow_add₀ ha₀.ne']
    simp only [List.map_cons, List.sum_cons]
    calc
      _ ≤ ρmax * a ^ height v + ρmax * a ^ height v * (r / (1 - r)) := add_le_add hv ht
      _ = ρmax * a ^ height v / (1 - r) := by
        field_simp [show 1 - r ≠ 0 by linarith]
        <;> ring
      _ ≤ (ρmax * (a ^ q₀ * r)) / (1 - r) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hρ) (by linarith)
      _ = _ := by ring

namespace CellSelection

variable {J D : Type*} [Fintype J] [DecidableEq J] [DecidableEq D]
  {A : J → Type*} [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]
  (S : CellSelection A) (owner : J → D)

def laterRow (i : Fin S.ordered.length) : List (TowerCard A) :=
  (S.ordered.drop (i.val + 1)).filter (fun v => owner v.1 = owner (S.ordered.get i).1)

def rowReserve (i : Fin S.ordered.length) : Finset (TowerCard A) :=
  towerRowCards A owner (owner (S.ordered.get i).1) ∩
    activeReserveCards S.ordered S.reserve i

theorem laterRow_nodup (i : Fin S.ordered.length) : (S.laterRow owner i).Nodup :=
  S.ordered_nodup.drop.filter _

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

theorem remaining_height_le (i : Fin S.ordered.length) {v : TowerCard A}
    (hv : v ∈ S.ordered.drop i.val) : S.heightOf v ≤ S.heightOf (S.ordered.get i) := by
  obtain ⟨n, hn, he⟩ := List.mem_drop_iff_getElem.mp hv
  have hh := S.ordered_pairwise_le.rel_get_of_le
    (a := i) (b := ⟨i.val + n, by omega⟩)
    (show i ≤ (⟨i.val + n, by omega⟩ : Fin S.ordered.length) by change i.val ≤ i.val + n; omega)
  simpa only [List.get_eq_getElem, he] using hh

theorem rowReserve_height_le (i : Fin S.ordered.length) {v : TowerCard A}
    (hv : v ∈ S.rowReserve owner i) :
    S.heightOf v ≤ S.heightOf (S.ordered.get i) - S.H := by
  obtain ⟨⟨u, hu⟩, hvres⟩ := (mem_filter.mp (mem_inter.mp hv).2).2
  have hul := (mem_remainingSelected _ _ _ _).mp hu
  have hus := (S.mem_ordered _).mp (List.mem_of_mem_drop hul)
  have hg := S.reserve_gap hus hvres
  have hle := S.remaining_height_le i hul
  change S.height v.1 v.2 ≤ S.height v.1 u - S.H at hg
  change S.height v.1 u ≤ S.heightOf (S.ordered.get i) at hle
  exact hg.trans (sub_le_sub_right hle _)

variable (hgrid : ∀ c, (S.H : ℤ) ∣ S.base c)
  (hbase : ∀ c d, owner c = owner d → S.base c = S.base d → c = d)

include hgrid hbase

theorem laterRow_pairwise_gap (i : Fin S.ordered.length) :
    (S.laterRow owner i).Pairwise
      (fun x y => S.heightOf y + (S.k : ℤ) + 1 ≤ S.heightOf x) := by
  have hp := ((S.ordered_pairwise_row_gap owner hgrid hbase).drop
    (i := i.val + 1)).filter (fun v => decide (owner v.1 = owner (S.ordered.get i).1))
  change (S.laterRow owner i).Pairwise _ at hp
  apply hp.imp_of_mem
  intro x y hx hy hxy
  have hxrow := of_decide_eq_true (List.mem_filter.mp hx).2
  have hyrow := of_decide_eq_true (List.mem_filter.mp hy).2
  exact hxy (hxrow.trans hyrow.symm)

theorem laterRow_below (i : Fin S.ordered.length) {v : TowerCard A}
    (hv : v ∈ S.laterRow owner i) :
    S.heightOf v + (S.k : ℤ) + 1 ≤ S.heightOf (S.ordered.get i) := by
  obtain ⟨hv, hrow⟩ := List.mem_filter.mp hv
  obtain ⟨n, hn, he⟩ := List.mem_drop_iff_getElem.mp hv
  have hh := (S.ordered_pairwise_row_gap owner hgrid hbase).rel_get_of_lt
    (a := i) (b := ⟨i.val + 1 + n, by omega⟩)
    (show i < (⟨i.val + 1 + n, by omega⟩ : Fin S.ordered.length) by
      change i.val < i.val + 1 + n
      omega)
  simp only [List.get_eq_getElem, he] at hh
  exact hh (of_decide_eq_true hrow).symm

/-- The genuine hidden sum in the row decomposition has the literal
geometric plus reserve upper bound, uniformly over all cell permutations. -/
theorem hidden_value_le {a ρmax : ℝ} (ha : 1 < a) (hρmax : 0 ≤ ρmax)
    (ρ : ∀ c, A c → ℝ) (hρ : ∀ c u, ρ c u ≤ ρmax)
    (i : Fin S.ordered.length) (σ : CellPermutations A)
    (N : ℕ) (hN : (S.rowReserve owner i).card ≤ N) :
    towerHiddenValue A owner a S.heightOf ρ (S.opened i) (S.ordered.get i) σ ≤
      ρmax * a ^ S.heightOf (S.ordered.get i) *
        (a ^ (-((S.k + 1 : ℕ) : ℤ)) / (1 - a ^ (-((S.k + 1 : ℕ) : ℤ))) +
          (N : ℝ) * a ^ (-(S.H : ℤ))) := by
  have ha₀ : 0 < a := by linarith
  let termρ : TowerCard A → ℝ := fun v => ρ v.1 (σ v.1 v.2)
  have hselected := selected_list_tail_le ha hρmax S.k S.heightOf termρ
    (S.laterRow owner i) (S.laterRow_pairwise_gap owner hgrid hbase i)
    (fun v hv => hρ _ _) (S.heightOf (S.ordered.get i))
    (fun v hv => S.laterRow_below owner hgrid hbase i hv)
  have hreserve := reserve_tower_tail_le ha hρmax (S.heightOf (S.ordered.get i)) S.H
    (S.rowReserve owner i) S.heightOf termρ
    (fun v hv => S.rowReserve_height_le owner i hv) (fun v hv => hρ _ _)
  have hNreal : ((S.rowReserve owner i).card : ℝ) ≤ N := by exact_mod_cast hN
  have hreserve' : (∑ v ∈ S.rowReserve owner i, termρ v * a ^ S.heightOf v) ≤
      ρmax * a ^ S.heightOf (S.ordered.get i) * ((N : ℝ) * a ^ (-(S.H : ℤ))) :=
    hreserve.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hNreal (zpow_pos ha₀ _).le) (by positivity))
  unfold towerHiddenValue
  rw [S.hidden_partition owner i, sum_union (S.hidden_partition_disjoint owner i)]
  have hterm : towerCardTerm A a S.heightOf ρ σ = fun v => termρ v * a ^ S.heightOf v := by
    funext v
    unfold towerCardTerm termρ
    ring
  rw [hterm, List.sum_toFinset _ (S.laterRow_nodup owner i)]
  exact (add_le_add hselected hreserve').trans_eq (by ring)

end CellSelection

#print axioms CellSelection.hidden_partition
#print axioms CellSelection.hidden_value_le

end LambertDigits.Resonance.Geometry.Converse
