import LambertDigits.Certificates.PureExcessArithmetic
import LambertDigits.Certificates.PureExcessWindowData
import LambertDigits.Binary.ProxyOutsideFull

/-! Exterior original sources in physical cells, with the original high-omega tail. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates.PureDirectOutside
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits
open LambertDigits.Binary PureDirectPairs PureDirectModel PureDirectTargets

set_option backward.isDefEq.respectTransparency false

def outsideHit (r t m L x : ℕ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ q ∉ Ioc m (m+L) ∧ pureHeight r t q=(r : ℤ)*m+x

def physicalOutsideCellTest (r t m L x₀ ell : ℕ) : ℝ :=
  (∑ x ∈ Ioc (r*x₀) (r*ell), if outsideHit r t m L x then (1 : ℝ) else 0) /
    (r*ell-r*x₀ : ℕ)

theorem landing_nat {r t q m x : ℕ}
    (h : pureHeight r t q=(r : ℤ)*m+x) : r*q=r*m+x+t*omega q := by
  have hz : (r : ℤ)*q=(r : ℤ)*m+x+(t : ℤ)*omega q := by
    unfold pureHeight at h
    linarith
  exact_mod_cast hz

theorem outside_right {r t q m L x : ℕ} (hr : 0 < r) (hx : 0 < x)
    (hnot : q ∉ Ioc m (m+L)) (hland : pureHeight r t q=(r : ℤ)*m+x) : m+L<q := by
  have h := landing_nat hland
  have hm : m<q := by nlinarith
  by_contra hq
  exact hnot (mem_Ioc.mpr ⟨hm,by omega⟩)

theorem outside_high_omega {r t q m L x₀ ell x : ℕ} (hr : 0 < r)
    (hx : x ∈ Ioc (r*x₀) (r*ell)) (hL : ell+t*x₀ ≤ L)
    (hnot : q ∉ Ioc m (m+L)) (hland : pureHeight r t q=(r : ℤ)*m+x) : x₀<omega q := by
  have hq := outside_right hr (by have := (mem_Ioc.mp hx).1; omega) hnot hland
  have he := landing_nat hland
  have hxell := (mem_Ioc.mp hx).2
  by_contra hω
  have hω' := Nat.mul_le_mul_left t (show omega q ≤ x₀ by omega)
  have hrL := Nat.mul_le_mul_left r hL
  have hrt := Nat.le_mul_of_pos_left (t*x₀) hr
  nlinarith

theorem source_upper_of_physical_landing {r t q m ell x : ℕ} (hr : 0 < r)
    (hx : x ≤ r*ell) (hland : pureHeight r t q=(r : ℤ)*m+x) :
    proxyHeight 1 t q ≤ ((m+ell : ℕ) : ℤ) := by
  have he := landing_nat hland
  have hrt := Nat.le_mul_of_pos_left (t*omega q) hr
  have hq : q ≤ m+ell+t*omega q := by
    by_contra hno
    have hmul := Nat.mul_lt_mul_of_pos_left (show m+ell+t*omega q<q by omega) hr
    nlinarith
  have hqZ : (q : ℤ) ≤ (m : ℤ)+ell+(t : ℤ)*omega q := by exact_mod_cast hq
  simp only [proxyHeight,Nat.div_one,Nat.cast_add,Nat.cast_mul]
  change (q : ℤ)-(t : ℤ)*omega q ≤ (m : ℤ)+ell
  linarith

theorem outside_source {r t m L x₀ ell x U : ℕ} (hr : 0 < r)
    (hx : x ∈ Ioc (r*x₀) (r*ell)) (hL : ell+t*x₀ ≤ L)
    (hU : proxySourceThreshold t ≤ U) (hm : 2*(m+ell) ≤ U)
    (h : outsideHit r t m L x) :
    ∃ q ∈ outsideSources U x₀, pureHeight r t q=(r : ℤ)*m+x := by
  obtain ⟨q,hq,hnot,hland⟩ := h
  have hs := source_bound_of_proxyHeight_le 1 t ((m+ell : ℕ) : ℤ)
    (source_upper_of_physical_landing hr (mem_Ioc.mp hx).2 hland)
  simp only [Int.toNat_natCast] at hs
  have hqU : q ≤ U := hs.trans (max_le hU hm)
  exact ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,hqU⟩,
    outside_high_omega hr hx hL hnot hland⟩,hland⟩

theorem outside_indicator_le {r t m L x₀ ell x U : ℕ} (hr : 0 < r)
    (hx : x ∈ Ioc (r*x₀) (r*ell)) (hL : ell+t*x₀ ≤ L)
    (hU : proxySourceThreshold t ≤ U) (hm : 2*(m+ell) ≤ U) :
    (if outsideHit r t m L x then (1 : ℝ) else 0) ≤
      ∑ q ∈ outsideSources U x₀,
        if pureHeight r t q=(r : ℤ)*m+x then (1 : ℝ) else 0 := by
  by_cases h : outsideHit r t m L x
  · rw [if_pos h]
    obtain ⟨q,hq,hland⟩ := outside_source hr hx hL hU hm h
    have hs := single_le_sum
      (f:=fun q => if pureHeight r t q=(r : ℤ)*m+x then (1 : ℝ) else 0)
      (fun q _ => by split_ifs <;> norm_num) hq
    simpa only [if_pos hland] using hs
  · rw [if_neg h]
    exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem physical_landing_le_atom {r : ℕ} (hr : 0 < r) (T : Finset ℕ)
    {d : ℕ} (hd : 0 < d) (height : ℤ) (x : ℕ) (weight : ℕ → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hw0 : ∀ n ∈ T, 0 ≤ weight n)
    (hw1 : ∀ n ∈ T, weight n ≤ α) :
    (∑ n ∈ T, weight n *
      if height=(r : ℤ)*coverIndex d n+x then (1 : ℝ) else 0) ≤ (d : ℝ)*α := by
  apply le_trans ?_ (ProxyOutsideSources.integer_landing_le_atom T hd
    ((height-x)/r) 0 weight hα hw0 hw1)
  apply sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_left _ (hw0 n hn)
  by_cases he : height=(r : ℤ)*coverIndex d n+x
  · have hr0 : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [he,if_true,add_sub_cancel_right,Int.mul_ediv_cancel_left _ hr0,
      Nat.add_zero,le_refl]
  · simp only [he,if_false]
    split_ifs <;> norm_num

theorem weighted_outside_hit_le {r : ℕ} (hr : 0 < r) (t : ℕ) (T : Finset ℕ)
    {d L x₀ ell x U : ℕ} (hd : 0 < d) (hx : x ∈ Ioc (r*x₀) (r*ell))
    (hL : ell+t*x₀ ≤ L) (hU : proxySourceThreshold t ≤ U)
    (hm : ∀ n ∈ T, 2*(coverIndex d n+ell) ≤ U) (weight : ℕ → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hw0 : ∀ n ∈ T, 0 ≤ weight n)
    (hw1 : ∀ n ∈ T, weight n ≤ α) :
    (∑ n ∈ T, weight n * if outsideHit r t (coverIndex d n) L x then (1 : ℝ) else 0) ≤
      (d : ℝ)*α*(outsideSources U x₀).card := by
  calc
    _ ≤ ∑ n ∈ T, weight n * ∑ q ∈ outsideSources U x₀,
        if pureHeight r t q=(r : ℤ)*coverIndex d n+x then (1 : ℝ) else 0 :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
        (outside_indicator_le hr hx hL hU (hm n hn)) (hw0 n hn)
    _ = ∑ q ∈ outsideSources U x₀, ∑ n ∈ T, weight n *
        if pureHeight r t q=(r : ℤ)*coverIndex d n+x then (1 : ℝ) else 0 := by
      simp_rw [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _q ∈ outsideSources U x₀, (d : ℝ)*α :=
      sum_le_sum fun q _ => physical_landing_le_atom hr T hd (pureHeight r t q) x
        weight hα hw0 hw1
    _ = _ := by simp [mul_comm]

def nearCells (r t m L W : ℕ) : Finset ℕ :=
  (Ioc (m+L) (m+W)).image (fun q => (pureHeight r t q-(r : ℤ)*m).toNat)

theorem nearCells_card_le (r t m L W : ℕ) : (nearCells r t m L W).card ≤ W-L := by
  exact card_image_le.trans_eq (by simp only [Nat.card_Ioc,Nat.add_sub_add_left])

theorem outside_indicator_split {r : ℕ} (hr : 0 < r) (t m L W x : ℕ) (hx : 0 < x) :
    (if outsideHit r t m L x then (1 : ℝ) else 0) ≤
      (if x ∈ nearCells r t m L W then (1 : ℝ) else 0)+
      (if outsideHit r t m W x then (1 : ℝ) else 0) := by
  by_cases h : outsideHit r t m L x
  · rw [if_pos h]
    by_cases hw : outsideHit r t m W x
    · simp only [hw,if_true]
      split_ifs <;> norm_num
    · rw [if_neg hw]
      obtain ⟨q,hq,hnot,hland⟩ := h
      have hright := outside_right hr hx hnot hland
      have hqW : q ∈ Ioc m (m+W) := by
        by_contra hno
        exact hw ⟨q,hq,hno,hland⟩
      have hc : x ∈ nearCells r t m L W := by
        apply mem_image.mpr
        refine ⟨q,mem_Ioc.mpr ⟨hright,(mem_Ioc.mp hqW).2⟩,?_⟩
        rw [hland]
        simp only [add_sub_cancel_left,Int.toNat_natCast]
      simp only [hc,if_true,add_zero,le_refl]
  · rw [if_neg h]
    split_ifs <;> norm_num

theorem outsideCellTest_boundary_le {r : ℕ} (hr : 0 < r) (t m L W x₀ ell : ℕ) :
    physicalOutsideCellTest r t m L x₀ ell ≤
      ((W-L : ℕ) : ℝ)/(r*ell-r*x₀ : ℕ)+physicalOutsideCellTest r t m W x₀ ell := by
  have hsum : (∑ x ∈ Ioc (r*x₀) (r*ell), if outsideHit r t m L x then (1 : ℝ) else 0) ≤
      (W-L : ℕ)+∑ x ∈ Ioc (r*x₀) (r*ell), if outsideHit r t m W x then (1 : ℝ) else 0 := by
    calc
      _ ≤ ∑ x ∈ Ioc (r*x₀) (r*ell),
          ((if x ∈ nearCells r t m L W then (1 : ℝ) else 0)+
            (if outsideHit r t m W x then (1 : ℝ) else 0)) :=
        sum_le_sum fun x hx => outside_indicator_split hr t m L W x
          (by have := (mem_Ioc.mp hx).1; omega)
      _ = ((Ioc (r*x₀) (r*ell)).filter (fun x => x ∈ nearCells r t m L W)).card+
          ∑ x ∈ Ioc (r*x₀) (r*ell), if outsideHit r t m W x then (1 : ℝ) else 0 := by
        rw [sum_add_distrib,sum_boole]
      _ ≤ _ := by
        apply add_le_add _ le_rfl
        exact_mod_cast (card_le_card (show
          (Ioc (r*x₀) (r*ell)).filter (fun x => x ∈ nearCells r t m L W) ⊆
            nearCells r t m L W from fun x hx => (mem_filter.mp hx).2)).trans
              (nearCells_card_le r t m L W)
  have hh := div_le_div_of_nonneg_right hsum
    (Nat.cast_nonneg (r*ell-r*x₀) : (0 : ℝ) ≤ _)
  simpa only [add_div,physicalOutsideCellTest] using hh

theorem weighted_outside_cellTest_le {r : ℕ} (hr : 0 < r) (t : ℕ) (T : Finset ℕ)
    {d L x₀ ell U : ℕ} (hd : 0 < d) (hmargin : x₀<ell) (hL : ell+t*x₀ ≤ L)
    (hU : proxySourceThreshold t ≤ U)
    (hm : ∀ n ∈ T, 2*(coverIndex d n+ell) ≤ U) (weight : ℕ → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (hw0 : ∀ n ∈ T, 0 ≤ weight n)
    (hw1 : ∀ n ∈ T, weight n ≤ α) :
    (∑ n ∈ T, weight n * physicalOutsideCellTest r t (coverIndex d n) L x₀ ell) ≤
      (d : ℝ)*α*(outsideSources U x₀).card := by
  have hk : (0 : ℝ) < (r*ell-r*x₀ : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_pos_left hmargin hr)
  have heq : (∑ n ∈ T, weight n * physicalOutsideCellTest r t (coverIndex d n) L x₀ ell) =
      (∑ x ∈ Ioc (r*x₀) (r*ell), ∑ n ∈ T,
        weight n * if outsideHit r t (coverIndex d n) L x then (1 : ℝ) else 0) /
          (r*ell-r*x₀ : ℕ) := by
    unfold physicalOutsideCellTest
    simp_rw [← mul_div_assoc,mul_sum,← sum_div]
    rw [sum_comm]
  rw [heq]
  apply (div_le_iff₀ hk).mpr
  calc
    _ ≤ ∑ _x ∈ Ioc (r*x₀) (r*ell), (d : ℝ)*α*(outsideSources U x₀).card :=
      sum_le_sum fun x hx => weighted_outside_hit_le hr t T hd hx hL hU hm weight hα hw0 hw1
    _ = _ := by simp [mul_comm]

#print axioms outside_source
#print axioms weighted_outside_cellTest_le

end LambertDigits.Certificates.PureDirectOutside
