import LambertDigits.Resonance.ZeroBlocks.ResonantFoundation.Elementary

/-!
# Collision mass of exact core patterns

The common-prime mass of two coordinates is derived from the actual core
weights. Collision losses are then bounded by a union over distinct coordinate
pairs and their common prime. Ordered pairs are used for a safe global constant.
-/

open Finset
open scoped Classical

namespace LambertDigits.Digits.Foundation.Resonant

theorem core_family_mass_nonneg (F : Finset (Finset ℕ))
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, 1 ≤ p) :
    0 ≤ ∑ d ∈ F, coreWeight Q d := by
  exact sum_nonneg fun d hd => coreWeight_nonneg hQ

theorem core_family_containing_le (P : Finset ℕ) (F : Finset (Finset ℕ))
    (hP : ∀ p ∈ P, 1 ≤ p) (hF : F ⊆ P.powerset) {p : ℕ} (hp : p ∈ P) :
    (∑ d ∈ F with p ∈ d, coreWeight P d) ≤ (p : ℝ)⁻¹ := by
  have hsub : F.filter (p ∈ ·) ⊆ P.powerset.filter (p ∈ ·) := by
    intro d hd
    exact mem_filter.mpr ⟨hF (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub
    (fun d hd hnot => coreWeight_nonneg hP)).trans (sum_coreWeight_containing_le hP hp)

theorem two_core_common_prime_mass (P : Finset ℕ) (F G : Finset (Finset ℕ)) (p : ℕ) :
    (∑ d ∈ F, ∑ e ∈ G,
      if p ∈ d ∧ p ∈ e then coreWeight P d * coreWeight P e else 0) =
      (∑ d ∈ F with p ∈ d, coreWeight P d) *
        (∑ e ∈ G with p ∈ e, coreWeight P e) := by
  rw [sum_filter, sum_filter, sum_mul]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum]
  apply sum_congr rfl
  intro e he
  by_cases hd : p ∈ d <;> by_cases he : p ∈ e <;> simp [hd, he]

theorem two_core_common_prime_mass_le (P : Finset ℕ) (F G : Finset (Finset ℕ))
    (hP : ∀ p ∈ P, 1 ≤ p) (hF : F ⊆ P.powerset) (hG : G ⊆ P.powerset)
    {p : ℕ} (hp : p ∈ P) :
    (∑ d ∈ F, ∑ e ∈ G,
      if p ∈ d ∧ p ∈ e then coreWeight P d * coreWeight P e else 0) ≤
        (p : ℝ)⁻¹ ^ 2 := by
  rw [two_core_common_prime_mass]
  have hF0 : 0 ≤ ∑ d ∈ F with p ∈ d, coreWeight P d :=
    sum_nonneg fun d hd => coreWeight_nonneg hP
  have hG0 : 0 ≤ ∑ d ∈ G with p ∈ d, coreWeight P d :=
    sum_nonneg fun d hd => coreWeight_nonneg hP
  have hi0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  simpa only [pow_two] using mul_le_mul
    (core_family_containing_le P F hP hF hp)
    (core_family_containing_le P G hP hG hp) hG0 hi0

noncomputable def pairPrimeFamilies {ι : Type*} [DecidableEq ι]
    (F : ι → Finset (Finset ℕ)) (i j : ι) (p : ℕ) : ι → Finset (Finset ℕ) :=
  fun l => if l = i ∨ l = j then (F l).filter (p ∈ ·) else F l

theorem pi_pairPrimeFamilies {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → Finset (Finset ℕ)) (i j : ι) (p : ℕ) :
    Fintype.piFinset (pairPrimeFamilies F i j p) =
      (Fintype.piFinset F).filter (fun d => p ∈ d i ∧ p ∈ d j) := by
  ext d
  rw [Fintype.mem_piFinset, mem_filter, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro l
      have hl := h l
      by_cases he : l = i ∨ l = j
      · have hl' : d l ∈ F l ∧ p ∈ d l := by
          simpa only [pairPrimeFamilies, he, ↓reduceIte, mem_filter] using hl
        exact hl'.1
      · simpa only [pairPrimeFamilies, he, ↓reduceIte] using hl
    · have hi : d i ∈ F i ∧ p ∈ d i := by simpa [pairPrimeFamilies] using h i
      exact hi.2
    · have hj : d j ∈ F j ∧ p ∈ d j := by simpa [pairPrimeFamilies] using h j
      exact hj.2
  · rintro ⟨h, hi, hj⟩ l
    by_cases he : l = i ∨ l = j
    · rw [pairPrimeFamilies, if_pos he]
      refine mem_filter.mpr ⟨h l, ?_⟩
      rcases he with rfl | rfl
      · exact hi
      · exact hj
    · simpa only [pairPrimeFamilies, he, ↓reduceIte] using h l

theorem tuple_common_prime_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finset ℕ) (F : ι → Finset (Finset ℕ)) {i j : ι} (hij : i ≠ j) (p : ℕ) :
    (∑ d ∈ (Fintype.piFinset F).filter (fun d => p ∈ d i ∧ p ∈ d j),
      ∏ l, coreWeight P (d l)) =
      (∑ d ∈ F i with p ∈ d, coreWeight P d) *
        (∑ d ∈ F j with p ∈ d, coreWeight P d) *
          ∏ l ∈ (univ.erase i).erase j, ∑ d ∈ F l, coreWeight P d := by
  rw [← pi_pairPrimeFamilies F i j p, model_pattern_product]
  let a : ι → ℝ := fun l => ∑ d ∈ pairPrimeFamilies F i j p l, coreWeight P d
  change (∏ l, a l) = _
  have hj : j ∈ (univ : Finset ι).erase i := by simp [hij.symm]
  rw [← mul_prod_erase univ a (mem_univ i), ← mul_prod_erase (univ.erase i) a hj]
  have hiA : a i = ∑ d ∈ F i with p ∈ d, coreWeight P d := by simp [a, pairPrimeFamilies]
  have hjA : a j = ∑ d ∈ F j with p ∈ d, coreWeight P d := by simp [a, pairPrimeFamilies]
  have hrest : (∏ l ∈ (univ.erase i).erase j, a l) =
      ∏ l ∈ (univ.erase i).erase j, ∑ d ∈ F l, coreWeight P d := by
    apply prod_congr rfl
    intro l hl
    have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
    have hlj : l ≠ j := (mem_erase.mp hl).1
    simp only [a, pairPrimeFamilies, hli, hlj, or_self, ↓reduceIte]
  rw [hiA, hjA, hrest, mul_assoc]

theorem tuple_common_prime_mass_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finset ℕ) (F : ι → Finset (Finset ℕ))
    (hP : ∀ p ∈ P, 1 ≤ p) (hF : ∀ l, F l ⊆ P.powerset)
    {i j : ι} (hij : i ≠ j) {p : ℕ} (hp : p ∈ P) :
    (∑ d ∈ (Fintype.piFinset F).filter (fun d => p ∈ d i ∧ p ∈ d j),
      ∏ l, coreWeight P (d l)) ≤
      (p : ℝ)⁻¹ ^ 2 * ∏ l ∈ (univ.erase i).erase j, ∑ d ∈ F l, coreWeight P d := by
  rw [tuple_common_prime_mass P F hij p]
  apply mul_le_mul_of_nonneg_right
  · have hG0 : 0 ≤ ∑ d ∈ F j with p ∈ d, coreWeight P d :=
      sum_nonneg fun d hd => coreWeight_nonneg hP
    have hi0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
    simpa only [pow_two] using mul_le_mul
      (core_family_containing_le P (F i) hP (hF i) hp)
      (core_family_containing_le P (F j) hP (hF j) hp) hG0 hi0
  · exact prod_nonneg fun l hl => sum_nonneg fun d hd => coreWeight_nonneg hP

theorem tuple_collision_mass_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finset ℕ) (F : ι → Finset (Finset ℕ))
    (hP : ∀ p ∈ P, 1 ≤ p) (hF : ∀ l, F l ⊆ P.powerset) :
    (∑ d ∈ (Fintype.piFinset F).filter
        (fun d => ¬Pairwise (fun i j => Disjoint (d i) (d j))),
      ∏ l, coreWeight P (d l)) ≤
      (∑ p ∈ P, (p : ℝ)⁻¹ ^ 2) *
        ∑ i : ι, ∑ j ∈ univ.erase i,
          ∏ l ∈ (univ.erase i).erase j, ∑ d ∈ F l, coreWeight P d := by
  have hpoint : ∀ d ∈ Fintype.piFinset F,
      (if ¬Pairwise (fun i j => Disjoint (d i) (d j)) then
        ∏ l, coreWeight P (d l) else 0) ≤
      ∑ i : ι, ∑ j ∈ univ.erase i, ∑ p ∈ P,
        if p ∈ d i ∧ p ∈ d j then ∏ l, coreWeight P (d l) else 0 := by
    intro d hd
    have hw : 0 ≤ ∏ l, coreWeight P (d l) :=
      prod_nonneg fun l hl => coreWeight_nonneg hP
    have hterm (i j : ι) (p : ℕ) :
        0 ≤ (if p ∈ d i ∧ p ∈ d j then ∏ l, coreWeight P (d l) else 0) := by
      split_ifs <;> positivity
    have hpSum (i j : ι) : 0 ≤ ∑ p ∈ P,
        if p ∈ d i ∧ p ∈ d j then ∏ l, coreWeight P (d l) else 0 :=
      sum_nonneg fun p hp => hterm i j p
    have hjSum (i : ι) : 0 ≤ ∑ j ∈ univ.erase i, ∑ p ∈ P,
        if p ∈ d i ∧ p ∈ d j then ∏ l, coreWeight P (d l) else 0 :=
      sum_nonneg fun j hj => hpSum i j
    by_cases hbad : ¬Pairwise (fun i j => Disjoint (d i) (d j))
    · rw [if_pos hbad]
      obtain ⟨i, j, hij, hdis⟩ : ∃ i j, i ≠ j ∧ ¬Disjoint (d i) (d j) := by
        simpa only [Pairwise, not_forall, Classical.not_imp, exists_prop] using hbad
      obtain ⟨p, hpi, hpj⟩ := Finset.not_disjoint_iff.mp hdis
      have hp : p ∈ P := (mem_powerset.mp (hF i (Fintype.mem_piFinset.mp hd i))) hpi
      have hj : j ∈ (univ : Finset ι).erase i := by simp [hij.symm]
      calc
        (∏ l, coreWeight P (d l)) =
            if p ∈ d i ∧ p ∈ d j then ∏ l, coreWeight P (d l) else 0 := by simp [hpi, hpj]
        _ ≤ ∑ p ∈ P, if p ∈ d i ∧ p ∈ d j then ∏ l, coreWeight P (d l) else 0 :=
          single_le_sum (fun p hp => hterm i j p) hp
        _ ≤ ∑ j ∈ univ.erase i, ∑ p ∈ P,
              if p ∈ d i ∧ p ∈ d j then ∏ l, coreWeight P (d l) else 0 :=
          single_le_sum (fun j hj => hpSum i j) hj
        _ ≤ ∑ i : ι, ∑ j ∈ univ.erase i, ∑ p ∈ P,
              if p ∈ d i ∧ p ∈ d j then ∏ l, coreWeight P (d l) else 0 :=
          single_le_sum (fun i hi => hjSum i) (mem_univ i)
    · rw [if_neg hbad]
      exact sum_nonneg fun i hi => hjSum i
  calc
    _ = ∑ d ∈ Fintype.piFinset F,
        if ¬Pairwise (fun i j => Disjoint (d i) (d j)) then
          ∏ l, coreWeight P (d l) else 0 := by rw [sum_filter]
    _ ≤ ∑ d ∈ Fintype.piFinset F, ∑ i : ι, ∑ j ∈ univ.erase i, ∑ p ∈ P,
        if p ∈ d i ∧ p ∈ d j then ∏ l, coreWeight P (d l) else 0 := sum_le_sum hpoint
    _ = ∑ i : ι, ∑ j ∈ univ.erase i, ∑ p ∈ P, ∑ d ∈ Fintype.piFinset F,
        if p ∈ d i ∧ p ∈ d j then ∏ l, coreWeight P (d l) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [sum_comm]
    _ ≤ ∑ i : ι, ∑ j ∈ univ.erase i, ∑ p ∈ P,
        (p : ℝ)⁻¹ ^ 2 * ∏ l ∈ (univ.erase i).erase j, ∑ d ∈ F l, coreWeight P d := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro p hp
      rw [← sum_filter]
      exact tuple_common_prime_mass_le P F hP hF (mem_erase.mp hj).1.symm hp
    _ = _ := by
      simp_rw [← sum_mul, ← mul_sum]

theorem sum_powersetCard_erase_extensions {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (r : ℕ) (f : Finset ι → ℝ) :
    (∑ u ∈ J.powersetCard (r + 1), ∑ i ∈ u, f (u.erase i)) =
      ∑ v ∈ J.powersetCard r, ∑ i ∈ J with i ∉ v, f v := by
  let S := ((J.powersetCard r) ×ˢ J).filter (fun q => q.2 ∉ q.1)
  let T := ((J.powersetCard (r + 1)) ×ˢ J).filter (fun q => q.2 ∈ q.1)
  have he : (∑ q ∈ S, f q.1) = ∑ q ∈ T, f (q.1.erase q.2) := by
    apply sum_bij' (fun q _ => (insert q.2 q.1, q.2))
      (fun q _ => (q.1.erase q.2, q.2))
    case hi =>
      intro q hq
      rcases mem_filter.mp hq with ⟨hq, hnot⟩
      rcases mem_product.mp hq with ⟨hu, hi⟩
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, hi⟩, mem_insert_self _ _⟩
      refine mem_powersetCard.mpr ⟨insert_subset hi (mem_powersetCard.mp hu).1, ?_⟩
      rw [card_insert_of_notMem hnot, (mem_powersetCard.mp hu).2]
    case hj =>
      intro q hq
      rcases mem_filter.mp hq with ⟨hq, hiu⟩
      rcases mem_product.mp hq with ⟨hu, hi⟩
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, hi⟩, notMem_erase _ _⟩
      refine mem_powersetCard.mpr ⟨(erase_subset _ _).trans (mem_powersetCard.mp hu).1, ?_⟩
      rw [card_erase_of_mem hiu, (mem_powersetCard.mp hu).2]
      omega
    case left_neg =>
      intro q hq
      have hn := (mem_filter.mp hq).2
      simp [hn]
    case right_neg =>
      intro q hq
      have hm := (mem_filter.mp hq).2
      simp [hm]
    case h =>
      intro q hq
      have hn := (mem_filter.mp hq).2
      simp [hn]
  have hS : (∑ q ∈ S, f q.1) =
      ∑ v ∈ J.powersetCard r, ∑ i ∈ J with i ∉ v, f v := by
    simp only [S, sum_filter, sum_product]
  have hT : (∑ q ∈ T, f (q.1.erase q.2)) =
      ∑ u ∈ J.powersetCard (r + 1), ∑ i ∈ u, f (u.erase i) := by
    simp only [T, sum_filter, sum_product]
    apply sum_congr rfl
    intro u hu
    have hfilter : J.filter (fun i => i ∈ u) = u := by
      ext i
      simp only [mem_filter]
      exact ⟨And.right, fun hi => ⟨(mem_powersetCard.mp hu).1 hi, hi⟩⟩
    rw [← sum_filter, hfilter]
  rw [hS, hT] at he
  exact he.symm

theorem sum_powersetCard_erase_le {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (r : ℕ) (f : Finset ι → ℝ)
    (hf : ∀ v ∈ J.powersetCard r, 0 ≤ f v) :
    (∑ u ∈ J.powersetCard (r + 1), ∑ i ∈ u, f (u.erase i)) ≤
      J.card * ∑ v ∈ J.powersetCard r, f v := by
  rw [sum_powersetCard_erase_extensions, mul_sum]
  apply sum_le_sum
  intro v hv
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf v hv)
  exact_mod_cast card_filter_le J (fun i => i ∉ v)

theorem double_erase_product_sum_le {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ J, 0 ≤ a i) (r : ℕ) :
    (∑ u ∈ J.powersetCard (r + 2), ∑ i ∈ u, ∑ j ∈ u.erase i,
      ∏ l ∈ (u.erase i).erase j, a l) ≤ J.card ^ 2 * elementarySum J a r := by
  have hf : ∀ v ∈ J.powersetCard (r + 1),
      0 ≤ ∑ j ∈ v, ∏ l ∈ v.erase j, a l := by
    intro v hv
    apply sum_nonneg
    intro j hj
    apply prod_nonneg
    intro l hl
    exact ha l ((mem_powersetCard.mp hv).1 (mem_of_mem_erase hl))
  have hfirst := sum_powersetCard_erase_le J (r + 1)
    (fun v => ∑ j ∈ v, ∏ l ∈ v.erase j, a l) hf
  have hsecond := sum_powersetCard_erase_le J r (fun v => ∏ l ∈ v, a l) (by
    intro v hv
    exact prod_nonneg fun l hl => ha l ((mem_powersetCard.mp hv).1 hl))
  calc
    _ ≤ J.card * ∑ v ∈ J.powersetCard (r + 1), ∑ j ∈ v, ∏ l ∈ v.erase j, a l := hfirst
    _ ≤ J.card * (J.card * ∑ v ∈ J.powersetCard r, ∏ l ∈ v, a l) :=
      mul_le_mul_of_nonneg_left hsecond (Nat.cast_nonneg J.card)
    _ = _ := by unfold elementarySum; ring

theorem prod_subtype_erase_two {ι : Type*} [DecidableEq ι]
    (u : Finset ι) (a : ι → ℝ) (i j : u) :
    (∏ l ∈ ((univ : Finset u).erase i).erase j, a l) =
      ∏ l ∈ (u.erase i.val).erase j.val, a l := by
  let emb : u ↪ ι := Function.Embedding.subtype (· ∈ u)
  have he : (((univ : Finset u).erase i).erase j).map emb =
      (u.erase i.val).erase j.val := by
    rw [map_erase, map_erase, univ_eq_attach]
    simp only [emb, attach_map_val, Function.Embedding.subtype_apply]
  rw [← he, prod_map]
  rfl

theorem double_erase_subtype_sum {ι : Type*} [DecidableEq ι]
    (u : Finset ι) (a : ι → ℝ) :
    (∑ i : u, ∑ j ∈ (univ : Finset u).erase i,
      ∏ l ∈ ((univ : Finset u).erase i).erase j, a l) =
      ∑ i ∈ u, ∑ j ∈ u.erase i, ∏ l ∈ (u.erase i).erase j, a l := by
  calc
    _ = ∑ i : u, ∑ j ∈ (univ : Finset u).erase i,
        ∏ l ∈ (u.erase i.val).erase j.val, a l := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      exact prod_subtype_erase_two u a i j
    _ = ∑ i : u, ∑ j ∈ u.erase i.val, ∏ l ∈ (u.erase i.val).erase j, a l := by
      apply sum_congr rfl
      intro i hi
      rw [univ_eq_attach]
      exact sum_erase_attach (fun j => ∏ l ∈ (u.erase i.val).erase j, a l) i
    _ = _ := sum_coe_sort u (fun i : ι =>
      ∑ j ∈ u.erase i, ∏ l ∈ (u.erase i).erase j, a l)

/-- Ordered colliding pairs are charged once before choosing the remaining
coordinates. No extra factor depending on the moment order is introduced. -/
theorem collisionMoment_le_elementary {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (P : Finset ℕ) (F : ι → Finset (Finset ℕ))
    (hP : ∀ p ∈ P, 1 ≤ p) (hF : ∀ i ∈ J, F i ⊆ P.powerset) (r : ℕ) :
    collisionMoment J F (fun _ d => coreWeight P d)
      (fun _u d => Pairwise (fun i j => Disjoint (d i) (d j))) (r + 2) ≤
      (J.card : ℝ) ^ 2 * (∑ p ∈ P, (p : ℝ)⁻¹ ^ 2) *
        elementarySum J (fun i => ∑ d ∈ F i, coreWeight P d) r := by
  let a : ι → ℝ := fun i => ∑ d ∈ F i, coreWeight P d
  let C : ℝ := ∑ p ∈ P, (p : ℝ)⁻¹ ^ 2
  have ha : ∀ i ∈ J, 0 ≤ a i := fun i hi =>
    sum_nonneg fun d hd => coreWeight_nonneg hP
  have hC : 0 ≤ C := sum_nonneg fun p hp => sq_nonneg _
  have hrow : ∀ u ∈ J.powersetCard (r + 2),
      (∑ d ∈ (Fintype.piFinset (fun (i : u) => F i)).filter
          (fun d => ¬Pairwise (fun i j => Disjoint (d i) (d j))),
        ∏ i : u, coreWeight P (d i)) ≤
      C * ∑ i ∈ u, ∑ j ∈ u.erase i, ∏ l ∈ (u.erase i).erase j, a l := by
    intro u hu
    have htuple := tuple_collision_mass_le P (fun (i : u) => F i) hP
      (fun i => hF i ((mem_powersetCard.mp hu).1 i.property))
    change _ ≤ C * ∑ i : u, ∑ j ∈ univ.erase i,
      ∏ l ∈ (univ.erase i).erase j, a l at htuple
    rw [double_erase_subtype_sum] at htuple
    exact htuple
  change _ ≤ (J.card : ℝ) ^ 2 * C * elementarySum J a r
  calc
    _ ≤ ∑ u ∈ J.powersetCard (r + 2),
        C * ∑ i ∈ u, ∑ j ∈ u.erase i, ∏ l ∈ (u.erase i).erase j, a l :=
      sum_le_sum hrow
    _ = C * ∑ u ∈ J.powersetCard (r + 2),
        ∑ i ∈ u, ∑ j ∈ u.erase i, ∏ l ∈ (u.erase i).erase j, a l := (mul_sum _ _ _).symm
    _ ≤ C * (J.card ^ 2 * elementarySum J a r) :=
      mul_le_mul_of_nonneg_left (double_erase_product_sum_le J a ha r) hC
    _ = _ := by ring

theorem collisionMoment_disjoint_le_succsucc {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (P : Finset ℕ) (F : ι → Finset (Finset ℕ))
    (hP : ∀ p ∈ P, 1 ≤ p) (hF : ∀ i ∈ J, F i ⊆ P.powerset) (r : ℕ) :
    collisionMoment J F (fun _ d => coreWeight P d)
      (fun _u d => Pairwise (fun i j => Disjoint (d i) (d j))) (r + 2) ≤
      (J.card : ℝ) ^ 2 * (∑ p ∈ P, (p : ℝ)⁻¹ ^ 2) *
        (∑ i ∈ J, ∑ d ∈ F i, coreWeight P d) ^ r / (r.factorial : ℝ) := by
  have he := elementarySum_le_pow_div_factorial J
    (fun i => ∑ d ∈ F i, coreWeight P d)
    (fun i hi => sum_nonneg fun d hd => coreWeight_nonneg hP) r
  have hC : 0 ≤ (J.card : ℝ) ^ 2 * (∑ p ∈ P, (p : ℝ)⁻¹ ^ 2) := by positivity
  have h := (collisionMoment_le_elementary J P F hP hF r).trans
    (mul_le_mul_of_nonneg_left he hC)
  simpa only [mul_div_assoc] using h

/-- The full finite collision estimate required by the resonant factorial
moment argument. Primality is not needed here; `p≥1` and the literal core
families are sufficient. -/
theorem collisionMoment_disjoint_le {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (P : Finset ℕ) (F : ι → Finset (Finset ℕ))
    (hP : ∀ p ∈ P, 1 ≤ p) (hF : ∀ i ∈ J, F i ⊆ P.powerset)
    (r : ℕ) (hr : 2 ≤ r) :
    collisionMoment J F (fun _ d => coreWeight P d)
      (fun _u d => Pairwise (fun i j => Disjoint (d i) (d j))) r ≤
      (J.card : ℝ) ^ 2 * (∑ p ∈ P, (p : ℝ)⁻¹ ^ 2) *
        (∑ i ∈ J, ∑ d ∈ F i, coreWeight P d) ^ (r - 2) /
          ((r - 2).factorial : ℝ) := by
  have h := collisionMoment_disjoint_le_succsucc J P F hP hF (r - 2)
  simpa only [Nat.sub_add_cancel hr] using h

theorem collisionMoment_disjoint_eq_zero_of_le_one {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (P : Finset ℕ) (F : ι → Finset (Finset ℕ))
    (r : ℕ) (hr : r ≤ 1) :
    collisionMoment J F (fun _ d => coreWeight P d)
      (fun _u d => Pairwise (fun i j => Disjoint (d i) (d j))) r = 0 := by
  unfold collisionMoment
  apply sum_eq_zero
  intro u hu
  have hcard : u.card ≤ 1 := by rw [(mem_powersetCard.mp hu).2]; exact hr
  have hgood (d : u → Finset ℕ) : Pairwise (fun i j => Disjoint (d i) (d j)) := by
    intro i j hij
    have he : i = j := Subtype.ext
      (card_le_one.mp hcard i.val i.property j.val j.property)
    exact (hij he).elim
  have hempty : (Fintype.piFinset (fun (i : u) => F i)).filter
      (fun d => ¬Pairwise (fun i j => Disjoint (d i) (d j))) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    exact (mem_filter.mp hd).2 (hgood d)
  rw [hempty, sum_empty]

end LambertDigits.Digits.Foundation.Resonant
