import LambertDigits.Thin.SparseAffineCounting
import LambertDigits.Thin.SparseProductMean

/-! # The first two single-element bounds in Lemma

The proportions are cardinalities on the literal product sample
`unitResidueSample M P ×ˢ Icc 1 T`. The coordinate bound from (K3) is used
only to truncate the endpoint error.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

theorem unitResidueSample_linear_compatibility_proportion_le {a b M z : ℕ}
    (ha : 0 < a) (hM : 0 < M) (i : ℤ) :
    (((unitResidueSample M (smallPrimeProduct z)).filter fun m₀ =>
      (Nat.gcd a (b * (M * smallPrimeProduct z)) : ℤ) ∣ (b : ℤ) * m₀ + i).card : ℝ) /
      (unitResidueSample M (smallPrimeProduct z)).card ≤
        smallPrimeWeight z a * (Nat.gcd a b : ℝ) /
          (Nat.gcd a (b * (M * smallPrimeProduct z)) : ℝ) := by
  let g := Nat.gcd a (b * (M * smallPrimeProduct z))
  have hh := unitResidueSample_affine_compatibility_proportion_le
    (g := g) (b := b) (Nat.gcd_pos_of_pos_left _ ha) hM
    (Nat.gcd_dvd_right a (b * (M * smallPrimeProduct z))) i
  have hgd : Nat.gcd g b = Nat.gcd a b := gcd_gcd_mul_left a b _
  rw [hgd] at hh
  calc
    _ ≤ (Nat.gcd a b : ℝ) * smallPrimeWeight z g / g := hh
    _ ≤ (Nat.gcd a b : ℝ) * smallPrimeWeight z a / g :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (smallPrimeWeight_mono_of_dvd (Nat.gcd_dvd_left a (b * (M * smallPrimeProduct z))))
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by dsimp [g]; ring

/-- The first single-element bound, with indicator [gcd(a,b) ∣ i]
and the truncated endpoint error stated in the paper. -/
theorem sparse_first_shift_divisibility_proportion_le {a b M z T X : ℕ}
    (ha : 0 < a) (hM : 0 < M) (hT : 0 < T) (i : ℤ)
    (hcoords : ∀ m₀ ∈ unitResidueSample M (smallPrimeProduct z),
      ∀ t ∈ Icc (1 : ℤ) (T : ℤ),
        0 < sparsePosition b M (smallPrimeProduct z) m₀ t + i ∧
        sparsePosition b M (smallPrimeProduct z) m₀ t + i ≤ (X : ℤ)) :
    ((((unitResidueSample M (smallPrimeProduct z) ×ˢ Icc (1 : ℤ) (T : ℤ)).filter
      fun x => (a : ℤ) ∣ sparsePosition b M (smallPrimeProduct z) x.1 x.2 + i).card : ℝ) /
      (unitResidueSample M (smallPrimeProduct z) ×ˢ Icc (1 : ℤ) (T : ℤ)).card) ≤
        (if (Nat.gcd a b : ℤ) ∣ i then 1 else 0) *
          (Nat.gcd a b : ℝ) * smallPrimeWeight z a / a +
          (if a ≤ X then (1 : ℝ) / T else 0) := by
  let R := unitResidueSample M (smallPrimeProduct z)
  let I := Icc (1 : ℤ) (T : ℤ)
  let E := (R ×ˢ I).filter fun x =>
    (a : ℤ) ∣ sparsePosition b M (smallPrimeProduct z) x.1 x.2 + i
  have hψ : 0 ≤ smallPrimeWeight z a := zero_le_one.trans (one_le_smallPrimeWeight _ _)
  by_cases hcut : a ≤ X
  · rw [if_pos hcut]
    by_cases hdi : (Nat.gcd a b : ℤ) ∣ i
    · rw [if_pos hdi, one_mul]
      let L := M * smallPrimeProduct z
      let g := Nat.gcd a (b * L)
      have hg : (0 : ℝ) < g := by exact_mod_cast Nat.gcd_pos_of_pos_left (b * L) ha
      have hp := product_progression_proportion_le R
        (unitResidueSample_nonempty hM (smallPrimeProduct_pos z)) ha hT (b * L)
        (fun m₀ => (b : ℤ) * m₀ + i)
        (smallPrimeWeight z a * (Nat.gcd a b : ℝ) / g)
        (unitResidueSample_linear_compatibility_proportion_le ha hM i)
      have he : E = (R ×ˢ I).filter
          (fun x => (a : ℤ) ∣ (b : ℤ) * x.1 + i + x.2 * (b * L : ℕ)) := by
        apply Finset.filter_congr
        intro x _
        congr 1
        dsimp [sparsePosition, L]
        push_cast
        ring
      have halg : (smallPrimeWeight z a * (Nat.gcd a b : ℝ) / g) * g / a =
          (Nat.gcd a b : ℝ) * smallPrimeWeight z a / a := by
        rw [div_mul_cancel₀ _ hg.ne']
        ring
      change (E.card : ℝ) / (R ×ˢ I).card ≤ _
      rw [he]
      change _ ≤ (smallPrimeWeight z a * (Nat.gcd a b : ℝ) / g) * g / a + 1 / T at hp
      rw [halg] at hp
      exact hp
    · have he : E = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hxdiv := (Finset.mem_filter.mp hx).2
        have hdiv : (a : ℤ) ∣ i +
            (x.1 + (M : ℤ) * smallPrimeProduct z * x.2) * b := by
          convert hxdiv using 1 <;> dsimp [sparsePosition] <;> ring
        exact hdi (gcd_dvd_of_dvd_progression hdiv)
      change (E.card : ℝ) / (R ×ˢ I).card ≤ _
      rw [he, Finset.card_empty, Nat.cast_zero, zero_div, if_neg hdi]
      positivity
  · have he : E = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxR, hxdiv⟩ := Finset.mem_filter.mp hx
      obtain ⟨hm, ht⟩ := Finset.mem_product.mp hxR
      have hbound := hcoords x.1 hm x.2 ht
      have haX : (X : ℤ) < a := by exact_mod_cast (Nat.lt_of_not_ge hcut)
      exact not_dvd_of_positive_lt hbound.1 (hbound.2.trans_lt haX) hxdiv
    change (E.card : ℝ) / (R ×ˢ I).card ≤ _
    rw [he, Finset.card_empty, Nat.cast_zero, zero_div, if_neg hcut, add_zero]
    split_ifs <;> positivity

/-- The second single-element bound: roughness follows from the actual
event and is not introduced as an additional support assumption. -/
theorem sparse_first_center_divisibility_proportion_le {a b M z T X : ℕ}
    (ha : 0 < a) (hM : 0 < M) (hT : 0 < T)
    (hcoords : ∀ m₀ ∈ unitResidueSample M (smallPrimeProduct z),
      ∀ t ∈ Icc (1 : ℤ) (T : ℤ),
        0 < sparsePosition b M (smallPrimeProduct z) m₀ t ∧
        sparsePosition b M (smallPrimeProduct z) m₀ t ≤ (X : ℤ)) :
    ((((unitResidueSample M (smallPrimeProduct z) ×ˢ Icc (1 : ℤ) (T : ℤ)).filter
      fun x => (a : ℤ) ∣ sparsePosition b M (smallPrimeProduct z) x.1 x.2).card : ℝ) /
      (unitResidueSample M (smallPrimeProduct z) ×ˢ Icc (1 : ℤ) (T : ℤ)).card) ≤
        (if IsZRough z (a / Nat.gcd a b) then 1 else 0) *
          (1 / ((a / Nat.gcd a b : ℕ) : ℝ) + (if a ≤ X then (1 : ℝ) / T else 0)) := by
  let R := unitResidueSample M (smallPrimeProduct z)
  let I := Icc (1 : ℤ) (T : ℤ)
  let h := a / Nat.gcd a b
  let L := M * smallPrimeProduct z
  let g := Nat.gcd h L
  let E := (R ×ˢ I).filter fun x =>
    (a : ℤ) ∣ sparsePosition b M (smallPrimeProduct z) x.1 x.2
  have hh : 0 < h := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b))
    (Nat.gcd_pos_of_pos_left b ha)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left L hh
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hequiv (m₀ t : ℤ) :
      (a : ℤ) ∣ sparsePosition b M (smallPrimeProduct z) m₀ t ↔
        (h : ℤ) ∣ m₀ + t * L := by
    unfold sparsePosition
    rw [int_dvd_nat_mul_iff_div_gcd_dvd ha]
    dsimp only [h, L]
    congr 1
    push_cast
    ring
  by_cases hrough : IsZRough z h
  · rw [if_pos hrough, one_mul]
    by_cases hcut : a ≤ X
    · rw [if_pos hcut]
      have hgr : IsZRough z g := isZRough_mono_of_dvd hrough (Nat.gcd_dvd_left h L)
      have hweight : smallPrimeWeight z g = 1 := smallPrimeWeight_eq_one_of_rough hgr
      have hc := unitResidueSample_modEq_proportion_le hM hg (Nat.gcd_dvd_right h L) 0
      simp only [Int.modEq_zero_iff_dvd, hweight] at hc
      have hp := product_progression_proportion_le R
        (unitResidueSample_nonempty hM (smallPrimeProduct_pos z)) hh hT L id (1 / (g : ℝ)) hc
      have he : E = (R ×ˢ I).filter fun x => (h : ℤ) ∣ x.1 + x.2 * L :=
        Finset.filter_congr (fun x _ => hequiv x.1 x.2)
      have halg : (1 / (g : ℝ)) * g / h = 1 / (h : ℝ) := by rw [div_mul_cancel₀ _ hgR.ne']
      change (E.card : ℝ) / (R ×ˢ I).card ≤ _
      rw [he]
      change _ ≤ (1 / (g : ℝ)) * g / h + 1 / T at hp
      rw [halg] at hp
      exact hp
    · have he : E = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxR, hxdiv⟩ := Finset.mem_filter.mp hx
        obtain ⟨hm, ht⟩ := Finset.mem_product.mp hxR
        have hbound := hcoords x.1 hm x.2 ht
        have haX : (X : ℤ) < a := by exact_mod_cast (Nat.lt_of_not_ge hcut)
        exact not_dvd_of_positive_lt hbound.1 (hbound.2.trans_lt haX) hxdiv
      change (E.card : ℝ) / (R ×ˢ I).card ≤ _
      rw [he, Finset.card_empty, Nat.cast_zero, zero_div, if_neg hcut, add_zero]
      positivity
  · have he : E = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxR, hxdiv⟩ := Finset.mem_filter.mp hx
      have hm := (Finset.mem_product.mp hxR).1
      have hdiv := (hequiv x.1 x.2).mp hxdiv
      have hdiv' : (h : ℤ) ∣ x.1 + (M : ℤ) * smallPrimeProduct z * x.2 := by
        convert hdiv using 1 <;> dsimp [L] <;> push_cast <;> ring
      exact hrough (rough_of_dvd_unit_shift hm hdiv')
    change (E.card : ℝ) / (R ×ˢ I).card ≤ _
    rw [he, Finset.card_empty, Nat.cast_zero, zero_div, if_neg hrough, zero_mul]

end LambertDigits.Thin
