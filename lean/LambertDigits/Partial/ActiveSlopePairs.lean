
import LambertDigits.Partial.ActiveResidueExcess
import LambertDigits.NumberFields.Galois.LowFrequencyMultiplication

/-! General slope: source multiplication within a fixed residue class. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Galois
set_option backward.isDefEq.respectTransparency false

theorem mem_sample_iff_real {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    n ∈ LambertDigits.Arithmetic.Model.sample u ↔ u < (n : ℝ) ∧ (n : ℝ) ≤ 2 * u := by
  rw [LambertDigits.Arithmetic.Model.sample, mem_Ioc, Nat.floor_lt hu,
    Nat.le_floor_iff (by positivity : 0 ≤ 2 * u)]

theorem mul_mem_sample {r : ℕ} (hr : 0 < r) {u : ℝ} (hu : 0 ≤ u)
    {n : ℕ} (hn : n ∈ LambertDigits.Arithmetic.Model.sample u) :
    r * n ∈ LambertDigits.Arithmetic.Model.sample ((r : ℝ) * u) := by
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  rw [mem_sample_iff_real (mul_nonneg hrr.le hu)]
  have hm := (mem_sample_iff_real hu n).mp hn
  push_cast
  constructor
  · exact mul_lt_mul_of_pos_left hm.1 hrr
  · nlinarith [mul_le_mul_of_nonneg_left hm.2 hrr.le]

namespace PartiallyActiveData
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem active_multiplication_correction_eq_of_mod_eq {r L n m : ℕ}
    (hrL : r ∣ L) (hn : n ≠ 0) (hm : m ≠ 0) (he : Nat.ModEq L n m) :
    d.activeMultiplicationCorrection r n = d.activeMultiplicationCorrection r m := by
  unfold activeMultiplicationCorrection
  apply congrArg card
  ext p
  by_cases hp : p ∈ r.primeFactors
  · have hd : p ∣ L := (Nat.dvd_of_mem_primeFactors hp).trans hrL
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hmem : p ∈ n.primeFactors ↔ p ∈ m.primeFactors := by
      constructor
      · intro hpn
        exact Nat.mem_primeFactors.mpr ⟨hprime, (he.dvd_iff hd).mp
          (Nat.dvd_of_mem_primeFactors hpn), hm⟩
      · intro hpm
        exact Nat.mem_primeFactors.mpr ⟨hprime, (he.dvd_iff hd).mpr
          (Nat.dvd_of_mem_primeFactors hpm), hn⟩
    simp only [mem_filter, Finset.mem_sdiff, hmem]
  · simp only [mem_filter, Finset.mem_sdiff, hp, false_and]

def activeSlopePairs (r : ℕ) (P : ℕ → Prop) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2 ∧
    d.activeProxyHeight r p.1 = d.activeProxyHeight r p.2 ∧ P p.1 ∧ P p.2)

def activeSlopeMean (r : ℕ) (L : ℕ) (ξ : Fin L) (u : ℝ) : ℝ :=
  ((d.activeSlopePairs r (fun n => n % L = ξ.val) (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) / u

def scaledResidueClass {r L : ℕ} (hr : 0 < r) (ξ : Fin L) : Fin (r * L) :=
  ⟨r * ξ.val, Nat.mul_lt_mul_of_pos_left ξ.isLt hr⟩

theorem mem_active_slope_pairs_iff (r : ℕ) (P : ℕ → Prop) (S : Finset ℕ) (p : ℕ × ℕ) :
    p ∈ d.activeSlopePairs r P S ↔ p ∈ S ×ˢ S ∧ p.1 < p.2 ∧
      d.activeProxyHeight r p.1 = d.activeProxyHeight r p.2 ∧ P p.1 ∧ P p.2 := by
  exact Finset.mem_filter

theorem mem_active_classes_pairs_iff (P : ℕ → Prop) (S : Finset ℕ) (p : ℕ × ℕ) :
    p ∈ d.activeClassesPairs P S ↔ p ∈ S ×ˢ S ∧ p.1 < p.2 ∧
      d.activeProxyHeight 1 p.1 = d.activeProxyHeight 1 p.2 ∧ P p.1 ∧ P p.2 := by
  exact Finset.mem_filter

/-- No rounding error is introduced by multiplying sources inside the dyadic interval. -/
theorem active_slope_pairs_card_le {r L : ℕ} (hr : 0 < r) (hrL : r ∣ L)
    (ξ : Fin L) {u : ℝ} (hu : 0 < u) :
    (d.activeSlopePairs r (fun n => n % L = ξ.val) (LambertDigits.Arithmetic.Model.sample u)).card ≤
      (d.activeClassesPairs (fun n => n % (r * L) = (scaledResidueClass hr ξ).val)
        (LambertDigits.Arithmetic.Model.sample ((r : ℝ) * u))).card := by
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => (r * p.1, r * p.2))
  · intro p hp
    obtain ⟨hmem, hlt, hheight, hξ, hξ'⟩ := (d.mem_active_slope_pairs_iff r _ _ p).mp hp
    obtain ⟨hn, hm⟩ := Finset.mem_product.mp hmem
    have hn0 : p.1 ≠ 0 := by have := (mem_Ioc.mp hn).1; omega
    have hm0 : p.2 ≠ 0 := by have := (mem_Ioc.mp hm).1; omega
    have he : Nat.ModEq L p.1 p.2 := hξ.trans hξ'.symm
    have hcor := d.active_multiplication_correction_eq_of_mod_eq hrL hn0 hm0 he
    have hh := (d.active_physical_collision_iff_multiplied hr.ne' hn0 hm0 hcor).mp hheight
    apply (d.mem_active_classes_pairs_iff _ _ _).mpr
    refine ⟨mem_product.mpr ⟨mul_mem_sample hr hu.le hn, mul_mem_sample hr hu.le hm⟩,
      Nat.mul_lt_mul_of_pos_left hlt hr, ?_, ?_, ?_⟩
    · simpa only [activeProxyHeight, Nat.cast_one, one_mul] using hh
    · change (r * p.1) % (r * L) = r * ξ.val
      rw [Nat.mul_mod_mul_left, hξ]
    · change (r * p.2) % (r * L) = r * ξ.val
      rw [Nat.mul_mod_mul_left, hξ']
  · intro p _ q _ he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hr (congrArg Prod.fst he))
      (Nat.eq_of_mul_eq_mul_left hr (congrArg Prod.snd he))

theorem active_slope_mean_le {r L : ℕ} (hr : 0 < r) (hrL : r ∣ L)
    (ξ : Fin L) {u : ℝ} (hu : 0 < u) :
    d.activeSlopeMean r L ξ u ≤ (r : ℝ) *
      d.activeClassesCollisionMean
        (fun n => n % (r * L) = (scaledResidueClass hr ξ).val) ((r : ℝ) * u) := by
  have hh := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (d.active_slope_pairs_card_le hr hrL ξ hu)) hu.le
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  apply hh.trans_eq
  unfold activeClassesCollisionMean
  field_simp [hr0, hu.ne']

#print axioms active_multiplication_correction_eq_of_mod_eq
#print axioms active_slope_mean_le
end PartiallyActiveData
end LambertDigits.NumberFields.Galois
