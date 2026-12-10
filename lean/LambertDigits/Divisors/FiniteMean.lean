import LambertDigits.Thin.CRTCounting
import LambertDigits.Thin.SparseMean

/-! # Finite residue means for the large-divisor moment condition

These finite counting identities support `thm:pisot-large-divisors`.
All averages are finite sums divided by their cardinalities.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Divisors

/-- Equal positive fibers transport every finite real mean exactly. -/
theorem finiteMean_comp_of_constant_fibers
    {A B : Type*} [DecidableEq B]
    (s : Finset A) (v : Finset B) (f : A → B)
    {k : ℕ} (hk : 0 < k)
    (hmap : ∀ x ∈ s, f x ∈ v)
    (hfib : ∀ y ∈ v, (s.filter fun x => f x = y).card = k)
    (F : B → ℝ) :
    LambertDigits.Thin.finiteMean s (fun x => F (f x)) = LambertDigits.Thin.finiteMean v F := by
  have hcard : s.card = k * v.card := by
    calc
      s.card = ∑ y ∈ v, (s.filter fun x => f x = y).card :=
        card_eq_sum_card_fiberwise hmap
      _ = ∑ _y ∈ v, k := sum_congr rfl hfib
      _ = k * v.card := by simp [Nat.mul_comm]
  have hsum : (∑ x ∈ s, F (f x)) = (k : ℝ) * ∑ y ∈ v, F y := by
    rw [← sum_fiberwise_of_maps_to' hmap F]
    calc
      _ = ∑ y ∈ v, (k : ℝ) * F y := by
        apply sum_congr rfl
        intro y hy
        simp only [sum_const, nsmul_eq_mul, hfib y hy]
      _ = _ := (mul_sum _ _ _).symm
  rw [LambertDigits.Thin.finiteMean, LambertDigits.Thin.finiteMean, hsum, hcard, Nat.cast_mul]
  exact mul_div_mul_left _ _ (by positivity : (k : ℝ) ≠ 0)

/-- A divisor of the ambient modulus divides a residue precisely when its
reduction to that divisor is zero. -/
theorem dvd_val_iff_castHom_eq_zero
    {a Q : ℕ} [NeZero Q] (ha : a ∣ Q) (z : ZMod Q) :
    a ∣ z.val ↔ ZMod.castHom ha (ZMod a) z = 0 := by
  rw [← ZMod.natCast_eq_zero_iff z.val a]
  change (z.val : ZMod a) = 0 ↔ (ZMod.cast z : ZMod a) = 0
  rw [ZMod.natCast_val]

/-- Reduction modulo a multiple does not change divisibility by its divisor. -/
theorem dvd_natCast_val_iff
    {a Q : ℕ} [NeZero Q] (ha : a ∣ Q) (n : ℕ) :
    a ∣ (n : ZMod Q).val ↔ a ∣ n := by
  rw [dvd_val_iff_castHom_eq_zero ha, map_natCast, ZMod.natCast_eq_zero_iff]

/-- The image of multiplication by a divisor is the kernel of reduction. -/
theorem exists_mul_eq_iff_castHom_eq_zero
    {M Q : ℕ} [NeZero M] [NeZero Q] (hMQ : M ∣ Q) (z : ZMod Q) :
    (∃ w : ZMod Q, (M : ZMod Q) * w = z) ↔
      ZMod.castHom hMQ (ZMod M) z = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    simp only [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · intro hz
    have hd : M ∣ z.val := (dvd_val_iff_castHom_eq_zero hMQ z).mpr hz
    refine ⟨((z.val / M : ℕ) : ZMod Q), ?_⟩
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]

/-- An affine map onto a residue class has exactly its uniform finite law. -/
theorem finiteMean_affine_residueClass
    {M Q : ℕ} [NeZero M] [NeZero Q] (hMQ : M ∣ Q)
    (r : ZMod M) (C : ZMod Q)
    (hC : ZMod.castHom hMQ (ZMod M) C = r)
    (F : ZMod Q → ℝ) :
    LambertDigits.Thin.finiteMean univ
        (fun w : ZMod Q => F (C + (M : ZMod Q) * w)) =
      LambertDigits.Thin.finiteMean
        (univ.filter fun z : ZMod Q =>
          ZMod.castHom hMQ (ZMod M) z = r) F := by
  let f : ZMod Q →+ ZMod Q := AddMonoidHom.mulLeft (M : ZMod Q)
  let k := (univ.filter fun w : ZMod Q => f w = 0).card
  have hk : 0 < k := by
    apply card_pos.mpr
    exact ⟨0, mem_filter.mpr ⟨mem_univ _, map_zero f⟩⟩
  apply finiteMean_comp_of_constant_fibers univ _
    (fun w : ZMod Q => C + (M : ZMod Q) * w) hk
  · intro w hw
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
      add_zero, hC]
  · intro z hz
    have hzr := (mem_filter.mp hz).2
    have him : z - C ∈ Set.range f := by
      apply (exists_mul_eq_iff_castHom_eq_zero hMQ (z - C)).mpr
      rw [map_sub, hzr, hC, sub_self]
    have hz0 : (0 : ZMod Q) ∈ Set.range f := ⟨0, map_zero f⟩
    have he : (univ.filter fun w : ZMod Q => C + (M : ZMod Q) * w = z) =
        (univ.filter fun w : ZMod Q => f w = z - C) := by
      ext w
      simp only [mem_filter, mem_univ, true_and]
      change C + (M : ZMod Q) * w = z ↔ (M : ZMod Q) * w = z - C
      exact eq_sub_iff_add_eq'.symm
    rw [he]
    exact AddMonoidHom.card_fiber_eq_of_mem_range f him hz0

/-- Positive representatives `1,...,Q` give the full residue-ring sum. -/
theorem sum_zmod_eq_sum_Icc
    (Q : ℕ) [NeZero Q] (F : ZMod Q → ℝ) :
    (∑ z : ZMod Q, F z) = ∑ n ∈ Icc 1 Q, F (n : ZMod Q) := by
  symm
  apply sum_bij (fun (n : ℕ) _ => (n : ZMod Q))
  · intro n hn
    exact mem_univ _
  · intro n hn m hm he
    obtain ⟨hn1, hnQ⟩ := mem_Icc.mp hn
    obtain ⟨hm1, hmQ⟩ := mem_Icc.mp hm
    have he' : ((n - 1 : ℕ) : ZMod Q) = ((m - 1 : ℕ) : ZMod Q) := by
      simpa only [Nat.cast_sub hn1, Nat.cast_sub hm1, Nat.cast_one] using
        congrArg (fun z : ZMod Q => z - 1) he
    have hmod := (ZMod.natCast_eq_natCast_iff' (n - 1) (m - 1) Q).mp he'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · intro z hz
    by_cases hz0 : z = 0
    · refine ⟨Q, mem_Icc.mpr ⟨NeZero.pos Q, le_rfl⟩, ?_⟩
      simp only [ZMod.natCast_self, hz0]
    · refine ⟨z.val, mem_Icc.mpr ⟨?_, z.val_lt.le⟩, ZMod.natCast_zmod_val z⟩
      have hv : z.val ≠ 0 := mt (ZMod.val_eq_zero z).mp hz0
      omega
  · intro n hn
    rfl

/-- The exact positive representative formula for a uniform residue mean. -/
theorem finiteMean_zmod_eq_sum_Icc
    (Q : ℕ) [NeZero Q] (F : ZMod Q → ℝ) :
    LambertDigits.Thin.finiteMean univ F =
      (∑ n ∈ Icc 1 Q, F (n : ZMod Q)) / (Q : ℝ) := by
  rw [LambertDigits.Thin.finiteMean, card_univ, ZMod.card, sum_zmod_eq_sum_Icc]

#print axioms finiteMean_comp_of_constant_fibers
#print axioms dvd_val_iff_castHom_eq_zero
#print axioms dvd_natCast_val_iff
#print axioms exists_mul_eq_iff_castHom_eq_zero
#print axioms finiteMean_affine_residueClass
#print axioms sum_zmod_eq_sum_Icc
#print axioms finiteMean_zmod_eq_sum_Icc

end LambertDigits.Divisors
