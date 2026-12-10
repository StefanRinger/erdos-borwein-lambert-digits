import LambertDigits.MultiValue.Model.Class

/-! # Relabelling empty prime classes

An arithmetic enumeration may include values
which are never attained on its prime class. Replacing such a label by a
fixed allowed value preserves every actual local factor and coefficient.
-/

noncomputable section
open Finset
open scoped Classical

namespace LambertDigits.MultiValue.Model.MultiValueData

variable {r : ℕ} {a : Fin r → ℕ} (d : MultiValueData a)

/-- Replace only labels of empty prime classes by the specified value. -/
def valuesWithoutEmpty (c : ℕ) (b : Fin r) : ℕ :=
  if (d.P b).Nonempty then a b else c

theorem valuesWithoutEmpty_of_nonempty (c : ℕ) (b : Fin r)
    (hb : (d.P b).Nonempty) : d.valuesWithoutEmpty c b = a b := by
  simp only [valuesWithoutEmpty, if_pos hb]

theorem valuesWithoutEmpty_of_empty (c : ℕ) (b : Fin r)
    (hb : ¬ (d.P b).Nonempty) : d.valuesWithoutEmpty c b = c := by
  simp only [valuesWithoutEmpty, if_neg hb]

/-- Relabelling empty classes changes only the harmless growth bound. -/
def replaceEmptyValues {c : ℕ} (hc : 2 ≤ c) :
    MultiValueData (d.valuesWithoutEmpty c) where
  rank_pos := d.rank_pos
  two_le_value := by
    intro b
    unfold valuesWithoutEmpty
    split_ifs
    · exact d.two_le_value b
    · exact hc
  S₀ := d.S₀
  S₀_prime := d.S₀_prime
  P := d.P
  P_prime := d.P_prime
  P_disjoint := d.P_disjoint
  P_pairwise := d.P_pairwise
  G := d.G
  H := d.H
  G_zero := d.G_zero
  G_one_active := by
    intro b p hp
    rw [d.valuesWithoutEmpty_of_nonempty c b ⟨p, hp⟩]
    exact d.G_one_active b p hp
  G_one_inactive := d.G_one_inactive
  H_zero := d.H_zero
  K := max d.K (c : ℝ)
  two_le_K := d.two_le_K.trans (le_max_left _ _)
  value_le_K := by
    intro b
    unfold valuesWithoutEmpty
    split_ifs
    · exact (d.value_le_K b).trans (le_max_left _ _)
    · exact le_max_right _ _
  C := d.C
  one_le_C := d.one_le_C
  G_growth := by
    intro p hp hS v
    exact (d.G_growth p hp hS v).trans
      (pow_le_pow_left₀ (by linarith [d.two_le_K]) (le_max_left _ _) v)
  H_growth := by
    intro p hp v
    exact (d.H_growth p hp v).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [d.two_le_K]) (le_max_left _ _) v)
        (by linarith [d.one_le_C p hp]))
  active_divergence := d.active_divergence

@[simp] theorem replaceEmptyValues_coeff {c : ℕ} (hc : 2 ≤ c) (n : ℕ) :
    (d.replaceEmptyValues hc).coeff n = d.coeff n := rfl

@[simp] theorem replaceEmptyValues_localFactor {c : ℕ} (hc : 2 ≤ c) (p v : ℕ) :
    (d.replaceEmptyValues hc).localFactor p v = d.localFactor p v := rfl

@[simp] theorem replaceEmptyValues_classMass {c : ℕ} (hc : 2 ≤ c)
    (b : Fin r) (x : ℝ) :
    (d.replaceEmptyValues hc).classMass b x = d.classMass b x := rfl

@[simp] theorem replaceEmptyValues_activeMass {c : ℕ} (hc : 2 ≤ c) (x : ℝ) :
    (d.replaceEmptyValues hc).activeMass x = d.activeMass x := rfl

end LambertDigits.MultiValue.Model.MultiValueData
