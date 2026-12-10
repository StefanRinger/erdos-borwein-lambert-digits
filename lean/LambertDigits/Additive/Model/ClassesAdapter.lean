import LambertDigits.Additive.Model.Arithmetic

/-!
# The class condition also at zero

The positive arithmetic interface is equivalent to additivity on all
coprime natural-number arguments. If one argument is zero, the other
equals one; the value w(0) remains arbitrary.
-/

namespace LambertDigits.Additive.Model

theorem additive.all_coprime {w : ℕ → ℕ} (hw : additive w) :
    ∀ m n : ℕ, m.Coprime n → w (m * n) = w m + w n := by
  intro m n hmn
  by_cases hm : m = 0
  · subst m
    have hn : n = 1 := (Nat.coprime_zero_left n).mp hmn
    subst n
    simp only [Nat.zero_mul, additive.map_one hw, Nat.add_zero]
  by_cases hn : n = 0
  · subst n
    have hm : m = 1 := (Nat.coprime_zero_right m).mp hmn
    subst m
    simp only [Nat.mul_zero, additive.map_one hw, Nat.zero_add]
  exact hw hm hn hmn

theorem additive_iff_all_coprime (w : ℕ → ℕ) :
    additive w ↔ ∀ m n : ℕ, m.Coprime n → w (m * n) = w m + w n := by
  constructor
  · exact additive.all_coprime
  · intro h m n _ _ hmn
    exact h m n hmn

theorem class_iff_all_coprime (w : ℕ → ℕ) :
    Class w ↔
      (∀ m n : ℕ, m.Coprime n → w (m * n) = w m + w n) ∧
        (∀ p : ℕ, p.Prime → w p = 1) := by
  constructor
  · intro hw
    exact ⟨additive.all_coprime hw.additive, hw.prime⟩
  · rintro ⟨ha, hp⟩
    exact ⟨(additive_iff_all_coprime w).mpr ha, hp⟩

#print axioms additive_iff_all_coprime
#print axioms class_iff_all_coprime

end LambertDigits.Additive.Model
