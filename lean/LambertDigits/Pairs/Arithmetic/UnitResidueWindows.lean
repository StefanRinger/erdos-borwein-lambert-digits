import LambertDigits.Pairs.Arithmetic.UnitWindows

/-! # Exact reduction of unit marks modulo c^R in the Fourier window -/
noncomputable section
open Finset LambertDigits.Binary
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Galois

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem phaseChar_integer_weight_mod {c : ℕ} (hc : 0 < c)
    (R : ℕ) (e h u : ℤ) (he : -(R : ℤ) ≤ e) :
    LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c : ℝ) ^ e * (u : ℝ))) =
      LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((c : ℝ) ^ e *
        ((u % ((c ^ R : ℕ) : ℤ) : ℤ) : ℝ))) := by
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have he0 : 0 ≤ e + (R : ℤ) := by omega
  let q : ℤ := u / ((c ^ R : ℕ) : ℤ)
  let z : ℤ := h * (c : ℤ) ^ (e + (R : ℤ)).toNat * q
  have hu : (u : ℝ) - ((u % ((c ^ R : ℕ) : ℤ) : ℤ) : ℝ) =
      (c : ℝ) ^ R * (q : ℝ) := by
    have hh := congrArg (fun a : ℤ => (a : ℝ))
      (Int.emod_add_mul_ediv u ((c ^ R : ℕ) : ℤ))
    push_cast at hh
    dsimp [q]
    linarith
  have hp : (c : ℝ) ^ e * (c : ℝ) ^ R =
      (c : ℝ) ^ (e + (R : ℤ)).toNat := by
    calc
      _ = (c : ℝ) ^ (e + (R : ℤ)) := by rw [zpow_add₀ hc0, zpow_natCast]
      _ = (c : ℝ) ^ (((e + (R : ℤ)).toNat : ℕ) : ℤ) :=
        congrArg (fun a : ℤ => (c : ℝ) ^ a) (Int.toNat_of_nonneg he0).symm
      _ = _ := zpow_natCast _ _
  have hz : (h : ℝ) * ((c : ℝ) ^ e * (u : ℝ)) -
      (h : ℝ) * ((c : ℝ) ^ e * ((u % ((c ^ R : ℕ) : ℤ) : ℤ) : ℝ)) =
        (z : ℝ) := by
    calc
      _ = (h : ℝ) * ((c : ℝ) ^ e *
          ((u : ℝ) - ((u % ((c ^ R : ℕ) : ℤ) : ℤ) : ℝ))) := by ring
      _ = _ := by
        rw [hu, ← mul_assoc ((c : ℝ) ^ e), hp]
        dsimp [z]
        push_cast
        ring
  have hs : (h : ℝ) * ((c : ℝ) ^ e * (u : ℝ)) =
      (h : ℝ) * ((c : ℝ) ^ e * ((u % ((c ^ R : ℕ) : ℤ) : ℤ) : ℝ)) + z := by
    linarith
  rw [hs, LambertDigits.Digits.Laws.phaseChar_add_intCast]

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem proxyWindow_fourier_mod {c : ℕ} (hc : 0 < c)
    (s : Finset ℕ) (height : ℕ → ℤ) (U : ℕ → ℤ)
    (R J m : ℕ) (hJR : J ≤ R) (h : ℤ) :
    LambertDigits.Digits.Laws.phaseChar ((h : ℝ) *
      proxyWindowPrefix c s height (fun n => (U n : ℝ)) J m) =
    LambertDigits.Digits.Laws.phaseChar ((h : ℝ) *
      proxyWindowPrefix c s height
        (fun n => ((U n % ((c ^ R : ℕ) : ℤ) : ℤ) : ℝ)) J m) := by
  unfold proxyWindowPrefix
  rw [mul_sum, mul_sum, LambertDigits.Digits.Laws.phaseChar_sum, LambertDigits.Digits.Laws.phaseChar_sum]
  apply prod_congr rfl
  intro n hn
  apply phaseChar_integer_weight_mod hc R ((m : ℤ) - height n) h (U n)
  have hwin := (mem_filter.mp hn).2
  have hcast : (J : ℤ) ≤ R := by exact_mod_cast hJR
  omega

#print axioms phaseChar_integer_weight_mod
#print axioms proxyWindow_fourier_mod
end LambertDigits.NumberFields.Galois
