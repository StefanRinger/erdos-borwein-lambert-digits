import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceJointFullSources

/-! # The original height and subcell counts, identified with physical coordinates -/
noncomputable section
open scoped Classical
namespace LambertDigits.Pairs.Arithmetic
open LambertDigits.NumberFields.Galois

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The literal original N_{j+1,rho,gamma}(m): every positive source with
nonzero original unit mark, its integer height, subcell and unit class. -/
def paperCellCount {c t : ℕ} (d : PartiallyActiveData c t) (r R m j : ℕ)
    (ρ : Fin r) (γ : Fin ((c^r)^R)) : ℕ :=
  Nat.card {n : ℕ // 0 < n ∧ d.unitMark n ≠ 0 ∧
    d.height r n = ((m+j+1 : ℕ) : ℤ) ∧ d.subcell r n = ρ.val ∧
    d.unitMark n % ((c^r)^R : ℕ) = (γ.val : ℤ)}

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The original integer height together with its subcell is exactly one
physical height; no natural truncated subtraction occurs. -/
theorem heightSubcellIffPhysical {c t : ℕ} (d : PartiallyActiveData c t)
    (r n v : ℕ) (hr : 0 < r) (ρ : Fin r) :
    (d.height r n = (v : ℤ) ∧ d.subcell r n = ρ.val) ↔
      PartiallyActiveField.physicalHeight d r n = (r : ℤ)*v - ρ.val := by
  have hdiv : d.exponent n % r + r * (d.exponent n / r) = d.exponent n :=
    Nat.mod_add_div _ _
  have hmod : d.exponent n % r < r := Nat.mod_lt _ hr
  have hρ := ρ.isLt
  have hdivZ : ((d.exponent n % r : ℕ) : ℤ) +
      (r : ℤ) * ((d.exponent n / r : ℕ) : ℤ) = d.exponent n := by exact_mod_cast hdiv
  have hmodZ : ((d.exponent n % r : ℕ) : ℤ) < r := by exact_mod_cast hmod
  have hρZ : (ρ.val : ℤ) < r := by exact_mod_cast hρ
  have hrZ : (0 : ℤ) < r := by exact_mod_cast hr
  unfold PartiallyActiveData.height PartiallyActiveData.subcell PartiallyActiveField.physicalHeight
  constructor
  · rintro ⟨hh, hρ⟩
    have hρ' : ((d.exponent n % r : ℕ) : ℤ) = ρ.val := by exact_mod_cast hρ
    nlinarith
  · intro hp
    let k : ℤ := (n : ℤ) - ((d.exponent n / r : ℕ) : ℤ) - (v : ℤ)
    have heq : (r : ℤ) * k =
        ((d.exponent n % r : ℕ) : ℤ) - ρ.val := by
      dsimp only [k]
      nlinarith
    have hk : k = 0 := by
      by_contra hne
      have hc : k ≤ -1 ∨ 1 ≤ k := by omega
      rcases hc with hneg | hpos
      · have hm := mul_le_mul_of_nonneg_left hneg hrZ.le
        have hn := Int.natCast_nonneg (d.exponent n % r)
        nlinarith
      · have hm := mul_le_mul_of_nonneg_left hpos hrZ.le
        have hn := Int.natCast_nonneg ρ.val
        nlinarith
    have hh : (n : ℤ) - ((d.exponent n / r : ℕ) : ℤ) = v := by
      dsimp only [k] at hk
      omega
    have hrem : ((d.exponent n % r : ℕ) : ℤ) = ρ.val := by
      rw [hk, mul_zero] at heq
      omega
    exact ⟨hh, by exact_mod_cast hrem⟩

/-- Paper: prop:arith-interface (Proposition 3.3(ii)).
The full physical-source count is exactly the original N_{j+1,rho,gamma}.
This is a pointwise equality, before any limit or distribution argument. -/
theorem paperCellCount_eq_physical {c t : ℕ} (d : PartiallyActiveData c t)
    (r R m j : ℕ) (hr : 0 < r) (ρ : Fin r) (γ : Fin ((c^r)^R)) :
    paperCellCount d r R m j ρ γ =
      PartiallyActiveUWindowTransfer.allCount d r R
        ((r : ℤ) * ((m+j+1 : ℕ) : ℤ) - ρ.val) γ := by
  unfold paperCellCount PartiallyActiveUWindowTransfer.allCount
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro n
  have he := heightSubcellIffPhysical d r n (m+j+1) hr ρ
  constructor
  · rintro ⟨hn, hU, hh, hρ, hγ⟩
    exact ⟨hn, hU, he.mp ⟨hh, hρ⟩, hγ⟩
  · rintro ⟨hn, hU, hp, hγ⟩
    obtain ⟨hh, hρ⟩ := he.mpr hp
    exact ⟨hn, hU, hh, hρ, hγ⟩

end LambertDigits.Pairs.Arithmetic
