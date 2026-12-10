import LambertDigits.Foundations.Canonical.Foundations_Entropy.Preparation.Averages.Entropy.Codes

/-! # Adding real observables costs at most one carry bit

The word-code reconstruction used in Proposition is particularly simple:
the two input word codes and one binary carry determine the output word code.
This gives the paper's entropy comparison with a sharper absolute constant.
-/

open Finset Real

namespace LambertDigits.Averages

/-- The carry when adding two real numbers before taking their integer floors. -/
noncomputable def floorAddCarry (x y : ℝ) : ℤ := ⌊x + y⌋ - ⌊x⌋ - ⌊y⌋

/-- The addition carry is always zero or one.
-/
theorem floorAddCarry_mem (x y : ℝ) : floorAddCarry x y ∈ ({0, 1} : Finset ℤ) := by
  have hlo := Int.le_floor_add x y
  have hhi := Int.le_floor_add_floor x y
  simp only [floorAddCarry, mem_insert, mem_singleton]
  omega

/-- Two input grid digits and the binary floor carry determine the sum digit. -/
theorem digit_add_eq_carry {s : ℕ} (hs : 0 < s) (x y : ℝ) :
    (digit s (x + y) : ℤ) = ((digit s x : ℤ) + (digit s y : ℤ) +
      floorAddCarry ((s : ℝ) * x) ((s : ℝ) * y)) % (s : ℤ) := by
  rw [digit_intCast_eq_emod hs, digit_intCast_eq_emod hs, digit_intCast_eq_emod hs]
  rw [mul_add]
  calc ⌊(s : ℝ) * x + (s : ℝ) * y⌋ % (s : ℤ) =
      (⌊(s : ℝ) * x⌋ + ⌊(s : ℝ) * y⌋ +
        floorAddCarry ((s : ℝ) * x) ((s : ℝ) * y)) % (s : ℤ) := by
          congr 1
          unfold floorAddCarry
          ring
    _ = ((⌊(s : ℝ) * x⌋ % (s : ℤ) + ⌊(s : ℝ) * y⌋ % (s : ℤ)) % (s : ℤ) +
        floorAddCarry ((s : ℝ) * x) ((s : ℝ) * y)) % (s : ℤ) := by
          rw [← Int.add_emod, Int.emod_add_emod]
    _ = _ := Int.emod_add_emod _ _ _

namespace Sample

variable {ι : Type*} (S : Sample ι)

/-- The carry observable has entropy at most one bit.
-/
theorem H_floorAddCarry_le_one (X Y : ι → ℝ) :
    S.H (fun i => floorAddCarry (X i) (Y i)) ≤ 1 := by
  have h := S.H_le_logb_card (fun i => floorAddCarry (X i) (Y i))
    ({0, 1} : Finset ℤ) (fun i _ => floorAddCarry_mem (X i) (Y i))
  simpa using h

/-- Adding grid-coded real observables costs at most one bit beyond their two
entropies.
-/
theorem H_digit_add_le {s : ℕ} (hs : 0 < s) (X Y : ι → ℝ) :
    S.H (fun i => digit s (X i + Y i)) ≤
      S.H (fun i => digit s (X i)) + S.H (fun i => digit s (Y i)) + 1 := by
  have hdet := S.H_le_add_of_determined (fun i => digit s (X i + Y i))
    (fun i => (digit s (X i), digit s (Y i)))
    (fun i => floorAddCarry ((s : ℝ) * X i) ((s : ℝ) * Y i)) (by
      intro i _ j _ hpair hcarry
      apply Int.ofNat_inj.mp
      rw [digit_add_eq_carry hs, digit_add_eq_carry hs,
        (Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2, hcarry])
  exact hdet.trans (add_le_add (S.H_prod_le _ _) (S.H_floorAddCarry_le_one _ _))

/-- Adding two real observables costs at most one carry bit for a word of any
length. This is the reconstruction inequality needed in Proposition.
-/
theorem H_wordCode_add_le {B : ℕ} (hB : 0 < B) (R : ℕ) (X Y : ι → ℝ) :
    S.H (fun i => wordCode B R (X i + Y i)) ≤
      S.H (fun i => wordCode B R (X i)) + S.H (fun i => wordCode B R (Y i)) + 1 := by
  simpa only [wordCode, digit, Nat.cast_pow] using
    S.H_digit_add_le (pow_pos hB R) X Y

end Sample

end LambertDigits.Averages
