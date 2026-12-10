import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.SmallTailCode

/-!
# Literal circle words under a small signed tail

A perturbation with absolute value below one word cell changes the full
scaled floor by exactly one of -1, 0, 1. The code is recovered modulo the
word alphabet, including wraparound in either direction. The entropy
transfer records one ternary carry per coordinate and one common bad
event. No sign assumption or digit-boundary exclusion is used.
-/

namespace LambertDigits.Digits.Foundation.Pivot

noncomputable section

/-- The three encoded integer carries are literally -1, 0, 1. -/
def ternaryCarryValue (carry : Fin 3) : ℤ := (carry.val : ℤ)-1

theorem ternaryCarryValue_cases (carry : Fin 3) :
    ternaryCarryValue carry = -1 ∨ ternaryCarryValue carry = 0 ∨
      ternaryCarryValue carry = 1 := by
  have hc := carry.isLt
  unfold ternaryCarryValue
  omega

/-- A strict absolute one-cell perturbation has a genuine signed floor carry. -/
theorem exists_ternary_scaled_carry {M : ℕ} (hM : 0 < M) (x : ℝ)
    {tail : ℝ} (htail : |tail| < 1/(M : ℝ)) :
    ∃ carry : Fin 3,
      ⌊(M : ℝ)*(x+tail)⌋ = ⌊(M : ℝ)*x⌋ + ternaryCarryValue carry := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hsmall : |(M : ℝ)*tail| < 1 := by
    rw [abs_mul,abs_of_pos hMR]
    simpa only [mul_comm] using (lt_div_iff₀ hMR).mp htail
  have hlo : ⌊(M : ℝ)*x⌋-1 ≤ ⌊(M : ℝ)*(x+tail)⌋ := by
    apply Int.le_floor.mpr
    push_cast
    nlinarith [Int.floor_le ((M : ℝ)*x),(abs_lt.mp hsmall).1]
  have hhi : ⌊(M : ℝ)*(x+tail)⌋ < ⌊(M : ℝ)*x⌋+2 := by
    apply Int.floor_lt.mpr
    push_cast
    nlinarith [Int.lt_floor_add_one ((M : ℝ)*x),(abs_lt.mp hsmall).2]
  let e : ℤ := ⌊(M : ℝ)*(x+tail)⌋-⌊(M : ℝ)*x⌋+1
  have he0 : 0 ≤ e := by dsimp [e]; omega
  have he3 : e.toNat < 3 := by dsimp [e]; omega
  refine ⟨⟨e.toNat,he3⟩,?_⟩
  change ⌊(M : ℝ)*(x+tail)⌋ = ⌊(M : ℝ)*x⌋+((e.toNat : ℤ)-1)
  rw [Int.toNat_of_nonneg he0]
  dsimp [e]
  ring

/-- The exact circle-code congruence for a signed tail. -/
theorem circleCode_add_signed_small_modEq {M : ℕ} (hM : 0 < M) (x : ℝ)
    {tail : ℝ} (htail : |tail| < 1/(M : ℝ)) :
    ∃ carry : Fin 3, Int.ModEq (M : ℤ)
      (circleCode M (x+tail) : ℤ) ((circleCode M x : ℤ)+ternaryCarryValue carry) := by
  obtain ⟨carry,hcarry⟩ := exists_ternary_scaled_carry hM x htail
  refine ⟨carry,?_⟩
  unfold Int.ModEq
  rw [circleCode_eq_scaled_floor_mod hM (x+tail),Int.emod_emod,
    hcarry,circleCode_eq_scaled_floor_mod hM x]
  exact (Int.emod_add_emod _ _ _).symm

/-- Subtracting the integer carry modulo M recovers the truncated word. -/
def subtractSignedCircleCarry (M : ℕ) (hM : 0 < M) (c : Fin M)
    (carry : Fin 3) : Fin M :=
  canonicalHeadResidue M hM ((c.val : ℤ)-ternaryCarryValue carry)

theorem circleCodeFin_recover_signed_small_tail {M : ℕ} (hM : 0 < M) (x : ℝ)
    {tail : ℝ} (htail : |tail| < 1/(M : ℝ)) :
    ∃ carry : Fin 3,
      subtractSignedCircleCarry M hM (circleCodeFin M hM (x+tail)) carry =
        circleCodeFin M hM x := by
  obtain ⟨carry,hcarry⟩ := circleCode_add_signed_small_modEq hM x htail
  refine ⟨carry,?_⟩
  have hsub := hcarry.sub_right (ternaryCarryValue carry)
  simp only [add_sub_cancel_right] at hsub
  have hmod : ((circleCode M (x+tail) : ℤ)-ternaryCarryValue carry) % (M : ℤ) =
      (circleCode M x : ℤ) := by
    rw [hsub.eq,Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (by exact_mod_cast circleCode_lt hM x)]
  apply Fin.ext
  change (((circleCode M (x+tail) : ℤ)-ternaryCarryValue carry) % (M : ℤ)).toNat =
    circleCode M x
  rw [hmod,Int.toNat_natCast]

end
end LambertDigits.Digits.Foundation.Pivot

namespace LambertDigits.Digits.Foundation.EntropyTransfer.Sample

open Finset Real LambertDigits.Digits.Foundation.Pivot
open scoped Classical
noncomputable section

/-- Actual finite entropy transfer with one ternary carry per coordinate
and one common exceptional event, for either sign of the real tail. -/
theorem H_circleWords_le_true_plus_signed_small_tail {ι : Type*} (S : EntropyTransfer.Sample ι)
    {M m : ℕ} (hM : 0 < M) (x tail : ι → Fin m → ℝ)
    (E : ι → Prop) [DecidablePred E]
    (htail : ∀ i ∈ S.s, ¬E i → ∀ d, |tail i d| < 1/(M : ℝ)) :
    S.H (fun i d => circleCodeFin M hM (x i d)) ≤
      S.H (fun i d => circleCodeFin M hM (x i d+tail i d))+
      (m : ℝ)*log 3+log 2+
      (∑ i ∈ S.s with E i, S.w i)*((m : ℝ)*log M) := by
  letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let C : ι → Fin m → Fin 3 := fun i d =>
    if h : |tail i d| < 1/(M : ℝ) then
      Classical.choose (circleCodeFin_recover_signed_small_tail hM (x i d) h)
    else ⟨1,by decide⟩
  let decode : (Fin m → Fin M) → (Fin m → Fin 3) → Fin m → Fin M :=
    fun y c d => subtractSignedCircleCarry M hM (y d) (c d)
  have hgood : ∀ i ∈ S.s, ¬E i →
      decode (fun d => circleCodeFin M hM (x i d+tail i d)) (C i) =
        (fun d => circleCodeFin M hM (x i d)) := by
    intro i hi hE
    funext d
    dsimp [decode,C]
    rw [dif_pos (htail i hi hE d)]
    exact Classical.choose_spec (circleCodeFin_recover_signed_small_tail hM (x i d)
      (htail i hi hE d))
  have h := S.H_le_log_record_off_exception
    (fun i d => circleCodeFin M hM (x i d))
    (fun i d => circleCodeFin M hM (x i d+tail i d)) C decode E hgood
  simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_pow] using h

end
end LambertDigits.Digits.Foundation.EntropyTransfer.Sample
