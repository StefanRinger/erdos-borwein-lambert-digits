import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.ExactHead
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.EntropyCarryTransfer
import Mathlib.Data.Int.ModEq

/-!
# Literal word codes under a small nonnegative tail

For a real perturbation in [0,1/M), the integer floor at scale M increases
by zero or one. Reducing modulo M proves the exact circle-word carry
relation, including wraparound at zero. This is stronger than declaring
word codes equal away from a boundary, which would be false here.
-/

namespace LambertDigits.Digits.Foundation.Pivot

noncomputable section

/-- Clearing the integer part before taking a floor gives the exact full
scaled floor and its circle code. -/
theorem scaled_floor_eq_circleCode_add (M : ℕ) (x : ℝ) :
    ⌊(M : ℝ)*x⌋ = (circleCode M x : ℤ) + (M : ℤ)*⌊x⌋ := by
  have hnonneg : 0 ≤ (M : ℝ)*Int.fract x :=
    mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg x)
  have heq : (M : ℝ)*x = (M : ℝ)*Int.fract x +
      (((M : ℤ)*⌊x⌋ : ℤ) : ℝ) := by
    unfold Int.fract
    push_cast
    ring
  rw [heq, Int.floor_add_intCast, ← Int.natCast_floor_eq_floor hnonneg]
  rfl

/-- The canonical code is exactly the residue of the full scaled floor. -/
theorem circleCode_eq_scaled_floor_mod {M : ℕ} (hM : 0 < M) (x : ℝ) :
    (circleCode M x : ℤ) = ⌊(M : ℝ)*x⌋ % (M : ℤ) := by
  rw [scaled_floor_eq_circleCode_add, Int.add_mul_emod_self_left]
  exact (Int.emod_eq_of_lt (Int.natCast_nonneg _)
    (by exact_mod_cast circleCode_lt hM x)).symm

/-- A strict one-cell perturbation has a literal binary floor carry. -/
theorem exists_binary_scaled_carry {M : ℕ} (hM : 0 < M) (x : ℝ)
    {tail : ℝ} (htail0 : 0 ≤ tail) (htail1 : tail < 1/(M : ℝ)) :
    ∃ carry : Fin 2,
      ⌊(M : ℝ)*(x+tail)⌋ = ⌊(M : ℝ)*x⌋ + (carry.val : ℤ) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hsmall : (M : ℝ)*tail < 1 := by
    have h := (lt_div_iff₀ hMR).mp htail1
    simpa only [mul_comm] using h
  have hlo : ⌊(M : ℝ)*x⌋ ≤ ⌊(M : ℝ)*(x+tail)⌋ :=
    Int.floor_mono (by nlinarith)
  have hhi : ⌊(M : ℝ)*(x+tail)⌋ < ⌊(M : ℝ)*x⌋ + 2 := by
    apply Int.floor_lt.mpr
    push_cast
    nlinarith [Int.lt_floor_add_one ((M : ℝ)*x)]
  let e : ℤ := ⌊(M : ℝ)*(x+tail)⌋ - ⌊(M : ℝ)*x⌋
  have he0 : 0 ≤ e := by dsimp [e]; omega
  have he2 : e.toNat < 2 := by dsimp [e]; omega
  refine ⟨⟨e.toNat, he2⟩, ?_⟩
  change ⌊(M : ℝ)*(x+tail)⌋ = ⌊(M : ℝ)*x⌋ + (e.toNat : ℤ)
  rw [Int.toNat_of_nonneg he0]
  dsimp [e]
  ring

/-- The true circle code has one of the two possible carries, modulo M. -/
theorem circleCode_add_small_modEq {M : ℕ} (hM : 0 < M) (x : ℝ)
    {tail : ℝ} (htail0 : 0 ≤ tail) (htail1 : tail < 1/(M : ℝ)) :
    ∃ carry : Fin 2, Int.ModEq (M : ℤ)
      (circleCode M (x+tail) : ℤ) ((circleCode M x : ℤ) + carry.val) := by
  obtain ⟨carry, hcarry⟩ := exists_binary_scaled_carry hM x htail0 htail1
  refine ⟨carry, ?_⟩
  unfold Int.ModEq
  rw [circleCode_eq_scaled_floor_mod hM (x+tail), Int.emod_emod,
    hcarry, circleCode_eq_scaled_floor_mod hM x]
  exact (Int.emod_add_emod _ _ _).symm

/-- The finite value of the actual circle code. -/
def circleCodeFin (M : ℕ) (hM : 0 < M) (x : ℝ) : Fin M :=
  ⟨circleCode M x, circleCode_lt hM x⟩

/-- Decode the truncated word from the true word and its one-bit carry. -/
def subtractCircleCarry (M : ℕ) (hM : 0 < M) (c : Fin M) (carry : Fin 2) : Fin M :=
  canonicalHeadResidue M hM ((c.val : ℤ) - carry.val)

/-- A tail smaller than a word cell needs no boundary exclusion: its carry
is recorded and the original word is recovered exactly. -/
theorem circleCodeFin_recover_small_tail {M : ℕ} (hM : 0 < M) (x : ℝ)
    {tail : ℝ} (htail0 : 0 ≤ tail) (htail1 : tail < 1/(M : ℝ)) :
    ∃ carry : Fin 2, subtractCircleCarry M hM (circleCodeFin M hM (x+tail)) carry =
      circleCodeFin M hM x := by
  obtain ⟨carry, hcarry⟩ := circleCode_add_small_modEq hM x htail0 htail1
  refine ⟨carry, ?_⟩
  have hsub := hcarry.sub_right (carry.val : ℤ)
  simp only [add_sub_cancel_right] at hsub
  have hmod : ((circleCode M (x+tail) : ℤ) - carry.val) % (M : ℤ) =
      (circleCode M x : ℤ) := by
    rw [hsub.eq, Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (by exact_mod_cast circleCode_lt hM x)]
  apply Fin.ext
  change (((circleCode M (x+tail) : ℤ) - carry.val) % (M : ℤ)).toNat = circleCode M x
  rw [hmod, Int.toNat_natCast]

end
end LambertDigits.Digits.Foundation.Pivot

namespace LambertDigits.Digits.Foundation.EntropyTransfer.Sample

open Finset Real LambertDigits.Digits.Foundation.Pivot
open scoped Classical
noncomputable section

/-- The actual vector of truncated circle words is recovered from the true
vector by one binary carry per coordinate on the common good event. -/
theorem H_circleWords_le_true_plus_small_tail {ι : Type*} (S : EntropyTransfer.Sample ι)
    {M m : ℕ} (hM : 0 < M) (x tail : ι → Fin m → ℝ)
    (E : ι → Prop) [DecidablePred E]
    (htail : ∀ i ∈ S.s, ¬ E i → ∀ d, 0 ≤ tail i d ∧ tail i d < 1/(M : ℝ)) :
    S.H (fun i d => circleCodeFin M hM (x i d)) ≤
      S.H (fun i d => circleCodeFin M hM (x i d + tail i d)) +
      (m : ℝ)*log 2 + log 2 +
      (∑ i ∈ S.s with E i, S.w i) * ((m : ℝ)*log M) := by
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let C : ι → Fin m → Fin 2 := fun i d =>
    if h : 0 ≤ tail i d ∧ tail i d < 1/(M : ℝ) then
      Classical.choose (circleCodeFin_recover_small_tail hM (x i d) h.1 h.2)
    else ⟨0, by decide⟩
  let decode : (Fin m → Fin M) → (Fin m → Fin 2) → Fin m → Fin M :=
    fun y c d => subtractCircleCarry M hM (y d) (c d)
  have hgood : ∀ i ∈ S.s, ¬ E i →
      decode (fun d => circleCodeFin M hM (x i d+tail i d)) (C i) =
        (fun d => circleCodeFin M hM (x i d)) := by
    intro i hi hE
    funext d
    dsimp [decode, C]
    rw [dif_pos (htail i hi hE d)]
    exact Classical.choose_spec
      (circleCodeFin_recover_small_tail hM (x i d)
        (htail i hi hE d).1 (htail i hi hE d).2)
  have h := S.H_le_binary_carries_off_exception
    (fun i d => circleCodeFin M hM (x i d))
    (fun i d => circleCodeFin M hM (x i d+tail i d)) C decode E hgood
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] using h

end
end LambertDigits.Digits.Foundation.EntropyTransfer.Sample
