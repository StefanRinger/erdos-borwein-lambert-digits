import LambertDigits.NumberFields.Binary.GroupCharacters

/-! # The kernel of the actual binary parity character

`lem:fields-spectrum`: the kernel acts transitively and every element
outside it has exponent one.  The proof uses the actual fixed-point counts
and Burnside's formula for the restricted subgroup action.
-/
noncomputable section
open Finset LambertDigits.NumberFields.Ideals
open scoped Classical BigOperators
namespace LambertDigits.NumberFields.Examples
open LambertDigits.NumberFields.Binary
variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
variable (d : BinaryActionData G X) (χ : G →* ℂ)
variable (hχ : ∀ σ, χ σ = (d.paritySign σ : ℂ))
include hχ

/-- The actual parity kernel consists exactly of the even exponents. -/
theorem parity_kernel_mem_iff_even (σ : G) : σ ∈ χ.ker ↔ Even (d.exponent σ) := by
  change χ σ = 1 ↔ Even (d.exponent σ)
  rw [hχ σ]
  norm_cast
  exact neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)

/-- Every exponent outside the parity kernel is odd. -/
theorem parity_kernel_notMem_iff_odd (σ : G) : σ ∉ χ.ker ↔ Odd (d.exponent σ) := by
  rw [parity_kernel_mem_iff_even d χ hχ]
  exact Nat.not_even_iff_odd

/-- A nontrivial parity character has equally many kernel and nonkernel elements. -/
theorem parity_kernel_card_complement (hn : ∃ σ, d.paritySign σ ≠ 1) :
    Fintype.card {σ : G // σ ∉ χ.ker} = Fintype.card χ.ker := by
  have hz : (∑ σ : G, d.paritySign σ) = 0 := by
    have hp := d.parityMean_eq_zero_of_character ⟨⟨χ, hχ⟩, hn⟩
    rw [d.parityMean_eq_average] at hp
    exact (mul_eq_zero.mp hp).resolve_left (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))
  have hs := Fintype.sum_subtype_add_sum_subtype (fun σ : G => σ ∈ χ.ker) d.paritySign
  have hpos (σ : χ.ker) : d.paritySign σ = 1 := by
    unfold BinaryActionData.paritySign
    exact ((parity_kernel_mem_iff_even d χ hχ σ).mp σ.property).neg_one_pow
  have hneg (σ : {σ : G // σ ∉ χ.ker}) : d.paritySign σ = -1 := by
    unfold BinaryActionData.paritySign
    exact ((parity_kernel_notMem_iff_odd d χ hχ σ).mp σ.property).neg_one_pow
  simp only [hpos, hneg, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_neg_one, hz] at hs
  exact_mod_cast (by linarith : (Fintype.card {σ : G // σ ∉ χ.ker} : ℝ) =
    (Fintype.card χ.ker : ℝ))

/-- Every nonkernel element fixes at least one root. -/
theorem parity_nonkernel_fixedPointCount_pos {σ : G} (hσ : σ ∉ χ.ker) :
    1 ≤ fixedPointCount G X σ := by
  have ho := (parity_kernel_notMem_iff_odd d χ hχ σ).mp hσ
  have hk : 1 ≤ d.exponent σ := by obtain ⟨k, hk⟩ := ho; omega
  have hp := Nat.pow_le_pow_right (n := 2) (by omega : 0 < 2) hk
  have hb := d.binary σ
  norm_num at hp
  omega

variable [Nonempty X] [MulAction.IsPretransitive G X]

/-- The kernel's fixed-point sum and the nonkernel sum both equal its order. -/
theorem parity_kernel_fixedPoint_sums (hn : ∃ σ, d.paritySign σ ≠ 1) :
    (∑ σ : χ.ker, fixedPointCount G X σ) = Fintype.card χ.ker ∧
    (∑ σ : {σ : G // σ ∉ χ.ker}, fixedPointCount G X σ) = Fintype.card χ.ker := by
  letI : Fintype (MulAction.orbitRel.Quotient χ.ker X) := Fintype.ofFinite _
  have hBurn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group χ.ker X
  change (∑ σ : χ.ker, fixedPointCount G X σ) =
    Fintype.card (MulAction.orbitRel.Quotient χ.ker X) * Fintype.card χ.ker at hBurn
  letI : Nonempty (MulAction.orbitRel.Quotient χ.ker X) :=
    (nonempty_quotient_iff _).mpr inferInstance
  have hb : 1 ≤ Fintype.card (MulAction.orbitRel.Quotient χ.ker X) := Fintype.card_pos
  have hinside : Fintype.card χ.ker ≤ ∑ σ : χ.ker, fixedPointCount G X σ := by
    rw [hBurn]
    exact le_mul_of_one_le_left (Nat.zero_le _) hb
  have houtside : Fintype.card χ.ker ≤
      ∑ σ : {σ : G // σ ∉ χ.ker}, fixedPointCount G X σ := by
    rw [← parity_kernel_card_complement d χ hχ hn]
    calc
      _ = ∑ σ : {σ : G // σ ∉ χ.ker}, (1 : ℕ) := by simp
      _ ≤ _ := sum_le_sum fun σ _ => parity_nonkernel_fixedPointCount_pos d χ hχ σ.property
  have hsum := Fintype.sum_subtype_add_sum_subtype (fun σ : G => σ ∈ χ.ker)
    (fixedPointCount G X)
  rw [BinaryActionData.sum_fixedPointCount (G := G) (X := X)] at hsum
  have hcard := Fintype.sum_subtype_add_sum_subtype (fun σ : G => σ ∈ χ.ker)
    (fun _ => (1 : ℕ))
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at hcard
  rw [parity_kernel_card_complement d χ hχ hn] at hcard
  omega

/-- `lem:fields-spectrum`: the nontrivial parity kernel acts transitively.
-/
theorem parity_kernel_isPretransitive (hn : ∃ σ, d.paritySign σ ≠ 1) :
    MulAction.IsPretransitive χ.ker X := by
  letI : Fintype (MulAction.orbitRel.Quotient χ.ker X) := Fintype.ofFinite _
  have hBurn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group χ.ker X
  change (∑ σ : χ.ker, fixedPointCount G X σ) =
    Fintype.card (MulAction.orbitRel.Quotient χ.ker X) * Fintype.card χ.ker at hBurn
  rw [(parity_kernel_fixedPoint_sums d χ hχ hn).1] at hBurn
  have hk : 0 < Fintype.card χ.ker := Fintype.card_pos
  have ho : Fintype.card (MulAction.orbitRel.Quotient χ.ker X) ≤ 1 := by nlinarith
  exact (MulAction.pretransitive_iff_subsingleton_quotient χ.ker X).mpr
    (Fintype.card_le_one_iff_subsingleton.mp ho)

/-- `lem:fields-spectrum`: every nonkernel exponent equals one.
-/
theorem parity_nonkernel_exponent_eq_one (hn : ∃ σ, d.paritySign σ ≠ 1)
    {σ : G} (hσ : σ ∉ χ.ker) : d.exponent σ = 1 := by
  have he : (∑ σ : {σ : G // σ ∉ χ.ker}, (1 : ℕ)) =
      ∑ σ : {σ : G // σ ∉ χ.ker}, fixedPointCount G X σ := by
    simp only [sum_const, card_univ, smul_eq_mul, mul_one]
    rw [parity_kernel_card_complement d χ hχ hn, (parity_kernel_fixedPoint_sums d χ hχ hn).2]
  have hpoint := (Finset.sum_eq_sum_iff_of_le
    (fun (τ : {σ : G // σ ∉ χ.ker}) _ => parity_nonkernel_fixedPointCount_pos d χ hχ τ.property)).mp he
  have hfix : fixedPointCount G X σ = 1 := (hpoint ⟨σ, hσ⟩ (mem_univ _)).symm
  apply Nat.pow_right_injective (by decide : 1 < 2)
  simpa [hfix] using d.binary σ

omit hχ in
/-- `lem:fields-spectrum`: all three kernel conclusions in case II.
-/
theorem caseII_kernel_structure (h : d.CaseII) :
    ∃ χ : G →* ℂ, (∀ σ, χ σ = (d.paritySign σ : ℂ)) ∧
      MulAction.IsPretransitive χ.ker X ∧
      (∀ σ, σ ∉ χ.ker → d.exponent σ = 1) ∧
      (∀ σ, σ ∈ χ.ker → Even (d.exponent σ)) := by
  obtain ⟨⟨ψ, hψ⟩, hn⟩ := h
  exact ⟨ψ, hψ, parity_kernel_isPretransitive d ψ hψ hn,
    fun _ hσ => parity_nonkernel_exponent_eq_one d ψ hψ hn hσ,
    fun σ hσ => (parity_kernel_mem_iff_even d ψ hψ σ).mp hσ⟩

end LambertDigits.NumberFields.Examples
