import LambertDigits.Pairs.Arithmetic.FiniteClassLimits
import LambertDigits.NumberFields.Binary.Law.SourceComparison
import LambertDigits.NumberFields.Binary.Law.ArithmeticInterfaceJointFullSources
import LambertDigits.NumberFields.Binary.Law.UnitWindowScales
import LambertDigits.Binary.ProxyWindowSources

/-! # The original U-residue histogram is the actual Fourier window -/
noncomputable section
open LambertDigits.NumberFields.Galois LambertDigits.Pairs.Arithmetic
open Finset LambertDigits.Binary
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
open PartiallyActiveUWindowTransfer
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- the original conditional pair interface.
-/
def unitResidue (r R n : ℕ) : Fin ((c ^ r) ^ R) :=
  ⟨(d.unitMark n % ((c ^ r) ^ R : ℕ)).toNat, by
    have hm : (0 : ℤ) < ((c ^ r) ^ R : ℕ) := by
      exact_mod_cast PartiallyActiveUField.modulus_pos d r R
    have hnon := Int.emod_nonneg (d.unitMark n) hm.ne'
    have hlt := Int.emod_lt_of_pos (d.unitMark n) hm
    exact_mod_cast (show ((d.unitMark n % ((c ^ r) ^ R : ℕ)).toNat : ℤ) <
      ((c ^ r) ^ R : ℕ) by rw [Int.toNat_of_nonneg hnon]; exact hlt)⟩

/-- the original conditional pair interface.
-/
theorem unitResidue_cast (r R n : ℕ) :
    ((d.unitResidue r R n).val : ℤ) = d.unitMark n % ((c ^ r) ^ R : ℕ) := by
  apply Int.toNat_of_nonneg
  apply Int.emod_nonneg
  exact_mod_cast (PartiallyActiveUField.modulus_pos d r R).ne'

/-- the original conditional pair interface.
-/
theorem unitResidue_eq (r R n : ℕ) (γ : Fin ((c ^ r) ^ R)) :
    d.unitResidue r R n = γ ↔ d.unitMark n % ((c ^ r) ^ R : ℕ) = (γ.val : ℤ) := by
  rw [Fin.ext_iff, ← Int.natCast_inj, d.unitResidue_cast]

/-- the original conditional pair interface.
-/
def unitWindowArgument (r R J m : ℕ) : ℝ :=
  ∑ j ∈ Ioc (-(J : ℤ)) (J : ℤ), ∑ γ : Fin ((c ^ r) ^ R),
    ((γ.val : ℝ) * (c : ℝ) ^ (-j)) *
      (allCount d r R (((r * m : ℕ) : ℤ) + j) γ : ℝ)

/-- the original conditional pair interface.
-/
theorem unitWindowArgument_eq_prefix (r R J m N : ℕ)
    (hN : ∀ j ∈ Ioc (-(J : ℤ)) (J : ℤ), ∀ n : ℕ, 0 < n →
      d.unitMark n ≠ 0 →
      PartiallyActiveField.physicalHeight d r n = ((r * m : ℕ) : ℤ) + j → n ≤ N) :
    d.unitWindowArgument r R J m =
      proxyWindowPrefix c (Ioc 0 N) (PartiallyActiveField.physicalHeight d r)
        (fun n => ((d.unitMark n % ((c ^ r) ^ R : ℕ) : ℤ) : ℝ)) J (r * m) := by
  let S := (Ioc 0 N).filter (fun n => d.unitMark n ≠ 0)
  let key : ℕ → ℤ × Fin ((c ^ r) ^ R) := fun n =>
    (PartiallyActiveField.physicalHeight d r n - ((r * m : ℕ) : ℤ), d.unitResidue r R n)
  let V := Ioc (-(J : ℤ)) (J : ℤ) ×ˢ (univ : Finset (Fin ((c ^ r) ^ R)))
  let W : ℤ × Fin ((c ^ r) ^ R) → ℝ := fun i => (i.2.val : ℝ) * (c : ℝ) ^ (-i.1)
  have hkey (n : ℕ) (j : ℤ) (γ : Fin ((c ^ r) ^ R)) :
      key n = (j, γ) ↔ PartiallyActiveField.physicalHeight d r n =
        ((r * m : ℕ) : ℤ) + j ∧ d.unitMark n % ((c ^ r) ^ R : ℕ) = (γ.val : ℤ) := by
    simp only [key, Prod.mk.injEq, d.unitResidue_eq]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by omega, h₂⟩
  have hc (j : ℤ) (hj : j ∈ Ioc (-(J : ℤ)) (J : ℤ)) (γ : Fin ((c ^ r) ^ R)) :
      allCount d r R (((r * m : ℕ) : ℤ) + j) γ = (S.filter (fun n => key n = (j,γ))).card := by
    rw [← prefixCount_eq_allCount d r R N _ γ (hN j hj)]
    unfold prefixCount
    congr 1
    ext n
    simp only [S, mem_filter, hkey]
    tauto
  have hW (n : ℕ) : W (key n) =
      (c : ℝ) ^ (((r * m : ℕ) : ℤ) - PartiallyActiveField.physicalHeight d r n) *
        ((d.unitMark n % ((c ^ r) ^ R : ℕ) : ℤ) : ℝ) := by
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (d.unitResidue_cast r R n)
    simp only [Int.cast_natCast] at hh
    simp only [W, key, neg_sub]
    rw [hh]
    ring
  calc
    _ = ∑ j ∈ Ioc (-(J : ℤ)) (J : ℤ), ∑ γ : Fin ((c ^ r) ^ R),
        W (j, γ) * ((S.filter (fun n => key n = (j,γ))).card : ℝ) := by
      unfold unitWindowArgument
      apply sum_congr rfl
      intro j hj
      exact sum_congr rfl (fun γ _ => by rw [hc j hj γ])
    _ = ∑ i ∈ V, W i * ((S.filter (fun n => key n = i)).card : ℝ) := by
      simp only [V, sum_product]
    _ = ∑ n ∈ S.filter (fun n => key n ∈ V), W (key n) :=
      sum_weighted_fiber_cards S V key W
    _ = _ := by
      simp only [S, sum_filter, proxyWindowPrefix, sum_filter]
      apply sum_congr rfl
      intro n hn
      rw [hW]
      simp only [V, key, mem_product, mem_Ioc, mem_univ, and_true]
      by_cases hu : d.unitMark n = 0 <;> simp [hu]

/-- the original conditional pair interface.
-/
theorem unitWindowArgument_fourier_eq_prefix (r R J m N : ℕ) (hJR : J ≤ r * R)
    (hN : ∀ j ∈ Ioc (-(J : ℤ)) (J : ℤ), ∀ n : ℕ, 0 < n →
      d.unitMark n ≠ 0 →
      PartiallyActiveField.physicalHeight d r n = ((r * m : ℕ) : ℤ) + j → n ≤ N) (h : ℤ) :
    LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * d.unitWindowArgument r R J m) =
      LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyWindowPrefix c (Ioc 0 N)
        (PartiallyActiveField.physicalHeight d r) (fun n => (d.unitMark n : ℝ)) J (r * m)) := by
  rw [d.unitWindowArgument_eq_prefix r R J m N hN]
  have hh := proxyWindow_fourier_mod (by have := d.two_le_c; omega : 0 < c)
    (Ioc 0 N) (PartiallyActiveField.physicalHeight d r) d.unitMark (r * R) J (r * m) hJR h
  simpa only [pow_mul] using hh.symm

end LambertDigits.NumberFields.Binary.Law.PartiallyActiveData
