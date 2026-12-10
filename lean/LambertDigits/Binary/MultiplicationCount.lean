import LambertDigits.Binary.MultiplicationDecoder
import LambertDigits.Binary.ProxyWindowSources

/-!
# Exact source-count transport under N = r*n

Every accepted auxiliary label fixes the original finite label and the
bounded omega correction. Its binary height fibre is therefore in exact
bijection with the corresponding rational-slope source fibre. This module
contains finite cardinal identities only; it assumes no hitting limit.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary.MultiplicationMarks
open FiniteEncoding

/-- The height and subcell together are exactly one binary height at the
multiplied source. The strict subcell bounds make the reverse implication
unique, even when the height itself is negative. -/
theorem proxyHeight_mul_source_iff {r t n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (m : ℕ) (j : ℤ) (ρ : Fin r) :
    (proxyHeight r t n = (m : ℤ) + j ∧ proxySubcell r t n = ρ.val) ↔
      proxyHeight 1 t (r * n) = (r * m : ℕ) +
        ((r : ℤ) * j - ρ.val - (t : ℤ) * omegaCorrection r n) := by
  have hraw := raw_proxyHeight_mul_source hr.ne' hn.ne' t
  have hsub : (proxySubcell r t n : ℤ) < (r : ℤ) := by
    exact_mod_cast proxySubcell_lt hr t n
  have hρ : (ρ.val : ℤ) < (r : ℤ) := by exact_mod_cast ρ.isLt
  have hrZ : (0 : ℤ) < r := by exact_mod_cast hr
  have hs0 : (0 : ℤ) ≤ proxySubcell r t n := Int.natCast_nonneg _
  have hρ0 : (0 : ℤ) ≤ ρ.val := Int.natCast_nonneg _
  push_cast
  constructor
  · rintro ⟨hh, hs⟩
    rw [hh, hs] at hraw
    nlinarith
  · intro hh
    have he : (r : ℤ) * (proxyHeight r t n - ((m : ℤ) + j)) =
        (proxySubcell r t n : ℤ) - ρ.val := by nlinarith
    have hheight : proxyHeight r t n = (m : ℤ) + j := by
      rcases lt_trichotomy (proxyHeight r t n) ((m : ℤ) + j) with h | h | h
      · have hle : proxyHeight r t n ≤ (m : ℤ) + j - 1 := by omega
        nlinarith
      · exact h
      · have hle : (m : ℤ) + j + 1 ≤ proxyHeight r t n := by omega
        nlinarith
    refine ⟨hheight, ?_⟩
    rw [hheight] at he
    have : (proxySubcell r t n : ℤ) = ρ.val := by nlinarith
    exact_mod_cast this

def originalCell (sites S₀ : Finset ℕ) (k r t : ℕ) (ht : 0 < t)
    (m : ℕ) (j : ℤ) (ρ : Fin r)
    (γ : FiniteValuationConfig sites S₀ k × Fin (phasePeriod r t)) (n : ℕ) : Prop :=
  0 < n ∧ proxyHeight r t n = (m : ℤ) + j ∧ proxySubcell r t n = ρ.val ∧
    (restoredSourceLabel sites S₀ k r t ht n).1 = γ

theorem originalCell_finite (sites S₀ : Finset ℕ) (k r t : ℕ) (ht : 0 < t)
    (m : ℕ) (j : ℤ) (ρ : Fin r)
    (γ : FiniteValuationConfig sites S₀ k × Fin (phasePeriod r t)) :
    Set.Finite {n : ℕ | originalCell sites S₀ k r t ht m j ρ γ n} :=
  (finite_proxyHeight_fiber r t ((m : ℤ) + j)).subset
    (fun _ hn => ⟨hn.1, hn.2.1⟩)

theorem originalCell_eq_finiteProxyCount {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (sites : Finset ℕ) (k : ℕ) (ht : 0 < t)
    (m : ℕ) (j : ℤ) (ρ : Fin r) (γ : FiniteProxyLabel d sites k (phasePeriod r t)) :
    Nat.card {n : ℕ // originalCell sites d.S₀ k r t ht m j ρ γ n} =
      finiteProxyCount d sites k m j ρ γ := by
  rcases γ with ⟨γ, ξ⟩
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro n
  simp only [originalCell, restoredSourceLabel, finiteProxyLabelHolds,
    Prod.mk.injEq, Fin.ext_iff]

theorem restored_eq_of_decoder
    {sites S₀ T : Finset ℕ} {r t n k K : ℕ}
    (hr : r ≠ 0) (ht : 0 < t) (hn : 0 < n)
    (hsub : sites ⊆ T) (hrsub : r.factorization.support ⊆ T)
    (hK : k + exponentBudget r ≤ K)
    (β : AuxiliaryLabel T K t) (v : RestoredLabel sites S₀ k r t)
    (hβ : auxiliarySourceLabel T K t ht (r * n) = β)
    (hdec : multipliedClassDecoder sites S₀ T k K r t ht β = some v) :
    restoredSourceLabel sites S₀ k r t ht n = v := by
  have ha := multipliedClassDecoder_actual (S₀ := S₀) hr ht hn hsub hrsub hK
  rw [hβ, hdec] at ha
  exact (Option.some.inj ha).symm

/-- A whole accepted auxiliary fibre consists of multiplied original
sources and preserves the complete marked cell, not just the height. -/
theorem originalCell_class_card_eq_binary
    {sites S₀ T : Finset ℕ} {r t k K : ℕ}
    (hr : 0 < r) (ht : 0 < t)
    (hsub : sites ⊆ T) (hrsub : r.factorization.support ⊆ T)
    (hK : k + exponentBudget r ≤ K)
    (m : ℕ) (j : ℤ) (ρ : Fin r)
    (γ : FiniteValuationConfig sites S₀ k × Fin (phasePeriod r t))
    (κ : Fin (LambertDigits.Digits.Laws.omega r + 1)) (β : AuxiliaryLabel T K t)
    (hdec : multipliedClassDecoder sites S₀ T k K r t ht β = some (γ, κ)) :
    Nat.card {n : ℕ // originalCell sites S₀ k r t ht m j ρ γ n ∧
      auxiliarySourceLabel T K t ht (r * n) = β} =
    Nat.card {N : ℕ // 0 < N ∧ auxiliarySourceLabel T K t ht N = β ∧
      proxyHeight 1 t N = (r * m : ℕ) + ((r : ℤ) * j - ρ.val - (t : ℤ) * κ.val)} := by
  let f : {n : ℕ // originalCell sites S₀ k r t ht m j ρ γ n ∧
      auxiliarySourceLabel T K t ht (r * n) = β} →
      {N : ℕ // 0 < N ∧ auxiliarySourceLabel T K t ht N = β ∧
        proxyHeight 1 t N = (r * m : ℕ) + ((r : ℤ) * j - ρ.val - (t : ℤ) * κ.val)} :=
    fun n => ⟨r * n.val, by
      have hn := n.property.1
      have hd := restored_eq_of_decoder hr.ne' ht hn.1 hsub hrsub hK β (γ, κ)
        n.property.2 hdec
      have hk : omegaCorrection r n.val = κ.val :=
        congrArg (fun v : RestoredLabel sites S₀ k r t => v.2.val) hd
      refine ⟨Nat.mul_pos hr hn.1, n.property.2, ?_⟩
      simpa only [hk] using (proxyHeight_mul_source_iff hr hn.1 m j ρ).mp
        ⟨hn.2.1, hn.2.2.1⟩⟩
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro n n' he
    apply Subtype.ext
    exact Nat.eq_of_mul_eq_mul_left hr (congrArg Subtype.val he)
  · intro N
    have hd : multipliedClassDecoder sites S₀ T k K r t ht
        (auxiliarySourceLabel T K t ht N.val) = some (γ, κ) := by
      rw [N.property.2.1]
      exact hdec
    obtain ⟨n, hn, hN, hv⟩ :=
      (multipliedClassDecoder_source_iff hr.ne' ht N.property.1 hsub hrsub hK (γ, κ)).mp hd
    have hk : omegaCorrection r n = κ.val :=
      (congrArg (fun v : RestoredLabel sites S₀ k r t => v.2.val) hv).symm
    have hh : proxyHeight 1 t (r * n) = (r * m : ℕ) +
        ((r : ℤ) * j - ρ.val - (t : ℤ) * omegaCorrection r n) := by
      rw [hk, ← hN]
      exact N.property.2.2
    have hcell := (proxyHeight_mul_source_iff hr hn m j ρ).mpr hh
    refine ⟨⟨n, ⟨hn, hcell.1, hcell.2, (congrArg Prod.fst hv).symm⟩, ?_⟩, ?_⟩
    · rw [← hN]
      exact N.property.2.1
    · apply Subtype.ext
      exact hN.symm

/-- Exact finite partition by auxiliary labels; its proof uses complete
source fibres and therefore introduces no truncation boundary. -/
theorem originalCell_card_sum_classes
    (sites S₀ T : Finset ℕ) (k K r t : ℕ) (ht : 0 < t)
    (m : ℕ) (j : ℤ) (ρ : Fin r)
    (γ : FiniteValuationConfig sites S₀ k × Fin (phasePeriod r t)) :
    Nat.card {n : ℕ // originalCell sites S₀ k r t ht m j ρ γ n} =
      ∑ β : AuxiliaryLabel T K t,
        Nat.card {n : ℕ // originalCell sites S₀ k r t ht m j ρ γ n ∧
          auxiliarySourceLabel T K t ht (r * n) = β} := by
  let A := {n : ℕ // originalCell sites S₀ k r t ht m j ρ γ n}
  let f : A → AuxiliaryLabel T K t := fun n => auxiliarySourceLabel T K t ht (r * n.val)
  letI : Finite A := (originalCell_finite sites S₀ k r t ht m j ρ γ).to_subtype
  have hf : Nat.card A = ∑ β : AuxiliaryLabel T K t, Nat.card {n : A // f n = β} := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv f).symm
  rw [hf]
  apply sum_congr rfl
  intro β _
  apply Nat.card_congr
  exact
    { toFun := fun n => ⟨n.val.val, n.val.property, n.property⟩
      invFun := fun n => ⟨⟨n.val, n.property.1⟩, n.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem originalCell_class_empty_of_decoder
    {sites S₀ T : Finset ℕ} {r t k K : ℕ}
    (hr : r ≠ 0) (ht : 0 < t)
    (hsub : sites ⊆ T) (hrsub : r.factorization.support ⊆ T)
    (hK : k + exponentBudget r ≤ K)
    (m : ℕ) (j : ℤ) (ρ : Fin r)
    (γ : FiniteValuationConfig sites S₀ k × Fin (phasePeriod r t))
    (β : AuxiliaryLabel T K t)
    (hdec : ∀ κ : Fin (LambertDigits.Digits.Laws.omega r + 1),
      multipliedClassDecoder sites S₀ T k K r t ht β ≠ some (γ, κ)) :
    Nat.card {n : ℕ // originalCell sites S₀ k r t ht m j ρ γ n ∧
      auxiliarySourceLabel T K t ht (r * n) = β} = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨fun n => ?_⟩
  have ha := multipliedClassDecoder_actual (S₀ := S₀) hr ht n.property.1.1 hsub hrsub hK
  rw [n.property.2] at ha
  apply hdec (restoredSourceLabel sites S₀ k r t ht n.val).2
  have he : restoredSourceLabel sites S₀ k r t ht n.val =
      (γ, (restoredSourceLabel sites S₀ k r t ht n.val).2) :=
    Prod.ext n.property.1.2.2.2 rfl
  rw [he] at ha
  exact ha

#print axioms proxyHeight_mul_source_iff
#print axioms originalCell_class_card_eq_binary
#print axioms originalCell_card_sum_classes

end LambertDigits.Binary.MultiplicationMarks
