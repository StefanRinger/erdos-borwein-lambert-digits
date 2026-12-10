

import LambertDigits.Partial.ActiveWindowSources
import LambertDigits.Partial.ActiveHeights
import LambertDigits.Pairs.Arithmetic.ArithmeticInterfaceWindowFullSources
import LambertDigits.Binary.ProxyWindowSources
import LambertDigits.Binary.ProxyWindowError

/-! # Complete Fin-L counters as actual CAP Fourier windows -/

noncomputable section
open Finset
open scoped BigOperators Classical
namespace LambertDigits.NumberFields.Galois.PartiallyActiveData
open PartiallyActiveWindowTransfer LambertDigits.Binary
variable {c t : ℕ} (d : PartiallyActiveData c t)

theorem capSourceWeight_eq_of_modEq (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    {n m : ℕ} (he : Nat.ModEq (d.cutPeriod sites k) n m) :
    d.capSourceWeight sites k hk n = d.capSourceWeight sites k hk m := by
  unfold capSourceWeight periodicCutCorrection periodicCutUnit cutRepresentative
  rw [show n % d.cutPeriod sites k = m % d.cutPeriod sites k from he]

theorem active_allCount_eq_card (r L : ℕ) (z : ℤ) (ξ : Fin L) (N : ℕ)
    (hN : ∀ n : ℕ, 0 < n → d.activeProxyHeight r n = z → n ≤ N) :
    allCount d.activeOmegaData r L z ξ =
      ((Ioc 0 N).filter (fun n => d.activeProxyHeight r n = z ∧ n % L = ξ.val)).card := by
  let S := (Ioc 0 N).filter (fun n => d.activeProxyHeight r n = z ∧ n % L = ξ.val)
  have hs (n : ℕ) : n ∈ S ↔ 0 < n ∧
      PartiallyActiveField.physicalHeight d.activeOmegaData r n = z ∧ n % L = ξ.val := by
    rw [d.active_physicalHeight_eq]
    simp only [S, mem_filter, mem_Ioc]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, hN n h.1 h.2.1⟩, h.2⟩⟩
  change Nat.card {n : ℕ // _} = S.card
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight hs).symm

def capWindowArgument (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (r L J m : ℕ) : ℝ :=
  ∑ j ∈ Ioc (-(J : ℤ)) (J : ℤ), ∑ ξ : Fin L,
    (d.capSourceWeight sites k hk ξ.val * (c : ℝ) ^ (-j)) *
      (allCount d.activeOmegaData r L (((r * m : ℕ) : ℤ) + j) ξ : ℝ)

/-- The source sum contains every positive source of every marked window cell. -/
theorem capWindowArgument_eq_prefix (sites : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (r L : ℕ) (hL : 0 < L) (hperiod : d.cutPeriod sites k ∣ L) (J m N : ℕ)
    (hN : ∀ j ∈ Ioc (-(J : ℤ)) (J : ℤ), ∀ n : ℕ, 0 < n →
      d.activeProxyHeight r n = ((r * m : ℕ) : ℤ) + j → n ≤ N) :
    d.capWindowArgument sites k hk r L J m =
      proxyWindowPrefix c (Ioc 0 N) (d.activeProxyHeight r)
        (d.capSourceWeight sites k hk) J (r * m) := by
  let key : ℕ → ℤ × Fin L := fun n =>
    (d.activeProxyHeight r n - ((r * m : ℕ) : ℤ), ⟨n % L, Nat.mod_lt _ hL⟩)
  let V := Ioc (-(J : ℤ)) (J : ℤ) ×ˢ (univ : Finset (Fin L))
  let W : ℤ × Fin L → ℝ := fun i => d.capSourceWeight sites k hk i.2.val * (c : ℝ) ^ (-i.1)
  have hkey (n : ℕ) (j : ℤ) (ξ : Fin L) :
      key n = (j, ξ) ↔ d.activeProxyHeight r n = ((r * m : ℕ) : ℤ) + j ∧ n % L = ξ.val := by
    simp only [key, Prod.mk.injEq, Fin.ext_iff]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by omega, h₂⟩
  calc
    _ = ∑ j ∈ Ioc (-(J : ℤ)) (J : ℤ), ∑ ξ : Fin L,
        W (j, ξ) * (((Ioc 0 N).filter (fun n => key n = (j, ξ))).card : ℝ) := by
      unfold capWindowArgument
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro ξ _
      rw [d.active_allCount_eq_card r L _ ξ N (hN j hj)]
      congr 2
      apply congrArg Finset.card
      exact filter_congr (fun n _ => (hkey n j ξ).symm)
    _ = ∑ i ∈ V, W i * (((Ioc 0 N).filter (fun n => key n = i)).card : ℝ) := by
      simp only [V, sum_product]
    _ = ∑ n ∈ (Ioc 0 N).filter (fun n => key n ∈ V), W (key n) :=
      sum_weighted_fiber_cards (Ioc 0 N) V key W
    _ = _ := by
      simp only [V, W, key, mem_product, mem_univ, and_true, mem_Ioc,
        proxyWindowPrefix]
      apply sum_congr rfl
      intro n hn
      have hm : Nat.ModEq L (n % L) n := Nat.mod_mod n L
      rw [d.capSourceWeight_eq_of_modEq sites k hk (hm.of_dvd hperiod), neg_sub]
      ring

#print axioms active_allCount_eq_card
#print axioms capWindowArgument_eq_prefix
end LambertDigits.NumberFields.Galois.PartiallyActiveData
