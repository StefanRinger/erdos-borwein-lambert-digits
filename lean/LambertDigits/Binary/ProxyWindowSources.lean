import LambertDigits.Binary.ProxyWindowData
import LambertDigits.Binary.ProxyHeights

/-!
# Complete proxy counts as finite source sums

Every count uses its entire height fibre. The properness estimate proves
that a fixed finite window is eventually contained in the source prefix
n ≤ floor(6Y), uniformly over m in (Y,2Y]. No source is silently discarded.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary
open FiniteEncoding

instance finite_finiteProxyCount {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k m : ℕ) (j : ℤ) (ρ : Fin r)
    (γ : FiniteProxyLabel d sites k (phasePeriod r t)) :
    Finite {n : ℕ // 0 < n ∧ proxyHeight r t n = (m : ℤ) + j ∧
      proxySubcell r t n = ρ.val ∧ finiteProxyLabelHolds d sites k (phasePeriod r t) n γ} := by
  apply Set.Finite.to_subtype
  apply (finite_proxyHeight_fiber r t ((m : ℤ) + j)).subset
  intro n hn
  exact ⟨hn.1, hn.2.1⟩

theorem source_proxy_window_le_six_scale (r t m n : ℕ) (j : ℤ) {Y : ℝ}
    (hsmall : (proxySourceThreshold t : ℝ) ≤ 6 * Y)
    (hm : (m : ℝ) ≤ 2 * Y) (hj : (j : ℝ) ≤ Y)
    (hh : proxyHeight r t n = (m : ℤ) + j) : n ≤ ⌊6 * Y⌋₊ := by
  apply Nat.le_floor
  by_cases hn : n < proxySourceThreshold t
  · exact (by exact_mod_cast hn.le : (n : ℝ) ≤ proxySourceThreshold t).trans hsmall
  · have hb := source_le_two_proxyHeight r t n (by omega)
    rw [hh] at hb
    have hbR : (n : ℝ) ≤ 2 * ((m : ℝ) + j) := by exact_mod_cast hb
    linarith

theorem finiteProxyCount_eq_card_filter {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k m N : ℕ) (j : ℤ) (ρ : Fin r)
    (γ : FiniteProxyLabel d sites k (phasePeriod r t))
    (hN : ∀ n : ℕ, 0 < n → proxyHeight r t n = (m : ℤ) + j → n ≤ N) :
    finiteProxyCount d sites k m j ρ γ =
      ((Ioc 0 N).filter (fun n => proxyHeight r t n = (m : ℤ) + j ∧
        proxySubcell r t n = ρ.val ∧ finiteProxyLabelHolds d sites k (phasePeriod r t) n γ)).card := by
  let s := (Ioc 0 N).filter (fun n => proxyHeight r t n = (m : ℤ) + j ∧
        proxySubcell r t n = ρ.val ∧ finiteProxyLabelHolds d sites k (phasePeriod r t) n γ)
  have hs (n : ℕ) : n ∈ s ↔ 0 < n ∧ proxyHeight r t n = (m : ℤ) + j ∧
      proxySubcell r t n = ρ.val ∧ finiteProxyLabelHolds d sites k (phasePeriod r t) n γ := by
    simp only [s, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hn, _⟩, hh, hρ, hγ⟩
      exact ⟨hn, hh, hρ, hγ⟩
    · rintro ⟨hn, hh, hρ, hγ⟩
      exact ⟨⟨hn, hN n hn hh⟩, hh, hρ, hγ⟩
  change Nat.card {n : ℕ // _} = s.card
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight hs).symm

def finiteProxySourceLabel {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k : ℕ) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    FiniteProxyLabel d sites k q :=
  (finiteValuationConfig sites d.S₀ k n, ⟨n % q, Nat.mod_lt _ hq⟩)

theorem finiteProxyLabelHolds_iff {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k : ℕ) {q : ℕ} (hq : 0 < q) (n : ℕ)
    (γ : FiniteProxyLabel d sites k q) :
    finiteProxyLabelHolds d sites k q n γ ↔ finiteProxySourceLabel d sites k hq n = γ := by
  rcases γ with ⟨γ, ξ⟩
  simp only [finiteProxyLabelHolds, finiteProxySourceLabel, Prod.mk.injEq, Fin.ext_iff]

theorem finiteProxyWeight_source {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k : ℕ) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    finiteProxyWeight d sites k q (finiteProxySourceLabel d sites k hq n) =
      retainedWeight d sites k n :=
  weightOnConfig_source d sites k n

def finiteProxySourceSubcell {r : ℕ} (hr : 0 < r) (t n : ℕ) : Fin r :=
  ⟨proxySubcell r t n, proxySubcell_lt hr t n⟩

theorem sum_weighted_fiber_cards {α β : Type*} [DecidableEq β]
    (s : Finset α) (v : Finset β) (f : α → β) (w : β → ℝ) :
    (∑ b ∈ v, w b * (((s.filter (fun a => f a = b)).card : ℕ) : ℝ)) =
      ∑ a ∈ s.filter (fun a => f a ∈ v), w (f a) := by
  simpa only [sum_const, nsmul_eq_mul, mul_comm] using
    sum_fiberwise_eq_sum_filter' s v f w

def finiteProxySourceKey {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k : ℕ) (hr : 0 < r) (hq : 0 < phasePeriod r t) (m n : ℕ) :
    ℤ × Fin r × FiniteProxyLabel d sites k (phasePeriod r t) :=
  (proxyHeight r t n - (m : ℤ), finiteProxySourceSubcell hr t n,
    finiteProxySourceLabel d sites k hq n)

theorem finiteProxySourceKey_eq_iff {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k : ℕ) (hr : 0 < r) (hq : 0 < phasePeriod r t)
    (m n : ℕ) (j : ℤ) (ρ : Fin r) (γ : FiniteProxyLabel d sites k (phasePeriod r t)) :
    finiteProxySourceKey d sites k hr hq m n = (j, ρ, γ) ↔
      proxyHeight r t n = (m : ℤ) + j ∧ proxySubcell r t n = ρ.val ∧
        finiteProxyLabelHolds d sites k (phasePeriod r t) n γ := by
  simp only [finiteProxySourceKey, Prod.mk.injEq,
    ← finiteProxyLabelHolds_iff d sites k hq n γ]
  have heq : finiteProxySourceSubcell hr t n = ρ ↔ proxySubcell r t n = ρ.val :=
    Fin.ext_iff
  rw [heq]
  constructor <;> rintro ⟨hh, hρ, hγ⟩ <;> exact ⟨by omega, hρ, hγ⟩

/-- Exact weighted partition of all source fibres in a finite window. -/
theorem finiteProxyWindowArgument_eq_source_sum {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (sites : Finset ℕ) (k : ℕ)
    (hr : 0 < r) (hq : 0 < phasePeriod r t) (m N : ℕ) (J : Finset ℤ)
    (θ : ℤ → Fin r → FiniteProxyLabel d sites k (phasePeriod r t) → ℝ)
    (hN : ∀ j ∈ J, ∀ n : ℕ, 0 < n → proxyHeight r t n = (m : ℤ) + j → n ≤ N) :
    finiteProxyWindowArgument d sites k J (fun j => θ j.val) m =
      ∑ n ∈ (Ioc 0 N).filter (fun n => proxyHeight r t n - (m : ℤ) ∈ J),
        θ (proxyHeight r t n - (m : ℤ)) (finiteProxySourceSubcell hr t n)
          (finiteProxySourceLabel d sites k hq n) := by
  let g := finiteProxySourceKey d sites k hr hq m
  let v := J ×ˢ (univ : Finset (Fin r)) ×ˢ
    (univ : Finset (FiniteProxyLabel d sites k (phasePeriod r t)))
  let w := fun i : ℤ × Fin r × FiniteProxyLabel d sites k (phasePeriod r t) =>
    θ i.1 i.2.1 i.2.2
  unfold finiteProxyWindowArgument
  calc
    _ = ∑ j ∈ J, ∑ ρ : Fin r, ∑ γ : FiniteProxyLabel d sites k (phasePeriod r t),
        θ j ρ γ * (finiteProxyCount d sites k m j ρ γ : ℝ) :=
      Finset.sum_coe_sort J (fun j : ℤ => ∑ ρ : Fin r,
        ∑ γ : FiniteProxyLabel d sites k (phasePeriod r t),
          θ j ρ γ * (finiteProxyCount d sites k m j ρ γ : ℝ))
    _ = ∑ j ∈ J, ∑ ρ : Fin r, ∑ γ : FiniteProxyLabel d sites k (phasePeriod r t),
        θ j ρ γ * (((Ioc 0 N).filter (fun n => g n = (j, ρ, γ))).card : ℝ) := by
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro ρ hρ
      apply sum_congr rfl
      intro γ hγ
      rw [finiteProxyCount_eq_card_filter d sites k m N j ρ γ (hN j hj)]
      congr 2
      apply congrArg Finset.card
      apply filter_congr
      intro n hn
      exact (finiteProxySourceKey_eq_iff d sites k hr hq m n j ρ γ).symm
    _ = ∑ i ∈ v, w i * (((Ioc 0 N).filter (fun n => g n = i)).card : ℝ) := by
      simp only [v, w, sum_product]
    _ = ∑ n ∈ (Ioc 0 N).filter (fun n => g n ∈ v), w (g n) :=
      sum_weighted_fiber_cards (Ioc 0 N) v g w
    _ = _ := by
      simp only [v, w, g, finiteProxySourceKey, mem_product, mem_univ, and_true]

#print axioms finite_finiteProxyCount
#print axioms source_proxy_window_le_six_scale
#print axioms finiteProxyCount_eq_card_filter
#print axioms sum_weighted_fiber_cards
#print axioms finiteProxyWindowArgument_eq_source_sum

end LambertDigits.Binary
