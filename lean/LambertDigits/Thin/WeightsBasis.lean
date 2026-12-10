import LambertDigits.Thin.RankinDefinitions
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorization.Basic

/-! # Elementary prime-factor product bounds for ψ in Lemma
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

theorem nat_weight_prod_le_card_add_one (P : Finset ℕ) :
    (∀ p ∈ P, 2 ≤ p) →
      (∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1)) ≤ (P.card : ℝ) + 1 := by
  induction P using Finset.induction_on_max with
  | empty => intro _; simp
  | insert p P hmax ih =>
    intro hP
    have hp2 : 2 ≤ p := hP p (Finset.mem_insert_self _ _)
    have hP' : ∀ q ∈ P, 2 ≤ q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hpnot : p ∉ P := fun hp => (lt_irrefl p) (hmax p hp)
    have hsub : P ⊆ Ico 2 p := fun q hq => Finset.mem_Ico.mpr ⟨hP' q hq, hmax q hq⟩
    have hcard : P.card + 2 ≤ p := by
      have hh := Finset.card_le_card hsub
      simp only [Nat.card_Ico] at hh
      omega
    have hcardR : (P.card : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast hcard
    have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hpden : 0 < (p : ℝ) - 1 := by linarith
    have hprod := ih hP'
    rw [Finset.prod_insert hpnot, Finset.card_insert_of_notMem hpnot]
    push_cast
    calc
      (p : ℝ) / ((p : ℝ) - 1) * (∏ q ∈ P, (q : ℝ) / ((q : ℝ) - 1)) ≤
          (p : ℝ) / ((p : ℝ) - 1) * ((P.card : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hprod (div_nonneg (Nat.cast_nonneg _) hpden.le)
      _ ≤ (P.card : ℝ) + 1 + 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hpden]
        nlinarith

theorem nat_weight_prod_mono {P Q : Finset ℕ} (hPQ : P ⊆ Q)
    (hQ : ∀ p ∈ Q, 2 ≤ p) :
    (∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1)) ≤
      ∏ p ∈ Q, (p : ℝ) / ((p : ℝ) - 1) := by
  apply Finset.prod_le_prod_of_subset_of_one_le₀ hPQ
  · intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hQ p (hPQ hp)
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  intro p hp _
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hQ p hp
  apply (one_le_div (by linarith : 0 < (p : ℝ) - 1)).mpr
  linarith

theorem prime_weight_prod_le_log {a : ℕ} (ha : 1 ≤ a) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hdvd : ∀ p ∈ P, p ∣ a) :
    (∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1)) ≤ Real.logb 2 (4 * (a : ℝ)) := by
  have ha0 : a ≠ 0 := by omega
  have haR : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hsub : P ⊆ a.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hprime p hp, hdvd p hp, ha0⟩
  have hdiv : (∏ p ∈ P, p) ∣ a :=
    (Finset.prod_dvd_prod_of_subset P a.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd a)
  have hpow : 2 ^ P.card ≤ a := by
    calc
      2 ^ P.card = ∏ _p ∈ P, 2 := by simp
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le 2)
        (fun p hp => (hprime p hp).two_le)
      _ ≤ a := Nat.le_of_dvd (by omega) hdiv
  have hpowR : (2 : ℝ) ^ P.card ≤ (a : ℝ) := by exact_mod_cast hpow
  have hlog : (P.card : ℝ) ≤ Real.logb 2 (a : ℝ) := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < 2 ^ P.card) hpowR
    simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] using hh
  have hfour : Real.logb 2 4 = 2 := by
    have hh := Real.logb_pow 2 2 2
    norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hh
    exact hh
  calc
    (∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1)) ≤ (P.card : ℝ) + 1 :=
      nat_weight_prod_le_card_add_one P (fun p hp => (hprime p hp).two_le)
    _ ≤ Real.logb 2 (4 * (a : ℝ)) := by
      rw [Real.logb_mul (by norm_num) haR.ne', hfour]
      linarith

end LambertDigits.Thin
