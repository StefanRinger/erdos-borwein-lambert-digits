import LambertDigits.Rates.Parry.MeanPinsker

/-! # The finite average law and its sharp reference-distance bound -/
noncomputable section
open Finset Real LambertDigits.Probability LambertDigits.Averages
open scoped Classical BigOperators
namespace LambertDigits.Rates.Parry

theorem law_eq_of_mass_eq {α : Type*} [Fintype α] {p q : Law α}
    (h : p.mass=q.mass) : p=q := by
  cases p
  cases q
  cases h
  rfl

def meanLaw {α : Type*} [Fintype α] {n : ℕ} (hn : 0<n)
    (p : Fin n → Law α) : Law α where
  mass a := (∑ i,(p i).mass a)/(n:ℝ)
  nonneg a := div_nonneg (sum_nonneg (fun i _ => (p i).nonneg a)) (Nat.cast_nonneg _)
  sum_eq_one := by
    rw [←sum_div,sum_comm]
    simp only [Law.sum_eq_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact div_self (by exact_mod_cast hn.ne' : (n:ℝ)≠0)

theorem meanLaw_event {α : Type*} [Fintype α] {n : ℕ} (hn : 0<n)
    (p : Fin n → Law α) (A : Finset α) :
    (∑ a∈A,(meanLaw hn p).mass a)=(∑ i,∑ a∈A,(p i).mass a)/(n:ℝ) := by
  change (∑ a∈A,(∑ i,(p i).mass a)/(n:ℝ))=_
  rw [←sum_div,sum_comm]

/-- Sharp Pinsker for the actual mixture, in total variation and with
the exact conversion from a mean bit-KL budget. -/
theorem mean_kl_tv_bound {α : Type*} [Fintype α] {n : ℕ} (hn : 0<n)
    (p : Fin n → Law α) (q : Law α)
    (hac : ∀ i,absoluteContinuous (p i).mass q.mass) {E : ℝ}
    (hb : ((∑ i,kl (p i).mass q.mass)/log 2)/(n:ℝ)≤E) :
    finiteTV (meanLaw hn p).mass q.mass≤sqrt (log 2/2*E) := by
  let A := univ.filter (fun a => q.mass a≤(meanLaw hn p).mass a)
  have hh := mean_kl_event_bound hn p q hac hb A
  rw [←meanLaw_event hn p A] at hh
  calc
    _ = (∑ a∈A,(meanLaw hn p).mass a)-(∑ a∈A,q.mass a) :=
      finiteTV_eq_positive_event _ _ (meanLaw hn p).sum_eq_one q.sum_eq_one
    _ ≤ |(∑ a∈A,(meanLaw hn p).mass a)-(∑ a∈A,q.mass a)| := le_abs_self _
    _ ≤ _ := hh

#print axioms mean_kl_tv_bound
end LambertDigits.Rates.Parry
