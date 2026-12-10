import LambertDigits.Additive.Model.TamePrimeParts
import LambertDigits.Additive.Model.TArithmetic
import LambertDigits.Arithmetic.Model.PrimeDecomposition
import LambertDigits.Arithmetic.Model.Positions

/-! # Exact comparison identity for general additive functions

Nonsaturation of the small valuations and absence of large prime squares
give the coprime squarefree gcd quotient. Every function in the class
equals omega there. The existing omega decomposition theorem identifies
its middle and remainder counts.

The paper adapters apply to arbitrary individual offsets t. In particular,
they require neither the original candidates with K=16 nor their `LambertDigits.Additive.Model.TameModel.goodClass`:
nonsaturation and squarefreeness appear explicitly in the statement.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Additive.Model

/-- Concrete valuation and square conditions for the rough quotient. -/
theorem gcd_quotient_coprime_squarefree {Q M P : ℕ}
    (hQ : Q ≠ 0) (hM : M ≠ 0)
    (honly : ∀ p : ℕ, p.Prime → p ∣ Q → p ≤ P)
    (hcap : ∀ p : ℕ, p.Prime → p ≤ P → M.factorization p ≤ Q.factorization p)
    (hsquare : ∀ p : ℕ, p.Prime → P < p → ¬p ^ 2 ∣ M) :
    (Nat.gcd Q M).Coprime (M / Nat.gcd Q M) ∧
      Squarefree (M / Nat.gcd Q M) := by
  let A := Nat.gcd Q M
  let q := M / A
  have hAM : A ∣ M := Nat.gcd_dvd_right Q M
  have hprod : A * q = M := Nat.mul_div_cancel' hAM
  have hq : q ≠ 0 := by
    intro h
    apply hM
    rw [← hprod, h, mul_zero]
  have hqM : q ∣ M := Nat.div_dvd_of_dvd hAM
  have hfac (p : ℕ) :
      q.factorization p = M.factorization p - min (Q.factorization p) (M.factorization p) := by
    change (M / Nat.gcd Q M).factorization p = _
    rw [Nat.factorization_div (Nat.gcd_dvd_right Q M), Finsupp.tsub_apply,
      Nat.factorization_gcd hQ hM, Finsupp.inf_apply]
  have hsmall (p : ℕ) (hp : p.Prime) (hpP : p ≤ P) : q.factorization p = 0 := by
    rw [hfac, min_eq_right (hcap p hp hpP), Nat.sub_self]
  have hsmall_not_dvd (p : ℕ) (hp : p.Prime) (hpP : p ≤ P) : ¬p ∣ q := by
    intro hpq
    have hpos := hp.factorization_pos_of_dvd hq hpq
    rw [hsmall p hp hpP] at hpos
    omega
  constructor
  · apply Nat.coprime_of_dvd
    intro p hp hpA
    exact hsmall_not_dvd p hp (honly p hp (hpA.trans (Nat.gcd_dvd_left Q M)))
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hpp
    by_cases hpP : p ≤ P
    · exact hsmall_not_dvd p hp hpP ((dvd_mul_right p p).trans hpp)
    · apply hsquare p hp (lt_of_not_ge hpP)
      simpa only [pow_two] using hpp.trans hqM

open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter

/-- Additive model height at the quotient, under the actual local conditions. -/
theorem tame_decomposition {f : ℕ → ℕ} (hf : Class f)
    (Y : ℝ) (s : Fin (Q Y)) (n t d : ℕ)
    (hnt : n + t ≠ 0) (hd : 0 < d) (hdQ : d ∣ Q Y)
    (hdnt : d ∣ n + t) (hdP : d ≤ P Y)
    (hn : n % Q Y = s.val)
    (hcover : ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ((n + t).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hsat : ∀ p : ℕ, p.Prime → p ≤ P Y → ¬p ^ exponentQ Y p ∣ n + t)
    (hsquare : ∀ p : ℕ, p.Prime → P Y < p → ¬p ^ 2 ∣ n + t) :
    f ((n + t) / d) = modelKappa f (smallPartial Y s) d t +
      meanCount Y n t + remainderCount Y n t := by
  have hcap (p : ℕ) (hp : p.Prime) (hpP : p ≤ P Y) :
      (n + t).factorization p ≤ (Q Y).factorization p := by
    have heQ : exponentQ Y p ≤ (Q Y).factorization p :=
      (hp.pow_dvd_iff_le_factorization (Q_pos Y).ne').mp
        (primePower_dvd_Q (Nat.mem_primesLE.mpr ⟨hpP, hp⟩))
    have hne : ¬exponentQ Y p ≤ (n + t).factorization p := by
      intro h
      exact hsat p hp hpP ((hp.pow_dvd_iff_le_factorization hnt).mpr h)
    exact (lt_of_not_ge hne).le.trans heQ
  let A := Nat.gcd (Q Y) (n + t)
  let q := (n + t) / A
  have hAeq : A = smallPartial Y s t := small_partial_eq_sample Y s n t hn
  have hAM : A ∣ n + t := Nat.gcd_dvd_right (Q Y) (n + t)
  have hprod : A * q = n + t := Nat.mul_div_cancel' hAM
  have hdA : d ∣ A := Nat.dvd_gcd hdQ hdnt
  have hA : A ≠ 0 := (Nat.gcd_pos_of_pos_left (n + t) (Q_pos Y)).ne'
  have hq : q ≠ 0 := by
    intro h
    apply hnt
    rw [← hprod, h, mul_zero]
  have hAd : A / d ≠ 0 := by
    intro h
    apply hA
    calc
      A = d * (A / d) := (Nat.mul_div_cancel' hdA).symm
      _ = 0 := by rw [h, mul_zero]
  obtain ⟨hcop, hsf⟩ := gcd_quotient_coprime_squarefree (Q_pos Y).ne' hnt
    (fun p hp hpQ => prime_dvd_Q_le_P Y hp hpQ) hcap hsquare
  have hcopd : (A / d).Coprime q :=
    Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hdA) hcop
  have hdivprod : (A / d) * q = (n + t) / d := by
    calc
      (A / d) * q = q * (A / d) := Nat.mul_comm _ _
      _ = q * A / d := (Nat.mul_div_assoc q hdA).symm
      _ = (A * q) / d := by rw [Nat.mul_comm q A]
      _ = (n + t) / d := by rw [hprod]
  have hfprod : f ((n + t) / d) = f (A / d) + LambertDigits.Arithmetic.Model.omega q := by
    rw [← hdivprod, hf.additive hAd hq hcopd, w_eq_omega_of_squarefree hf hsf]
  have homega : LambertDigits.Arithmetic.Model.omega ((n + t) / d) =
      LambertDigits.Arithmetic.Model.omega (A / d) + LambertDigits.Arithmetic.Model.omega q := by
    rw [← hdivprod]
    exact omega_class.additive hAd hq hcopd
  have hpaper := omega_decomposition Y s n t d hnt hd hdQ hdnt hdP hn hcover hPU hrest
  rw [← hAeq] at hpaper
  have hqcount : LambertDigits.Arithmetic.Model.omega q = meanCount Y n t + remainderCount Y n t := by
    omega
  simpa only [modelKappa, hAeq, hqcount, Nat.add_assoc] using hfprod

/-- The same identity at the actual source in the word; arbitrary offset t. -/
theorem tame_function_of_source {f : ℕ → ℕ} (hf : Class f)
    (Y : ℝ) (s : Fin (Q Y)) (n d j t : ℕ)
    (hn : n % Q Y = s.val) (hd : 0 < d) (hj : 1 ≤ j)
    (hdt : sourceShift d s.val j = t) (hdQ : d ∣ Q Y) (hdP : d ≤ P Y)
    (hcover : ∀ p : ℕ, p.Prime → p ≤ P Y → p ∣ Q Y / d)
    (hPU : (P Y : ℝ) ≤ windowUpper Y)
    (hrest : ((n + t).primeFactors.filter
      (fun p : ℕ => windowUpper Y < (p : ℝ))).card ≤ w Y)
    (hsat : ∀ p : ℕ, p.Prime → p ≤ P Y → ¬p ^ exponentQ Y p ∣ n + t)
    (hsquare : ∀ p : ℕ, p.Prime → P Y < p → ¬p ^ 2 ∣ n + t) :
    f (coverIndex d n + j) = modelKappa f (smallPartial Y s) d t +
      meanCount Y n t + remainderCount Y n t := by
  have hnmod : Nat.ModEq (Q Y) n s.val := by
    change n % Q Y = s.val % Q Y
    rw [Nat.mod_eq_of_lt s.isLt, hn]
  have hsource := fixed_shifts hd hdQ hnmod j
  rw [hdt] at hsource
  have hnt : n + t ≠ 0 := by
    rw [← hsource]
    exact Nat.mul_ne_zero hd.ne' (by omega)
  have hdiv : (n + t) / d = coverIndex d n + j := by
    rw [← hsource, Nat.mul_div_cancel_left _ hd]
  have h := tame_decomposition hf Y s n t d hnt hd hdQ
    ⟨coverIndex d n + j, hsource.symm⟩ hdP hn hcover hPU hrest hsat hsquare
  simpa only [hdiv] using h

#print axioms gcd_quotient_coprime_squarefree
#print axioms tame_decomposition
#print axioms tame_function_of_source

end LambertDigits.Additive.Model
