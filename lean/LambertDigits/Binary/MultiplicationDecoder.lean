import LambertDigits.Binary.MultiplicationMarks

/-!
# A literal finite decoder for the multiplied sources

The decoder is defined on a finite exceptional valuation record and the
original phase modulo t. It returns the original retained source label and
the bounded omega correction, precisely on classes consisting of multiples
of r. The defining witness is removed by the proved constancy on each
finite class; it is not an assumed decoding contract.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Binary.MultiplicationMarks
open FiniteEncoding

abbrev AuxiliaryLabel (T : Finset ℕ) (K t : ℕ) := FiniteValuationConfig T T K × Fin t

abbrev RestoredLabel (sites S₀ : Finset ℕ) (k r t : ℕ) :=
  (FiniteValuationConfig sites S₀ k × Fin (phasePeriod r t)) × Fin (LambertDigits.Digits.Laws.omega r + 1)

def auxiliarySourceLabel (T : Finset ℕ) (K t : ℕ) (ht : 0 < t) (N : ℕ) :
    AuxiliaryLabel T K t :=
  (finiteValuationConfig T T K N, ⟨N % t, Nat.mod_lt _ ht⟩)

def restoredSourceLabel (sites S₀ : Finset ℕ) (k r t : ℕ) (ht : 0 < t) (n : ℕ) :
    RestoredLabel sites S₀ k r t :=
  ((finiteValuationConfig sites S₀ k n,
    ⟨n % phasePeriod r t, Nat.mod_lt _
      (Nat.div_pos (Nat.gcd_le_right r ht) (Nat.gcd_pos_of_pos_right r ht))⟩),
    ⟨omegaCorrection r n, Nat.lt_succ_of_le (omegaCorrection_le r n)⟩)

def multipliedClassDecoder (sites S₀ T : Finset ℕ) (k K r t : ℕ) (ht : 0 < t)
    (γ : AuxiliaryLabel T K t) : Option (RestoredLabel sites S₀ k r t) :=
  if h : ∃ n : ℕ, 0 < n ∧ auxiliarySourceLabel T K t ht (r * n) = γ
  then some (restoredSourceLabel sites S₀ k r t ht (Classical.choose h))
  else none

theorem restoredSourceLabel_eq_of_auxiliary
    {sites S₀ T : Finset ℕ} {r t n m k K : ℕ}
    (hr : r ≠ 0) (ht : 0 < t) (hn : n ≠ 0) (hm : m ≠ 0)
    (hsub : sites ⊆ T) (hrsub : r.factorization.support ⊆ T)
    (hK : k + exponentBudget r ≤ K)
    (hlabel : auxiliarySourceLabel T K t ht (r * n) =
      auxiliarySourceLabel T K t ht (r * m)) :
    restoredSourceLabel sites S₀ k r t ht n = restoredSourceLabel sites S₀ k r t ht m := by
  have hh : finiteValuationLabel T T K t (r * n) = finiteValuationLabel T T K t (r * m) :=
    congrArg (fun γ : AuxiliaryLabel T K t => (γ.1, γ.2.val)) hlabel
  have he := multiplied_label_determines_original (S₀ := S₀) hr ht hn hm hsub hrsub hK hh
  have hcfg : finiteValuationConfig sites S₀ k n = finiteValuationConfig sites S₀ k m :=
    congrArg (fun z : FiniteValuationConfig sites S₀ k × ℕ => z.1) he.1
  have hmod : n % phasePeriod r t = m % phasePeriod r t :=
    congrArg (fun z : FiniteValuationConfig sites S₀ k × ℕ => z.2) he.1
  simpa only [restoredSourceLabel, Prod.mk.injEq, Fin.ext_iff] using
    And.intro (And.intro hcfg hmod) he.2

theorem multipliedClassDecoder_actual
    {sites S₀ T : Finset ℕ} {r t n k K : ℕ}
    (hr : r ≠ 0) (ht : 0 < t) (hn : 0 < n)
    (hsub : sites ⊆ T) (hrsub : r.factorization.support ⊆ T)
    (hK : k + exponentBudget r ≤ K) :
    multipliedClassDecoder sites S₀ T k K r t ht (auxiliarySourceLabel T K t ht (r * n)) =
      some (restoredSourceLabel sites S₀ k r t ht n) := by
  unfold multipliedClassDecoder
  split_ifs with h
  · have hw := Classical.choose_spec h
    exact congrArg some (restoredSourceLabel_eq_of_auxiliary hr ht hw.1.ne' hn.ne'
      hsub hrsub hK hw.2)
  · exact False.elim (h ⟨n, hn, rfl⟩)

/-- No spurious source is accepted: every positive source whose finite
record decodes is itself an exact multiple of r, with the stated label. -/
theorem multipliedClassDecoder_source_iff
    {sites S₀ T : Finset ℕ} {r t N k K : ℕ}
    (hr : r ≠ 0) (ht : 0 < t) (hN : 0 < N)
    (hsub : sites ⊆ T) (hrsub : r.factorization.support ⊆ T)
    (hK : k + exponentBudget r ≤ K) (v : RestoredLabel sites S₀ k r t) :
    multipliedClassDecoder sites S₀ T k K r t ht (auxiliarySourceLabel T K t ht N) = some v ↔
      ∃ n : ℕ, 0 < n ∧ N = r * n ∧ v = restoredSourceLabel sites S₀ k r t ht n := by
  constructor
  · intro hdec
    have hw : ∃ n : ℕ, 0 < n ∧ auxiliarySourceLabel T K t ht (r * n) =
        auxiliarySourceLabel T K t ht N := by
      by_contra hh
      simp only [multipliedClassDecoder, dif_neg hh] at hdec
      cases hdec
    obtain ⟨m, hm, haux⟩ := hw
    have hcfg : finiteValuationConfig T T K (r * m) = finiteValuationConfig T T K N :=
      congrArg Prod.fst haux
    have hd : r ∣ N := (divides_iff_of_exceptional_configuration hr
      (Nat.mul_ne_zero hr hm.ne') hN.ne' hrsub (by omega) hcfg).mp (dvd_mul_right r m)
    obtain ⟨n, he⟩ := hd
    have hn : 0 < n := by
      by_contra hh
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos hh
      simp only [hn0, Nat.mul_zero] at he
      omega
    refine ⟨n, hn, he, ?_⟩
    rw [he, multipliedClassDecoder_actual hr ht hn hsub hrsub hK] at hdec
    exact (Option.some.inj hdec).symm
  · rintro ⟨n, hn, rfl, rfl⟩
    exact multipliedClassDecoder_actual hr ht hn hsub hrsub hK

theorem multipliedClassDecoder_finite_range (sites S₀ T : Finset ℕ)
    (k K r t : ℕ) (ht : 0 < t) :
    Set.Finite (Set.range (multipliedClassDecoder sites S₀ T k K r t ht)) :=
  Set.finite_range _

#print axioms multipliedClassDecoder_actual
#print axioms multipliedClassDecoder_source_iff

end LambertDigits.Binary.MultiplicationMarks
