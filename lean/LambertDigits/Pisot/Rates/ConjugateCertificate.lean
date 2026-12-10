import LambertDigits.Pisot.Rates.FiniteSpectralData
import LambertDigits.Pisot.Rates.TraceRateData

/-! # Explicit spectral extraction from finite conjugate data

`thm:rate-pisot`: once the finite conjugates of the minimal
polynomial and the distinguished real root are supplied, every
spectral datum is produced by finite matrix arithmetic. Obtaining
this root list by a certified polynomial-isolation program is a
separate representation issue and is not asserted here.
-/

noncomputable section
open Finset Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Normality.Divergence LambertDigits.Normality.Divergence.Pisot
open scoped Classical Matrix
namespace LambertDigits.Pisot.Rates
set_option backward.isDefEq.respectTransparency false
variable {a : ℕ} {β : ℝ}

/-- Finite exact conjugates of the given minimal polynomial, with
the distinguished real root explicitly indexed. -/
structure ConjugateCertificate (β : ℝ) where
  value : Fin (pisotDegree β) → ℂ
  injective : Function.Injective value
  root : ∀ i, Polynomial.aeval (value i) (minpoly ℤ β) = 0
  distinguished : Fin (pisotDegree β)
  distinguished_eq : value distinguished = (β : ℂ)

theorem conjugateCertificate_nonempty (hβ : IsPisot β) :
    Nonempty (ConjugateCertificate β) := by
  obtain ⟨z,hz,hr,i₀,h₀,_⟩ := pisot_distinct_roots hβ
  exact ⟨⟨z,hz,hr,i₀,h₀⟩⟩

/-- The maximum modulus over the explicitly indexed stable roots. -/
def conjugateStableRadius (c : ConjugateCertificate β) : ℝ :=
  univ.sup' ⟨c.distinguished, mem_univ _⟩
    (fun i => if i = c.distinguished then 0 else ‖c.value i‖)

/-- A positive strict contraction factor computed from the finite maximum. -/
def conjugateRate (c : ConjugateCertificate β) : ℝ := (conjugateStableRadius c+1)/2

theorem conjugateStableRadius_bounds (hβ : IsPisot β) (c : ConjugateCertificate β) :
    0 ≤ conjugateStableRadius c ∧ conjugateStableRadius c < 1 := by
  have h0 := Finset.le_sup' (fun i => if i = c.distinguished then (0 : ℝ) else ‖c.value i‖)
    (mem_univ c.distinguished)
  refine ⟨by simpa [conjugateStableRadius] using h0, ?_⟩
  apply (Finset.sup'_lt_iff _).mpr
  intro i hi
  split_ifs with he
  · norm_num
  · apply hβ.2.2 (c.value i) (c.root i)
    intro hh
    exact he (c.injective (hh.trans c.distinguished_eq.symm))

theorem conjugateRate_bounds (hβ : IsPisot β) (c : ConjugateCertificate β) :
    0 < conjugateRate c ∧ conjugateRate c < 1 := by
  have hh := conjugateStableRadius_bounds hβ c
  unfold conjugateRate
  constructor <;> linarith

theorem conjugate_modulus_le_rate (hβ : IsPisot β) (c : ConjugateCertificate β)
    (i : Fin (pisotDegree β)) (hi : i ≠ c.distinguished) :
    ‖c.value i‖ ≤ conjugateRate c := by
  have hh := Finset.le_sup' (fun j => if j = c.distinguished then (0 : ℝ) else ‖c.value j‖)
    (mem_univ i)
  rw [if_neg hi] at hh
  have hR := (conjugateStableRadius_bounds hβ c).2
  change ‖c.value i‖ ≤ conjugateStableRadius c at hh
  unfold conjugateRate
  linarith

/-- The finite Vandermonde eigenbasis of the companion matrix. -/
def conjugateEigenbasis (c : ConjugateCertificate β) :
    Matrix (Fin (pisotDegree β)) (Fin (pisotDegree β)) ℂ :=
  (Matrix.vandermonde c.value)ᵀ

theorem conjugateEigenbasis_det_ne_zero (c : ConjugateCertificate β) :
    (conjugateEigenbasis c).det ≠ 0 := by
  rw [conjugateEigenbasis, Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr c.injective

/-- Direct finite construction of every spectral field used by the
effective trace rate. No spectral certificate is chosen from existence. -/
def companionSpectralFromConjugates (hβ : IsPisot β) (c : ConjugateCertificate β) :
    PisotSpectralData (companionMatrix (minpoly ℤ β)) β :=
  finiteSpectralData (companionMatrix (minpoly ℤ β)) β (powerVector (pisotDegree β) β)
    (conjugateEigenbasis c) (conjugateEigenbasis_det_ne_zero c) c.value c.distinguished
    (by
      intro i
      change complexMatrixMap (companionMatrix (minpoly ℤ β))
        (powerVector (pisotDegree β) (c.value i)) = _
      exact companionMatrix_mulVec_powerVector (minpoly ℤ β) (minpoly.monic hβ.2.1)
        (c.value i) (c.root i))
    c.distinguished_eq
    (by
      change powerVector (pisotDegree β) (c.value c.distinguished) =
        complexifyVector (powerVector (pisotDegree β) β)
      rw [c.distinguished_eq]
      ext i
      simp [powerVector])
    (conjugateRate c) (conjugateRate_bounds hβ c).1 (conjugateRate_bounds hβ c).2
    (conjugate_modulus_le_rate hβ c)

theorem companionSpectralFromConjugates_bound (hβ : IsPisot β)
    (c : ConjugateCertificate β) :
    (companionSpectralFromConjugates hβ c).bound =
      inverseMatrixBound (conjugateEigenbasis c) *
        ∑ i ∈ (univ : Finset (Fin (pisotDegree β))).erase c.distinguished,
          ‖(conjugateEigenbasis c).col i‖ := rfl

theorem companionSpectralFromConjugates_rate (hβ : IsPisot β)
    (c : ConjugateCertificate β) :
    (companionSpectralFromConjugates hβ c).rho = conjugateRate c := rfl

/-- The only remaining numerical inputs are the explicitly listed
conjugates and the printed finite-type constants. -/
def rateDataFromConjugates (hβ : IsPisot β) (c : ConjugateCertificate β)
    (κ c₀ : ℝ) (hk : 2 ≤ κ) (hc₀ : 0 < c₀)
    (htype : ∀ p : ℤ, ∀ r : ℕ, 1 ≤ r →
      c₀*(r : ℝ)^(-κ) ≤ |multiplicativeAngle a β-(p : ℝ)/r|) : PisotRateData a hβ :=
  ⟨companionSpectralFromConjugates hβ c,κ,c₀,hk,hc₀,htype⟩

end LambertDigits.Pisot.Rates
#print axioms LambertDigits.Pisot.Rates.conjugateCertificate_nonempty
#print axioms LambertDigits.Pisot.Rates.conjugateStableRadius_bounds
#print axioms LambertDigits.Pisot.Rates.conjugateRate_bounds
#print axioms LambertDigits.Pisot.Rates.conjugate_modulus_le_rate
#print axioms LambertDigits.Pisot.Rates.conjugateEigenbasis_det_ne_zero
#print axioms LambertDigits.Pisot.Rates.companionSpectralFromConjugates
#print axioms LambertDigits.Pisot.Rates.companionSpectralFromConjugates_bound
#print axioms LambertDigits.Pisot.Rates.companionSpectralFromConjugates_rate
#print axioms LambertDigits.Pisot.Rates.rateDataFromConjugates
