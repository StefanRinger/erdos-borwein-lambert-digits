import LambertDigits.Certificates.PureExcessData

/-! Natural-density and unit-support checks for the literal paper excess. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding

theorem pureSourcePhase_mod (r t n : ℕ) :
    pureSourcePhase r t (n % t) = pureSourcePhase r t n := by
  exact (Int.natCast_modEq_iff.mpr (Nat.mod_modEq n t)).mul_left (-(r : ℤ))

theorem pureSourcePhase_exponent (r t n : ℕ) :
    ((t : ℤ) * LambertDigits.Digits.Laws.omega n - (r : ℤ) * n) % t = pureSourcePhase r t n := by
  simp only [pureSourcePhase, Int.mul_sub_emod_self_left, neg_mul]

theorem pureCodePhaseLabel_shift_periodic {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (r t : ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) :
    Function.Periodic (fun n => pureCodePhaseLabel tags r t (n + 1))
      (t * valuationPeriod sites k) := by
  let f : FiniteValuationConfig sites S₀ k × ℕ → ℕ × ℤ :=
    fun z => (configurationCode tags z.1, pureSourcePhase r t z.2)
  have h (n : ℕ) : pureCodePhaseLabel tags r t n =
      f (finiteValuationLabel sites S₀ k t n) := by
    simp only [pureCodePhaseLabel, f, finiteValuationLabel, valuationCode, pureSourcePhase_mod]
  intro n
  dsimp only
  rw [h, h]
  exact congrArg f (finiteValuationLabel_shift_periodic k t hprime n)

/-- The symbol π in the excess is proved to be the actual natural source density. -/
theorem purePaperCodeDensity_tendsto {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (r t R : ℕ)
    (ht : 0 < t) (hprime : ∀ p ∈ sites, Nat.Prime p)
    (γ : (ZMod (c ^ (r * R)))ˣ) (φ : Fin t) :
    Tendsto (positiveLabelFrequency (pureCodePhaseLabel tags r t)
      (fun z => z.1 ≠ 0 ∧ (z.1 : ZMod (c ^ (r * R))) = γ ∧ z.2 = φ.val))
      atTop (𝓝 (purePaperCodeDensity tags r t R γ φ)) :=
  positiveLabelFrequency_tendsto_of_periodic _ _
    (Nat.mul_pos ht (valuationPeriod_pos k hprime))
    (pureCodePhaseLabel_shift_periodic tags r t hprime)

theorem valuationCode_isUnit_general_modulus {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 0 < c)
    (r R n : ℕ) : IsUnit (valuationCode tags n : ZMod (c ^ (r * R))) :=
  (ZMod.isUnit_iff_coprime _ _).mpr ((valuationCode_coprime tags hc n).pow_right (r * R))

theorem valuationCode_ne_nonunit {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 0 < c) (r R : ℕ)
    (γ : ZMod (c ^ (r * R))) (hγ : ¬ IsUnit γ) (n : ℕ) :
    (valuationCode tags n : ZMod (c ^ (r * R))) ≠ γ := by
  intro h
  exact hγ (h ▸ valuationCode_isUnit_general_modulus tags hc r R n)

def purePaperResidueDensity {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (r t R : ℕ)
    (γ : ZMod (c ^ (r * R))) (φ : Fin t) : ℝ :=
  positiveLabelFrequency (pureCodePhaseLabel tags r t)
    (fun z => z.1 ≠ 0 ∧ (z.1 : ZMod (c ^ (r * R))) = γ ∧ z.2 = φ.val)
    (t * valuationPeriod sites k)

def purePaperResidueCollision {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (r t R : ℕ)
    (γ : ZMod (c ^ (r * R))) (u : ℝ) : ℝ :=
  ((pureClassPairs r t (fun n => valuationCode tags n ≠ 0 ∧
    (valuationCode tags n : ZMod (c ^ (r * R))) = γ) (LambertDigits.Arithmetic.Model.sample u)).card : ℝ) / u

theorem purePaperResidueDensity_nonunit {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 0 < c) (r t R : ℕ)
    (γ : ZMod (c ^ (r * R))) (hγ : ¬ IsUnit γ) (φ : Fin t) :
    purePaperResidueDensity tags r t R γ φ = 0 := by
  simp [purePaperResidueDensity, positiveLabelFrequency, pureCodePhaseLabel,
    valuationCode_ne_nonunit tags hc r R γ hγ]

theorem purePaperResidueCollision_nonunit {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 0 < c) (r t R : ℕ)
    (γ : ZMod (c ^ (r * R))) (hγ : ¬ IsUnit γ) (u : ℝ) :
    purePaperResidueCollision tags r t R γ u = 0 := by
  simp [purePaperResidueCollision, pureClassPairs,
    valuationCode_ne_nonunit tags hc r R γ hγ]

theorem purePaperResidueCenter_nonunit {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 0 < c) (r t R : ℕ)
    (γ : ZMod (c ^ (r * R))) (hγ : ¬ IsUnit γ) :
    (t : ℝ) / (2 * r) * ∑ φ : Fin t, (purePaperResidueDensity tags r t R γ φ)^2 = 0 := by
  simp [purePaperResidueDensity_nonunit tags hc r t R γ hγ]

theorem sum_units_eq_sum_of_nonunit_zero {A : Type*} [CommMonoid A] [Fintype A]
    [DecidableEq A] (f : A → ℝ) (hf : ∀ a, ¬ IsUnit a → f a = 0) :
    (∑ u : Aˣ, f u) = ∑ a : A, f a := by
  classical
  calc
    _ = ∑ a ∈ (univ : Finset Aˣ).image (fun u : Aˣ => (u : A)), f a := by
      rw [Finset.sum_image]
      intro u hu v hv h
      exact Units.ext h
    _ = ∑ a : A, f a := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a ha hnot
      apply hf a
      rintro ⟨u, hu⟩
      exact hnot (mem_image.mpr ⟨u, mem_univ _, hu⟩)

/-- Adding all nonunit residue classes leaves the paper excess exactly unchanged. -/
theorem purePaperCodeExcess_eq_all_residues {sites S₀ : Finset ℕ} {k c : ℕ} [NeZero c]
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 0 < c) (r t R Y) :
    purePaperCodeExcess tags r t R Y =
      LambertDigits.Collision.dilationMean (fun u => ∑ γ : ZMod (c ^ (r * R)),
        max 0 (purePaperResidueCollision tags r t R γ u -
          (t : ℝ) / (2 * r) * ∑ φ : Fin t,
            (purePaperResidueDensity tags r t R γ φ)^2)) Y := by
  unfold purePaperCodeExcess
  congr 1
  funext u
  change (∑ γ : (ZMod (c ^ (r * R)))ˣ,
      max 0 (purePaperResidueCollision tags r t R γ u -
        (t : ℝ) / (2 * r) * ∑ φ : Fin t,
          (purePaperResidueDensity tags r t R γ φ)^2)) = _
  refine sum_units_eq_sum_of_nonunit_zero
    (fun γ : ZMod (c ^ (r * R)) =>
      max 0 (purePaperResidueCollision tags r t R γ u -
        (t : ℝ) / (2 * r) * ∑ φ : Fin t,
          (purePaperResidueDensity tags r t R γ φ)^2)) ?_
  intro γ hγ
  rw [purePaperResidueCollision_nonunit tags hc r t R γ hγ,
    purePaperResidueCenter_nonunit tags hc r t R γ hγ]
  norm_num

end LambertDigits.Certificates

#print axioms LambertDigits.Certificates.purePaperCodeDensity_tendsto
#print axioms LambertDigits.Certificates.purePaperResidueCollision_nonunit
#print axioms LambertDigits.Certificates.purePaperResidueCenter_nonunit
#print axioms LambertDigits.Certificates.purePaperCodeExcess_eq_all_residues
