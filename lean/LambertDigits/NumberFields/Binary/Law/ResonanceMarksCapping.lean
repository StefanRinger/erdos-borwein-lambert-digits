import LambertDigits.NumberFields.Binary.Law.ResonanceMarksApproximation
import LambertDigits.NumberFields.Galois.ResonanceMarksValuations

/-!
# The actual small source mark in the quotient modulus

The initial value is `gcd(Q/a, ceil(s/a)+j)`. Its unit mark and exponent
modulo t are fixed before the prime-count field. The source term `-r*n`
remains at the original n; it is not shifted to the gcd value. The fixed
periodic type approximation controls these actual initial marks uniformly
over all admissible dilations.
-/

noncomputable section
open Finset Filter LambertDigits.NumberFields.Galois
open scoped BigOperators Topology Classical

namespace LambertDigits.NumberFields.Binary.Law
namespace PartiallyActiveData

variable {c t : ℕ} (d : PartiallyActiveData c t)

def clippedMarkLabel (M r n : ℕ) : ℤ × ℤ :=
  (d.unitMark (Nat.gcd M n),
    ((d.exponent (Nat.gcd M n) : ℤ) - (r : ℤ) * n) % t)

/-- Outside the unchanged large squares and small high powers,
n and gcd(M,n) have the same valuations stored in the type. -/
theorem sourceType_gcd_fst_eq {r P k M n : ℕ}
    (hM : 0 < M) (hn : 0 < n) (hperiod : d.markPeriod r P k ∣ M)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) (hgood : ¬ LambertDigits.Binary.badType P k n) :
    (LambertDigits.Binary.sourceType d.fullyActiveFactors (LambertDigits.Binary.phasePeriod r t)
      (Nat.gcd M n)).1 =
      (LambertDigits.Binary.sourceType d.fullyActiveFactors (LambertDigits.Binary.phasePeriod r t) n).1 := by
  apply factorization_gcd_retained hM.ne' hn.ne' hS
  · intro p hp hpP
    have hmem : p ∈ P.primesLE := Nat.mem_primesLE.mpr ⟨hpP, hp⟩
    exact ⟨(LambertDigits.Binary.prime_power_dvd_typeModulus hmem).trans hperiod,
      fun hdiv => hgood (Or.inr ⟨p, hmem, hdiv⟩)⟩
  · intro p hp hpP hdiv
    exact hgood (Or.inl ⟨p, hp, hpP, hdiv⟩)

theorem clippedMarkLabel_eq_actual {r P k M n : ℕ}
    (hM : 0 < M) (hn : 0 < n) (hperiod : d.markPeriod r P k ∣ M)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) (hgood : ¬ LambertDigits.Binary.badType P k n) :
    d.clippedMarkLabel M r n = d.literalMarkLabel r n := by
  let q := LambertDigits.Binary.phasePeriod r t
  have hfst := d.sourceType_gcd_fst_eq hM hn hperiod hS hgood
  have hU := congrArg (fun f : ℕ →₀ ℕ => LambertDigits.Binary.typePureUnit d.fullyActiveData (f, 0)) hfst
  change LambertDigits.Binary.typePureUnit d.fullyActiveData
      (LambertDigits.Binary.sourceType d.fullyActiveFactors q (Nat.gcd M n)) =
    LambertDigits.Binary.typePureUnit d.fullyActiveData (LambertDigits.Binary.sourceType d.fullyActiveFactors q n) at hU
  rw [LambertDigits.Binary.typePureUnit_source_eq, LambertDigits.Binary.typePureUnit_source_eq,
    d.fully_active_unit_mark, d.fully_active_unit_mark] at hU
  have hDelta := congrArg
    (fun f : ℕ →₀ ℕ => LambertDigits.Binary.typePureDelta d.fullyActiveData (f, 0)) hfst
  change LambertDigits.Binary.typePureDelta d.fullyActiveData
      (LambertDigits.Binary.sourceType d.fullyActiveFactors q (Nat.gcd M n)) =
    LambertDigits.Binary.typePureDelta d.fullyActiveData (LambertDigits.Binary.sourceType d.fullyActiveFactors q n)
      at hDelta
  rw [LambertDigits.Binary.typePureDelta_source_eq, LambertDigits.Binary.typePureDelta_source_eq] at hDelta
  have hE : Int.ModEq (t : ℤ) (d.fullyActiveData.exponent (Nat.gcd M n) : ℤ)
      (d.fullyActiveData.exponent n : ℤ) := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(n.factorization.support.card : ℤ) - (Nat.gcd M n).factorization.support.card, ?_⟩
    nlinarith [hDelta]
  have hactual := ((d.completed_exponent_mod_eq (Nat.gcd M n)).symm.trans hE).trans
    (d.completed_exponent_mod_eq n)
  exact Prod.ext hU (hactual.sub Int.ModEq.rfl)

theorem clippedMarkLabel_periodic {M r : ℕ}
    (hqM : LambertDigits.Binary.phasePeriod r t ∣ M) :
    Function.Periodic (d.clippedMarkLabel M r) M := by
  intro n
  simp only [clippedMarkLabel, Nat.gcd_add_self_right]
  apply congrArg (Prod.mk (d.unitMark (Nat.gcd M n)))
  apply Int.modEq_iff_dvd.mpr
  have hd : t ∣ r * M := (LambertDigits.Binary.dvd_mul_phasePeriod r t).trans
    (Nat.mul_dvd_mul_left r hqM)
  have hdZ : (t : ℤ) ∣ (r : ℤ) * M := by exact_mod_cast hd
  convert hdZ using 1 <;> push_cast <;> congr 1 <;> ring

/-- The gcd initial value satisfies the same uniform error theorem
as the fixed type cap. In particular, the error is independent of M
and the prefix N. -/
theorem classProportion_clipped_error {r P k M : ℕ}
    (hM : 0 < M) (hperiod : d.markPeriod r P k ∣ M)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) (R γ φ N : ℕ) :
    |LambertDigits.Resonance.ZeroBlocks.predicateProportion
        (fun n => d.residueMarkPredicate r R γ φ (d.literalMarkLabel r n)) N -
      LambertDigits.Resonance.ZeroBlocks.predicateProportion
        (fun n => d.residueMarkPredicate r R γ φ (d.clippedMarkLabel M r n)) N| ≤
      LambertDigits.Binary.badTypeError P k := by
  have hc := LambertDigits.Resonance.ZeroBlocks.abs_filter_card_sub_le (Finset.Ioc 0 N)
    (fun n => d.residueMarkPredicate r R γ φ (d.literalMarkLabel r n))
    (fun n => d.residueMarkPredicate r R γ φ (d.clippedMarkLabel M r n))
    (LambertDigits.Binary.badType P k) (fun n hn hgood => by
      rw [d.clippedMarkLabel_eq_actual hM (Finset.mem_Ioc.mp hn).1 hperiod hS hgood])
  unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion
  have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
  rw [← sub_div, abs_div, hNabs]
  convert (div_le_div_of_nonneg_right hc (Nat.cast_nonneg N)).trans
    (LambertDigits.Binary.badType_prefix_mean_le P k N) using 1 <;> congr

def clippedClassDensity (M r R γ φ : ℕ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity
    (fun n => d.residueMarkPredicate r R γ φ (d.clippedMarkLabel M r n)) M

theorem classDensity_clipped_error {r P k M : ℕ}
    (hM : 0 < M) (hperiod : d.markPeriod r P k ∣ M)
    (hS : ∀ p ∈ d.factors.S₀, p ≤ P) (R γ φ : ℕ) :
    |d.classDensity r R γ φ - d.clippedClassDensity M r R γ φ| ≤
      LambertDigits.Binary.badTypeError P k := by
  have hqM : LambertDigits.Binary.phasePeriod r t ∣ M :=
    (Nat.dvd_mul_right (LambertDigits.Binary.phasePeriod r t) _).trans hperiod
  have hc := LambertDigits.Resonance.ZeroBlocks.predicateProportion_tendsto_of_periodic
    (fun n => d.residueMarkPredicate r R γ φ (d.clippedMarkLabel M r n)) hM
    (fun n => by rw [d.clippedMarkLabel_periodic hqM n])
  exact le_of_tendsto ((d.classProportion_tendsto r R γ φ).sub hc).abs
    (Eventually.of_forall (fun N => d.classProportion_clipped_error hM hperiod hS R γ φ N))

def initialClippedClassMean (Y : ℝ) (r R γ φ a j : ℕ) : ℝ :=
  LambertDigits.Binary.FiniteEncoding.initialLabelMean Y a j
    (d.clippedMarkLabel (LambertDigits.Arithmetic.Model.PaperParameter.Q Y / a) r)
    (d.residueMarkPredicate r R γ φ)

theorem initialClippedClassMean_eq_density (Y : ℝ) {r a : ℕ}
    (ha : 0 < a) (haQ : a ∣ LambertDigits.Arithmetic.Model.PaperParameter.Q Y)
    (hqM : LambertDigits.Binary.phasePeriod r t ∣ LambertDigits.Arithmetic.Model.PaperParameter.Q Y / a)
    (R γ φ j : ℕ) :
    d.initialClippedClassMean Y r R γ φ a j =
      d.clippedClassDensity (LambertDigits.Arithmetic.Model.PaperParameter.Q Y / a) r R γ φ := by
  have hM : 0 < LambertDigits.Arithmetic.Model.PaperParameter.Q Y / a :=
    Nat.div_pos (Nat.le_of_dvd (LambertDigits.Arithmetic.Model.PaperParameter.Q_pos Y) haQ) ha
  simpa only [initialClippedClassMean, clippedClassDensity,
    LambertDigits.Resonance.ZeroBlocks.predicateResidueDensity_eq_average] using
    LambertDigits.Binary.FiniteEncoding.initialLabelMean_eq_periodMean Y ha haQ hM (dvd_refl _)
      (d.clippedMarkLabel (LambertDigits.Arithmetic.Model.PaperParameter.Q Y / a) r)
      (d.clippedMarkLabel_periodic hqM) (d.residueMarkPredicate r R γ φ) j

/-- Uniform passage to the limit for the actual small source marks;
all initial classes and every j retain their original weights. -/
theorem initialClippedClassMean_uniform (r R γ φ : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop, ∀ a : ℕ,
      0 < a → a ≤ LambertDigits.Arithmetic.Model.PaperParameter.D Y → ∀ j : ℕ,
        |d.initialClippedClassMean Y r R γ φ a j - d.classDensity r R γ φ| < ε := by
  intro ε hε
  have he := LambertDigits.Binary.badTypeError_diagonal_tendsto_zero.eventually_lt_const hε
  obtain ⟨P, hP, herr⟩ := ((eventually_ge_atTop (d.factors.S₀.sup id)).and he).exists
  have hS : ∀ p ∈ d.factors.S₀, p ≤ P :=
    fun p hp => (Finset.le_sup (f := id) hp).trans hP
  obtain ⟨Y₀, hY₀⟩ := LambertDigits.Arithmetic.Model.PaperParameter.dvd_q_threshold
  filter_upwards [eventually_ge_atTop Y₀,
    LambertDigits.Poisson.Hits.fixedPeriod_dvd_quotient_eventually (d.markPeriod r P (2 * P))
      (d.markPeriod_pos r P (2 * P))] with Y hY hperiod
  intro a ha haD j
  have hD := LambertDigits.Arithmetic.Model.PaperParameter.D_pos Y
  have haQ : a ∣ LambertDigits.Arithmetic.Model.PaperParameter.Q Y := hY₀ Y hY a ha (by nlinarith)
  have hM : 0 < LambertDigits.Arithmetic.Model.PaperParameter.Q Y / a :=
    Nat.div_pos (Nat.le_of_dvd (LambertDigits.Arithmetic.Model.PaperParameter.Q_pos Y) haQ) ha
  have hper := hperiod a ha haD
  have hqM : LambertDigits.Binary.phasePeriod r t ∣ LambertDigits.Arithmetic.Model.PaperParameter.Q Y / a :=
    (Nat.dvd_mul_right (LambertDigits.Binary.phasePeriod r t) _).trans hper
  rw [d.initialClippedClassMean_eq_density Y ha haQ hqM, abs_sub_comm]
  exact (d.classDensity_clipped_error hM hper hS R γ φ).trans_lt herr

#print axioms clippedMarkLabel_eq_actual
#print axioms classDensity_clipped_error
#print axioms initialClippedClassMean_uniform

end PartiallyActiveData
end LambertDigits.NumberFields.Binary.Law
