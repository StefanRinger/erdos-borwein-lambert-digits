import LambertDigits.Applications.Classical.GaussUnits
import LambertDigits.Applications.Classical.IdealsSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # The actual Gaussian lattice formula in Corollary

A bijection parametrizes the nonzero integers by their principal ideal
and one of the four units. Absolute convergence comes from the already
proved general ideal Lambert adapter.
-/

noncomputable section
open scoped BigOperators NumberField
namespace LambertDigits.Applications.Classical

instance gaussianIntegerRing_isPrincipalIdealRing :
    IsPrincipalIdealRing (𝓞 GaussianNumberField) :=
  IsPrincipalIdealRing.of_surjective gaussianIntegersEquiv.toRingHom
    gaussianIntegersEquiv.surjective

abbrev NonzeroGaussianInteger := {x : 𝓞 GaussianNumberField // x ≠ 0}
abbrev NonzeroGaussianLattice := {v : ℤ × ℤ // v ≠ (0, 0)}

def gaussianPrincipalIdeal (x : NonzeroGaussianInteger) :
    NonzeroIntegralIdeal GaussianNumberField :=
  ⟨Ideal.span {x.1}, fun h => x.2 (Ideal.span_singleton_eq_bot.mp h)⟩

def gaussianIdealGenerator (I : NonzeroIntegralIdeal GaussianNumberField) :
    𝓞 GaussianNumberField := Submodule.IsPrincipal.generator I.1

theorem gaussianIdealGenerator_ne_zero (I : NonzeroIntegralIdeal GaussianNumberField) :
    gaussianIdealGenerator I ≠ 0 := by
  intro h
  exact I.2 ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I.1).mpr h)

def gaussianIdealUnitElement
    (p : NonzeroIntegralIdeal GaussianNumberField × (𝓞 GaussianNumberField)ˣ) :
    NonzeroGaussianInteger :=
  ⟨gaussianIdealGenerator p.1 * p.2,
    mul_ne_zero (gaussianIdealGenerator_ne_zero p.1) p.2.ne_zero⟩

theorem gaussianIdealUnitElement_principal
    (p : NonzeroIntegralIdeal GaussianNumberField × (𝓞 GaussianNumberField)ˣ) :
    gaussianPrincipalIdeal (gaussianIdealUnitElement p) = p.1 := by
  apply Subtype.ext
  change Ideal.span {gaussianIdealGenerator p.1 * (p.2 : 𝓞 GaussianNumberField)} = p.1.1
  rw [Ideal.span_singleton_mul_right_unit p.2.isUnit,
    gaussianIdealGenerator, Ideal.span_singleton_generator]

theorem gaussianIdealUnitElement_injective : Function.Injective gaussianIdealUnitElement := by
  rintro ⟨I, u⟩ ⟨J, v⟩ h
  have hI : I = J := by
    simpa only [gaussianIdealUnitElement_principal] using congrArg gaussianPrincipalIdeal h
  subst J
  have hv := congrArg Subtype.val h
  have huv : u = v := by
    apply Units.ext
    exact mul_left_cancel₀ (gaussianIdealGenerator_ne_zero I) hv
  cases huv
  rfl

theorem gaussianIdealUnitElement_surjective : Function.Surjective gaussianIdealUnitElement := by
  intro x
  obtain ⟨u, hu⟩ := Submodule.IsPrincipal.associated_generator_span_self x.1
  refine ⟨(gaussianPrincipalIdeal x, u), ?_⟩
  exact Subtype.ext hu

/-- Every nonzero algebraic integer has one ideal coordinate and one of four unit coordinates. -/
def gaussianIdealUnitEquiv :
    NonzeroIntegralIdeal GaussianNumberField × (𝓞 GaussianNumberField)ˣ ≃
      NonzeroGaussianInteger :=
  Equiv.ofBijective gaussianIdealUnitElement
    ⟨gaussianIdealUnitElement_injective, gaussianIdealUnitElement_surjective⟩

def gaussianPairEquiv : (ℤ × ℤ) ≃ GaussianInt where
  toFun v := ⟨v.1, v.2⟩
  invFun x := (x.re, x.im)
  left_inv v := by cases v; rfl
  right_inv x := by cases x; rfl

/-- Literal lattice coordinates, transported into the actual ring of integers. -/
def gaussianLatticeIntegersEquiv : NonzeroGaussianLattice ≃ NonzeroGaussianInteger :=
  (gaussianPairEquiv.trans gaussianIntegersEquiv.toEquiv).subtypeEquiv (fun v => by
    change (v ≠ (0, 0)) ↔ gaussianIntegersEquiv (gaussianPairEquiv v) ≠ 0
    constructor
    · intro hv h
      apply hv
      apply gaussianPairEquiv.injective
      apply gaussianIntegersEquiv.injective
      simpa only [show gaussianPairEquiv (0, 0) = 0 from rfl, map_zero] using h
    · intro hx h
      apply hx
      subst v
      change gaussianIntegersEquiv 0 = 0
      exact map_zero _)

def gaussianLatticeNorm (v : ℤ × ℤ) : ℕ :=
  v.1.natAbs ^ 2 + v.2.natAbs ^ 2

theorem gaussianLatticeNorm_intCast (v : ℤ × ℤ) :
    (gaussianLatticeNorm v : ℤ) = v.1 ^ 2 + v.2 ^ 2 := by
  simp [gaussianLatticeNorm, Int.natCast_natAbs, sq_abs]

theorem gaussianLatticeNorm_eq_toNat (v : ℤ × ℤ) :
    gaussianLatticeNorm v = (v.1 ^ 2 + v.2 ^ 2).toNat := by
  rw [← gaussianLatticeNorm_intCast, Int.toNat_natCast]

theorem gaussianLattice_principal_norm (v : NonzeroGaussianLattice) :
    Ideal.absNorm (gaussianPrincipalIdeal (gaussianLatticeIntegersEquiv v)).1 =
      gaussianLatticeNorm v.1 :=
  gaussianInteger_absNorm_principal (gaussianPairEquiv v.1)

def gaussianLatticeValue (β : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑' v : NonzeroGaussianLattice,
    1 / (β ^ ((v.1.1 ^ 2 + v.1.2 ^ 2).toNat) - 1)

theorem summable_gaussianIdealUnitLambert {β : ℝ} (hβ : 1 < β) :
    Summable (fun p : NonzeroIntegralIdeal GaussianNumberField ×
        (𝓞 GaussianNumberField)ˣ => (1 : ℝ) / (β ^ Ideal.absNorm p.1.1 - 1)) := by
  have hf := summable_idealLambertValue GaussianNumberField hβ
  simpa only [mul_one] using
    hf.mul_of_nonneg (hasSum_fintype (fun _u : (𝓞 GaussianNumberField)ˣ => (1 : ℝ))).summable
      (fun _I => div_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ hβ.le)))
      (fun _ => by norm_num)

theorem gaussianIdealUnitLattice_norm
    (p : NonzeroIntegralIdeal GaussianNumberField × (𝓞 GaussianNumberField)ˣ) :
    gaussianLatticeNorm (gaussianLatticeIntegersEquiv.symm (gaussianIdealUnitEquiv p)).1 =
      Ideal.absNorm p.1.1 := by
  rw [← gaussianLattice_principal_norm, Equiv.apply_symm_apply]
  change Ideal.absNorm (gaussianPrincipalIdeal (gaussianIdealUnitElement p)).1 = _
  rw [gaussianIdealUnitElement_principal]

/-- Absolute convergence of the literal nonzero lattice series at every real base greater than one. -/
theorem summable_gaussianLattice {β : ℝ} (hβ : 1 < β) :
    Summable (fun v : NonzeroGaussianLattice =>
      (1 : ℝ) / (β ^ ((v.1.1 ^ 2 + v.1.2 ^ 2).toNat) - 1)) := by
  let e := gaussianIdealUnitEquiv.trans gaussianLatticeIntegersEquiv.symm
  apply e.summable_iff.mp
  refine (summable_gaussianIdealUnitLambert hβ).congr (fun p => ?_)
  change (1 : ℝ) / (β ^ Ideal.absNorm p.1.1 - 1) =
    1 / (β ^ (((e p).1.1 ^ 2 + (e p).1.2 ^ 2).toNat) - 1)
  rw [← gaussianLatticeNorm_eq_toNat]
  change _ = 1 / (β ^ gaussianLatticeNorm
    (gaussianLatticeIntegersEquiv.symm (gaussianIdealUnitEquiv p)).1 - 1)
  rw [gaussianIdealUnitLattice_norm]

/-- The literal nonzero lattice sum is four times the literal ideal sum. -/
theorem gaussianLattice_tsum_eq_four_mul {β : ℝ} (hβ : 1 < β) :
    (∑' v : NonzeroGaussianLattice, (1 : ℝ) / (β ^ gaussianLatticeNorm v.1 - 1)) =
      4 * idealLambertValue GaussianNumberField β := by
  let f : NonzeroIntegralIdeal GaussianNumberField → ℝ :=
    fun I => 1 / (β ^ Ideal.absNorm I.1 - 1)
  have hprod : Summable
      (fun p : NonzeroIntegralIdeal GaussianNumberField × (𝓞 GaussianNumberField)ˣ => f p.1) :=
    summable_gaussianIdealUnitLambert hβ
  calc
    _ = ∑' v : NonzeroGaussianLattice,
        f (gaussianPrincipalIdeal (gaussianLatticeIntegersEquiv v)) := by
      apply tsum_congr
      intro v
      simp only [f, gaussianLattice_principal_norm]
    _ = ∑' x : NonzeroGaussianInteger, f (gaussianPrincipalIdeal x) :=
      gaussianLatticeIntegersEquiv.tsum_eq (fun x : NonzeroGaussianInteger =>
        f (gaussianPrincipalIdeal x))
    _ = ∑' p : NonzeroIntegralIdeal GaussianNumberField × (𝓞 GaussianNumberField)ˣ,
        f (gaussianPrincipalIdeal (gaussianIdealUnitEquiv p)) :=
      (gaussianIdealUnitEquiv.tsum_eq (fun x : NonzeroGaussianInteger =>
        f (gaussianPrincipalIdeal x))).symm
    _ = ∑' p : NonzeroIntegralIdeal GaussianNumberField × (𝓞 GaussianNumberField)ˣ,
        f p.1 := by
      apply tsum_congr
      intro p
      rw [show gaussianIdealUnitEquiv p = gaussianIdealUnitElement p from rfl,
        gaussianIdealUnitElement_principal]
    _ = ∑' I : NonzeroIntegralIdeal GaussianNumberField,
        ∑' _u : (𝓞 GaussianNumberField)ˣ, f I := hprod.tsum_prod
    _ = ∑' I : NonzeroIntegralIdeal GaussianNumberField, 4 * f I := by
      apply tsum_congr
      intro I
      simp [tsum_fintype, gaussianIntegerRingUnits_card, nsmul_eq_mul]
    _ = _ := by rw [tsum_mul_left]; rfl

/-- The Gaussian identity in Corollary, valid at every real argument greater than one.
-/
theorem idealLambertValue_gaussian_eq_lattice {β : ℝ} (hβ : 1 < β) :
    idealLambertValue GaussianNumberField β = gaussianLatticeValue β := by
  unfold gaussianLatticeValue
  simp_rw [← gaussianLatticeNorm_eq_toNat]
  rw [gaussianLattice_tsum_eq_four_mul hβ]
  ring

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.gaussianIdealUnitEquiv
#print axioms LambertDigits.Applications.Classical.summable_gaussianLattice
#print axioms LambertDigits.Applications.Classical.gaussianLattice_tsum_eq_four_mul
#print axioms LambertDigits.Applications.Classical.idealLambertValue_gaussian_eq_lattice
