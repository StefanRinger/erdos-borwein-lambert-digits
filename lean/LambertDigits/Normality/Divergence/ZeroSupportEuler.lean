import LambertDigits.Normality.Divergence.ZeroSupportBasics
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Ring

/-! # The actual support density for the divergence data -/

noncomputable section
open Filter Finset LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
def supportTerm {a : ℕ} (d : MStarDataDiv a) (p v : ℕ) : ℝ :=
  if d.localFactor p v ≠ 0 then ((p : ℝ)⁻¹) ^ v else 0

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem prime_inv_lt_one {p : ℕ} (hp : Nat.Prime p) : ‖(p : ℝ)⁻¹‖ < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp0)]
  exact (inv_lt_one₀ hp0).mpr (by exact_mod_cast hp.one_lt)

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem supportTerm_nonneg {a : ℕ} (d : MStarDataDiv a) (p v : ℕ) :
    0 ≤ supportTerm d p v := by
  unfold supportTerm
  split_ifs <;> positivity

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem supportTerm_le_geometric {a : ℕ} (d : MStarDataDiv a) (p v : ℕ) :
    supportTerm d p v ≤ ((p : ℝ)⁻¹) ^ v := by
  unfold supportTerm
  split_ifs
  · exact le_rfl
  · positivity

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem supportTerm_summable {a p : ℕ} (d : MStarDataDiv a) (hp : Nat.Prime p) :
    Summable (supportTerm d p) :=
  (summable_geometric_of_norm_lt_one (prime_inv_lt_one hp)).of_nonneg_of_le
    (supportTerm_nonneg d p) (supportTerm_le_geometric d p)

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem supportTerm_zero {a p : ℕ} (d : MStarDataDiv a) (hp : Nat.Prime p) :
    supportTerm d p 0 = 1 := by
  simp [supportTerm, d.localFactor_zero_ne_zero hp]

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem supportTerm_one {a p : ℕ} (d : MStarDataDiv a) (hp : Nat.Prime p)
    (hS : p ∉ d.S₀) : supportTerm d p 1 = (p : ℝ)⁻¹ := by
  simp [supportTerm, d.localFactor_one_ne_zero hp hS]

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem localSupportFactor_pos {a p : ℕ} (d : MStarDataDiv a) (hp : Nat.Prime p) :
    0 < localSupportFactor d p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hi : (p : ℝ)⁻¹ < 1 := by
    exact (inv_lt_one₀ hp0).mpr (by exact_mod_cast hp.one_lt)
  have hsum : 1 ≤ ∑' v : ℕ, supportTerm d p v := by
    rw [← supportTerm_zero d hp]
    exact (supportTerm_summable d hp).le_tsum 0 (fun v _ => supportTerm_nonneg d p v)
  exact mul_pos (sub_pos.mpr hi) (lt_of_lt_of_le zero_lt_one hsum)

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem localSupportFactor_le_one {a p : ℕ} (d : MStarDataDiv a) (hp : Nat.Prime p) :
    localSupportFactor d p ≤ 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hi : (p : ℝ)⁻¹ < 1 := by
    exact (inv_lt_one₀ hp0).mpr (by exact_mod_cast hp.one_lt)
  have hsum := (supportTerm_summable d hp).tsum_le_tsum
    (supportTerm_le_geometric d p)
    (summable_geometric_of_norm_lt_one (prime_inv_lt_one hp))
  change (1 - (p : ℝ)⁻¹) * (∑' v : ℕ, supportTerm d p v) ≤ 1
  calc
    _ ≤ (1 - (p : ℝ)⁻¹) * (∑' v : ℕ, ((p : ℝ)⁻¹) ^ v) :=
      mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hi.le)
    _ = 1 := by
      rw [tsum_geometric_of_norm_lt_one (prime_inv_lt_one hp)]
      exact mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hi))

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem localSupportFactor_ge_one_sub_inv_sq {a p : ℕ} (d : MStarDataDiv a)
    (hp : Nat.Prime p) (hS : p ∉ d.S₀) :
    1 - ((p : ℝ)⁻¹) ^ 2 ≤ localSupportFactor d p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hi : (p : ℝ)⁻¹ < 1 := by
    exact (inv_lt_one₀ hp0).mpr (by exact_mod_cast hp.one_lt)
  have hsum : 1 + (p : ℝ)⁻¹ ≤ ∑' v : ℕ, supportTerm d p v := by
    have hh := (supportTerm_summable d hp).sum_le_tsum (range 2)
      (fun v _ => supportTerm_nonneg d p v)
    simpa [Finset.sum_range_succ, supportTerm_zero d hp, supportTerm_one d hp hS] using hh
  calc
    1 - ((p : ℝ)⁻¹) ^ 2 = (1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹) := by ring
    _ ≤ localSupportFactor d p :=
      mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hi.le)

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem summable_localSupportFactor_sub_one {a : ℕ} (d : MStarDataDiv a) :
    Summable (fun p : Nat.Primes => localSupportFactor d (p : ℕ) - 1) := by
  have hprime : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ)⁻¹ ^ 2) := by
    simpa only [inv_pow, Function.comp_def] using
      ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide : 1 < 2)).comp_injective
        (i := fun p : Nat.Primes => (p : ℕ)) Subtype.val_injective
  apply hprime.of_norm_bounded_eventually
  have hS : ∀ᶠ p : Nat.Primes in cofinite, (p : ℕ) ∉ d.S₀ :=
    Subtype.val_injective.tendsto_cofinite.eventually d.S₀.eventually_cofinite_notMem
  filter_upwards [hS] with p hp
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (localSupportFactor_le_one d p.property))]
  have hl := localSupportFactor_ge_one_sub_inv_sq d p.property hp
  linarith

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem supportEuler_hasProd {a : ℕ} (d : MStarDataDiv a) :
    HasProd (fun p : Nat.Primes => localSupportFactor d (p : ℕ))
      (Real.exp (∑' p : Nat.Primes, Real.log (localSupportFactor d (p : ℕ)))) := by
  have hl : Summable (fun p : Nat.Primes => Real.log (localSupportFactor d (p : ℕ))) := by
    apply (Real.summable_log_one_add_of_summable
      (summable_localSupportFactor_sub_one d)).congr
    intro p
    congr 1
    ring
  exact Real.hasProd_of_hasSum_log (fun p => localSupportFactor_pos d p.property) hl.hasSum

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem eulerSupportDensity_pos {a : ℕ} (d : MStarDataDiv a) :
    0 < eulerSupportDensity d := by
  rw [eulerSupportDensity, (supportEuler_hasProd d).tprod_eq]
  exact Real.exp_pos _

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem eulerSupportDensity_le_one {a : ℕ} (d : MStarDataDiv a) :
    eulerSupportDensity d ≤ 1 := by
  have hp := supportEuler_hasProd d
  rw [eulerSupportDensity, hp.tprod_eq]
  apply le_of_tendsto hp
  exact Eventually.of_forall (fun s => prod_le_one₀
    (fun p _ => (localSupportFactor_pos d p.property).le)
    (fun p _ => localSupportFactor_le_one d p.property))

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem localSupportFactor_eq_one_of_nonzero {a p : ℕ} (d : MStarDataDiv a)
    (hp : Nat.Prime p) (h : ∀ v : ℕ, d.localFactor p v ≠ 0) :
    localSupportFactor d p = 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hi : (p : ℝ)⁻¹ < 1 := by
    exact (inv_lt_one₀ hp0).mpr (by exact_mod_cast hp.one_lt)
  have hf : (fun v : ℕ => if d.localFactor p v ≠ 0 then ((p : ℝ)⁻¹) ^ v else 0) =
      fun v => ((p : ℝ)⁻¹) ^ v := by
    funext v
    exact if_pos (h v)
  unfold localSupportFactor
  rw [hf]
  rw [tsum_geometric_of_norm_lt_one (prime_inv_lt_one hp)]
  exact mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hi))

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem MStarDataDiv.localFactor_ne_zero_of_full_support {a : ℕ} (d : MStarDataDiv a)
    (h : ∀ n : ℕ, 0 < n → d.coeff n ≠ 0) {p : ℕ} (hp : Nat.Prime p) (v : ℕ) :
    d.localFactor p v ≠ 0 := by
  have hh := (d.coeff_ne_zero_iff (p ^ v)).mp (h (p ^ v) (pow_pos hp.pos v)) p hp
  simpa only [Nat.factorization_pow_self hp] using hh

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem eulerSupportDensity_eq_one_of_full_support {a : ℕ} (d : MStarDataDiv a)
    (h : ∀ n : ℕ, 0 < n → d.coeff n ≠ 0) : eulerSupportDensity d = 1 := by
  unfold eulerSupportDensity
  have hf : (fun p : Nat.Primes => localSupportFactor d (p : ℕ)) = fun _ => (1 : ℝ) := by
    funext p
    exact localSupportFactor_eq_one_of_nonzero d p.property
      (d.localFactor_ne_zero_of_full_support h p.property)
  rw [hf, tprod_one]

/-- Paper: lem:zero:support (Lemma 6.1). Copied support argument for the divergence data. -/
theorem supportDensity_eq_euler_of_full_support {a : ℕ} {g : ℕ → ℤ}
    (d : MStarDataDiv a) (hd : ∀ n : ℕ, 0 < n → g n = d.coeff n)
    (hg : ∀ n : ℕ, 0 < n → g n ≠ 0) : supportDensity g = eulerSupportDensity d := by
  have hcoeff : ∀ n : ℕ, 0 < n → d.coeff n ≠ 0 := by
    intro n hn
    rw [← hd n hn]
    exact hg n hn
  rw [supportDensity_eq_one_of_nonzero hg, eulerSupportDensity_eq_one_of_full_support d hcoeff]

#check @supportTerm
#print axioms supportTerm
#check @prime_inv_lt_one
#print axioms prime_inv_lt_one
#check @supportTerm_nonneg
#print axioms supportTerm_nonneg
#check @supportTerm_le_geometric
#print axioms supportTerm_le_geometric
#check @supportTerm_summable
#print axioms supportTerm_summable
#check @supportTerm_zero
#print axioms supportTerm_zero
#check @supportTerm_one
#print axioms supportTerm_one
#check @localSupportFactor_pos
#print axioms localSupportFactor_pos
#check @localSupportFactor_le_one
#print axioms localSupportFactor_le_one
#check @localSupportFactor_ge_one_sub_inv_sq
#print axioms localSupportFactor_ge_one_sub_inv_sq
#check @summable_localSupportFactor_sub_one
#print axioms summable_localSupportFactor_sub_one
#check @supportEuler_hasProd
#print axioms supportEuler_hasProd
#check @eulerSupportDensity_pos
#print axioms eulerSupportDensity_pos
#check @eulerSupportDensity_le_one
#print axioms eulerSupportDensity_le_one
#check @localSupportFactor_eq_one_of_nonzero
#print axioms localSupportFactor_eq_one_of_nonzero
#check @MStarDataDiv.localFactor_ne_zero_of_full_support
#print axioms MStarDataDiv.localFactor_ne_zero_of_full_support
#check @eulerSupportDensity_eq_one_of_full_support
#print axioms eulerSupportDensity_eq_one_of_full_support
#check @supportDensity_eq_euler_of_full_support
#print axioms supportDensity_eq_euler_of_full_support

end LambertDigits.Normality.Divergence
