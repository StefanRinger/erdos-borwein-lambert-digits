import LambertDigits.Normality.Divergence.ZeroRelativeLaws
import LambertDigits.Normality.Divergence.ZeroWindowGeometry

/-! # The literal uniform comparison of Lemma on active scales
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
open LambertDigits.Resonance.ZeroBlocks LambertDigits.Resonance.Geometry LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.DiscreteDistribution LambertDigits.Arithmetic.Model.ModelImport
open LambertDigits.Arithmetic.Model.ModelLargeAtoms LambertDigits.Sieve.RelativeSieve

namespace ZeroWindow

/-- Paper: lem:zero:laws (Lemma F.23). An arbitrary bounded core test,
with the printed relative constant and a single explicit arithmetic remainder.
-/
theorem coreLawLiteral {a : ℕ} (f : ZeroWindow) (d : MStarDataDiv a)
    (N : ℝ) (k u : ℕ) (hsieve : f.SieveSetup N k u)
    (s : Fin (supportModulus f.w)) (T : Finset ℕ)
    (hTS : T ⊆ Ioc 0 f.S) (hT : 0 < T.card) (hTk : T.card ≤ 2 * k)
    (F : (↥(f.primeWindow d) → Offset T → ℕ) → ℝ)
    (hF : ∀ v, 0 ≤ F v ∧ F v ≤ 1)
    (hcut : ∀ v ∈ (patternsSupport (I := Offset T) (J := ↥(f.primeWindow d))),
      F v ≠ 0 → ∀ j : Offset T,
        (patternsProduct T (f.primeWindow d) v j : ℝ) ≤ f.cut) :
    |(arithmeticPrimePatternsLaw N (supportModulus f.w) T (f.primeWindow d)
        s (hsieve.sample_nonempty s)).mean F -
      (primeIndependentBernoulli T (f.primeWindow d)
        (fun p => (f.primeWindow_prime d p.val p.property).pos)).mean F| ≤
      literalSieveEpsilon k *
        (primeIndependentBernoulli T (f.primeWindow d)
          (fun p => (f.primeWindow_prime d p.val p.property).pos)).mean F +
        f.tupleRemainder N k := by
  have hN1 : 1 ≤ N := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 6)).trans hsieve.N_large
  have hdegree : (T.card : ℝ) * (1 / (4 * (k : ℝ))) ≤ 1 / 2 := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hsieve.k_pos)
    have hcard : (T.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hTk
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (k : ℝ))).mpr
    nlinarith
  have hh := bernoulliCoreTestRelativeLiteral N f.z f.w (supportModulus f.w)
    k u f.S T (f.primeWindow d) s (hsieve.sample_nonempty s)
    (supportModulus_pos f.w) hsieve.k_pos hsieve.u_large hsieve.N_large
    hsieve.class_size (by exact_mod_cast hsieve.z_pos) hsieve.level
    hsieve.w_large hsieve.offset_size hT hTk
    (fun j hj => (mem_Ioc.mp (hTS hj)).2) (hsieve.prime_conditions d) F hF
    (by
      intro v hv hbig
      by_contra hne
      have hsite (j : Offset T) : (patternsProduct T (f.primeWindow d) v j : ℝ) ≤
          N ^ (1 / (4 * (k : ℝ))) := by
        rw [← hsieve.cut_eq]
        exact hcut v hv hne j
      exact (not_le_of_gt hbig) (rad_core_le_of_site_le N (1 / (4 * (k : ℝ)))
        T (f.primeWindow d) hN1 v (mem_patterns_support_iff v |>.mp hv) hsite hdegree))
  have hpow := pow_le_pow_right₀ hsieve.log_bound (by omega : 2 * T.card + 1 ≤ 4 * k + 1)
  have hmul := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ 3 * (supportModulus f.w : ℝ) * N ^ (-1 / 4 : ℝ) by positivity)
  exact hh.trans (by unfold tupleRemainder; linarith)

end ZeroWindow

/-- Paper: lem:zero:laws (Lemma F.23). One natural-scale threshold works
for all residue classes, selected sites, and bounded tests of the exact cores.
-/
theorem literalCoreLawEventually {a c r t L : ℕ} (d : MStarDataDiv a)
    {ε η : ℝ} (hc : 2 ≤ c) (ht : 1 ≤ t) (hη : 0 < η) (hL : 22 ≤ L) :
    ∀ᶠ N : ℕ in atTop,
      let f := paperWindow d c r t ε η L N
      ∀ s : Fin (supportModulus f.w), ∀ T : Finset ℕ,
        T ⊆ Ioc 0 f.S → 0 < T.card → T.card ≤ 2 * Parameter.order L →
        ∀ F : (↥(f.primeWindow d) → Offset T → ℕ) → ℝ,
          (∀ v, 0 ≤ F v ∧ F v ≤ 1) →
          (∀ v ∈ (patternsSupport (I := Offset T) (J := ↥(f.primeWindow d))),
            F v ≠ 0 → ∀ j : Offset T,
              (patternsProduct T (f.primeWindow d) v j : ℝ) ≤ f.cut) →
          ∀ hSample : (probe (N : ℝ) (supportModulus f.w) s).Nonempty,
          |(arithmeticPrimePatternsLaw (N : ℝ) (supportModulus f.w) T
              (f.primeWindow d) s hSample).mean F -
            (primeIndependentBernoulli T (f.primeWindow d)
              (fun p => (f.primeWindow_prime d p.val p.property).pos)).mean F| ≤
            literalSieveEpsilon (Parameter.order L) *
              (primeIndependentBernoulli T (f.primeWindow d)
                (fun p => (f.primeWindow_prime d p.val p.property).pos)).mean F +
              zeroCoreRemainder d.P₀ (Parameter.order L) N := by
  filter_upwards [paperWindow_sieveSetup_eventually d hc ht hη hL,
    eventually_zeroTupleRemainder_le_core d.P₀ (Parameter.order L)] with N hsieve hR
  dsimp only
  intro s T hTS hT hTk F hF hcut hSample
  have h := (paperWindow d c r t ε η L N).coreLawLiteral d (N : ℝ)
    (Parameter.order L) (Parameter.level L) hsieve s T hTS hT hTk F hF hcut
  have hR' : (paperWindow d c r t ε η L N).tupleRemainder (N : ℝ) (Parameter.order L) ≤
      zeroCoreRemainder d.P₀ (Parameter.order L) N := by
    simpa only [ZeroWindow.tupleRemainder, paperWindow, zeroTupleRemainder,
      zeroSupportModulus] using hR
  exact h.trans (add_le_add le_rfl hR')

/-- Paper: lem:zero:laws (Lemma F.23). The printed additive remainder
vanishes after exactly S^(2k+1) possible site tests.
-/
theorem literalCoreRemainder_tendsto_zero {P : Set ℕ}
    (hdiv : ActivePrimeDivergence P) {B : ℕ} (hB : 2 ≤ B)
    {η : ℝ} (hη : 0 < η) (k : ℕ) :
    Tendsto (fun N : ℕ => (zeroSiteCount P B η N : ℝ) ^ (2 * k + 1) *
      zeroCoreRemainder P k N) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun N => by
    unfold zeroCoreRemainder
    positivity)) ?_ (zeroCoreRemainder_weighted_tendsto_zero hdiv hB hη k (2 * k + 1))
  exact Eventually.of_forall (fun N => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _)
    (by unfold zeroCoreRemainder; positivity))

#check @ZeroWindow.coreLawLiteral
#check @literalCoreLawEventually
#check @literalCoreRemainder_tendsto_zero
#print axioms ZeroWindow.coreLawLiteral
#print axioms literalCoreLawEventually
#print axioms literalCoreRemainder_tendsto_zero

end LambertDigits.Normality.Divergence
