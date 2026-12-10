import LambertDigits.Sieve.IntegerShifts
import LambertDigits.Sieve.Uniform

/-!
# Finitely many prime classes without an additional error factor

Each prime is assigned exactly one color. Embedding a prime row sets
all other color coordinates to zero. For independent Poisson variables,
this is exactly equivalent to Poisson mean zero at those coordinates;
the column sums therefore have the desired separate means. All colors,
including empty classes, remain in the product.
-/

noncomputable section
open Finset
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Sieve.PrimeClasses
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.ModelImport LambertDigits.Arithmetic.Model.DiscreteDistribution

variable {I B J : Type} [Fintype I] [Fintype B] [Fintype J]

/-- A prime row receives exactly one active color. -/
def colorEmbedding (b : B) (v : I → ℕ) : I × B → ℕ :=
  fun ib => if ib.2 = b then v ib.1 else 0

omit [Fintype I] [Fintype B] in
theorem color_embedding_injective (b : B) :
    Function.Injective (colorEmbedding (I := I) b) := by
  intro v w h
  funext i
  have hi := congrFun h (i, b)
  simpa [colorEmbedding] using hi

/-- Embedding independent Poisson variables gives exactly an independent
product whose means vanish outside the active color. -/
theorem poisson_color_embedding (μ : ℝ) (hμ : 0 ≤ μ) (b : B) :
    (productLaw (fun _ : I => poissonDistribution μ hμ)).image
      (colorEmbedding b) =
    productLaw (fun ib : I × B =>
      poissonDistribution (if ib.2 = b then μ else 0) (by split_ifs <;> positivity)) := by
  apply ext_mass
  intro w
  by_cases hw : ∀ ib : I × B, ib.2 ≠ b → w ib = 0
  · let v : I → ℕ := fun i => w (i, b)
    have hpre : colorEmbedding b v = w := by
      funext ib
      rcases ib with ⟨i, c⟩
      by_cases hc : c = b
      · subst c
        simp [colorEmbedding, v]
      · simp [colorEmbedding, hc, hw (i, c) hc]
    have hmass : ((productLaw (fun _ : I => poissonDistribution μ hμ)).image
        (colorEmbedding b)).mass w =
          (productLaw (fun _ : I => poissonDistribution μ hμ)).mass v := by
      rw [image_mass, tsum_eq_single v]
      · simp only [hpre, if_true]
      · intro u hu
        have hne : colorEmbedding b u ≠ w := by
          intro heq
          exact hu (color_embedding_injective b (heq.trans hpre.symm))
        simp only [hne, if_false]
    rw [hmass]
    change (∏ i : I, PaperParameter.poissonMass μ (v i)) =
      ∏ ib : I × B, PaperParameter.poissonMass
        (if ib.2 = b then μ else 0) (w ib)
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i hi
    symm
    rw [Finset.prod_eq_single b]
    · simp [v]
    · intro c hc hcb
      simp [hcb, hw (i, c) hcb, ModelPoisson.poisson_mass_mean_zero]
    · simp
  · obtain ⟨ib, hib⟩ := not_forall.mp hw
    obtain ⟨hb, hwib⟩ := Classical.not_imp.mp hib
    have hno (v : I → ℕ) : colorEmbedding b v ≠ w := by
      intro heq
      have h := congrFun heq ib
      simp only [colorEmbedding, hb, if_false] at h
      exact hwib h.symm
    have hzero : ((productLaw (fun _ : I => poissonDistribution μ hμ)).image
        (colorEmbedding b)).mass w = 0 := by
      simp only [image_mass, hno, if_false, tsum_zero]
    rw [hzero]
    change 0 = ∏ jb : I × B, PaperParameter.poissonMass
      (if jb.2 = b then μ else 0) (w jb)
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ ib)
    simp [hb, ModelPoisson.poisson_mass_mean_zero, hwib]

/-- Independent prime rows are summed separately by color. The means may
differ from prime to prime and may also be zero. -/
theorem poisson_class_sums (μ : J → ℝ) (hμ : ∀ j, 0 ≤ μ j) (farbe : J → B) :
    (productLaw (fun j : J => productLaw
      (fun _ : I => poissonDistribution (μ j) (hμ j)))).image
        (fun z : J → I → ℕ => fun ib : I × B =>
          ∑ j : J, if ib.2 = farbe j then z j ib.1 else 0) =
      productLaw (fun ib : I × B =>
        poissonDistribution (∑ j : J, if ib.2 = farbe j then μ j else 0)
          (by
            apply sum_nonneg
            intro j _hj
            split_ifs
            · exact hμ j
            · exact le_rfl)) := by
  let μ' : J → I × B → ℝ := fun j ib => if ib.2 = farbe j then μ j else 0
  have hμ' : ∀ j ib, 0 ≤ μ' j ib := by
    intro j ib
    dsimp only [μ']
    split_ifs
    · exact hμ j
    · exact le_rfl
  have hbild : (productLaw (fun j : J => productLaw
      (fun _ : I => poissonDistribution (μ j) (hμ j)))).image
        (fun z : J → I → ℕ => fun j : J => colorEmbedding (farbe j) (z j)) =
      productLaw (fun j : J => productLaw
        (fun ib : I × B => poissonDistribution (μ' j ib) (hμ' j ib))) := by
    rw [product_law_image_components]
    congr 1
    funext j
    exact poisson_color_embedding (μ j) (hμ j) (farbe j)
  calc
    _ = ((productLaw (fun j : J => productLaw
        (fun _ : I => poissonDistribution (μ j) (hμ j)))).image
          (fun z : J → I → ℕ => fun j : J => colorEmbedding (farbe j) (z j))).image
            (fun z : J → I × B → ℕ => fun ib => ∑ j, z j ib) := by
      rw [image_composition]
      rfl
    _ = (productLaw (fun j : J => productLaw
        (fun ib : I × B => poissonDistribution (μ' j ib) (hμ' j ib)))).image
          (fun z : J → I × B → ℕ => fun ib => ∑ j, z j ib) := by rw [hbild]
    _ = _ := ModelPoisson.poisson_independent_column_sums μ' hμ'

/-- The full independent Poisson field before any summation maps. -/
def primePoissonLaw (T P : Finset ℕ) :
    DiscreteDistribution (↥P → Offset T → ℕ) :=
  productLaw (fun p : ↥P => productLaw
    (fun _ : Offset T => poissonDistribution (p.val : ℝ)⁻¹ (by positivity)))

/-- The actual colored summation map of the full prime pattern. -/
def colorSum (T P : Finset ℕ) (farbe : ↥P → B)
    (v : ↥P → Offset T → ℕ) : Offset T × B → ℕ :=
  fun tb => ∑ p : ↥P, if tb.2 = farbe p then v p tb.1 else 0

/-- The arithmetic colored counts: exactly the sum of the selected prime
divisibility indicators in the corresponding class. -/
def colorCount (T P : Finset ℕ) (farbe : ↥P → B) (n : ℕ) : Offset T × B → ℕ :=
  colorSum T P farbe (primePatterns T P n)

/-- The mean of each prime class, including empty classes. -/
def colorMean (P : Finset ℕ) (farbe : ↥P → B) (b : B) : ℝ :=
  ∑ p : ↥P, if b = farbe p then (p.val : ℝ)⁻¹ else 0

omit [Fintype B] in
theorem color_mean_nonneg (P : Finset ℕ) (farbe : ↥P → B) (b : B) :
    0 ≤ colorMean P farbe b := by
  unfold colorMean
  apply sum_nonneg
  intro p hp
  split_ifs <;> positivity

def colorPoissonLaw (T P : Finset ℕ) (farbe : ↥P → B) :
    DiscreteDistribution (Offset T × B → ℕ) :=
  productLaw (fun tb : Offset T × B =>
    poissonDistribution (colorMean P farbe tb.2) (color_mean_nonneg P farbe tb.2))

/-- After separation by color, the entire Poisson product remains independent. -/
theorem prime_poisson_image_color_sum (T P : Finset ℕ) (farbe : ↥P → B) :
    (primePoissonLaw T P).image (colorSum T P farbe) = colorPoissonLaw T P farbe :=
  poisson_class_sums (fun p : ↥P => (p.val : ℝ)⁻¹) (fun p => by positivity) farbe

/-- Poissonizing the full reference prime vector costs only the prime square
sum already present. Colors do not enter. -/
theorem reference_prime_patterns_poisson_tv (T P : Finset ℕ) {xi : ℝ}
    (hxi : 2 ≤ xi) (hT : (T.card : ℝ) ≤ xi ^ 3)
    (hP : ∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ))
    (hdiam : ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12) :
    (referencePrimePatternsLaw T P (fun p => (hP p.val p.property).1.pos)).totalvariation
      (primePoissonLaw T P) ≤ 2 * xi ^ 6 / (xi ^ 12 - 1) := by
  let hpos : ∀ p : ↥P, 0 < p.val := fun p => (hP p.val p.property).1.pos
  let r : ↥P → DiscreteDistribution (Offset T → ℕ) := fun p =>
    (ModelOnePrime.uniformResidueClass p.val (hpos p)).image
      (ModelOnePrime.residueClassesIndicator (fun t : Offset T => site p.val (hpos p) t.val))
  let q : ↥P → DiscreteDistribution (Offset T → ℕ) := fun p =>
    productLaw (fun _ : Offset T => poissonDistribution (p.val : ℝ)⁻¹ (by positivity))
  change (productLaw r).totalvariation (productLaw q) ≤ _
  calc
    _ ≤ ∑ p : ↥P, (r p).totalvariation (q p) := total_variation_product_law_le r q
    _ ≤ ∑ p : ↥P, (T.card : ℝ) ^ 2 / (p.val : ℝ) ^ 2 := by
      apply sum_le_sum
      intro p hp
      have hh := ModelOnePrime.residue_classes_total_variation_le (hpos p)
        (fun t : Offset T => site p.val (hpos p) t.val)
        (site_offset_injective T p.val (hpos p)
          (fun t ht u hu => (hdiam t ht u hu).trans (hP p.val p.property).2))
      simpa only [r, q, ModelOnePrime.poissonLaw, product_law_nat_eq,
        Fintype.card_coe] using hh
    _ ≤ _ := (Finset.sum_coe_sort P
      (fun p : ℕ => (T.card : ℝ) ^ 2 / (p : ℝ) ^ 2)).le.trans
        (prime_comparison_square_sum_xi_paper P T.card hxi hT (fun p hp => (hP p hp).2))

/-- Every color summation map contracts the same global prime vector total
variation. No separate coupling per color or color factor is used. -/
theorem color_tv_le_prime_tv (N : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty) (farbe : ↥P → B) :
    ((uniformFinsetLaw (probe N Q s) hS).image (colorCount T P farbe)).totalvariation
      (colorPoissonLaw T P farbe) ≤
      (arithmeticPrimePatternsLaw N Q T P s hS).totalvariation (primePoissonLaw T P) := by
  rw [← prime_poisson_image_color_sum T P farbe]
  have hbild : (arithmeticPrimePatternsLaw N Q T P s hS).image (colorSum T P farbe) =
      (uniformFinsetLaw (probe N Q s) hS).image (colorCount T P farbe) := by
    unfold arithmeticPrimePatternsLaw colorCount
    rw [image_composition]
  rw [← hbild]
  exact total_variation_image_le _ _ _

/-- The small-atom total variation estimate on the complete pattern space.
The same established reference large-atom rate applies before any projection. -/
theorem prime_patterns_tv_le_small_atoms (N xi : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (s : Fin Q) (hS : (probe N Q s).Nonempty)
    (hN : 1 < N) (hxi : 15 ≤ xi) (hT : (T.card : ℝ) ≤ xi ^ 3)
    (hWindowRange : modelPrimeWeightThreshold ≤ modelWindowEnd N xi)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ modelWindowEnd N xi)
    (hdiam : ∀ p ∈ P, ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < (p : ℝ)) :
    (arithmeticPrimePatternsLaw N Q T P s hS).totalvariation
      (referencePrimePatternsLaw T P (fun p => (hP p.val p.property).1.pos)) ≤
      smallAtomDeviation N Q T P s hS (fun p => (hP p.val p.property).1.pos) +
        Real.exp (-(xi ^ 3)) := by
  let hpos : ∀ p : ↥P, 0 < p.val := fun p => (hP p.val p.property).1.pos
  let G : (↥P → Offset T → ℕ) → Prop :=
    fun v => ModelLargeAtoms.core (fun p : ↥P => (p.val : ℝ)) v ≤ N ^ (1 / 2 : ℝ)
  let hNorm : ∀ p : ↥P, (Fintype.card (Offset T) : ℝ) / (p.val : ℝ) ≤ 1 :=
    fun p => ModelOnePrime.residue_classes_intensity_le_one (hpos p)
      (fun t : Offset T => site p.val (hpos p) t.val)
      (site_offset_injective T p.val (hpos p) (hdiam p.val p.property))
  have hTail : (referencePrimePatternsLaw T P hpos).eventMass (fun v => ¬G v) ≤
      Real.exp (-(xi ^ 3)) := by
    rw [reference_prime_patterns_eq_categorical T P hpos hdiam]
    have hh := ModelLargeAtoms.reference_large_atoms_paper (I := Offset T) P hN hxi
      (by simpa only [Fintype.card_coe] using hT) hWindowRange hP hNorm
    simpa only [G, not_le] using hh
  exact (total_variation_le_small_atoms
    (arithmeticPrimePatternsLaw N Q T P s hS)
      (referencePrimePatternsLaw T P hpos) G).trans (add_le_add le_rfl hTail)

/-- The same appendix majorant applies to the full independent Poisson field,
hence before summation and before any selection of prime classes. -/
theorem prime_poisson_tv_le_model_error_of_small_atoms
    (N xi : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty) (hN : 1 < N) (hxi : 15 ≤ xi)
    (hlog : 1 ≤ 2 * Real.log N) (hQ : (Q : ℝ) ≤ N ^ (1 / 8 : ℝ))
    (hT : (T.card : ℝ) ≤ xi ^ 3)
    (hWindowRange : modelPrimeWeightThreshold ≤ modelWindowEnd N xi)
    (hdiam : ∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12)
    (hP : ∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
      (p : ℝ) ≤ modelWindowEnd N xi)
    (hsmall : smallAtomDeviation N Q T P s hS
        (fun p => (hP p.val p.property).1.pos) ≤
      (1 / 2 : ℝ) * Real.exp (-(xi ^ 3)) +
        3 * (Q : ℝ) * N ^ (-1 / 4 : ℝ) * (2 * Real.log N) ^ (2 * T.card + 1)) :
    (arithmeticPrimePatternsLaw N Q T P s hS).totalvariation
      (primePoissonLaw T P) ≤ modelErrorAppendix N xi := by
  let r := referencePrimePatternsLaw T P (fun p => (hP p.val p.property).1.pos)
  have hprim := prime_patterns_tv_le_small_atoms N xi Q T P s hS hN hxi hT hWindowRange
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.2⟩)
    (fun p hp t ht u hu => (hdiam t ht u hu).trans (hP p hp).2.1)
  have hpois := reference_prime_patterns_poisson_tv T P (by linarith : 2 ≤ xi) hT
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) hdiam
  have htri := total_variation_triangle
    (arithmeticPrimePatternsLaw N Q T P s hS) r (primePoissonLaw T P)
  have hrest := LambertDigits.Sieve.small_atoms_remainder_le (by linarith : 0 < N) hlog hQ hT
  have hexp := Real.exp_pos (-(xi ^ 3))
  dsimp only [r] at htri
  unfold modelErrorAppendix
  simp only [Real.rpow_eq_pow]
  linarith only [hprim, hpois, htri, hsmall, hrest, hexp]

/-- The whole colored coupling has the actual source and the full independent
product with the respective class means as its marginal laws. -/
structure ColorModelCoupling (N xi : ℝ) (Q : ℕ) (T P : Finset ℕ)
    (farbe : ↥P → B) (s : Fin Q) where
  law : DiscreteDistribution (ℕ × (Offset T × B → ℕ))
  arith_marginal : ∀ n, (∑' z, law.mass (n, z)) =
    if n ∈ probe N Q s then (1 : ℝ) / (probe N Q s).card else 0
  poisson_marginal : ∀ z, (∑' n, law.mass (n, z)) =
    ∏ tb : Offset T × B, PaperParameter.poissonMass (colorMean P farbe tb.2) (z tb)
  error : law.eventMass (fun nz => colorCount T P farbe nz.1 ≠ nz.2) ≤ 4 / xi ^ 4

/-- A single coupling of the entire prime vector controls every finite
partition into classes. Fiber lifting and product independence are included. -/
theorem color_coupling_of_prime_tv (N xi : ℝ) (Q : ℕ) (T P : Finset ℕ) (s : Fin Q)
    (hS : (probe N Q s).Nonempty) (farbe : ↥P → B)
    (hTV : (arithmeticPrimePatternsLaw N Q T P s hS).totalvariation
      (primePoissonLaw T P) ≤ 4 / xi ^ 4) :
    Nonempty (ColorModelCoupling N xi Q T P farbe s) := by
  let p := (uniformFinsetLaw (probe N Q s) hS).image (colorCount T P farbe)
  let q := colorPoissonLaw T P farbe
  have hfarb : p.totalvariation q ≤ 4 / xi ^ 4 :=
    (color_tv_le_prime_tv N Q T P s hS farbe).trans hTV
  obtain ⟨L, hlinks, hrechts, hfehler⟩ := coupling_exists_of_total_variation_le p q hfarb
  have hFaser : ∀ v : Offset T × B → ℕ, (∑' z, L.mass (v, z)) =
      (fiberCount (probe N Q s) (colorCount T P farbe) v : ℝ) / (probe N Q s).card := by
    intro v
    rw [← image_fst_mass, hlinks]
    exact uniform_finset_law_image_mass (probe N Q s) hS (colorCount T P farbe) v
  let H := uniformFiberLift (probe N Q s) hS (colorCount T P farbe) L hFaser
  refine ⟨{
    law := H.law
    arith_marginal := H.firstMarginalDistribution
    poisson_marginal := ?_
    error := ?_ }⟩
  · intro z
    rw [H.second_marginal_distribution, ← image_snd_mass, hrechts]
    rfl
  · rw [H.discrepancy_equal]
    exact hfehler

/-- A uniform bound for the full prime Poisson field. The thresholds
are chosen before any selection of colors or their number. -/
theorem prime_poisson_tv_uniform_of_small_atoms (hSmall : LambertDigits.Sieve.smallAtomsUniform) :
    ∃ N₀ xi₀ : ℝ, 4 ≤ N₀ ∧ 2 ≤ xi₀ ∧
      ∀ N xi : ℝ, N₀ ≤ N → xi₀ ≤ xi → xi ≤ 2 * Real.log (Real.log N) →
        ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ N ^ (1 / 8 : ℝ) →
          ∀ T P : Finset ℕ, (T.card : ℝ) ≤ xi ^ 3 →
            (∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12) →
            (∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
              (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q) →
            ∀ s : Fin Q, ∀ hS : (probe N Q s).Nonempty,
              (arithmeticPrimePatternsLaw N Q T P s hS).totalvariation
                (primePoissonLaw T P) ≤ 4 / xi ^ 4 := by
  obtain ⟨Na, xa, hNa, hxa, hsmall⟩ := hSmall
  obtain ⟨Nf, hNf, hfehler⟩ := model_error_uniform_threshold_four
  obtain ⟨Nc, xc, hNc, hxc, hcore⟩ := model_core_window_threshold_uniform
  refine ⟨max (max 4 (Real.exp 1)) (max Na (max Nf Nc)), max xa xc, ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact hxa.trans (le_max_left _ _)
  intro N xi hN hxi hupper Q hQ hQN T P hT hdiam hP s hS
  have hN4 : 4 ≤ N :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNexp : Real.exp 1 ≤ N :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNlarge : max Na (max Nf Nc) ≤ N := (le_max_right _ _).trans hN
  have hNaN : Na ≤ N := (le_max_left _ _).trans hNlarge
  have hNfc : max Nf Nc ≤ N := (le_max_right _ _).trans hNlarge
  have hNfN : Nf ≤ N := (le_max_left _ _).trans hNfc
  have hNcN : Nc ≤ N := (le_max_right _ _).trans hNfc
  have hxaXi : xa ≤ xi := (le_max_left _ _).trans hxi
  have hxcXi : xc ≤ xi := (le_max_right _ _).trans hxi
  have hxi65 : 65 ≤ xi := hxc.trans hxcXi
  have hNpos : 0 < N := by linarith
  have hlogN : 1 ≤ Real.log N := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hNexp
  have hP' : ∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
      (p : ℝ) ≤ modelWindowEnd N xi := by
    intro p hp
    rw [model_window_end_eq_rpow hNpos]
    exact ⟨(hP p hp).1, (hP p hp).2.1, (hP p hp).2.2.1⟩
  have hsmall' := hsmall N xi hNaN hxaXi hupper Q hQ hQN T P hT hdiam hP s hS
  exact (prime_poisson_tv_le_model_error_of_small_atoms N xi Q T P s hS
    (by linarith) (by linarith) (by linarith) hQN hT
    (hcore N xi hNcN hxcXi hupper) hdiam hP' hsmall').trans
    (hfehler N hNfN xi (by linarith) hupper)

/-- The uniform target statement for multiple classes and natural shifts.
The finite color type also lies within the uniform quantifiers. -/
def colorModelLemma26Uniform : Prop :=
  ∃ N₀ xi₀ : ℝ, 2 ≤ N₀ ∧ 2 ≤ xi₀ ∧
    ∀ N xi : ℝ, N₀ ≤ N → xi₀ ≤ xi → xi ≤ 2 * Real.log (Real.log N) →
      ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ N ^ (1 / 8 : ℝ) →
        ∀ T P : Finset ℕ, (T.card : ℝ) ≤ xi ^ 3 →
          (∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12) →
          (∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
            (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q) →
          ∀ (C : Type) [Fintype C] (farbe : ↥P → C),
            ∀ s : Fin Q, Nonempty (ColorModelCoupling N xi Q T P farbe s)

/-- All colors are read from the same prime field coupling. -/
theorem color_model_lemma26_uniform_of_small_atoms (hSmall : LambertDigits.Sieve.smallAtomsUniform) :
    colorModelLemma26Uniform := by
  obtain ⟨N₀, xi₀, hN₀, hxi₀, hTV⟩ := prime_poisson_tv_uniform_of_small_atoms hSmall
  refine ⟨N₀, xi₀, (by linarith), hxi₀, ?_⟩
  intro N xi hN hxi hupper Q hQ hQN T P hT hdiam hP C instC farbe s
  have hS : (probe N Q s).Nonempty :=
    initial_class_nonempty hQ (two_mul_modulus_le_of_eighth (hN₀.trans hN) hQN)
  exact color_coupling_of_prime_tv N xi Q T P s hS farbe
    (hTV N xi hN hxi hupper Q hQ hQN T P hT hdiam hP s hS)

/-- Integer counts in each prime class, directly through divisibility in ℤ. -/
def fullColorCount (T : Finset ℤ) (P : Finset ℕ) (farbe : ↥P → B)
    (n : ℕ) : ↥T × B → ℕ :=
  fun tb => ∑ p : ↥P, if tb.2 = farbe p then
    if (p.val : ℤ) ∣ (n : ℤ) + tb.1.val then 1 else 0 else 0

/-- The same common prime product translation preserves every color coordinate. -/
theorem full_color_count_eq_nat (T : Finset ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (farbe : ↥P → B) (n : ℕ) (tb : ↥T × B) :
    fullColorCount T P farbe n tb =
      colorCount (LambertDigits.Sieve.natShifts T P) P farbe n
        (LambertDigits.Sieve.shiftEquiv T P hP tb.1, tb.2) := by
  unfold fullColorCount colorCount colorSum primePatterns
  apply sum_congr rfl
  intro p hp
  simp only [LambertDigits.Sieve.shift_equiv_val,
    LambertDigits.Sieve.nat_shift_divisible_iff T P hP n tb.1.property p.property]

/-- The full paper coupling for multiple classes and integer shifts. -/
structure IntegerColorModelCoupling (N xi : ℝ) (Q : ℕ) (T : Finset ℤ)
    (P : Finset ℕ) (farbe : ↥P → B) (s : Fin Q) where
  law : DiscreteDistribution (ℕ × (↥T × B → ℕ))
  arith_marginal : ∀ n, (∑' z, law.mass (n, z)) =
    if n ∈ probe N Q s then (1 : ℝ) / (probe N Q s).card else 0
  poisson_marginal : ∀ z, (∑' n, law.mass (n, z)) =
    ∏ tb : ↥T × B, PaperParameter.poissonMass (colorMean P farbe tb.2) (z tb)
  error : law.eventMass (fun nz => fullColorCount T P farbe nz.1 ≠ nz.2) ≤
    4 / xi ^ 4

/-- Lossless transport of the entire colored field along `e × id`.
The source need not be chosen anew, nor the interval translated. -/
theorem integer_color_coupling_of_nat (N xi : ℝ) (Q : ℕ) (T : Finset ℤ)
    (P : Finset ℕ) (farbe : ↥P → B) (s : Fin Q)
    (hP : ∀ p ∈ P, p.Prime)
    (C : ColorModelCoupling N xi Q (LambertDigits.Sieve.natShifts T P) P farbe s) :
    Nonempty (IntegerColorModelCoupling N xi Q T P farbe s) := by
  let e : (↥T × B) ≃ (Offset (LambertDigits.Sieve.natShifts T P) × B) :=
    Equiv.prodCongr (LambertDigits.Sieve.shiftEquiv T P hP) (Equiv.refl B)
  let f : (Offset (LambertDigits.Sieve.natShifts T P) × B → ℕ) → (↥T × B → ℕ) :=
    fun v tb => v (e tb)
  let L := C.law.image (fun nz => (nz.1, f nz.2))
  let q := productLaw (fun tb : ↥T × B =>
    poissonDistribution (colorMean P farbe tb.2) (color_mean_nonneg P farbe tb.2))
  have hcounts (n : ℕ) : fullColorCount T P farbe n =
      f (colorCount (LambertDigits.Sieve.natShifts T P) P farbe n) := by
    funext tb
    exact full_color_count_eq_nat T P hP farbe n tb
  have hLlinks : L.image Prod.fst = C.law.image Prod.fst := by
    simp only [L, image_composition]
  have hrechts : C.law.image Prod.snd =
      colorPoissonLaw (LambertDigits.Sieve.natShifts T P) P farbe := by
    apply ext_mass
    intro z
    rw [image_snd_mass]
    exact C.poisson_marginal z
  have hLrechts : L.image Prod.snd = q := by
    calc
      _ = (C.law.image Prod.snd).image f := by
        simp only [L, image_composition]
      _ = (colorPoissonLaw (LambertDigits.Sieve.natShifts T P) P farbe).image f := by
        rw [hrechts]
      _ = q := product_law_image_reindexing _ e
  refine ⟨{
    law := L
    arith_marginal := ?_
    poisson_marginal := ?_
    error := ?_ }⟩
  · intro n
    rw [← image_fst_mass, hLlinks, image_fst_mass]
    exact C.arith_marginal n
  · intro z
    rw [← image_snd_mass, hLrechts]
    rfl
  · dsimp only [L]
    rw [event_mass_image]
    apply le_trans ?_ C.error
    apply event_mass_mono
    intro nz hne heq
    apply hne
    rw [hcounts]
    exact congrArg f heq

/-- The literal uniform target statement of Lemma with integer shifts
and arbitrarily many finitely indexed prime classes.
-/
def integerColorModelLemma26Uniform : Prop :=
  ∃ N₀ xi₀ : ℝ, 2 ≤ N₀ ∧ 2 ≤ xi₀ ∧
    ∀ N xi : ℝ, N₀ ≤ N → xi₀ ≤ xi → xi ≤ 2 * Real.log (Real.log N) →
      ∀ Q : ℕ, 0 < Q → (Q : ℝ) ≤ N ^ (1 / 8 : ℝ) →
        ∀ (T : Finset ℤ) (P : Finset ℕ), (T.card : ℝ) ≤ xi ^ 3 →
          (∀ t ∈ T, ∀ u ∈ T, |(t : ℝ) - u| < xi ^ 12) →
          (∀ p ∈ P, p.Prime ∧ xi ^ 12 < (p : ℝ) ∧
            (p : ℝ) ≤ N ^ ((xi ^ 4)⁻¹) ∧ p.Coprime Q) →
          ∀ (C : Type) [Fintype C] (farbe : ↥P → C),
            ∀ s : Fin Q, Nonempty (IntegerColorModelCoupling N xi Q T P farbe s)

theorem integer_color_model_lemma26_uniform_of_nat (hM : colorModelLemma26Uniform) :
    integerColorModelLemma26Uniform := by
  obtain ⟨N₀, xi₀, hN₀, hxi₀, hM⟩ := hM
  refine ⟨N₀, xi₀, hN₀, hxi₀, ?_⟩
  intro N xi hN hxi hupper Q hQ hQN T P hT hdiam hP C instC farbe s
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨K⟩ := hM N xi hN hxi hupper Q hQ hQN (LambertDigits.Sieve.natShifts T P) P
    (by simpa only [LambertDigits.Sieve.nat_shifts_card T P hprime] using hT)
    (LambertDigits.Sieve.nat_shifts_diameter T P hprime hdiam) hP C farbe s
  exact integer_color_coupling_of_nat N xi Q T P farbe s hprime K

/-- The integer version with multiple classes needs exactly the same
small-atom comparison as the agreed natural single-color endpoint. -/
theorem integer_color_model_lemma26_uniform_of_small_atoms
    (hSmall : LambertDigits.Sieve.smallAtomsUniform) : integerColorModelLemma26Uniform :=
  integer_color_model_lemma26_uniform_of_nat (color_model_lemma26_uniform_of_small_atoms hSmall)

#print axioms poisson_color_embedding
#print axioms poisson_class_sums
#print axioms prime_poisson_image_color_sum
#print axioms reference_prime_patterns_poisson_tv
#print axioms color_tv_le_prime_tv
#print axioms prime_patterns_tv_le_small_atoms
#print axioms prime_poisson_tv_le_model_error_of_small_atoms
#print axioms color_coupling_of_prime_tv
#print axioms prime_poisson_tv_uniform_of_small_atoms
#print axioms color_model_lemma26_uniform_of_small_atoms
#print axioms full_color_count_eq_nat
#print axioms integer_color_coupling_of_nat
#print axioms integer_color_model_lemma26_uniform_of_small_atoms

end LambertDigits.Sieve.PrimeClasses
