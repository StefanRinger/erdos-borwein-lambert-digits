import LambertDigits.Thin.SparseDistribution

/-! # Finite conditional means for the construction in Lemma

First, (m₀,t) is chosen uniformly from a finite product set. The σ set
depends on the N already determined; t′ is chosen afterward. The following
definitions represent exactly this order.
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

def finiteMean {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ s, f x) / s.card

theorem finiteMean_congr {α : Type*} (s : Finset α) {f g : α → ℝ}
    (h : ∀ x ∈ s, f x = g x) : finiteMean s f = finiteMean s g := by
  unfold finiteMean
  rw [sum_congr rfl h]

theorem finiteMean_nonneg {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ finiteMean s f :=
  div_nonneg (sum_nonneg hf) (Nat.cast_nonneg _)

theorem finiteMean_mono {α : Type*} (s : Finset α) {f g : α → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : finiteMean s f ≤ finiteMean s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem finiteMean_const {α : Type*} (s : Finset α) (hs : s.Nonempty) (r : ℝ) :
    finiteMean s (fun _ => r) = r := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  simp [finiteMean, hcard]

theorem finiteMean_add {α : Type*} (s : Finset α) (f g : α → ℝ) :
    finiteMean s (fun x => f x + g x) = finiteMean s f + finiteMean s g := by
  simp only [finiteMean, sum_add_distrib, add_div]

theorem finiteMean_mul_const {α : Type*} (s : Finset α) (f : α → ℝ) (r : ℝ) :
    finiteMean s (fun x => f x * r) = finiteMean s f * r := by
  simp only [finiteMean, ← sum_mul]
  ring

theorem finiteMean_sum {α ι : Type*} (s : Finset α) (J : Finset ι) (f : ι → α → ℝ) :
    finiteMean s (fun x => ∑ j ∈ J, f j x) = ∑ j ∈ J, finiteMean s (f j) := by
  simp only [finiteMean, sum_div]
  exact sum_comm

theorem finiteMean_indicator {α : Type*} (s : Finset α) (E : α → Prop)
    [DecidablePred E] :
    finiteMean s (fun x => if E x then 1 else 0) = ((s.filter E).card : ℝ) / s.card := by
  unfold finiteMean
  rw [← sum_filter]
  simp

theorem finiteMean_markov {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) {u : ℝ} (hu : 0 < u) :
    finiteMean s (fun x => if u ≤ f x then 1 else 0) ≤ finiteMean s f / u := by
  rw [finiteMean_indicator]
  exact finite_markov_proportion s f hf hu

theorem finiteMean_le_const {α : Type*} (s : Finset α) {f : α → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ x ∈ s, f x ≤ r) : finiteMean s f ≤ r := by
  by_cases hs : s.Nonempty
  · exact (finiteMean_mono s hf).trans_eq (finiteMean_const s hs r)
  · simp only [not_nonempty_iff_eq_empty.mp hs, finiteMean, sum_empty, card_empty,
      Nat.cast_zero, zero_div]
    exact hr

def sparseInitialSample (M z T : ℕ) : Finset (ℤ × ℤ) :=
  unitResidueSample M (smallPrimeProduct z) ×ˢ Icc (1 : ℤ) (T : ℤ)

def sparseInitialPosition (b M z : ℕ) (w : ℤ × ℤ) : ℤ :=
  sparsePosition b M (smallPrimeProduct z) w.1 w.2

def sparseInitialMean (b M z T : ℕ) (f : ℤ → ℝ) : ℝ :=
  finiteMean (sparseInitialSample M z T) (fun w => f (sparseInitialPosition b M z w))

def sparseInitialProbability (b M z T : ℕ) (E : ℤ → Prop) : ℝ :=
  sparseInitialMean b M z T (fun N => if E N then 1 else 0)

def sparseMean (b M z T : ℕ) (f : ℤ → ℤ → ℝ) : ℝ :=
  finiteMean (sparseInitialSample M z T) (fun w =>
    let N := sparseInitialPosition b M z w
    finiteMean (allowedSigma M z N) (fun σ =>
      finiteMean (Icc (1 : ℤ) (T : ℤ)) (fun t' =>
        f N (sparseNextPosition M (smallPrimeProduct z) N σ t'))))

def sparseProbability (b M z T : ℕ) (E : ℤ → ℤ → Prop) : ℝ :=
  sparseMean b M z T (fun N N' => if E N N' then 1 else 0)

theorem sparseInitialSample_nonempty {M z T : ℕ} (hM : 0 < M) (hT : 0 < T) :
    (sparseInitialSample M z T).Nonempty := by
  exact (unitResidueSample_nonempty hM (smallPrimeProduct_pos z)).product
    ⟨1, mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hT⟩⟩

theorem sparseInitialProbability_eq_count (b M z T : ℕ) (E : ℤ → Prop) :
    sparseInitialProbability b M z T E =
      (((sparseInitialSample M z T).filter fun w =>
        E (sparseInitialPosition b M z w)).card : ℝ) /
        (sparseInitialSample M z T).card := by
  exact finiteMean_indicator _ _

theorem sparseMean_congr (b M z T : ℕ) {f g : ℤ → ℤ → ℝ}
    (h : ∀ N N', f N N' = g N N') : sparseMean b M z T f = sparseMean b M z T g := by
  apply finiteMean_congr
  intro w hw
  apply finiteMean_congr
  intro σ hσ
  apply finiteMean_congr
  intro t' ht'
  exact h _ _

theorem sparseMean_nonneg (b M z T : ℕ) {f : ℤ → ℤ → ℝ}
    (hf : ∀ N N', 0 ≤ f N N') : 0 ≤ sparseMean b M z T f := by
  apply finiteMean_nonneg
  intro w hw
  apply finiteMean_nonneg
  intro σ hσ
  apply finiteMean_nonneg
  intro t' ht'
  exact hf _ _

theorem sparseMean_mono (b M z T : ℕ) {f g : ℤ → ℤ → ℝ}
    (h : ∀ N N', f N N' ≤ g N N') : sparseMean b M z T f ≤ sparseMean b M z T g := by
  apply finiteMean_mono
  intro w hw
  apply finiteMean_mono
  intro σ hσ
  apply finiteMean_mono
  intro t' ht'
  exact h _ _

theorem sparseMean_add (b M z T : ℕ) (f g : ℤ → ℤ → ℝ) :
    sparseMean b M z T (fun N N' => f N N' + g N N') =
      sparseMean b M z T f + sparseMean b M z T g := by
  simp only [sparseMean, finiteMean_add]

theorem sparseMean_sum {ι : Type*} (b M z T : ℕ) (J : Finset ι)
    (f : ι → ℤ → ℤ → ℝ) :
    sparseMean b M z T (fun N N' => ∑ j ∈ J, f j N N') =
      ∑ j ∈ J, sparseMean b M z T (f j) := by
  simp only [sparseMean, finiteMean_sum]

theorem sparseMean_mul_const (b M z T : ℕ) (f : ℤ → ℤ → ℝ) (r : ℝ) :
    sparseMean b M z T (fun N N' => f N N' * r) = sparseMean b M z T f * r := by
  simp only [sparseMean, finiteMean_mul_const]

/-- N-only events reduce to the original independent (m₀,t) sample, provided
the actual conditional σ-sets are nonempty. -/
theorem sparseMean_first_only {b M z T : ℕ} (hT : 0 < T)
    (hσ : ∀ w ∈ sparseInitialSample M z T,
      (allowedSigma M z (sparseInitialPosition b M z w)).Nonempty) (f : ℤ → ℝ) :
    sparseMean b M z T (fun N _ => f N) = sparseInitialMean b M z T f := by
  have ht : (Icc (1 : ℤ) (T : ℤ)).Nonempty :=
    ⟨1, mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hT⟩⟩
  apply finiteMean_congr
  intro w hw
  simp only [finiteMean_const _ ht]
  exact finiteMean_const _ (hσ w hw) _

theorem sparseProbability_first_only {b M z T : ℕ} (hT : 0 < T)
    (hσ : ∀ w ∈ sparseInitialSample M z T,
      (allowedSigma M z (sparseInitialPosition b M z w)).Nonempty) (E : ℤ → Prop) :
    sparseProbability b M z T (fun N _ => E N) = sparseInitialProbability b M z T E :=
  sparseMean_first_only hT hσ _

theorem sparseMean_const {b M z T : ℕ} (hM : 0 < M) (hT : 0 < T)
    (hσ : ∀ w ∈ sparseInitialSample M z T,
      (allowedSigma M z (sparseInitialPosition b M z w)).Nonempty) (r : ℝ) :
    sparseMean b M z T (fun _ _ => r) = r := by
  rw [sparseMean_first_only hT hσ]
  exact finiteMean_const _ (sparseInitialSample_nonempty hM hT) r

theorem sparseProbability_nonneg (b M z T : ℕ) (E : ℤ → ℤ → Prop) :
    0 ≤ sparseProbability b M z T E := by
  apply sparseMean_nonneg
  intro N N'
  split_ifs <;> norm_num

theorem sparseProbability_le_one (b M z T : ℕ) (E : ℤ → ℤ → Prop) :
    sparseProbability b M z T E ≤ 1 := by
  apply finiteMean_le_const _ (by norm_num)
  intro w hw
  apply finiteMean_le_const _ (by norm_num)
  intro σ hσ
  apply finiteMean_le_const _ (by norm_num)
  intro t' ht'
  dsimp only
  split_ifs <;> norm_num

theorem sparseProbability_markov (b M z T : ℕ) (f : ℤ → ℤ → ℝ)
    (hf : ∀ N N', 0 ≤ f N N') {u : ℝ} (hu : 0 < u) :
    sparseProbability b M z T (fun N N' => u ≤ f N N') ≤ sparseMean b M z T f / u := by
  calc
    _ ≤ sparseMean b M z T (fun N N' => f N N' * u⁻¹) := by
      apply sparseMean_mono
      intro N N'
      dsimp only
      by_cases h : u ≤ f N N'
      · rw [if_pos h, ← div_eq_mul_inv]
        exact (le_div_iff₀ hu).mpr (by simpa only [one_mul] using h)
      · rw [if_neg h]
        exact mul_nonneg (hf _ _) (inv_nonneg.mpr hu.le)
    _ = _ := by rw [sparseMean_mul_const, div_eq_mul_inv]

/-- The finite union bound survives the prescribed conditional averaging order. -/
theorem sparseProbability_union_le_sum {ι : Type*} (b M z T : ℕ) (J : Finset ι)
    (E : ι → ℤ → ℤ → Prop) :
    sparseProbability b M z T (fun N N' => ∃ j ∈ J, E j N N') ≤
      ∑ j ∈ J, sparseProbability b M z T (E j) := by
  rw [sparseProbability]
  calc
    _ ≤ sparseMean b M z T (fun N N' => ∑ j ∈ J, if E j N N' then 1 else 0) := by
      apply sparseMean_mono
      intro N N'
      split_ifs with he
      · obtain ⟨j, hj, hE⟩ := he
        have h := single_le_sum (f := fun j => if E j N N' then (1 : ℝ) else 0)
          (fun i hi => by split_ifs <;> norm_num) hj
        simpa only [if_pos hE] using h
      · apply sum_nonneg
        intro j hj
        split_ifs <;> norm_num
    _ = _ := sparseMean_sum b M z T J _

/-- A bad-event proportion below one gives an actual good tuple in the
prescribed order, with the conditional sigma membership retained. -/
theorem exists_sparse_good_of_probability_lt_one {b M z T : ℕ}
    (hM : 0 < M) (hT : 0 < T)
    (hσ : ∀ w ∈ sparseInitialSample M z T,
      (allowedSigma M z (sparseInitialPosition b M z w)).Nonempty)
    (E : ℤ → ℤ → Prop) (hsmall : sparseProbability b M z T E < 1) :
    ∃ w ∈ sparseInitialSample M z T,
      ∃ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
        ∃ t' ∈ Icc (1 : ℤ) (T : ℤ),
          ¬ E (sparseInitialPosition b M z w)
            (sparseNextPosition M (smallPrimeProduct z)
              (sparseInitialPosition b M z w) σ t') := by
  by_contra h
  push Not at h
  have he : sparseProbability b M z T E = sparseMean b M z T (fun _ _ => 1) := by
    apply finiteMean_congr
    intro w hw
    apply finiteMean_congr
    intro σ hσ'
    apply finiteMean_congr
    intro t' ht'
    dsimp only
    rw [if_pos (h w hw σ hσ' t' ht')]
  rw [he, sparseMean_const hM hT hσ] at hsmall
  exact (lt_irrefl (1 : ℝ)) hsmall

end LambertDigits.Thin

#print axioms LambertDigits.Thin.sparseProbability_union_le_sum
#print axioms LambertDigits.Thin.sparseProbability_first_only
#print axioms LambertDigits.Thin.exists_sparse_good_of_probability_lt_one
