import LambertDigits.Thin.SparseCover
import LambertDigits.Thin.SparseSummationsDefinitions

/-!
# Finite upper union bounds for the three actual events

The support set is restricted to the finite range up to 2X only after
the positive position bounds. The conditional σ distribution is unchanged;
monotonicity is used at the actual admissible tuples.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology Classical

namespace LambertDigits.Thin
open LambertDigits.Applications.Classical LambertDigits.Averages

/-- The positive remainder support up to the actual divisor endpoint. -/
def residualPrefix (c : ℕ → ℤ) (M X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun a => a ∈ residualSupport c M

@[simp] theorem mem_residualPrefix {c : ℕ → ℤ} {M X a : ℕ} :
    a ∈ residualPrefix c M X ↔ 1 ≤ a ∧ a ≤ X ∧ a ∈ residualSupport c M := by
  simp only [residualPrefix, mem_filter, mem_Icc, and_assoc]

theorem residualPrefix_residual {c : ℕ → ℤ} {M X a : ℕ}
    (ha : a ∈ residualPrefix c M X) : a ∈ residualSupport c M :=
  (mem_residualPrefix.mp ha).2.2

/-- Positivity prevents the false conclusion from a ∣ 0 at the endpoints. -/
theorem mem_residualPrefix_of_dvd {c : ℕ → ℤ} {M X a : ℕ} {n : ℤ}
    (ha : a ∈ residualSupport c M) (hn : 0 < n) (hX : n ≤ X)
    (hd : (a : ℤ) ∣ n) : a ∈ residualPrefix c M X := by
  have haX : (a : ℤ) ≤ X := (Int.le_of_dvd hn hd).trans hX
  exact mem_residualPrefix.mpr ⟨ha.1, by exact_mod_cast haX, ha⟩

/-- Monotonicity of the full conditional mean needs only the tuples
actually used, not an artificial statement for arbitrary N and N'. -/
theorem sparseMean_mono_on_sample (b M z T : ℕ) {f g : ℤ → ℤ → ℝ}
    (h : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
        ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
          f (sparseInitialPosition b M z w)
            (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t') ≤
          g (sparseInitialPosition b M z w)
            (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t')) :
    sparseMean b M z T f ≤ sparseMean b M z T g := by
  apply finiteMean_mono
  intro w hw
  apply finiteMean_mono
  intro σ hσ
  apply finiteMean_mono
  intro t' ht'
  exact h w hw σ hσ t' ht'

theorem sparseProbability_mono_on_sample (b M z T : ℕ) {E F : ℤ → ℤ → Prop}
    (h : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
        ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
          E (sparseInitialPosition b M z w)
            (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t') →
          F (sparseInitialPosition b M z w)
            (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t')) :
    sparseProbability b M z T E ≤ sparseProbability b M z T F := by
  apply sparseMean_mono_on_sample
  intro w hw σ hσ t' ht'
  split_ifs with he hf
  · norm_num
  · exact False.elim (hf (h w hw σ hσ t' ht' he))
  · norm_num
  · norm_num

theorem sparseProbability_or_le (b M z T : ℕ) (E F : ℤ → ℤ → Prop) :
    sparseProbability b M z T (fun N N' => E N N' ∨ F N N') ≤
      sparseProbability b M z T E + sparseProbability b M z T F := by
  calc
    _ ≤ sparseMean b M z T (fun N N' =>
      (if E N N' then (1 : ℝ) else 0) + (if F N N' then (1 : ℝ) else 0)) := by
      apply sparseMean_mono
      intro N N'
      by_cases hE : E N N' <;> by_cases hF : F N N' <;> simp [hE, hF]
    _ = _ := sparseMean_add _ _ _ _ _ _

/-- The four finite sums of actual individual-event proportions. -/
def sparseIndividualProbabilitySum (A : Finset ℕ) (b M z T L₁ L₂ : ℕ) : ℝ :=
  (∑ a ∈ A, ∑ i ∈ sparseWindowOffsets L₁ L₂,
    sparseProbability b M z T (fun N _ => (a : ℤ) ∣ N + i)) +
  (∑ a ∈ A.erase b, sparseProbability b M z T (fun N _ => (a : ℤ) ∣ N)) +
  (∑ a ∈ A,
    (sparseProbability b M z T (fun _ N' => (a : ℤ) ∣ N') +
      ∑ i ∈ sparseWindowOffsets L₁ L₂,
        sparseProbability b M z T (fun _ N' => (a : ℤ) ∣ N' + i)))

/-- After the coordinate bounds, E1 is decomposed into an actual finite union. -/
theorem sparseBadOne_probability_le_finite_sum (c : ℕ → ℤ) (b M z T X L₁ L₂ : ℕ)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
        ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
          SparseWindowBounds b X L₁ L₂ (sparseInitialPosition b M z w)
            (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t')) :
    sparseProbability b M z T (fun N _ => sparseBadOne c M L₁ L₂ N) ≤
      ∑ a ∈ residualPrefix c M (2 * X), ∑ i ∈ sparseWindowOffsets L₁ L₂,
        sparseProbability b M z T (fun N _ => (a : ℤ) ∣ N + i) := by
  let A := residualPrefix c M (2 * X)
  let W := sparseWindowOffsets L₁ L₂
  calc
    _ ≤ sparseProbability b M z T (fun N _ => ∃ a ∈ A, ∃ i ∈ W, (a : ℤ) ∣ N + i) := by
      apply sparseProbability_mono_on_sample
      intro w hw σ hσ t' ht' he
      obtain ⟨a, ha, i, hi, had⟩ := he
      have hpos := (hcoords w hw σ hσ t' ht').first_window i (mem_filter.mp hi).1
      have hend : sparseInitialPosition b M z w + i ≤ ((2 * X : ℕ) : ℤ) := by
        push_cast
        linarith [Int.natCast_nonneg X]
      exact ⟨a, mem_residualPrefix_of_dvd ha (by omega) hend had, i, hi, had⟩
    _ ≤ ∑ a ∈ A, sparseProbability b M z T
        (fun N _ => ∃ i ∈ W, (a : ℤ) ∣ N + i) :=
      sparseProbability_union_le_sum b M z T A _
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      exact sparseProbability_union_le_sum b M z T W _

/-- E2 uses exactly the finite set A without the distinguished element b. -/
theorem sparseBadTwo_probability_le_finite_sum (c : ℕ → ℤ) (b M z T X L₁ L₂ : ℕ)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
        ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
          SparseWindowBounds b X L₁ L₂ (sparseInitialPosition b M z w)
            (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t')) :
    sparseProbability b M z T (fun N _ => sparseBadTwo c M b N) ≤
      ∑ a ∈ (residualPrefix c M (2 * X)).erase b,
        sparseProbability b M z T (fun N _ => (a : ℤ) ∣ N) := by
  let A := (residualPrefix c M (2 * X)).erase b
  calc
    _ ≤ sparseProbability b M z T (fun N _ => ∃ a ∈ A, (a : ℤ) ∣ N) := by
      apply sparseProbability_mono_on_sample
      intro w hw σ hσ t' ht' he
      obtain ⟨a, ha, hab, had⟩ := he
      have hbound := hcoords w hw σ hσ t' ht'
      have hnpos : 0 < sparseInitialPosition b M z w := by
        have := hbound.first_center
        omega
      have hend : sparseInitialPosition b M z w ≤ ((2 * X : ℕ) : ℤ) := by
        push_cast
        linarith [hbound.first_upper, Int.natCast_nonneg X]
      exact ⟨a, mem_erase.mpr ⟨hab, mem_residualPrefix_of_dvd ha hnpos hend had⟩, had⟩
    _ ≤ _ := sparseProbability_union_le_sum b M z T A _

/-- E3 is split into the central position and the remaining window positions. -/
theorem sparseBadThree_probability_le_finite_sum (c : ℕ → ℤ) (b M z T X L₁ L₂ : ℕ)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
        ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
          SparseWindowBounds b X L₁ L₂ (sparseInitialPosition b M z w)
            (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t')) :
    sparseProbability b M z T (fun _ N' => sparseBadThree c M L₁ L₂ N') ≤
      ∑ a ∈ residualPrefix c M (2 * X),
        (sparseProbability b M z T (fun _ N' => (a : ℤ) ∣ N') +
          ∑ i ∈ sparseWindowOffsets L₁ L₂,
            sparseProbability b M z T (fun _ N' => (a : ℤ) ∣ N' + i)) := by
  let A := residualPrefix c M (2 * X)
  let W := sparseWindowOffsets L₁ L₂
  calc
    _ ≤ sparseProbability b M z T (fun _ N' =>
        ∃ a ∈ A, (a : ℤ) ∣ N' ∨ ∃ i ∈ W, (a : ℤ) ∣ N' + i) := by
      apply sparseProbability_mono_on_sample
      intro w hw σ hσ t' ht' he
      obtain ⟨a, ha, he⟩ := he
      have hbound := hcoords w hw σ hσ t' ht'
      rcases he with had | ⟨i, hi, had⟩
      · have hnpos : 0 < sparseNextPosition M (smallPrimeProduct z)
            (sparseInitialPosition b M z w) σ t' := by
          have := hbound.second_center
          omega
        have hend : sparseNextPosition M (smallPrimeProduct z)
            (sparseInitialPosition b M z w) σ t' ≤ ((2 * X : ℕ) : ℤ) := by
          push_cast
          linarith [hbound.second_upper, Int.natCast_nonneg X]
        exact ⟨a, mem_residualPrefix_of_dvd ha hnpos hend had, Or.inl had⟩
      · have hpos := hbound.second_window i (mem_filter.mp hi).1
        have hend : sparseNextPosition M (smallPrimeProduct z)
            (sparseInitialPosition b M z w) σ t' + i ≤ ((2 * X : ℕ) : ℤ) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using hpos.2
        exact ⟨a, mem_residualPrefix_of_dvd ha (by omega) hend had, Or.inr ⟨i, hi, had⟩⟩
    _ ≤ ∑ a ∈ A, sparseProbability b M z T
        (fun _ N' => (a : ℤ) ∣ N' ∨ ∃ i ∈ W, (a : ℤ) ∣ N' + i) :=
      sparseProbability_union_le_sum b M z T A _
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      calc
        _ ≤ sparseProbability b M z T (fun _ N' => (a : ℤ) ∣ N') +
          sparseProbability b M z T (fun _ N' => ∃ i ∈ W, (a : ℤ) ∣ N' + i) :=
          sparseProbability_or_le b M z T _ _
        _ ≤ _ := add_le_add (le_refl _) (sparseProbability_union_le_sum b M z T W _)

/-- The full finite union bound before substitution of the four estimates. -/
theorem sparseBadProbabilitySum_le_individual (c : ℕ → ℤ) (b M z T X L₁ L₂ : ℕ)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
        ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
          SparseWindowBounds b X L₁ L₂ (sparseInitialPosition b M z w)
            (sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t')) :
    sparseBadProbabilitySum c b M z T L₁ L₂ ≤
      sparseIndividualProbabilitySum (residualPrefix c M (2 * X)) b M z T L₁ L₂ :=
  add_le_add
    (add_le_add (sparseBadOne_probability_le_finite_sum c b M z T X L₁ L₂ hcoords)
      (sparseBadTwo_probability_le_finite_sum c b M z T X L₁ L₂ hcoords))
    (sparseBadThree_probability_le_finite_sum c b M z T X L₁ L₂ hcoords)

/-- Pure finite-sum monotonicity: substituting the four actual individual bounds. -/
theorem sparseIndividualProbabilitySum_le_rhs (A : Finset ℕ) (b M z T X L₁ L₂ : ℕ)
    (h₁ : ∀ a ∈ A, ∀ i ∈ sparseWindowOffsets L₁ L₂,
      sparseProbability b M z T (fun N _ => (a : ℤ) ∣ N + i) ≤
        sparseFirstShiftBound a b z T X i)
    (h₂ : ∀ a ∈ A.erase b,
      sparseProbability b M z T (fun N _ => (a : ℤ) ∣ N) ≤
        sparseFirstCenterBound a b z T X)
    (h₃ : ∀ a ∈ A, ∀ i ∈ sparseWindowOffsets L₁ L₂,
      sparseProbability b M z T (fun _ N' => (a : ℤ) ∣ N' + i) ≤
        sparseSecondShiftBound a b M z T X i)
    (h₄ : ∀ a ∈ A,
      sparseProbability b M z T (fun _ N' => (a : ℤ) ∣ N') ≤
        sparseSecondCenterBound a b M z T X) :
    sparseIndividualProbabilitySum A b M z T L₁ L₂ ≤ sparseRhsSum A b M z T X L₁ L₂ := by
  apply add_le_add
  · exact add_le_add (sum_le_sum (fun a ha => sum_le_sum (h₁ a ha))) (sum_le_sum h₂)
  · exact sum_le_sum (fun a ha => add_le_add (h₄ a ha) (sum_le_sum (h₃ a ha)))

#print axioms sparseBadProbabilitySum_le_individual
#print axioms sparseIndividualProbabilitySum_le_rhs

end LambertDigits.Thin
