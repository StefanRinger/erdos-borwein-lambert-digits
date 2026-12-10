import LambertDigits.Thin.SparseMean
import LambertDigits.Thin.SigmaCRT
import LambertDigits.Thin.SparseAffineCounting
import LambertDigits.Thin.SparseProductMean
import LambertDigits.Thin.SparseGCD

/-! # Conditional averaging of the final progression choice in Lemma
-/

noncomputable section
open Finset
open scoped BigOperators Classical

namespace LambertDigits.Thin

theorem finiteMean_product {α β : Type*} (R : Finset α) (I : Finset β) (f : α → β → ℝ) :
    finiteMean (R ×ˢ I) (fun w => f w.1 w.2) =
      finiteMean R (fun r => finiteMean I (f r)) := by
  simp only [finiteMean, sum_product, card_product, Nat.cast_mul, ← sum_div]
  ring

theorem int_dvd_add_mul_iff {g M : ℕ} (hgM : g ∣ M) (n σ : ℤ) :
    ((g : ℤ) ∣ n + (M : ℤ) * σ) ↔ (g : ℤ) ∣ n := by
  have hM : (g : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hgM
  have hs := dvd_mul_of_dvd_left hM σ
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using Int.dvd_sub h hs
  · intro h
    exact Int.dvd_add h hs

theorem sparseInitialPosition_divisibility_iff {g M : ℕ} (hgM : g ∣ M)
    (b z : ℕ) (w : ℤ × ℤ) (i : ℤ) :
    ((g : ℤ) ∣ sparseInitialPosition b M z w + i) ↔ (g : ℤ) ∣ (b : ℤ) * w.1 + i := by
  have hM : (g : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hgM
  have hs : (g : ℤ) ∣ (b : ℤ) * ((M : ℤ) * smallPrimeProduct z * w.2) :=
    dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hM (smallPrimeProduct z : ℤ)) w.2) b
  have he : sparseInitialPosition b M z w + i =
      ((b : ℤ) * w.1 + i) + (b : ℤ) * ((M : ℤ) * smallPrimeProduct z * w.2) := by
    simp only [sparseInitialPosition, sparsePosition]
    ring
  rw [he]
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using Int.dvd_sub h hs
  · intro h
    exact Int.dvd_add h hs

/-- Exact initial compatibility proportion, with no spurious endpoint term. -/
theorem sparseInitial_common_divisor_proportion_le {b M z T g : ℕ}
    (hM : 0 < M) (hT : 0 < T) (hg : 0 < g) (hgM : g ∣ M) (i : ℤ) :
    sparseInitialProbability b M z T (fun N => (g : ℤ) ∣ N + i) ≤
      (if (Nat.gcd g b : ℤ) ∣ i then 1 else 0) *
        (Nat.gcd g b : ℝ) * smallPrimeWeight z g / g := by
  have ht : (Icc (1 : ℤ) (T : ℤ)).Nonempty :=
    ⟨1, mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hT⟩⟩
  have hdiv : g ∣ b * (M * smallPrimeProduct z) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hgM (smallPrimeProduct z)) b
  unfold sparseInitialProbability sparseInitialMean
  calc
    _ = finiteMean (sparseInitialSample M z T)
        (fun w => if (g : ℤ) ∣ (b : ℤ) * w.1 + i then 1 else 0) := by
      apply finiteMean_congr
      intro w hw
      dsimp only
      simp only [sparseInitialPosition_divisibility_iff hgM]
    _ = finiteMean (unitResidueSample M (smallPrimeProduct z))
        (fun m₀ => if (g : ℤ) ∣ (b : ℤ) * m₀ + i then 1 else 0) := by
      rw [sparseInitialSample, finiteMean_product
        (unitResidueSample M (smallPrimeProduct z)) (Icc (1 : ℤ) (T : ℤ))
        (fun m₀ (_ : ℤ) => if (g : ℤ) ∣ (b : ℤ) * m₀ + i then 1 else 0)]
      simp only [finiteMean_const _ ht]
    _ = _ := finiteMean_indicator _ _
    _ ≤ _ := unitResidueSample_affine_divisibility_proportion_le hg hM hdiv i

def sparseCompatibilityMean (b M z T g : ℕ) (i : ℤ) : ℝ :=
  finiteMean (sparseInitialSample M z T) (fun w =>
    let N := sparseInitialPosition b M z w
    finiteMean (allowedSigma M z N) (fun σ =>
      if (g : ℤ) ∣ N + (M : ℤ) * σ + i then 1 else 0))

/-- When g divides M, sigma does not affect this compatibility condition. -/
theorem sparseCompatibilityMean_of_dvd {b M z T g : ℕ} (hM : 0 < M)
    (hgM : g ∣ M) (i : ℤ) :
    sparseCompatibilityMean b M z T g i =
      sparseInitialProbability b M z T (fun N => (g : ℤ) ∣ N + i) := by
  apply finiteMean_congr
  intro w hw
  have he (σ : ℤ) :
      ((g : ℤ) ∣ sparseInitialPosition b M z w + (M : ℤ) * σ + i) ↔
        (g : ℤ) ∣ sparseInitialPosition b M z w + i := by
    have ha : sparseInitialPosition b M z w + (M : ℤ) * σ + i =
        (sparseInitialPosition b M z w + i) + (M : ℤ) * σ := by ring
    rw [ha]
    exact int_dvd_add_mul_iff hgM (sparseInitialPosition b M z w + i) σ
  have hc := finiteMean_congr (allowedSigma M z (sparseInitialPosition b M z w))
    (f := fun σ => if (g : ℤ) ∣ sparseInitialPosition b M z w + (M : ℤ) * σ + i then 1 else 0)
    (g := fun _ => if (g : ℤ) ∣ sparseInitialPosition b M z w + i then 1 else 0)
    (fun σ _ => by simp only [he σ])
  have hc' := finiteMean_const _
    (allowedSigma_nonempty hM z (sparseInitialPosition b M z w))
    (if (g : ℤ) ∣ sparseInitialPosition b M z w + i then (1 : ℝ) else 0)
  convert hc.trans hc' using 1 <;> congr
  dsimp only
  split_ifs <;> rfl

/-- The last independent progression parameter contributes precisely the
cut-off endpoint error 1/T, after the conditional sigma average. -/
theorem sparse_next_event_le_compatibility_mean {a b M z T X : ℕ}
    (ha : 0 < a) (hM : 0 < M) (hT : 0 < T) (i : ℤ)
    (hcoords : ∀ w ∈ sparseInitialSample M z T,
      ∀ σ ∈ allowedSigma M z (sparseInitialPosition b M z w),
      ∀ t' ∈ Icc (1 : ℤ) (T : ℤ),
        0 < sparseNextPosition M (smallPrimeProduct z)
          (sparseInitialPosition b M z w) σ t' + i ∧
        sparseNextPosition M (smallPrimeProduct z)
          (sparseInitialPosition b M z w) σ t' + i ≤ (X : ℤ)) :
    sparseProbability b M z T (fun _ N' => (a : ℤ) ∣ N' + i) ≤
      sparseCompatibilityMean b M z T (Nat.gcd a (M * smallPrimeProduct z)) i *
        (Nat.gcd a (M * smallPrimeProduct z) : ℝ) / a +
          (if a ≤ X then (1 : ℝ) / T else 0) := by
  let g := Nat.gcd a (M * smallPrimeProduct z)
  let ε : ℝ := if a ≤ X then (1 : ℝ) / T else 0
  have hpoint (w : ℤ × ℤ) (hw : w ∈ sparseInitialSample M z T)
      (σ : ℤ) (hσ : σ ∈ allowedSigma M z (sparseInitialPosition b M z w)) :
      finiteMean (Icc (1 : ℤ) (T : ℤ)) (fun t' =>
        if (a : ℤ) ∣ sparseNextPosition M (smallPrimeProduct z)
          (sparseInitialPosition b M z w) σ t' + i then 1 else 0) ≤
      (if (g : ℤ) ∣ sparseInitialPosition b M z w + (M : ℤ) * σ + i then 1 else 0) *
        ((g : ℝ) / a) + ε := by
    let n := sparseInitialPosition b M z w + (M : ℤ) * σ + i
    have he (t' : ℤ) : n + t' * (M * smallPrimeProduct z : ℕ) =
        sparseNextPosition M (smallPrimeProduct z) (sparseInitialPosition b M z w) σ t' + i := by
      simp only [n, sparseNextPosition, Nat.cast_mul]
      ring
    have h := positive_progression_proportion_le ha hT (M * smallPrimeProduct z) n
      (fun t' ht' => by rw [he]; exact hcoords w hw σ hσ t' ht')
    have hmean : finiteMean (Icc (1 : ℤ) (T : ℤ)) (fun t' =>
        if (a : ℤ) ∣ sparseNextPosition M (smallPrimeProduct z)
          (sparseInitialPosition b M z w) σ t' + i then 1 else 0) =
        ((((Icc (1 : ℤ) (T : ℤ)).filter fun t' => (a : ℤ) ∣ n + t' *
          (M * smallPrimeProduct z : ℕ)).card : ℝ) / T) := by
      have hf : ((Icc (1 : ℤ) (T : ℤ)).filter fun t' =>
          (a : ℤ) ∣ sparseNextPosition M (smallPrimeProduct z)
            (sparseInitialPosition b M z w) σ t' + i) =
          (Icc (1 : ℤ) (T : ℤ)).filter fun t' => (a : ℤ) ∣ n + t' *
            (M * smallPrimeProduct z : ℕ) := by
        ext t'
        simp only [mem_filter, he]
      rw [finiteMean_indicator, int_positive_interval_card]
      rw [hf]
    rw [hmean]
    simpa only [g, ε, n, mul_div_assoc] using h
  have houter : sparseProbability b M z T (fun _ N' => (a : ℤ) ∣ N' + i) ≤
      finiteMean (sparseInitialSample M z T) (fun w =>
        finiteMean (allowedSigma M z (sparseInitialPosition b M z w)) (fun σ =>
          (if (g : ℤ) ∣ sparseInitialPosition b M z w + (M : ℤ) * σ + i then 1 else 0) *
            ((g : ℝ) / a) + ε)) := by
    apply finiteMean_mono
    intro w hw
    apply finiteMean_mono
    intro σ hσ
    convert hpoint w hw σ hσ using 1 <;> congr
    funext t'
    dsimp only
    split_ifs <;> rfl
  apply houter.trans_eq
  simp only [finiteMean_add, finiteMean_mul_const,
    finiteMean_const _ (allowedSigma_nonempty hM z _),
    finiteMean_const _ (sparseInitialSample_nonempty hM hT)]
  dsimp only [sparseCompatibilityMean, g, ε]
  ring

end LambertDigits.Thin

#print axioms LambertDigits.Thin.sparseInitial_common_divisor_proportion_le
#print axioms LambertDigits.Thin.sparse_next_event_le_compatibility_mean
