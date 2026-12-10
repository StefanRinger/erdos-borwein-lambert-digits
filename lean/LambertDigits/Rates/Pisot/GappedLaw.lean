import LambertDigits.Rates.Pisot.FiniteWords

/-! Exact finite reference laws of literal gapped greedy blocks. -/
noncomputable section
open Finset Set MeasureTheory LambertDigits.Pisot.Geometry LambertDigits.Pisot.Parry LambertDigits.Rates.Parry LambertDigits.Probability
open scoped Classical
namespace LambertDigits.Rates.Pisot
variable {β : ℝ}

theorem mem_gappedCylinder_iff {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1)
    (r g n : ℕ) (w : Fin n → Fin r → ℕ) :
    x ∈ gappedCylinder β r g n w ↔
      ∀ i, greedyWord β x r (i.val*(r+g)) = w i := by
  induction n generalizing x with
  | zero => simp [gappedCylinder]
  | succ n ih =>
    simp only [gappedCylinder, Set.mem_inter_iff, Set.mem_preimage,
      greedyCylinder, Set.mem_setOf_eq, hx, true_and,
      ih (betaMap_iterate_mem_Ico β hx (r+g)), Fin.forall_fin_succ,
      Fin.val_zero, zero_mul, Fin.val_succ, greedyWord_iterate, Nat.add_mul, one_mul]

/-- The actual tuple of finite greedy blocks at gaps of length `g`. -/
def finiteGappedWord (β : ℝ) (r g n : ℕ) (x : ℝ) : Fin n → FiniteGreedyWord β r :=
  fun i => finiteGreedyWord β r (i.val*(r+g)) x

theorem measurable_finiteGappedWord (β : ℝ) (r g n : ℕ) :
    Measurable (finiteGappedWord β r g n) :=
  Measurable.of_eval (fun i => measurable_finiteGreedyWord β r (i.val*(r+g)))

def parryGappedLaw (hβ : IsPisot β) (r g n : ℕ) : Law (Fin n → FiniteGreedyWord β r) := by
  letI : IsProbabilityMeasure (parryMeasure β) := parryMeasure_isProbabilityMeasure hβ.1
  exact finiteObservationLaw (parryMeasure β) (finiteGappedWord β r g n)
    (fun w => measurableSet_eq_fun (measurable_finiteGappedWord β r g n) measurable_const)

theorem parryGappedLaw_mass (hβ : IsPisot β) (r g n : ℕ)
    (w : Fin n → FiniteGreedyWord β r) :
    (parryGappedLaw hβ r g n).mass w =
      (parryMeasure β).real (gappedCylinder β r g n (fun i j => (w i j).val)) := by
  apply measureReal_congr
  filter_upwards [ae_mem_unitInterval_parryMeasure β] with x hx
  apply propext
  change (finiteGappedWord β r g n x = w) ↔ _
  rw [mem_gappedCylinder_iff hx]
  change ((fun i => finiteGreedyWord β r (i.val*(r+g)) x) = w) ↔ _
  rw [funext_iff]
  exact forall_congr' (fun i => finiteGreedyWord_fiber_iff
    (le_trans zero_le_one hβ.1.le) hx r (i.val*(r+g)) (w i))

/-- Literal finite-law product domination, with no mixing premise. -/
theorem parryGappedLaw_product_upper (hβ : IsPisot β) (r g n : ℕ)
    (w : Fin n → FiniteGreedyWord β r) :
    (parryGappedLaw hβ r g n).mass w ≤
      (1+parryMixingConstant hβ*parryMixingRate hβ^g)^(n-1) *
        (productLaw (fun _ : Fin n => parryWordLaw hβ r)).mass w := by
  rw [parryGappedLaw_mass]
  simpa only [productLaw, parryWordLaw_mass] using
    gappedCylinder_product_upper hβ r g n (fun i j => (w i j).val)

/-- The literal restriction of a complete word to the chosen gapped blocks. -/
def gappedProjection (β : ℝ) (ell r g n : ℕ)
    (hfit : ∀ i : Fin n, i.val*(r+g)+r ≤ ell) :
    FiniteGreedyWord β ell → Fin n → FiniteGreedyWord β r :=
  fun w i j => w ⟨i.val*(r+g)+j.val,
    (Nat.add_lt_add_left j.isLt _).trans_le (hfit i)⟩

theorem gappedProjection_finiteGreedyWord (β : ℝ) (ell r g n : ℕ)
    (hfit : ∀ i : Fin n, i.val*(r+g)+r ≤ ell) (x : ℝ) :
    gappedProjection β ell r g n hfit (finiteGreedyWord β ell 0 x) =
      finiteGappedWord β r g n x := by
  funext i j
  simp only [gappedProjection, finiteGreedyWord, finiteGappedWord, Nat.zero_add]

/-- The projected complete reference word is exactly the actual gapped law. -/
theorem image_parryWordLaw_gappedProjection (hβ : IsPisot β) (ell r g n : ℕ)
    (hfit : ∀ i : Fin n, i.val*(r+g)+r ≤ ell) (w : Fin n → FiniteGreedyWord β r) :
    (imageLaw (parryWordLaw hβ ell) (gappedProjection β ell r g n hfit)).mass w =
      (parryGappedLaw hβ r g n).mass w := by
  letI : IsProbabilityMeasure (parryMeasure β) := parryMeasure_isProbabilityMeasure hβ.1
  rw [parryWordLaw, image_finiteObservationLaw]
  simp only [gappedProjection_finiteGreedyWord]
  rfl

/-- The genuine reference projection satisfies the exact product bound. -/
theorem parry_projected_blocks_product_upper (hβ : IsPisot β) (ell r g n : ℕ)
    (hfit : ∀ i : Fin n, i.val*(r+g)+r ≤ ell) (w : Fin n → FiniteGreedyWord β r) :
    (imageLaw (parryWordLaw hβ ell) (gappedProjection β ell r g n hfit)).mass w ≤
      (1+parryMixingConstant hβ*parryMixingRate hβ^g)^(n-1) *
        (productLaw (fun _ : Fin n => parryWordLaw hβ r)).mass w := by
  rw [image_parryWordLaw_gappedProjection]
  exact parryGappedLaw_product_upper hβ r g n w

#print axioms parry_projected_blocks_product_upper
end LambertDigits.Rates.Pisot
