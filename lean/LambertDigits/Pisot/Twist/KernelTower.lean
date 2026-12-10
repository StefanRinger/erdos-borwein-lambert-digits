import LambertDigits.Pisot.Twist.KernelWeights
import LambertDigits.Pisot.Transfer.AdditiveTargetTower

/-!
# A Poisson tower with position-dependent signed weights

The pivot weights may have different signs and magnitudes at every
position. Their magnitudes lie between one and a fixed constant K.
The additional factor K appears only in the width estimates;
the atom cap remains unchanged.
-/

noncomputable section
open Finset Real LambertDigits.Foundations.Entropy LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer LambertDigits.Digits.Foundation.Pivot
open scoped Classical BigOperators

namespace LambertDigits.Pisot.Twist

def weightedPoissonSummand {μ ν β : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (hβ : 1 < β) (w : ℕ → ℝ) (hw : ∀ j, w j ≠ 0) (j : ℕ) : FiniteSummand :=
  signedPoissonSummand hμ hν (w j * betaPivotWeight β j)
    (mul_ne_zero (hw j) (betaPivotWeight_pos (lt_trans zero_lt_one hβ) j).ne')

def weightedPoissonList {μ ν β : ℝ} (hμ : 1 ≤ μ) (hν : 2 ≤ ν)
    (hβ : 1 < β) (w : ℕ → ℝ) (hw : ∀ j, w j ≠ 0) (js : List ℕ) :
    List FiniteSummand := js.map (weightedPoissonSummand hμ hν hβ w hw)

@[simp] theorem weightedPoissonSummand_cap {μ ν β : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (hβ : 1 < β)
    (w : ℕ → ℝ) (hw : ∀ j, w j ≠ 0) (j : ℕ) :
    (weightedPoissonSummand hμ hν hβ w hw j).cap = 6 / sqrt μ := by
  exact signedPoissonSummand_cap hμ hν _ _

theorem weightedPoissonSummand_separation {μ ν β : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (hβ : 1 < β)
    (w : ℕ → ℝ) (hw : ∀ j, w j ≠ 0) (j : ℕ) :
    (weightedPoissonSummand hμ hν hβ w hw j).separation =
      |w j| * betaPivotWeight β j := by
  simp only [weightedPoissonSummand, signedPoissonSummand_separation,
    abs_mul, abs_of_pos (betaPivotWeight_pos (lt_trans zero_lt_one hβ) j)]

theorem weightedPoissonSummand_width {μ ν β : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (hβ : 1 < β)
    (w : ℕ → ℝ) (hw : ∀ j, w j ≠ 0) (j : ℕ) :
    (weightedPoissonSummand hμ hν hβ w hw j).upper -
      (weightedPoissonSummand hμ hν hβ w hw j).lower =
      (2 * ν * sqrt μ) * |w j| * betaPivotWeight β j := by
  rw [weightedPoissonSummand, signedPoissonSummand_width, abs_mul,
    abs_of_pos (betaPivotWeight_pos (lt_trans zero_lt_one hβ) j)]
  ring

theorem weightedPoissonList_cap {μ ν β : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (hβ : 1 < β)
    (w : ℕ → ℝ) (hw : ∀ j, w j ≠ 0) (js : List ℕ) :
    pivotCapProduct (weightedPoissonList hμ hν hβ w hw js) =
      (6 / sqrt μ) ^ js.length := by
  induction js with
  | nil => simp [pivotCapProduct, weightedPoissonList]
  | cons j js ih =>
      change (weightedPoissonSummand hμ hν hβ w hw j).cap *
        pivotCapProduct (weightedPoissonList hμ hν hβ w hw js) = _
      rw [weightedPoissonSummand_cap, ih, List.length_cons, pow_succ, mul_comm]

theorem weightedPoissonList_width_le {μ ν β K : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (hβ : 1 < β)
    (w : ℕ → ℝ) (hw : ∀ j, w j ≠ 0) (js : List ℕ)
    (hbound : ∀ j ∈ js, |w j| ≤ K) :
    widthSum (weightedPoissonList hμ hν hβ w hw js) ≤
      betaPivotRange β ((2 * ν * sqrt μ) * K) js := by
  have hR : 0 ≤ 2 * ν * sqrt μ := by positivity
  induction js with
  | nil => simp [widthSum, weightedPoissonList, betaPivotRange]
  | cons j js ih =>
      change ((weightedPoissonSummand hμ hν hβ w hw j).upper -
        (weightedPoissonSummand hμ hν hβ w hw j).lower) +
        widthSum (weightedPoissonList hμ hν hβ w hw js) ≤
        ((2 * ν * sqrt μ) * K) * betaPivotWeight β j +
          betaPivotRange β ((2 * ν * sqrt μ) * K) js
      rw [weightedPoissonSummand_width]
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hbound j (by simp)) hR)
          (betaPivotWeight_pos (lt_trans zero_lt_one hβ) j).le)
        (ih (fun t ht => hbound t (by simp [ht])))

/-- Every later pivot has total width smaller than the current lattice step,
uniformly over all signs and bounded nonzero integral weights. -/
theorem weightedPoisson_short {μ ν β K δscale : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (hβ : 1 < β) (hK : 0 ≤ K)
    (hδscale : 0 ≤ δscale) (w : ℕ → ℝ) (hw : ∀ j, w j ≠ 0)
    (js : List ℕ) {k margin ell : ℕ}
    (hsep : js.Pairwise (fun j t => j + k < t))
    (hword : ∀ j ∈ js, j + margin ≤ ell)
    (hlow : ∀ j ∈ js, 1 ≤ |w j|) (hhigh : ∀ j ∈ js, |w j| ≤ K)
    (hnum : δscale * betaPivotWeight β margin +
      (β / (β - 1)) * ((2 * ν * sqrt μ) * K) * betaPivotWeight β k < 1) :
    ShortAtEveryPivot (weightedPoissonList hμ hν hβ w hw js)
      (δscale * betaPivotWeight β ell) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hR : 0 ≤ (2 * ν * sqrt μ) * K := by positivity
  induction js with
  | nil => trivial
  | cons j js ih =>
      obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hsep
      have hsort : js.Pairwise (fun a b => a < b) :=
        htail.imp (by intro a b hab; omega)
      have hmin : ∀ t ∈ js, j + k ≤ t :=
        fun t ht => (hfirst t ht).le
      have htailbound :=
        (weightedPoissonList_width_le hμ hν hβ w hw js
          (fun t ht => hhigh t (by simp [ht]))).trans
          (betaPivotRange_le hβ hR js hsort hmin)
      have hdelta := mul_le_mul_of_nonneg_left
        (betaPivotWeight_antitone hβ.le (hword j (by simp))) hδscale
      change (δscale * betaPivotWeight β ell +
        widthSum (weightedPoissonList hμ hν hβ w hw js) <
          (weightedPoissonSummand hμ hν hβ w hw j).separation) ∧
        ShortAtEveryPivot (weightedPoissonList hμ hν hβ w hw js)
          (δscale * betaPivotWeight β ell)
      refine ⟨?_, ih htail (fun t ht => hword t (by simp [ht]))
        (fun t ht => hlow t (by simp [ht])) (fun t ht => hhigh t (by simp [ht]))⟩
      calc
        _ ≤ δscale * betaPivotWeight β (j + margin) +
            (β / (β - 1)) * ((2 * ν * sqrt μ) * K) *
              betaPivotWeight β (j + k) := add_le_add hdelta htailbound
        _ = betaPivotWeight β j * (δscale * betaPivotWeight β margin +
            (β / (β - 1)) * ((2 * ν * sqrt μ) * K) * betaPivotWeight β k) := by
          rw [betaPivotWeight_add, betaPivotWeight_add]
          ring
        _ < betaPivotWeight β j * 1 :=
          mul_lt_mul_of_pos_left hnum (betaPivotWeight_pos hβ0 j)
        _ = betaPivotWeight β j := mul_one _
        _ ≤ (weightedPoissonSummand hμ hν hβ w hw j).separation := by
          rw [weightedPoissonSummand_separation]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (hlow j (by simp)) (betaPivotWeight_pos hβ0 j).le

theorem weightedPoisson_total_width {μ ν β K gap : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (hβ : 1 < β) (hK : 0 ≤ K)
    (w : ℕ → ℝ) (hw : ∀ j, w j ≠ 0) (js : List ℕ) {k H0 : ℕ}
    (hsep : js.Pairwise (fun j t => j + k < t))
    (hmin : ∀ j ∈ js, H0 ≤ j) (hhigh : ∀ j ∈ js, |w j| ≤ K)
    (hsize : (β / (β - 1)) * ((2 * ν * sqrt μ) * K) *
      betaPivotWeight β H0 < gap) :
    widthSum (weightedPoissonList hμ hν hβ w hw js) < gap := by
  have hsort : js.Pairwise (fun a b => a < b) :=
    hsep.imp (by intro a b hab; omega)
  have hR : 0 ≤ (2 * ν * sqrt μ) * K := by positivity
  exact ((weightedPoissonList_width_le hμ hν hβ w hw js hhigh).trans
    (betaPivotRange_le hβ hR js hsort hmin)).trans_lt hsize

theorem weighted_poisson_target_tower {ι : Type*} {μ ν β K δscale gap : ℝ}
    (hμ : 1 ≤ μ) (hν : 2 ≤ ν) (hβ : 1 < β) (hK : 0 ≤ K)
    (hδscale : 0 ≤ δscale) (w : ℕ → ℝ) (hw : ∀ j, w j ≠ 0)
    (js : List ℕ) {k margin H0 ell : ℕ}
    (hsep : js.Pairwise (fun j t => j + k < t))
    (hmin : ∀ j ∈ js, H0 ≤ j) (hword : ∀ j ∈ js, j + margin ≤ ell)
    (hlow : ∀ j ∈ js, 1 ≤ |w j|) (hhigh : ∀ j ∈ js, |w j| ≤ K)
    (hnum : δscale * betaPivotWeight β margin +
      (β / (β - 1)) * ((2 * ν * sqrt μ) * K) * betaPivotWeight β k < 1)
    (hsize : (β / (β - 1)) * ((2 * ν * sqrt μ) * K) *
      betaPivotWeight β H0 < gap)
    (hgap : 0 < gap) (a b : ι → ℝ)
    (hlen : ∀ i, b i - a i ≤ δscale * betaPivotWeight β ell)
    (htarget : ∀ i j, i ≠ j → b i + gap ≤ a j ∨ b j + gap ≤ a i) (σ : ℝ) :
    finiteSumEventMass (weightedPoissonList hμ hν hβ w hw js)
      (fun x => if σ + x ∈ ⋃ i, Set.Icc (a i) (b i) then 1 else 0) ≤
      (6 / sqrt μ) ^ js.length := by
  have hs := weightedPoisson_short hμ hν hβ hK hδscale w hw js
    hsep hword hlow hhigh hnum
  have hwid := weightedPoisson_total_width hμ hν hβ hK w hw js
    hsep hmin hhigh hsize
  have ht := finite_tower_periodic (weightedPoissonList hμ hν hβ w hw js) a b
    (mul_nonneg hδscale (betaPivotWeight_pos (lt_trans zero_lt_one hβ) ell).le)
    hgap hlen htarget hs hwid σ
  rwa [weightedPoissonList_cap] at ht

/-- Actual cube itineraries for arbitrary position-dependent signed weights.
The statement follows from the real targets of Lemma and the finite tower.
-/
theorem weighted_poisson_cubeItinerary_atom {q : ℕ}
    (A : Matrix (Fin q) (Fin q) ℤ) (β : ℝ) (hβ : 1 < β)
    (e : Fin q → ℝ) (he0 : e ≠ 0) (he : realMatrixMap A e = β • e)
    (J : ℕ) (hJ : 0 < J)
    (hgrid : (1 + integerMatrixMaxRowMass A) / (J : ℝ) < 1 / 4) :
    ∃ C_T gap : ℝ, 0 < C_T ∧ 0 < gap ∧
      ∀ μ ν : ℝ, ∀ hμ : 1 ≤ μ, ∀ hν : 2 ≤ ν,
      ∀ K : ℝ, 0 ≤ K → ∀ (w : ℕ → ℝ) (hw : ∀ j, w j ≠ 0) (js : List ℕ),
      ∀ k margin H0 ell : ℕ, 1 ≤ ell →
      js.Pairwise (fun j t => j + k < t) →
      (∀ j ∈ js, H0 ≤ j) → (∀ j ∈ js, j + margin ≤ ell) →
      (∀ j ∈ js, 1 ≤ |w j|) → (∀ j ∈ js, |w j| ≤ K) →
      (C_T * betaPivotWeight β margin +
        (β / (β - 1)) * ((2 * ν * sqrt μ) * K) * betaPivotWeight β k < 1) →
      ((β / (β - 1)) * ((2 * ν * sqrt μ) * K) * betaPivotWeight β H0 < gap) →
      ∀ θ offset : Fin q → ℝ, ∀ σ : ℝ, ∀ word : Fin ell → Fin q → Fin J,
      finiteSumEventMass (weightedPoissonList hμ hν hβ w hw js)
        (fun x => if cubeItinerary A J hJ θ
          (torusQuotient (offset + (σ + x) • e)) ell 0 = word then 1 else 0) ≤
        (6 / sqrt μ) ^ js.length := by
  obtain ⟨C_T, gap, hCT, hgap, htargets⟩ :=
    lemma_9_1_targets A β hβ e he0 he J hJ hgrid
  refine ⟨C_T, gap, hCT, hgap, ?_⟩
  intro μ ν hμ hν K hK w hw js k margin H0 ell hell hsep hmin hword
    hlow hhigh hnum hsize θ offset σ word
  obtain ⟨I, _hI, a, b, hcover, hlen, hseparated⟩ :=
    htargets ell hell θ offset word
  have hlen' : ∀ i, b i - a i ≤ C_T * betaPivotWeight β ell := by
    intro i
    simpa only [betaPivotWeight, div_eq_mul_inv, one_mul] using (hlen i).2
  have hbound := weighted_poisson_target_tower hμ hν hβ hK hCT.le w hw js
    hsep hmin hword hlow hhigh hnum hsize hgap a b hlen' hseparated σ
  have hpoint (x : ℝ) :
      (if cubeItinerary A J hJ θ (torusQuotient (offset + (σ + x) • e)) ell 0 = word
        then (1 : ℝ) else 0) ≤
      (if σ + x ∈ ⋃ i, Set.Icc (a i) (b i) then (1 : ℝ) else 0) := by
    by_cases hx : cubeItinerary A J hJ θ
        (torusQuotient (offset + (σ + x) • e)) ell 0 = word
    · have ht : σ + x ∈ torusItineraryLineTarget A J hJ θ offset e word := hx
      simp only [if_pos hx, if_pos (hcover ht), le_refl]
    · simp only [if_neg hx]
      split_ifs <;> norm_num
  exact (finiteSumEventMass_mono _ _ _ (fun x _ _ => hpoint x)).trans hbound

end LambertDigits.Pisot.Twist

#print axioms LambertDigits.Pisot.Twist.weightedPoisson_short
#print axioms LambertDigits.Pisot.Twist.weighted_poisson_target_tower
#print axioms LambertDigits.Pisot.Twist.weighted_poisson_cubeItinerary_atom
