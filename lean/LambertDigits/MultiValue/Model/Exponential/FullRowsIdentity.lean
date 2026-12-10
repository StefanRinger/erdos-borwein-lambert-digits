import LambertDigits.MultiValue.Model.Exponential.FullCardFibers
import LambertDigits.MultiValue.Model.Exponential.CardSizeIdentity
import LambertDigits.MultiValue.Model.Exponential.RealTower
import LambertDigits.Resonance.Geometry.Converse.RowsIdentity

/-! # The literal multi-class row sum on a full-card fiber

The coefficient identity is applied to every actual member term. The row sum
is then partitioned using the existing unshared-site geometry. The
exterior contribution consists exactly of the fixed excluded vector
coordinates; no independent outside perturbation is introduced.
-/

noncomputable section

namespace LambertDigits.MultiValue.Model.Exponential

open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.Geometry.Converse
open scoped BigOperators Classical

variable {rank : ℕ} {pivot : Fin rank}
variable {κ D ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable [Fintype ι] [DecidableEq ι]
variable {A : κ → Type*} [∀ c, Fintype (A c)] [∀ c, DecidableEq (A c)]
variable {J : ℕ} (G : CellReadGeometry A D ι J)

/-- The mask of complete selected coordinates is exactly the product
of the physical selected-site mask and the class set. -/
theorem full_cell_mask_mem_iff (loc : (Σ c, A c) → ι) (site : ι) (b : Fin rank) :
    (site, b) ∈ cellSiteMask (fun c => A c × Fin rank) (fullCellLoc A loc) ↔
      site ∈ cellSiteMask A loc := by
  constructor
  · intro h
    obtain ⟨⟨c, u, e⟩, hcu, he⟩ := mem_image.mp h
    refine mem_image.mpr ⟨⟨c, u⟩, mem_univ _, ?_⟩
    exact congrArg Prod.fst he
  · intro h
    obtain ⟨⟨c, u⟩, hcu, he⟩ := mem_image.mp h
    refine mem_image.mpr ⟨⟨c, u, b⟩, mem_univ _, ?_⟩
    change (loc ⟨c, u⟩, b) = (site, b)
    rw [he]

def fullActualRowValue (values : Fin rank → ℝ) (base : ℝ)
    (coefficient : D → ↥(Ioc 0 J) → ℝ) (x : ι × Fin rank → ℕ) (d : D) : ℝ :=
  ∑ j : ↥(Ioc 0 J), (∏ b : Fin rank, values b ^ x (G.site d j, b)) *
    coefficient d j / base ^ (j : ℕ)

/-- The literal outside sum, including every excluded class coordinate. -/
def fullOutsideRowSum (values : Fin rank → ℝ) (base : ℝ)
    (coefficient : D → ↥(Ioc 0 J) → ℝ)
    (outside : FullOutsideCounts (rank := rank) A G.loc) (d : D) : ℝ :=
  ∑ j : {j : ↥(Ioc 0 J) // G.site d j ∉ cellSiteMask A G.loc},
    (∏ b : Fin rank, values b ^ outside ⟨(G.site d j.val, b),
      fun h => j.property ((full_cell_mask_mem_iff G.loc (G.site d j.val) b).mp h)⟩) *
      coefficient d j.val / base ^ (j.val : ℕ)

def fullNormalizedOuter (values : Fin rank → ℝ) (base : ℝ)
    (coefficient : D → ↥(Ioc 0 J) → ℝ)
    (outside : FullOutsideCounts (rank := rank) A G.loc) (γ : D → ℝ) (d : D) : ℝ :=
  fullOutsideRowSum G values base coefficient outside d / γ d

def fullCountOffset (angle : ℝ) (center : Fin rank → ℤ) (pivot : Fin rank) :
    ∀ c, A c → ℤ :=
  fun c u => siteOffset angle (center pivot) (G.jmap c u : ℕ)

def fullMemberMantissa (pivotValue angle : ℝ) (theta : Fin rank → ℝ)
    (outside : ∀ c, A c → Fin rank → ℤ) (center : Fin rank → ℤ) : ∀ c, A c → ℝ :=
  fun c u => multiSiteMantissa pivotValue angle theta (outside c u) center (G.jmap c u : ℕ)

/-- the actual member summand equals the assigned
full-card magnitude times its site factor on the true Poisson support.
-/
theorem full_member_term_eq_on_support
    {values theta mean : Fin rank → ℝ} {base angle : ℝ}
    (hvalues : ∀ b, 0 < values b) (hbase : 0 < base)
    (htheta : theta pivot = 1)
    (hlog : ∀ b, Real.log (values pivot) * theta b = Real.log (values b))
    (hbaseLog : Real.log (values pivot) * angle = Real.log base)
    (center : Fin rank → ℤ) (exponent : ∀ c, A c → Fin rank → ℤ)
    (cards : ∀ c, A c → MultiCard pivot)
    (coefficient : D → ↥(Ioc 0 J) → ℝ) (γ : D → ℝ)
    (hcoefficient : ∀ c u, coefficient (G.owner c) (G.jmap c u) =
      γ (G.owner c) * ∏ b : Fin rank, values b ^ exponent c u b)
    (outside : FullOutsideCounts (rank := rank) A G.loc) (σ : CellPermutations A)
    (hweight : fullCellAssignmentProduct A mean (fullCountOffset G angle center pivot) cards σ ≠ 0)
    (c : κ) (u : A c) :
    let x := fullCellInsert A G.loc G.loc_injective (fullCountOffset G angle center pivot) cards outside σ
    (∏ b : Fin rank, values b ^ x (G.site (G.owner c) (G.jmap c u), b)) *
        coefficient (G.owner c) (G.jmap c u) / base ^ (G.jmap c u : ℕ) =
      γ (G.owner c) * (values pivot) ^ cardSize theta center (cards c ((σ c).symm u)) *
        fullMemberMantissa G (values pivot) angle theta exponent center c u := by
  dsimp only
  rw [← G.loc_eq, hcoefficient]
  let x := fullCellInsert A G.loc G.loc_injective (fullCountOffset G angle center pivot) cards outside σ
  have hcard := fullCellInsert_card_of_weight_ne_zero A mean G.loc G.loc_injective
    (fullCountOffset G angle center pivot) cards outside σ hweight c u
  have hterm := full_term_eq_card_size_mul_site_mantissa pivot hvalues hbase htheta hlog hbaseLog
    (fun b => x (G.loc ⟨c, u⟩, b)) (exponent c u) center (G.jmap c u : ℕ)
  change cardOfCounts pivot (siteOffset angle (center pivot) (G.jmap c u : ℕ))
    (fun b => x (G.loc ⟨c, u⟩, b)) = _ at hcard
  rw [hcard] at hterm
  change (∏ b : Fin rank, values b ^ x (G.loc ⟨c, u⟩, b)) *
      (γ (G.owner c) * ∏ b : Fin rank, values b ^ exponent c u b) /
      base ^ (G.jmap c u : ℕ) = _
  calc
    _ = γ (G.owner c) *
        (((∏ b : Fin rank, values b ^ x (G.loc ⟨c, u⟩, b)) *
          ∏ b : Fin rank, values b ^ exponent c u b) / base ^ (G.jmap c u : ℕ)) := by ring
    _ = _ := by rw [hterm]; unfold fullMemberMantissa; ring

/-- Reindex the actual member-site sum by the full physical cards. -/
theorem full_row_site_sum_eq_real_card_sum (a : ℝ) (size : TowerCard A → ℝ)
    (ρ : ∀ c, A c → ℝ) (σ : CellPermutations A) (d : D) :
    (∑ v ∈ towerRowCards A G.owner d, a ^ size ⟨v.1, (σ v.1).symm v.2⟩ * ρ v.1 v.2) =
      ∑ v ∈ towerRowCards A G.owner d, realTowerCardTerm A a size ρ σ v := by
  symm
  apply sum_equiv (Equiv.sigmaCongrRight σ)
  · intro v
    simp only [towerRowCards, mem_filter, mem_univ, true_and, Equiv.sigmaCongrRight_apply]
  · intro v hv
    rcases v with ⟨c, u⟩
    change a ^ size ⟨c, u⟩ * ρ c ((σ c) u) =
      a ^ size ⟨c, (σ c).symm ((σ c) u)⟩ * ρ c ((σ c) u)
    rw [Equiv.symm_apply_apply]

/-- equality between the literal multivalue row
sum and its real-size tower on every nonzero full assignment weight.
-/
theorem fullActualRowValue_eq_realTower_on_support
    {values theta mean : Fin rank → ℝ} {base angle : ℝ}
    (hvalues : ∀ b, 0 < values b) (hbase : 0 < base)
    (htheta : theta pivot = 1)
    (hlog : ∀ b, Real.log (values pivot) * theta b = Real.log (values b))
    (hbaseLog : Real.log (values pivot) * angle = Real.log base)
    (center : Fin rank → ℤ) (exponent : ∀ c, A c → Fin rank → ℤ)
    (cards : ∀ c, A c → MultiCard pivot)
    (coefficient : D → ↥(Ioc 0 J) → ℝ) (γ : D → ℝ)
    (hcoefficient : ∀ c u, coefficient (G.owner c) (G.jmap c u) =
      γ (G.owner c) * ∏ b : Fin rank, values b ^ exponent c u b)
    (outside : FullOutsideCounts (rank := rank) A G.loc) (σ : CellPermutations A)
    (hweight : fullCellAssignmentProduct A mean (fullCountOffset G angle center pivot) cards σ ≠ 0)
    (d : D) (hγ : γ d ≠ 0) :
    fullActualRowValue G values base coefficient
      (fullCellInsert A G.loc G.loc_injective (fullCountOffset G angle center pivot) cards outside σ) d =
      realTowerRowValue A G.owner (values pivot)
        (fun v => cardSize theta center (cards v.1 v.2))
        (fullMemberMantissa G (values pivot) angle theta exponent center)
        (fullNormalizedOuter G values base coefficient outside γ) γ σ d := by
  let x := fullCellInsert A G.loc G.loc_injective (fullCountOffset G angle center pivot) cards outside σ
  have hout : outsideCounts (fun c => A c × Fin rank) (fullCellLoc A G.loc) x = outside :=
    insertCellCounts_outside _ _ (fullCellLoc_injective A G.loc G.loc_injective) _ outside
  have houter : (∑ j : {j : ↥(Ioc 0 J) // G.site d j ∉ cellSiteMask A G.loc},
      (∏ b : Fin rank, values b ^ x (G.site d j.val, b)) *
        coefficient d j.val / base ^ (j.val : ℕ)) =
      fullOutsideRowSum G values base coefficient outside d := by
    apply sum_congr rfl
    intro j hj
    congr 2
    apply prod_congr rfl
    intro b hb
    congr 1
    exact congrFun hout ⟨(G.site d j.val, b),
      fun h => j.property ((full_cell_mask_mem_iff G.loc (G.site d j.val) b).mp h)⟩
  have hmember : (∑ v ∈ towerRowCards A G.owner d,
      (∏ b : Fin rank, values b ^ x (G.site d (G.jmap v.1 v.2), b)) *
        coefficient d (G.jmap v.1 v.2) / base ^ (G.jmap v.1 v.2 : ℕ)) =
      γ d * ∑ v ∈ towerRowCards A G.owner d,
        (values pivot) ^ cardSize theta center (cards v.1 ((σ v.1).symm v.2)) *
          fullMemberMantissa G (values pivot) angle theta exponent center v.1 v.2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro v hv
    have ho : G.owner v.1 = d := (mem_filter.mp hv).2
    have h := full_member_term_eq_on_support G hvalues hbase htheta hlog hbaseLog center exponent
      cards coefficient γ hcoefficient outside σ hweight v.1 v.2
    dsimp only at h
    simpa only [ho, mul_assoc] using h
  change (∑ j : ↥(Ioc 0 J), (∏ b : Fin rank, values b ^ x (G.site d j, b)) *
    coefficient d j / base ^ (j : ℕ)) = _
  rw [G.row_sum_partition d, hmember, houter,
    full_row_site_sum_eq_real_card_sum G (values pivot)
      (fun v => cardSize theta center (cards v.1 v.2))
      (fullMemberMantissa G (values pivot) angle theta exponent center) σ d]
  unfold realTowerRowValue fullNormalizedOuter
  rw [mul_add, mul_div_cancel₀ _ hγ]
  ring

def fullActualRowCode {B : ℕ} (hB : 0 < B) (wordLength : ℕ) (values : Fin rank → ℝ)
    (coefficient : D → ↥(Ioc 0 J) → ℝ) (x : ι × Fin rank → ℕ) : D → Fin (B ^ wordLength) :=
  fun d => wordCodeFin hB wordLength (fullActualRowValue G values B coefficient x d)

/-- Equality of the actual simultaneous row words with the finite tower
observable on precisely the true Poisson support. -/
theorem fullActualRowCode_eq_realTower_on_support
    {values theta mean : Fin rank → ℝ} {angle : ℝ} {B : ℕ}
    (hvalues : ∀ b, 0 < values b) (hB : 0 < B) (wordLength : ℕ)
    (htheta : theta pivot = 1)
    (hlog : ∀ b, Real.log (values pivot) * theta b = Real.log (values b))
    (hbaseLog : Real.log (values pivot) * angle = Real.log (B : ℝ))
    (center : Fin rank → ℤ) (exponent : ∀ c, A c → Fin rank → ℤ)
    (cards : ∀ c, A c → MultiCard pivot)
    (coefficient : D → ↥(Ioc 0 J) → ℝ) (γ : D → ℝ) (hγ : ∀ d, γ d ≠ 0)
    (hcoefficient : ∀ c u, coefficient (G.owner c) (G.jmap c u) =
      γ (G.owner c) * ∏ b : Fin rank, values b ^ exponent c u b)
    (outside : FullOutsideCounts (rank := rank) A G.loc) (σ : CellPermutations A)
    (hweight : fullCellAssignmentProduct A mean (fullCountOffset G angle center pivot) cards σ ≠ 0) :
    fullActualRowCode G hB wordLength values coefficient
      (fullCellInsert A G.loc G.loc_injective (fullCountOffset G angle center pivot) cards outside σ) =
      fun d => wordCodeFin hB wordLength
        (realTowerRowValue A G.owner (values pivot)
          (fun v => cardSize theta center (cards v.1 v.2))
          (fullMemberMantissa G (values pivot) angle theta exponent center)
          (fullNormalizedOuter G values B coefficient outside γ) γ σ d) := by
  funext d
  unfold fullActualRowCode
  rw [fullActualRowValue_eq_realTower_on_support G hvalues (Nat.cast_pos.mpr hB)
    htheta hlog hbaseLog center exponent cards coefficient γ hcoefficient outside σ hweight d (hγ d)]

#print axioms full_member_term_eq_on_support
#print axioms fullActualRowValue_eq_realTower_on_support
#print axioms fullActualRowCode_eq_realTower_on_support

end LambertDigits.MultiValue.Model.Exponential
