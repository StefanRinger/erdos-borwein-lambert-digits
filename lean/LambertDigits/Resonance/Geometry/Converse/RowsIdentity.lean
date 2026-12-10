import LambertDigits.Resonance.Geometry.Converse.PoissonRawFibers
import LambertDigits.Resonance.Geometry.Converse.TowerSums
import LambertDigits.Resonance.Geometry.Converse.ExponentialForm
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.CanonicalWords

/-!
# The actual exponential row sum on the weight support

The small geometric structure fixes the actual reading sites. Its final
property is exactly the unshared-member condition: a selected source
site must not be read by any other row. Exterior sites may be shared
arbitrarily many times. The exterior sum is computed explicitly from
the fixed exterior vector.
-/

namespace LambertDigits.Resonance.Geometry.Converse

noncomputable section
open Finset LambertDigits.Digits.Foundation.PoissonCells LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical

variable {κ : Type*}

structure CellReadGeometry (α : κ → Type*) (D ι : Type*) (J : ℕ) where
  owner : κ → D
  site : D → ↥(Ioc 0 J) → ι
  loc : (Σ c, α c) → ι
  jmap : ∀ c, α c → ↥(Ioc 0 J)
  loc_injective : Function.Injective loc
  loc_eq : ∀ c u, loc ⟨c, u⟩ = site (owner c) (jmap c u)
  unshared : ∀ d j c u, site d j = loc ⟨c, u⟩ →
    d = owner c ∧ j = jmap c u

namespace CellReadGeometry

variable {D ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq D]
variable [Fintype ι] [DecidableEq ι]
variable {α : κ → Type*} [∀ c, Fintype (α c)] [∀ c, DecidableEq (α c)]
variable {J : ℕ} (G : CellReadGeometry α D ι J)

def memberReadEquiv (d : D) : ↥(towerRowCards α G.owner d) ≃
    {j : ↥(Ioc 0 J) // G.site d j ∈ cellSiteMask α G.loc} :=
  Equiv.ofBijective (fun v => ⟨G.jmap v.val.1 v.val.2, by
    have ho : G.owner v.val.1 = d := (mem_filter.mp v.property).2
    have hm : G.loc v.val ∈ cellSiteMask α G.loc := mem_image_of_mem _ (mem_univ _)
    simpa only [G.loc_eq, ho] using hm⟩) ⟨by
      intro v w h
      apply Subtype.ext
      apply G.loc_injective
      have hv : G.owner v.val.1 = d := (mem_filter.mp v.property).2
      have hw : G.owner w.val.1 = d := (mem_filter.mp w.property).2
      have hj := congrArg Subtype.val h
      change G.jmap v.val.1 v.val.2 = G.jmap w.val.1 w.val.2 at hj
      rw [G.loc_eq, G.loc_eq, hv, hw, hj], by
      intro j
      obtain ⟨v, hv, he⟩ := mem_image.mp j.property
      have hread := G.unshared d j.val v.1 v.2 he.symm
      refine ⟨⟨v, mem_filter.mpr ⟨mem_univ _, hread.1.symm⟩⟩, ?_⟩
      exact Subtype.ext hread.2.symm⟩

/-- Exact finite partition, with all selected occurrences counted once
and precisely the actual excluded occurrences in the other summand. -/
theorem row_sum_partition (d : D) (f : ↥(Ioc 0 J) → ℝ) :
    (∑ j : ↥(Ioc 0 J), f j) =
      (∑ v ∈ towerRowCards α G.owner d, f (G.jmap v.1 v.2)) +
        ∑ j : {j : ↥(Ioc 0 J) // G.site d j ∉ cellSiteMask α G.loc}, f j.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun j : ↥(Ioc 0 J) => G.site d j ∈ cellSiteMask α G.loc) f]
  rw [← Equiv.sum_comp (G.memberReadEquiv d) (fun j => f j.val)]
  change (∑ v : ↥(towerRowCards α G.owner d), f (G.jmap v.val.1 v.val.2)) + _ = _
  rw [sum_coe_sort (towerRowCards α G.owner d) (fun v => f (G.jmap v.1 v.2))]

def actualRowValue (a B : ℝ) (coefficient : D → ↥(Ioc 0 J) → ℝ)
    (x : ι → ℕ) (d : D) : ℝ :=
  ∑ j : ↥(Ioc 0 J), a ^ x (G.site d j) * coefficient d j / B ^ (j : ℕ)

def outsideRowSum (a B : ℝ) (coefficient : D → ↥(Ioc 0 J) → ℝ)
    (outside : ExcludedExponents (cellSiteMask α G.loc)) (d : D) : ℝ :=
  ∑ j : {j : ↥(Ioc 0 J) // G.site d j ∉ cellSiteMask α G.loc},
    a ^ outside ⟨G.site d j.val, j.property⟩ * coefficient d j.val / B ^ (j.val : ℕ)

def normalizedOuter (a B : ℝ) (coefficient : D → ↥(Ioc 0 J) → ℝ)
    (outside : ExcludedExponents (cellSiteMask α G.loc)) (γ : D → ℝ) (d : D) : ℝ :=
  G.outsideRowSum a B coefficient outside d / γ d

def countOffset (angle : ℝ) (vbar : ℤ) : ∀ c, α c → ℤ :=
  fun c u => siteOffset angle vbar (G.jmap c u : ℕ)

def memberMantissa (a angle : ℝ) (vbar : ℤ) (e : ∀ c, α c → ℤ) : ∀ c, α c → ℝ :=
  fun c u => powerMantissaValue a angle (fun _ => e c u - vbar) (G.jmap c u : ℕ)

theorem member_term_eq_on_support {a B angle μ : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hlog : Real.log a * angle = Real.log B)
    (vbar : ℤ) (e q : ∀ c, α c → ℤ)
    (coefficient : D → ↥(Ioc 0 J) → ℝ) (γ : D → ℝ)
    (hcoefficient : ∀ c u, coefficient (G.owner c) (G.jmap c u) = γ (G.owner c) * a ^ e c u)
    (outside : ExcludedExponents (cellSiteMask α G.loc)) (σ : CellPermutations α)
    (hweight : rawCellAssignmentProduct α μ (G.countOffset angle vbar) q σ ≠ 0)
    (c : κ) (u : α c) :
    let x := rawCellInsert α G.loc G.loc_injective (G.countOffset angle vbar) q outside σ
    a ^ x (G.site (G.owner c) (G.jmap c u)) * coefficient (G.owner c) (G.jmap c u) /
        B ^ (G.jmap c u : ℕ) =
      γ (G.owner c) * a ^ q c ((σ c).symm u) * G.memberMantissa a angle vbar e c u := by
  dsimp only
  rw [← G.loc_eq, hcoefficient]
  have hcount := rawCellInsert_cast_of_weight_ne_zero α μ G.loc G.loc_injective
    (G.countOffset angle vbar) q outside σ hweight c u
  have hheight :
      (rawCellInsert α G.loc G.loc_injective (G.countOffset angle vbar) q outside σ
        (G.loc ⟨c, u⟩) : ℤ) + vbar - ⌈((G.jmap c u : ℕ) : ℝ) * angle⌉ =
          q c ((σ c).symm u) := by
    rw [hcount]
    simp only [countOffset, siteOffset, Int.cast_natCast]
    ring
  rw [term_eq_height_mul_mantissa ha hB hlog _ (G.jmap c u : ℕ) (e c u) vbar,
    hheight]
  rfl

theorem row_site_sum_eq_card_sum (a : ℝ) (q : ∀ c, α c → ℤ)
    (ρ : ∀ c, α c → ℝ) (σ : CellPermutations α) (d : D) :
    (∑ v ∈ towerRowCards α G.owner d, a ^ q v.1 ((σ v.1).symm v.2) * ρ v.1 v.2) =
      ∑ v ∈ towerRowCards α G.owner d, towerCardTerm α a (fun v => q v.1 v.2) ρ σ v := by
  symm
  apply sum_equiv (Equiv.sigmaCongrRight σ)
  · intro v
    simp only [towerRowCards, mem_filter, mem_univ, true_and, Equiv.sigmaCongrRight_apply]
  · intro v hv
    rcases v with ⟨c, u⟩
    change a ^ q c u * ρ c ((σ c) u) = a ^ q c ((σ c).symm ((σ c) u)) * ρ c ((σ c) u)
    rw [Equiv.symm_apply_apply]

/-- The complete actual row sum agrees with the same tower row value on
every nonzero-weight assignment. The outside term is the displayed sum
over fixed excluded counts, not an arbitrary perturbation. -/
theorem actualRowValue_eq_tower_on_support {a B angle μ : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hlog : Real.log a * angle = Real.log B)
    (vbar : ℤ) (e q : ∀ c, α c → ℤ)
    (coefficient : D → ↥(Ioc 0 J) → ℝ) (γ : D → ℝ)
    (hcoefficient : ∀ c u, coefficient (G.owner c) (G.jmap c u) = γ (G.owner c) * a ^ e c u)
    (outside : ExcludedExponents (cellSiteMask α G.loc)) (σ : CellPermutations α)
    (hweight : rawCellAssignmentProduct α μ (G.countOffset angle vbar) q σ ≠ 0)
    (d : D) (hγ : γ d ≠ 0) :
    G.actualRowValue a B coefficient
      (rawCellInsert α G.loc G.loc_injective (G.countOffset angle vbar) q outside σ) d =
      towerRowValue α G.owner a (fun v => q v.1 v.2) (G.memberMantissa a angle vbar e)
        (G.normalizedOuter a B coefficient outside γ) γ σ d := by
  let x := rawCellInsert α G.loc G.loc_injective (G.countOffset angle vbar) q outside σ
  have hout : outsideCounts α G.loc x = outside :=
    insertCellCounts_outside α G.loc G.loc_injective _ outside
  have houter : (∑ j : {j : ↥(Ioc 0 J) // G.site d j ∉ cellSiteMask α G.loc},
      a ^ x (G.site d j.val) * coefficient d j.val / B ^ (j.val : ℕ)) =
        G.outsideRowSum a B coefficient outside d := by
    apply sum_congr rfl
    intro j hj
    rw [show x (G.site d j.val) = outside ⟨G.site d j.val, j.property⟩ from
      congrFun hout ⟨G.site d j.val, j.property⟩]
  have hmember : (∑ v ∈ towerRowCards α G.owner d,
      a ^ x (G.site d (G.jmap v.1 v.2)) * coefficient d (G.jmap v.1 v.2) /
        B ^ (G.jmap v.1 v.2 : ℕ)) =
      γ d * ∑ v ∈ towerRowCards α G.owner d,
        a ^ q v.1 ((σ v.1).symm v.2) * G.memberMantissa a angle vbar e v.1 v.2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro v hv
    have ho : G.owner v.1 = d := (mem_filter.mp hv).2
    have h := G.member_term_eq_on_support ha hB hlog vbar e q coefficient γ
      hcoefficient outside σ hweight v.1 v.2
    dsimp only at h
    simpa only [ho, mul_assoc] using h
  change (∑ j : ↥(Ioc 0 J), a ^ x (G.site d j) * coefficient d j / B ^ (j : ℕ)) = _
  rw [G.row_sum_partition d, hmember, houter,
    G.row_site_sum_eq_card_sum a q (G.memberMantissa a angle vbar e) σ d]
  unfold towerRowValue normalizedOuter
  rw [mul_add, mul_div_cancel₀ _ hγ]
  ring

def actualRowCode {B : ℕ} (hB : 0 < B) (L : ℕ) (a : ℝ)
    (coefficient : D → ↥(Ioc 0 J) → ℝ) (x : ι → ℕ) : D → Fin (B ^ L) :=
  fun d => wordCodeFin hB L (G.actualRowValue a B coefficient x d)

theorem actualRowCode_eq_tower_on_support {a angle μ : ℝ} {B : ℕ}
    (ha : 0 < a) (hB : 0 < B) (hlog : Real.log a * angle = Real.log B) (L : ℕ)
    (vbar : ℤ) (e q : ∀ c, α c → ℤ)
    (coefficient : D → ↥(Ioc 0 J) → ℝ) (γ : D → ℝ) (hγ : ∀ d, γ d ≠ 0)
    (hcoefficient : ∀ c u, coefficient (G.owner c) (G.jmap c u) = γ (G.owner c) * a ^ e c u)
    (outside : ExcludedExponents (cellSiteMask α G.loc)) (σ : CellPermutations α)
    (hweight : rawCellAssignmentProduct α μ (G.countOffset angle vbar) q σ ≠ 0) :
    G.actualRowCode hB L a coefficient
      (rawCellInsert α G.loc G.loc_injective (G.countOffset angle vbar) q outside σ) =
      fun d => wordCodeFin hB L (towerRowValue α G.owner a (fun v => q v.1 v.2)
        (G.memberMantissa a angle vbar e) (G.normalizedOuter a B coefficient outside γ) γ σ d) := by
  funext d
  unfold actualRowCode
  rw [G.actualRowValue_eq_tower_on_support ha (Nat.cast_pos.mpr hB) hlog
    vbar e q coefficient γ hcoefficient outside σ hweight d (hγ d)]

#print axioms row_sum_partition
#print axioms member_term_eq_on_support
#print axioms actualRowValue_eq_tower_on_support
#print axioms actualRowCode_eq_tower_on_support

end CellReadGeometry
end
end LambertDigits.Resonance.Geometry.Converse
