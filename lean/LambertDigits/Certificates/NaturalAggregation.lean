import LambertDigits.Foundations.Canonical.Binary.ProxyPairClosure

/-! # The unit-aggregated positive excess, with source phases summed first

This module treats the slope r = 1. Its collision quantity retains the
actual finite valuation configuration and sums over the source phase before
taking the positive part. The ensuing upper bound is the aggregate bound
used in the paper's proof of Proposition; no bound on a sum of
positive parts of finer phase classes is inferred.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Certificates
open LambertDigits.Arithmetic.Model LambertDigits.Arithmetic.Model.PaperParameter LambertDigits.Arithmetic.Model.PaperArray LambertDigits.Poisson.Hits LambertDigits.Collision
open LambertDigits.Binary LambertDigits.Binary.FiniteEncoding LambertDigits.Binary.ProxyPairDistance
open LambertDigits.Binary.ProxyMarkTargets LambertDigits.Binary.ProxyMarkLoss
open LambertDigits.Binary.ProxyPairClosure

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Equal r=1 proxy heights force equality of the original source residues. -/
theorem binary_collision_source_mod_eq {q m n : ℕ} (hq : 0 < q)
    (hmn : m < n) (hh : proxyHeight 1 q m = proxyHeight 1 q n) :
    m % q = n % q := by
  rw [collision_source_eq_quotient_gap hq hmn hh]
  simp only [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod]

/-- Exact finite partition of literal collisions by their common source phase. -/
theorem classPairs_card_eq_sum_phase (q : ℕ) (hq : 0 < q)
    (P : ℕ → Prop) (S : Finset ℕ) :
    (classPairs q P S).card =
      ∑ ξ : Fin q, (classPairs q (fun n => P n ∧ n % q = ξ.val) S).card := by
  let f : ℕ × ℕ → Fin q := fun p => ⟨p.1 % q, Nat.mod_lt _ hq⟩
  have hf : (classPairs q P S : Set (ℕ × ℕ)).MapsTo f (univ : Finset (Fin q)) := by
    intro p hp
    exact mem_univ _
  rw [card_eq_sum_card_fiberwise hf]
  apply sum_congr rfl
  intro ξ hξ
  congr 1
  ext p
  simp only [mem_filter, classPairs]
  have hphase : p.1 < p.2 → proxyHeight 1 q p.1 = proxyHeight 1 q p.2 →
      p.1 % q = p.2 % q := fun hlt heq => binary_collision_source_mod_eq hq hlt heq
  change ((p ∈ S ×ˢ S ∧ p.1 < p.2 ∧ proxyHeight 1 q p.1 = proxyHeight 1 q p.2 ∧
      P p.1 ∧ P p.2) ∧ f p = ξ) ↔
    p ∈ S ×ˢ S ∧ p.1 < p.2 ∧ proxyHeight 1 q p.1 = proxyHeight 1 q p.2 ∧
      (P p.1 ∧ p.1 % q = ξ.val) ∧ (P p.2 ∧ p.2 % q = ξ.val)
  constructor
  · rintro ⟨⟨hS, hlt, heq, hP, hP'⟩, hf⟩
    have hp : p.1 % q = ξ.val := congrArg Fin.val hf
    exact ⟨hS, hlt, heq, ⟨hP, hp⟩, ⟨hP', (hphase hlt heq).symm.trans hp⟩⟩
  · rintro ⟨hS, hlt, heq, ⟨hP, hp⟩, ⟨hP', hp'⟩⟩
    exact ⟨⟨hS, hlt, heq, hP, hP'⟩, Fin.ext hp⟩

theorem classCollisionMean_eq_sum_phase (q : ℕ) (hq : 0 < q)
    (P : ℕ → Prop) (u : ℝ) :
    classCollisionMean q P u =
      ∑ ξ : Fin q, classCollisionMean q (fun n => P n ∧ n % q = ξ.val) u := by
  unfold classCollisionMean
  rw [classPairs_card_eq_sum_phase q hq P]
  simp only [Nat.cast_sum, sum_div]

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k : ℕ)

/-- The collision class is the complete unit dataset, with no source-phase cut. -/
def aggregatedUnitCollision (q : ℕ) (x : FiniteValuationConfig sites d.S₀ k)
    (u : ℝ) : ℝ :=
  classCollisionMean q (fun n => finiteValuationConfig sites d.S₀ k n = x) u

/-- The paper's r=1 centre: sum the squared phase densities for one unit mark. -/
def aggregatedUnitCenter (q : ℕ) (x : FiniteValuationConfig sites d.S₀ k) : ℝ :=
  (q : ℝ) / 2 * ∑ ξ : Fin q, (finiteProxyDensity d sites k q (x, ξ)) ^ 2

/-- The positive part is taken only after aggregating all source phases. -/
def aggregatedExcessSum (q : ℕ) (u : ℝ) : ℝ :=
  ∑ x : FiniteValuationConfig sites d.S₀ k,
    max 0 (aggregatedUnitCollision d sites k q x u - aggregatedUnitCenter d sites k q x)

/-- All dilation parameters are evaluated at the outer scale Y. -/
def aggregatedExcessMean (q : ℕ) (Y : ℝ) : ℝ :=
  dilationMean (aggregatedExcessSum d sites k q) Y

theorem aggregatedExcessMean_nonneg (q : ℕ) (Y : ℝ) :
    0 ≤ aggregatedExcessMean d sites k q Y :=
  dilation_mean_nonneg (fun _ => sum_nonneg (fun _ _ => le_max_left _ _)) Y

theorem aggregatedUnitCollision_eq_sum_phase (hq : 0 < q)
    (x : FiniteValuationConfig sites d.S₀ k) (u : ℝ) :
    aggregatedUnitCollision d sites k q x u =
      ∑ ξ : Fin q, classCollisionMean q
        (fun n => finiteProxyLabelHolds d sites k q n (x, ξ)) u :=
  classCollisionMean_eq_sum_phase q hq _ u

theorem aggregatedUnitCenter_sum (q : ℕ) :
    (∑ x : FiniteValuationConfig sites d.S₀ k, aggregatedUnitCenter d sites k q x) =
      squareMass (q := q) d sites k / 2 := by
  simp only [aggregatedUnitCenter, squareMass, Fintype.sum_prod_type, ← mul_sum]
  ring

/-- The source-pair upper bound needs precisely the aggregated positive excess. -/
theorem classCollisionMeanOnDilations_le_aggregated (hq : 0 < q) (Y : ℝ) :
    classCollisionMeanOnDilations (q := q) d sites k Y (1 / 2) ≤
      squareMass (q := q) d sites k / 2 + aggregatedExcessMean d sites k q Y := by
  have hM : (0 : ℝ) < M Y (1 / 2) := by
    exact_mod_cast M_pos Y (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hpoint (v : ℕ) :
      (∑ γ : FiniteProxyLabel d sites k q,
        classCollisionMean q (fun n => finiteProxyLabelHolds d sites k q n γ) (N Y / v)) ≤
      squareMass (q := q) d sites k / 2 + aggregatedExcessSum d sites k q (N Y / v) := by
    rw [Fintype.sum_prod_type]
    simp_rw [← aggregatedUnitCollision_eq_sum_phase d sites k hq]
    rw [← aggregatedUnitCenter_sum d sites k q]
    unfold aggregatedExcessSum
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have hh := le_max_right 0
      (aggregatedUnitCollision d sites k q x (N Y / v) - aggregatedUnitCenter d sites k q x)
    linarith
  have hsum := sum_le_sum (s := words Y (1 / 2)) (fun v _ => hpoint v)
  have hexc : (∑ v ∈ words Y (1 / 2), aggregatedExcessSum d sites k q (N Y / v)) =
      aggregatedExcessMean d sites k q Y * (M Y (1 / 2) : ℝ) := by
    unfold aggregatedExcessMean dilationMean
    rw [← words_half_eq_full]
    simp only [N, M]
    exact (div_mul_cancel₀ _ (ne_of_gt hM)).symm
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  rw [hexc] at hsum
  unfold classCollisionMeanOnDilations
  rw [sum_comm]
  apply (div_le_iff₀ hM).mpr
  change (∑ v ∈ words Y (1 / 2), ∑ γ : FiniteProxyLabel d sites k q,
    classCollisionMean q (fun n => finiteProxyLabelHolds d sites k q n γ) (N Y / v)) ≤ _
  dsimp only [M] at hsum ⊢
  nlinarith only [hsum]

#print axioms classCollisionMean_eq_sum_phase
#print axioms classCollisionMeanOnDilations_le_aggregated

end LambertDigits.Certificates
