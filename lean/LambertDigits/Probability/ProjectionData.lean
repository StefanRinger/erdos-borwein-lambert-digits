import LambertDigits.Probability.ProjectionFiltration
import LambertDigits.Probability.BudgetBasis

/-!
# Finite source data and their exact target-list projection

The auxiliary structure allows a finite site alphabet before projection.
The output remains the required reading-field structure. Impossible lists
have no mass and are not required in the geometry.
-/

noncomputable section
open scoped BigOperators Classical
open Finset
namespace LambertDigits.Probability

/-- Positive image mass has a preimage point of positive actual mass. -/
theorem image_weight_ne_zero_preimage {α β : Type*} [Fintype α]
    (P : α → ℝ) (f : α → β) (y : β) (hy : imageWeight P f y ≠ 0) :
    ∃ x, P x ≠ 0 ∧ f x = y := by
  by_contra h
  apply hy
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : f x = y
  · have hp : P x = 0 := by
      by_contra hp
      exact h ⟨x, hp, hx⟩
    simp [hx, hp]
  · simp [hx]

/-- An unprojected finite reading field with fixed site-target maps. -/
structure SourceField (S α : Type*) [Fintype S] [Fintype α] (J k : ℕ) where
  pi : S → ℝ
  admissible : S → Fin k → Finset α
  A : S → Fin k → α → targetList J
  P : S → (Fin k → α) → ℝ
  q : S → Fin k → α → ℝ
  pi_nonneg : ∀ s, 0 ≤ pi s
  pi_sum : ∑ s, pi s = 1
  P_nonneg : ∀ s x, 0 ≤ P s x
  P_sum : ∀ s, ∑ x, P s x = 1
  pAdmissible : ∀ s x, P s x ≠ 0 → ∀ i, x i ∈ admissible s i
  q_nonneg : ∀ s i z, 0 ≤ q s i z
  q_sum : ∀ s i, ∑ z, q s i z = 1
  qAdmissible : ∀ s i z, z ∉ admissible s i → q s i z = 0
  P_ll_q : ∀ s x, P s x ≠ 0 → ∀ i, q s i (x i) ≠ 0

namespace SourceField
variable {S α : Type*} [Fintype S] [Fintype α] {J k : ℕ} (Q : SourceField S α J k)

def imageP (s : S) : path J k → ℝ := imageWeight (Q.P s) (coordinates_image (Q.A s))
def imageQ (s : S) (i : Fin k) : targetList J → ℝ := imageWeight (Q.q s i) (Q.A s i)
def imageAdmissible (s : S) (i : Fin k) : Finset (targetList J) := (Q.admissible s i).image (Q.A s i)

theorem image_q_admissible (s : S) (i : Fin k) (B : targetList J) (hB : B ∉ Q.imageAdmissible s i) :
    Q.imageQ s i B = 0 := by
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : Q.A s i z = B
  · have hzz : z ∉ Q.admissible s i := by
      intro h
      exact hB (Finset.mem_image.mpr ⟨z, h, hz⟩)
    simp [hz, Q.qAdmissible s i z hzz]
  · simp [hz]

theorem image_q_sum (s : S) (i : Fin k) : ∑ B ∈ Q.imageAdmissible s i, Q.imageQ s i B = 1 := by
  calc
    _ = ∑ B, Q.imageQ s i B := Finset.sum_subset (Finset.subset_univ _)
      (fun B _ hB => Q.image_q_admissible s i B hB)
    _ = ∑ z, Q.q s i z := image_weight_sum _ _
    _ = 1 := Q.q_sum s i

theorem image_p_admissible (s : S) (y : path J k) (hy : Q.imageP s y ≠ 0) (i : Fin k) :
    y i ∈ Q.imageAdmissible s i := by
  obtain ⟨x, hx, hxy⟩ := image_weight_ne_zero_preimage (Q.P s) (coordinates_image (Q.A s)) y hy
  exact Finset.mem_image.mpr ⟨x i, Q.pAdmissible s x hx i, congrFun hxy i⟩

theorem image_p_ll_q (s : S) (y : path J k) (hy : Q.imageP s y ≠ 0) (i : Fin k) :
    Q.imageQ s i (y i) ≠ 0 := by
  obtain ⟨x, hx, hxy⟩ := image_weight_ne_zero_preimage (Q.P s) (coordinates_image (Q.A s)) y hy
  have hpos : 0 < Q.q s i (x i) := lt_of_le_of_ne (Q.q_nonneg s i (x i)) (Ne.symm (Q.P_ll_q s x hx i))
  have hle : Q.q s i (x i) ≤ Q.imageQ s i (y i) := by
    have he : Q.A s i (x i) = y i := congrFun hxy i
    change Q.q s i (x i) ≤ imageWeight (Q.q s i) (Q.A s i) (y i)
    rw [← he]
    exact weight_le_image_weight (Q.q_nonneg s i) (Q.A s i) (x i)
  exact (hpos.trans_le hle).ne'

/-- The projection lands exactly in the required core structure. -/
def projection : ReadField S J k where
  π := Q.pi
  admissible := Q.imageAdmissible
  P := Q.imageP
  q := Q.imageQ
  π_nonneg := Q.pi_nonneg
  π_sum := Q.pi_sum
  P_nonneg := fun s => image_weight_nonneg (Q.P_nonneg s) _
  P_sum := fun s => (image_weight_sum _ _).trans (Q.P_sum s)
  pAdmissible := Q.image_p_admissible
  q_nonneg := fun s i => image_weight_nonneg (Q.q_nonneg s i) _
  q_sum := Q.image_q_sum
  qAdmissible := Q.image_q_admissible
  P_ll_q := Q.image_p_ll_q

/-- The original count before alphabet projection. -/
def sourceN (s : S) (x : Fin k → α) (a : Fin J) : ℝ :=
  ∑ i, if a ∈ Q.A s i (x i) then 1 else 0

@[simp] theorem projection_n (s : S) (x : Fin k → α) (a : Fin J) :
    N (coordinates_image (Q.A s) x) a = Q.sourceN s x a := rfl

/-- Every functional of the entire count vector is preserved exactly. -/
theorem projection_counter_law (s : S) (f : (Fin J → ℝ) → ℝ) :
    expectation (Q.projection.P s) (fun y => f (N y)) =
      expectation (Q.P s) (fun x => f (Q.sourceN s x)) := by
  exact image_weight_expectation (Q.P s) (coordinates_image (Q.A s)) (fun y => f (N y))

/-- The exact reference hit mass, including the admissible image family. -/
theorem projection_reference_hits (s : S) (i : Fin k) (a : Fin J) :
    Q.projection.referenceHits s i a = ∑ z, if a ∈ Q.A s i z then Q.q s i z else 0 := by
  rw [ReadField.reference_hits_eq]
  exact projection_hit_mass (Q.q s i) (Q.A s i) a

/-- Finite KL data processing of the full field. -/
theorem projection_k_le (s : S) :
    Q.projection.K s ≤ kl (Q.P s) (fun x => ∏ i, Q.q s i (x i)) := by
  apply projection_kl_le (Q.P_nonneg s) (Q.q_nonneg s) _ (Q.A s)
  intro x hx
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Q.P_ll_q s x hx i)

/-- The reconditioned hit squares can only decrease. -/
theorem projection_s2_at_le (s : S) :
    Q.projection.s2At s ≤ rawS2 (Q.P s) (Q.A s) := by
  rw [ReadField.s2_at_eq_raw_s2]
  exact projection_s2_le (Q.P_nonneg s) (Q.A s)

theorem projection_kbar_le :
    Q.projection.Kbar ≤ ∑ s, Q.pi s * kl (Q.P s) (fun x => ∏ i, Q.q s i (x i)) := by
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (Q.projection_k_le s) (Q.pi_nonneg s)

theorem projection_s2_mean_le :
    Q.projection.S2 ≤ ∑ s, Q.pi s * rawS2 (Q.P s) (Q.A s) := by
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (Q.projection_s2_at_le s) (Q.pi_nonneg s)

/-- Every geometric assumption transfers solely from actual preimage
lists to their admissible images. -/
theorem projection_geometry {I c mStar : ℕ} {m : S → Fin k → ℕ}
    (hliste : ∀ s i z, z ∈ Q.admissible s i → (Q.A s i z).card ≤ m s i)
    (hsumme : ∀ s, ∑ i, m s i ≤ I) (heinzel : ∀ s i, m s i ≤ mStar)
    (hkograd : ∀ s i j, i ≠ j → ∀ z ∈ Q.admissible s i,
      ∀ z' ∈ Q.admissible s j, (Q.A s i z ∩ Q.A s j z').card ≤ c)
    (hc : 1 ≤ c) : Geometry Q.projection I c mStar m where
  list := by
    intro s i B hB
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hB
    exact hliste s i z hz
  sum := hsumme
  single := heinzel
  codegree := by
    intro s i j hij B hB B' hB'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hB'
    exact hkograd s i j hij z hz z' hz'
  c_pos := hc

/-- Window density, overlap and single hits also transfer exactly to the image. -/
def projectionWindowScheme {r : ℕ} {kap bw : ℝ}
    (W : S → Finset (Fin r → Fin J))
    (hinj : ∀ s w, w ∈ W s → Function.Injective w)
    (hdichte : ∀ s, kap * J ≤ ((W s).card : ℝ))
    (hueber : ∀ s a, (((W s).filter fun w => ∃ j, w j = a).card : ℝ) ≤ bw)
    (heinzel : ∀ s i z, z ∈ Q.admissible s i → ∀ w ∈ W s,
      (univ.filter fun j => w j ∈ Q.A s i z).card ≤ 1) :
    WindowScheme Q.projection r kap bw where
  window := W
  distinct := hinj
  density := hdichte
  overlap := hueber
  singleHits := by
    intro s i B hB w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hB
    exact heinzel s i z hz w hw

#print axioms projectionWindowScheme

#print axioms projection
#print axioms projection_k_le
#print axioms projection_s2_at_le
#print axioms projection_counter_law
#print axioms projection_geometry
end SourceField
end LambertDigits.Probability
