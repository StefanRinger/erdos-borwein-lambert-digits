

import LambertDigits.Pisot.Transfer.MultiplicativeTruncationMatrix
import LambertDigits.Pisot.Transfer.CubeMismatch

noncomputable section
open Finset Filter MeasureTheory LambertDigits.Pisot.Transfer
open scoped Classical BigOperators Topology

namespace LambertDigits.Foundations.Analytic

/-- Paper: lem:truncation (Lemma A.12), an actual finite real maximum,
totalized by zero only when its index set is empty. -/
def finiteRealMaximum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  if hs : s.Nonempty then s.sup' hs f else 0

/-- Paper: lem:truncation (Lemma A.12), finite maximum upper bound. -/
theorem finiteRealMaximum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {E : ℝ} (hE : 0 ≤ E) (hf : ∀ i ∈ s, f i ≤ E) :
    finiteRealMaximum s f ≤ E := by
  unfold finiteRealMaximum
  split_ifs with hs
  · exact Finset.sup'_le hs f hf
  · exact hE

/-- Paper: lem:truncation (Lemma A.12), every actual index is bounded
by the same finite maximum, with no union or cardinality loss. -/
theorem le_finiteRealMaximum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {i : ι} (hi : i ∈ s) : f i ≤ finiteRealMaximum s f := by
  rw [finiteRealMaximum, dif_pos ⟨i, hi⟩]
  exact Finset.le_sup' f hi

/-- Paper: lem:truncation (Lemma A.12), the literal coordinate ℓ¹
moment. The factor q^η is retained explicitly. -/
theorem coordinateL1MomentLe {Ω : Type*} (S : LambertDigits.Averages.Sample Ω)
    {q : ℕ} (f : Ω → Fin q → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    (∑ ω ∈ S.s, S.w ω * (∑ i : Fin q, |f ω i|) ^ η) ≤
      (q : ℝ) ^ η * (∑ ω ∈ S.s, S.w ω * ‖f ω‖ ^ η) := by
  rw [mul_sum]
  apply sum_le_sum
  intro ω hω
  calc
    _ ≤ S.w ω * ((q : ℝ) * ‖f ω‖) ^ η :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sum_nonneg (fun _ _ => abs_nonneg _))
          (coordinateL1_le_dim_norm _) hη) (S.w_nonneg ω hω)
    _ = _ := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (norm_nonneg _)]
      ring

/-- Paper: lem:truncation (Lemma A.12), the explicit ℓ¹ majorant for
the single common cut; all constants are independent of d and k. -/
def commonTruncationL1Majorant {q : ℕ} (v : Fin q → ℝ)
    (β ρ η C A B : ℝ) (e N H : ℕ) : ℝ :=
  (q : ℝ) ^ η *
    (‖v‖ ^ η *
      (A * ((β ^ η)⁻¹) ^ (H + 1) / (1 - (β ^ η)⁻¹) +
        ((2 : ℝ) ^ e * C * (β ^ η)⁻¹) *
          LambertDigits.Pisot.Transfer.natTail (fun j : ℕ => ((j : ℝ) + 1) ^ e *
            (Real.sqrt ((β ^ η)⁻¹)) ^ j) N) +
      A * B ^ η * ((ρ ^ η) ^ (H + 1) / (1 - ρ ^ η)))

/-- Paper: lem:truncation (Lemma A.12), the true maximum over all
retained rows d and all 0≤k<ell of expected coordinate ℓ¹ errors. -/
theorem commonTruncationMaximumL1Bound {Ω : Type*}
    (S : LambertDigits.Averages.Sample Ω) {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ))
    {β α η C A B ρ : ℝ} {e N ell : ℕ}
    (hβ : 1 < β) (hη : 0 < η) (hη1 : η ≤ 1)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {v : Fin q → ℝ} (hv : E v = β • v) (w : Fin q → ℝ)
    (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) α)
    (hbound : ∀ n : ℕ, 0 < n → |(u n : ℝ)| ^ η ≤ C * (n : ℝ) ^ e)
    (D : Finset ℕ) (m : Ω → ℕ → ℕ)
    (hm : ∀ d ∈ D, ∀ ω ∈ S.s, m ω d ≤ N)
    (hplus : ∀ d ∈ D, ∀ j : ℕ, j < N →
      (∑ ω ∈ S.s, S.w ω * |(u (m ω d + j + 1) : ℝ)| ^ η) ≤ A)
    (hminus : ∀ d ∈ D, ∀ j : ℕ, j < N →
      (∑ ω ∈ S.s, S.w ω *
        |zeroExtendedCoefficient (fun n => (u n : ℝ)) ((m ω d : ℤ) - j)| ^ η) ≤ A)
    (hdecay : ∀ j, ‖(E ^ j) w‖ ≤ B * ρ ^ j)
    (hell : 2 * ell ≤ N) (H : ℕ) :
    finiteRealMaximum (D.product (range ell))
      (fun dk => ∑ ω ∈ S.s, S.w ω *
        (∑ i : Fin q, |((E ^ dk.2)
          (bilateralTruncationError β u v (fun j => (E ^ j) w)
            (m ω dk.1) (ell + H) H)) i|) ^ η) ≤
      commonTruncationL1Majorant v β ρ η C A B e N H := by
  have hβpow := Real.one_lt_rpow hβ hη
  have hdenβ : 0 < 1 - (β ^ η)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hβpow)
  have hdenρ : 0 < 1 - ρ ^ η := sub_pos.mpr (Real.rpow_lt_one hρ0.le hρ1 hη)
  have htail : 0 ≤ LambertDigits.Pisot.Transfer.natTail
      (fun j : ℕ => ((j : ℝ) + 1) ^ e * (Real.sqrt ((β ^ η)⁻¹)) ^ j) N :=
    LambertDigits.Pisot.Transfer.natTail_nonneg (fun j => by positivity) N
  apply finiteRealMaximum_le
  · unfold commonTruncationL1Majorant
    positivity
  · intro dk hdk
    obtain ⟨hd, hk⟩ := mem_product.mp hdk
    have hkn : dk.2 ≤ ell := (mem_range.mp hk).le
    have hnorm := equiv_commonTruncation_fractional_moment_le S E hβ hη hη1
      hC hA hB hρ0 hρ1 hv w u hs hbound (fun ω => m ω dk.1)
      (hm dk.1 hd) (hplus dk.1 hd) (hminus dk.1 hd) hdecay hkn hell H
    exact (coordinateL1MomentLe S
      (fun ω => (E ^ dk.2) (bilateralTruncationError β u v
        (fun j => (E ^ j) w) (m ω dk.1) (ell + H) H)) hη.le).trans
      (mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg (Nat.cast_nonneg q) η))

/-- Paper: lem:truncation (Lemma A.12), the true full iterated point
equals the iterated common truncation plus the iterate of one fixed error. -/
theorem commonTruncationFullPoint {q : ℕ}
    (E : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) (β : ℝ)
    (u : ℕ → ℤ) (v w : Fin q → ℝ) (m L H k : ℕ) :
    (E ^ k) (bilateralFullPoint β u v (fun j => (E ^ j) w) m) =
      (E ^ k) (bilateralTruncatedPoint β u v (fun j => (E ^ j) w) m L H) +
      (E ^ k) (bilateralTruncationError β u v (fun j => (E ^ j) w) m L H) := by
  rw [← map_add]
  unfold bilateralTruncationError
  congr 1
  abel

/-- Paper: lem:truncation (Lemma A.12), both shifted-cube entropy
recovery directions from the actual maximum ℓ¹ moment. Taking a
maximum here introduces no extra cardinality factor inside epsilon. -/
theorem cubeRecoveryFromMaximum {Ω κ : Type*} [Countable Ω] [Fintype κ]
    {q : ℕ} (J : ℕ) (hJ : 0 < J) (S : LambertDigits.Averages.Sample Ω)
    (x δ : Ω → κ → Fin q → ℝ) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hsmall : (J : ℝ) ^ η * finiteRealMaximum univ
      (fun k : κ => ∑ ω ∈ S.s, S.w ω * (∑ i : Fin q, |δ ω k i|) ^ η) ≤ 1 / 2) :
    let e := finiteRealMaximum univ
      (fun k : κ => ∑ ω ∈ S.s, S.w ω * (∑ i : Fin q, |δ ω k i|) ^ η)
    let X : LambertDigits.Pisot.Geometry.CubeTheta q J → Ω → κ → Fin q → Fin J := fun θ ω k =>
      LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x ω k))
    let Y : LambertDigits.Pisot.Geometry.CubeTheta q J → Ω → κ → Fin q → Fin J := fun θ ω k =>
      LambertDigits.Pisot.Geometry.cubeLabel J hJ θ.val (LambertDigits.Pisot.Geometry.torusQuotient (x ω k + δ ω k))
    (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit (LambertDigits.Foundations.Entropy.samplesMass S) (X θ) (Y θ)
      ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
      (Fintype.card κ : ℝ) * perturbationEntropyCost (J ^ q) ((J : ℝ) ^ η * e) ∧
    (∫ θ, LambertDigits.Foundations.Entropy.conditionalEntropyBit (LambertDigits.Foundations.Entropy.samplesMass S) (Y θ) (X θ)
      ∂LambertDigits.Pisot.Geometry.cubeThetaMeasure q J) ≤
      (Fintype.card κ : ℝ) * perturbationEntropyCost (J ^ q) ((J : ℝ) ^ η * e) := by
  exact cube_array_M3 J hJ S x δ hη hη1
    (fun k => le_finiteRealMaximum (univ : Finset κ)
      (fun z : κ => ∑ ω ∈ S.s, S.w ω * (∑ i : Fin q, |δ ω z i|) ^ η)
      (mem_univ k)) hsmall

end LambertDigits.Foundations.Analytic

#check @LambertDigits.Foundations.Analytic.finiteRealMaximum_le
#print axioms LambertDigits.Foundations.Analytic.finiteRealMaximum_le
#check @LambertDigits.Foundations.Analytic.le_finiteRealMaximum
#print axioms LambertDigits.Foundations.Analytic.le_finiteRealMaximum
#check @LambertDigits.Foundations.Analytic.coordinateL1MomentLe
#print axioms LambertDigits.Foundations.Analytic.coordinateL1MomentLe
#check @LambertDigits.Foundations.Analytic.commonTruncationMaximumL1Bound
#print axioms LambertDigits.Foundations.Analytic.commonTruncationMaximumL1Bound
#check @LambertDigits.Foundations.Analytic.commonTruncationFullPoint
#print axioms LambertDigits.Foundations.Analytic.commonTruncationFullPoint
#check @LambertDigits.Foundations.Analytic.cubeRecoveryFromMaximum
#print axioms LambertDigits.Foundations.Analytic.cubeRecoveryFromMaximum
