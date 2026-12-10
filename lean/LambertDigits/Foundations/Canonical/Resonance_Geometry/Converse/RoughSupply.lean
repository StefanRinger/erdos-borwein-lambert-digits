import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RoughnessResidueClasses
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RoughnessConcentration

/-!
# Actual (R) supply on consecutive reads of every dilation

The residue stays uniform on the actual modulus Q. The ceiling map is
normalized by its true fibres. All means, centered second moments and
shortage masses below are theorems for the actual roughness event.
-/
namespace LambertDigits.Resonance.Geometry.Converse

open Finset Real LambertDigits.Averages LambertDigits.Digits.Foundation.EntropyTransfer RoughnessVariance
open scoped Classical
noncomputable section

theorem uniformMean_fin_eq_range (f:ℕ→ℝ) (Q:ℕ) :
    uniformMean (fun s:Fin Q=>f s.val)=(∑s∈range Q,f s)/(Q:ℝ) := by
  unfold uniformMean
  rw [Fintype.card_fin]
  congr 1
  exact Fin.sum_univ_eq_sum_range f Q

def actualRoughCount (D r j0 K s : ℕ) : ℕ :=
  ((range K).filter fun j=>RoughAt D (ceilIndex r s+(j0+j))).card

theorem actualRoughCount_cast (D r j0 K s:ℕ) :
    (actualRoughCount D r j0 K s:ℝ)=
      ∑j∈range K,if RoughAt D (ceilIndex r s+(j0+j)) then (1:ℝ) else 0 := by
  simp only [actualRoughCount,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem rough_residue_fin_mean {D r Q:ℕ} (hr:0<r) (hQ:0<Q)
    (hdiv:r*roughPeriod D∣Q) (j:ℕ) :
    uniformMean (fun s:Fin Q=>if RoughAt D (ceilIndex r s.val+j) then (1:ℝ) else 0)=roughDensity D := by
  exact (uniformMean_fin_eq_range (fun s=>if RoughAt D (ceilIndex r s+j) then (1:ℝ) else 0) Q).trans
    (rough_residue_mean hr hQ hdiv j)

theorem rough_residue_fin_pair_mean {D r Q:ℕ} (hr:0<r) (hQ:0<Q)
    (hdiv:r*roughPeriod D∣Q) (j0 i j:ℕ) :
    uniformMean (fun s:Fin Q=>
      (if RoughAt D (ceilIndex r s.val+(j0+i)) then (1:ℝ) else 0)*
        (if RoughAt D (ceilIndex r s.val+(j0+j)) then (1:ℝ) else 0)) =
      pairKernel D.primesLE i j := by
  have hm := rough_residue_pair_mean hr hQ hdiv (j0+i) (j0+j)
  have he : (∏p:SmallPrime D,(1-2/(p.val:ℝ)+
      (if Nat.ModEq p.val (j0+i) (j0+j) then (p.val:ℝ)⁻¹ else 0))) =
      ∏p∈D.primesLE,(1-2/(p:ℝ)+(if Nat.ModEq p (j0+i) (j0+j) then (p:ℝ)⁻¹ else 0)) :=
    prod_coe_sort D.primesLE (fun p:ℕ=>1-2/(p:ℝ)+(if Nat.ModEq p (j0+i) (j0+j) then (p:ℝ)⁻¹ else 0))
  rw [he] at hm
  have hconv : uniformMean (fun s:Fin Q=>
      (if RoughAt D (ceilIndex r s.val+(j0+i)) then (1:ℝ) else 0)*
        (if RoughAt D (ceilIndex r s.val+(j0+j)) then (1:ℝ) else 0)) =
      (∑s∈range Q,(if RoughAt D (ceilIndex r s+(j0+i)) then (1:ℝ) else 0)*
        (if RoughAt D (ceilIndex r s+(j0+j)) then (1:ℝ) else 0))/(Q:ℝ) := by
    exact uniformMean_fin_eq_range (fun s:ℕ=>
      (if RoughAt D (ceilIndex r s+(j0+i)) then (1:ℝ) else 0)*
        (if RoughAt D (ceilIndex r s+(j0+j)) then (1:ℝ) else 0)) Q
  rw [hconv,hm]
  unfold pairKernel
  apply prod_congr rfl
  intro p hp
  simp only [(Nat.ModEq.refl j0).add_iff_left]

theorem actual_rough_count_mean {D r Q:ℕ} (hr:0<r) (hQ:0<Q)
    (hdiv:r*roughPeriod D∣Q) (j0 K:ℕ) :
    uniformMean (fun s:Fin Q=>(actualRoughCount D r j0 K s.val:ℝ))=
      (K:ℝ)*roughDensity D := by
  simp_rw [actualRoughCount_cast]
  rw [uniformMean_sum]
  simp_rw [rough_residue_fin_mean hr hQ hdiv]
  simp

theorem actual_rough_count_variance {D r Q:ℕ} (hr:0<r) (hQ:0<Q)
    (hdiv:r*roughPeriod D∣Q) (j0 K:ℕ) :
    uniformMean (fun s:Fin Q=>
      ((actualRoughCount D r j0 K s.val:ℝ)-(K:ℝ)*roughDensity D)^2)≤
        (K:ℝ)*roughDensity D := by
  letI : NeZero Q := ⟨hQ.ne'⟩
  have hh := count_centered_secondMoment_le D.primesLE
    (fun p hp=>(Nat.mem_primesLE.mp hp).2) K
    (fun j (s:Fin Q)=>if RoughAt D (ceilIndex r s.val+(j0+j)) then (1:ℝ) else 0)
    (fun j hj=>by rw [rough_residue_fin_mean hr hQ hdiv]; exact (primeDensity_primesLE D).symm)
    (fun i hi j hj=>rough_residue_fin_pair_mean hr hQ hdiv j0 i j)
  simpa only [actualRoughCount_cast,primeDensity_primesLE] using hh

theorem actual_rough_count_zero_probability {D r Q:ℕ} (hr:0<r) (hQ:0<Q)
    (hdiv:r*roughPeriod D∣Q) (j0:ℕ) {K:ℕ} (hK:0<K) :
    uniformMean (fun s:Fin Q=>if actualRoughCount D r j0 K s.val=0 then (1:ℝ) else 0)≤
      1/((K:ℝ)*roughDensity D) := by
  letI : NeZero Q := ⟨hQ.ne'⟩
  have hh := count_zero_probability_le D.primesLE
    (fun p hp=>(Nat.mem_primesLE.mp hp).2) hK
    (fun j (s:Fin Q)=>if RoughAt D (ceilIndex r s.val+(j0+j)) then (1:ℝ) else 0)
    (fun j hj=>by rw [rough_residue_fin_mean hr hQ hdiv]; exact (primeDensity_primesLE D).symm)
    (fun i hi j hj=>rough_residue_fin_pair_mean hr hQ hdiv j0 i j)
  simpa only [← actualRoughCount_cast,Nat.cast_eq_zero,primeDensity_primesLE] using hh

theorem actual_rough_count_three_fifths_probability {D r Q:ℕ} (hr:0<r) (hQ:0<Q)
    (hdiv:r*roughPeriod D∣Q) (j0:ℕ) {K:ℕ} (hK:0<K) :
    uniformMean (fun s:Fin Q=>if (actualRoughCount D r j0 K s.val:ℝ)<
      (3/5:ℝ)*(K:ℝ)*roughDensity D then (1:ℝ) else 0)≤
      7/((K:ℝ)*roughDensity D) := by
  letI : NeZero Q := ⟨hQ.ne'⟩
  have hh := count_three_fifths_probability_le D.primesLE
    (fun p hp=>(Nat.mem_primesLE.mp hp).2) hK
    (fun j (s:Fin Q)=>if RoughAt D (ceilIndex r s.val+(j0+j)) then (1:ℝ) else 0)
    (fun j hj=>by rw [rough_residue_fin_mean hr hQ hdiv]; exact (primeDensity_primesLE D).symm)
    (fun i hi j hj=>rough_residue_fin_pair_mean hr hQ hdiv j0 i j)
  simpa only [← actualRoughCount_cast,primeDensity_primesLE] using hh

#print axioms actual_rough_count_mean
#print axioms actual_rough_count_variance
#print axioms actual_rough_count_zero_probability
#print axioms actual_rough_count_three_fifths_probability

end
end LambertDigits.Resonance.Geometry.Converse
