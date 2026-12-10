import LambertDigits.Pisot.Transfer.ThinSupportMean

/-!
# A sparse bounded-mean coefficient sequence has a null Pisot torus orbit

The bilateral formula and both summable kernels give bounded responses
for the individual torus terms.
-/

noncomputable section

open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Averages.MatrixCore
open scoped Topology BigOperators

namespace LambertDigits.Pisot.Transfer

def torusClassAddHom {ι : Type*} : (ι → ℝ) →+ UnitAddTorus ι where
  toFun := torusClass
  map_zero' := rfl
  map_add' x y := by
    funext i
    exact QuotientAddGroup.mk_add _ (x i) (y i)

theorem continuous_torusClassAddHom {ι : Type*} :
    Continuous (torusClassAddHom (ι := ι)) := by
  apply continuous_pi
  intro i
  exact QuotientAddGroup.continuous_mk.comp (continuous_apply i)

theorem torus_norm_le_one {ι : Type*} [Fintype ι] (x : UnitAddTorus ι) :
    ‖x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  have h := AddCircle.norm_le_half_period (1 : ℝ) (x := x i) (by norm_num)
  norm_num at h
  linarith

theorem torusClass_norm_le {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖torusClass x‖ ≤ ‖x‖ := by
  have h := torusClass_dist_le_norm x 0
  simpa only [sub_zero, show torusClass (0 : ι → ℝ) = 0 from rfl,
    dist_zero_right] using h

theorem torus_coefficient_norm_le_indicator {ι : Type*} [Fintype ι]
    (u : ℕ → ℤ) (n : ℕ) (x : ι → ℝ) :
    ‖torusClass ((u n : ℝ) • x)‖ ≤ coefficientSupportIndicator u n := by
  by_cases hn : u n = 0
  · simp only [coefficientSupportIndicator, hn, if_true, Int.cast_zero, zero_smul,
      show torusClass (0 : ι → ℝ) = 0 from rfl, norm_zero, le_refl]
  · simpa only [coefficientSupportIndicator, if_neg hn] using
      torus_norm_le_one (torusClass ((u n : ℝ) • x))

theorem torus_coefficient_norm_le_weight {ι : Type*} [Fintype ι]
    (u : ℕ → ℤ) (n : ℕ) (x : ι → ℝ) :
    ‖torusClass ((u n : ℝ) • x)‖ ≤ |(u n : ℝ)| * ‖x‖ := by
  simpa only [norm_smul, Real.norm_eq_abs] using
    torusClass_norm_le ((u n : ℝ) • x)

/-- No value at coefficient zero is read.  The assumptions are the actual
absolute prefix bound and density-zero support, both at positive indices. -/
theorem torusMeanDistance_zero_of_sparse_support {β α C : ℝ}
    (hβ : IsPisot β) (u : ℕ → ℤ)
    (hs : HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) α)
    (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(u n : ℝ)| ≤ C * K)
    (hu : SparseCoefficientSupport u) :
    Tendsto (fun N : ℕ => torusMeanDistance
      (torusPowerOrbit β α (pisotDegree β)) (fun _ => 0) N) atTop (𝓝 0) := by
  classical
  let a := pisotForwardKernel β
  let b := pisotStableSums hβ
  let F (m j : ℕ) : ℝ := ‖torusClass ((u (m + j + 1) : ℝ) • a j)‖
  let G (m j : ℕ) : ℝ :=
    if j < m then ‖torusClass ((u (m - j) : ℝ) • b j)‖ else 0
  have ha : Summable (fun j : ℕ => ((j : ℝ) + 2) * ‖a j‖) :=
    pisotForwardKernel_weighted_norm_summable hβ
  have hb : Summable (fun j : ℕ => ‖b j‖) := pisotStableSums_norm_summable hβ
  have hF : Tendsto (fun N : ℕ => (∑ m ∈ Icc 1 N, ∑' j, F m j) / N)
      atTop (𝓝 0) :=
    sparse_forward_response_mean_zero hC hmean hu (fun j => norm_nonneg (a j)) ha
      (fun _ _ => norm_nonneg _) (fun m j => torus_coefficient_norm_le_indicator u _ _)
      (fun m j => torus_coefficient_norm_le_weight u _ _)
  have hG : Tendsto (fun N : ℕ => (∑ m ∈ Icc 1 N, ∑' j, G m j) / N)
      atTop (𝓝 0) := by
    apply sparse_backward_response_mean_zero hC hmean hu (fun j => norm_nonneg (b j)) hb
    · intro m j
      dsimp only [G]
      split_ifs <;> positivity
    · intro m j
      dsimp only [G]
      split_ifs <;> first | exact torus_coefficient_norm_le_indicator u _ _ | exact le_rfl
    · intro m j
      dsimp only [G]
      split_ifs <;> first | exact torus_coefficient_norm_le_weight u _ _ | exact le_rfl
  have hsumF (m : ℕ) : Summable (F m) :=
    (summable_abs_forward_convolution hC hmean (fun j => norm_nonneg (a j)) ha m).of_nonneg_of_le (fun j => norm_nonneg _) (fun j => torus_coefficient_norm_le_weight u _ _)
  have hGsum (m : ℕ) : (∑' j : ℕ, G m j) =
      ∑ j ∈ range m, ‖torusClass ((u (m - j) : ℝ) • b j)‖ := by
    rw [tsum_eq_sum (s := range m) (fun j hj => by
      have hj' : ¬j < m := by simpa only [mem_range] using hj
      simp only [G, if_neg hj'])]
    apply sum_congr rfl
    intro j hj
    simp only [G, if_pos (mem_range.mp hj)]
  have hpoint (m : ℕ) :
      dist (torusPowerOrbit β α (pisotDegree β) m) 0 ≤
        (∑' j : ℕ, F m j) + ∑' j : ℕ, G m j := by
    rw [pisot_bilateral_identity_of_hasSum hβ u hs m, dist_zero_right, hGsum m]
    have hforward :
        (∑' j : ℕ, ((u (m + j + 1) : ℝ) / β ^ (j + 1)) •
          powerVector (pisotDegree β) β) =
          ∑' j : ℕ, (u (m + j + 1) : ℝ) • a j := by
      apply tsum_congr
      intro j
      simp only [a, pisotForwardKernel, div_eq_mul_inv, smul_smul]
    rw [hforward]
    let Q := torusClassAddHom (ι := Fin (pisotDegree β))
    have hrealnorm : Summable (fun j : ℕ => ‖(u (m + j + 1) : ℝ) • a j‖) := by
      simpa only [norm_smul, Real.norm_eq_abs] using
        summable_abs_forward_convolution hC hmean (fun j => norm_nonneg (a j)) ha m
    have hmap : Q (∑' j : ℕ, (u (m + j + 1) : ℝ) • a j) =
        ∑' j : ℕ, Q ((u (m + j + 1) : ℝ) • a j) :=
      hrealnorm.of_norm.map_tsum Q continuous_torusClassAddHom
    change ‖Q ((∑' j : ℕ, (u (m + j + 1) : ℝ) • a j) -
      ∑ j ∈ range m, (u (m - j) : ℝ) • b j)‖ ≤ _
    rw [map_sub, hmap, map_sum]
    exact (norm_sub_le _ _).trans (add_le_add
      (norm_tsum_le_tsum_norm (hsumF m)) (norm_sum_le _ _))
  have hIcc : Tendsto (fun N : ℕ =>
      (∑ m ∈ Icc 1 N, dist (torusPowerOrbit β α (pisotDegree β) m) 0) / N)
      atTop (𝓝 0) := by
    have hlimit := hF.add hG
    simp only [zero_add] at hlimit
    apply squeeze_zero (fun N => div_nonneg (sum_nonneg (fun m _ => dist_nonneg))
      (Nat.cast_nonneg N)) _ hlimit
    intro N
    rw [← add_div, ← sum_add_distrib]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun m _ => hpoint m))
      (Nat.cast_nonneg N)
  have hlimit := (tendsto_const_div_atTop_nhds_zero_nat
    (dist (torusPowerOrbit β α (pisotDegree β) 0) 0)).add hIcc
  simp only [zero_add] at hlimit
  apply squeeze_zero (fun N => torusMeanDistance_nonneg _ _ N) _ hlimit
  intro N
  have hsub : range N ⊆ insert 0 (Icc 1 N) := by
    intro n hn
    simp only [mem_range] at hn
    simp only [mem_insert, mem_Icc]
    omega
  rw [← add_div]
  unfold torusMeanDistance
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  calc
    _ ≤ ∑ n ∈ insert 0 (Icc 1 N),
        dist (torusPowerOrbit β α (pisotDegree β) n) 0 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => dist_nonneg)
    _ = _ := sum_insert (by simp)

theorem hasSum_betaSeries_of_prefix_bound {β C : ℝ} (hβ : 1 < β)
    (u : ℕ → ℤ)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(u n : ℝ)| ≤ C * K) :
    HasSum (fun n : ℕ => (u (n + 1) : ℝ) / β ^ (n + 1)) (betaSeries β u) := by
  apply hasSum_betaSeries_of_linear_bound hβ (C := C)
  intro n hn
  exact (single_le_sum (fun k _ => abs_nonneg (u k : ℝ))
    (mem_Icc.mpr ⟨hn, le_rfl⟩)).trans (hmean n)

theorem meanPeriodicApproximation_of_sparse_support {β C : ℝ}
    (hβ : IsPisot β) (u : ℕ → ℤ) (hC : 0 ≤ C)
    (hmean : ∀ K : ℕ, ∑ n ∈ Icc 1 K, |(u n : ℝ)| ≤ C * K)
    (hu : SparseCoefficientSupport u) :
    MeanPeriodicApproximation
      (torusPowerOrbit β (betaSeries β u) (pisotDegree β)) := by
  have ht := torusMeanDistance_zero_of_sparse_support hβ u
    (hasSum_betaSeries_of_prefix_bound hβ.1 u hmean) hC hmean hu
  intro ε hε
  refine ⟨1, by norm_num, fun _ => 0, fun _ => rfl, ?_⟩
  exact ht.eventually (eventually_lt_nhds hε)

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.torusMeanDistance_zero_of_sparse_support
#print axioms LambertDigits.Pisot.Transfer.meanPeriodicApproximation_of_sparse_support
