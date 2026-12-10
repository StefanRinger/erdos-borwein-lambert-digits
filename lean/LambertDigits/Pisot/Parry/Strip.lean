import LambertDigits.Pisot.Geometry.TorusAssembly
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Euclidean strips and their actual torus Haar images

All constants are independent of the interval endpoints. The quotient bound
uses finitely many genuine measure-preserving unit charts on a fixed compact
ball. No Pisot, genericity, or beta-transformation hypothesis appears here.
-/

noncomputable section

open Filter Finset MeasureTheory LambertDigits.Pisot.Geometry
open scoped Topology Matrix ENNReal

namespace LambertDigits.Pisot.Parry

/-- A closed strip inside a fixed compact box. The bounds are stated in
the actual finite-product norm. -/
def stableSlab {q : ℕ} (ℓ : (Fin q → ℝ) →ₗ[ℝ] ℝ) (R a b : ℝ) :
    Set (Fin q → ℝ) :=
  Metric.closedBall 0 R ∩ ℓ ⁻¹' Set.Icc a b

theorem isCompact_stableSlab {q : ℕ}
    (ℓ : (Fin q → ℝ) →ₗ[ℝ] ℝ) (R a b : ℝ) :
    IsCompact (stableSlab ℓ R a b) := by
  exact (isCompact_closedBall (0 : Fin q → ℝ) R).inter_right
    (isClosed_Icc.preimage ℓ.continuous_of_finiteDimensional)

/-- Stable-plus-expanding points over an interval lie in its closed strip. -/
theorem mem_stableSlab_of_split {q : ℕ}
    (ℓ : (Fin q → ℝ) →ₗ[ℝ] ℝ) (u s : Fin q → ℝ)
    (hu : ℓ u = 1) (hs : ℓ s = 0) {R a b y : ℝ}
    (hR : ‖s‖ ≤ R) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hyab : y ∈ Set.Icc a b) :
    y • u + s ∈ stableSlab ℓ (‖u‖ + R) a b := by
  constructor
  · rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖y • u + s‖ ≤ ‖y • u‖ + ‖s‖ := norm_add_le _ _
      _ = y * ‖u‖ + ‖s‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hy.1]
      _ ≤ 1 * ‖u‖ + R := by
        gcongr
        exact hy.2
      _ = ‖u‖ + R := by rw [one_mul]
  · change ℓ (y • u + s) ∈ Set.Icc a b
    simpa only [map_add, map_smul, hu, hs, smul_eq_mul, mul_one, add_zero]
      using hyab

/-- A linear form which is one somewhere has a nonzero standard coefficient. -/
theorem exists_nonzero_linearForm_coefficient {q : ℕ}
    (ℓ : (Fin q → ℝ) →ₗ[ℝ] ℝ) (u : Fin q → ℝ) (hu : ℓ u = 1) :
    ∃ k : Fin q, ℓ (Pi.single k (1 : ℝ)) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hz : ℓ u = 0 := by
    calc
      ℓ u = ℓ (∑ i : Fin q, Pi.single i (u i)) := by
        rw [Finset.univ_sum_single]
      _ = ∑ i : Fin q, ℓ (Pi.single i (u i)) := by rw [map_sum]
      _ = 0 := by
        apply sum_eq_zero
        intro i _
        have hs : Pi.single i (u i) = u i • Pi.single i (1 : ℝ) := by
          funext j
          by_cases hji : j = i
          · subst j
            simp
          · simp [Pi.single_eq_of_ne hji]
        rw [hs, map_smul, h i, smul_zero]
  exact one_ne_zero (hu.symm.trans hz)

/-- Replace one standard coordinate by a given linear form. -/
def linearFormCoordinateMap {q : ℕ}
    (ℓ : (Fin q → ℝ) →ₗ[ℝ] ℝ) (k : Fin q) :
    (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ) :=
  LinearMap.pi fun i => if i = k then ℓ else LinearMap.proj i

@[simp] theorem linearFormCoordinateMap_apply {q : ℕ}
    (ℓ : (Fin q → ℝ) →ₗ[ℝ] ℝ) (k : Fin q) (x : Fin q → ℝ) (i : Fin q) :
    linearFormCoordinateMap ℓ k x i = if i = k then ℓ x else x i := by
  by_cases h : i = k <;> simp [linearFormCoordinateMap, h]

/-- Nonvanishing of that coefficient makes the coordinate replacement invertible. -/
theorem det_linearFormCoordinateMap_ne_zero {q : ℕ}
    (ℓ : (Fin q → ℝ) →ₗ[ℝ] ℝ) (k : Fin q)
    (hk : ℓ (Pi.single k (1 : ℝ)) ≠ 0) :
    LinearMap.det (linearFormCoordinateMap ℓ k) ≠ 0 := by
  intro hdet
  apply (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet)
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hxk : ℓ x = 0 := by
    simpa using congr_fun hx k
  have hs : x = x k • Pi.single k (1 : ℝ) := by
    funext i
    by_cases hi : i = k
    · subst i
      simp
    · have hxi : x i = 0 := by
        simpa only [linearFormCoordinateMap_apply, if_neg hi, Pi.zero_apply] using
          congr_fun hx i
      simp [Pi.single_eq_of_ne hi, hxi]
  have hz : x k = 0 := by
    rw [hs, map_smul, smul_eq_mul] at hxk
    exact (mul_eq_zero.mp hxk).resolve_right hk
  rw [hs, hz, zero_smul]

/-- Elementary finite-dimensional strip estimate. Its constant does not depend
on the interval endpoints. The determinant formula avoids a separate Fubini
development for a non-coordinate hyperplane. -/
theorem stableSlab_volume_le {q : ℕ}
    (ℓ : (Fin q → ℝ) →ₗ[ℝ] ℝ) (k : Fin q)
    (hk : ℓ (Pi.single k (1 : ℝ)) ≠ 0) (R a b : ℝ) :
    volume (stableSlab ℓ R a b) ≤
      ENNReal.ofReal |(LinearMap.det (linearFormCoordinateMap ℓ k))⁻¹| *
        (ENNReal.ofReal (2 * R)) ^ (q - 1) * ENNReal.ofReal (b - a) := by
  classical
  let f := linearFormCoordinateMap ℓ k
  let B : Fin q → Set ℝ := fun i =>
    if i = k then Set.Icc a b else Set.Icc (-R) R
  have hB : MeasurableSet (Set.univ.pi B) := by
    apply MeasurableSet.pi Set.countable_univ
    intro i _
    dsimp [B]
    split_ifs <;> exact measurableSet_Icc
  have hsub : stableSlab ℓ R a b ⊆ f ⁻¹' Set.univ.pi B := by
    intro x hx i _
    by_cases hi : i = k
    · subst i
      simpa [B, f] using hx.2
    · have hnorm : ‖x‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hx.1
      have hxi : |x i| ≤ R := by
        simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans hnorm
      simpa [B, f, hi] using abs_le.mp hxi
  have hprod : (∏ i ∈ (Finset.univ : Finset (Fin q)).erase k, volume (B i)) =
      (ENNReal.ofReal (2 * R)) ^ (q - 1) := by
    calc
      _ = ∏ _i ∈ (Finset.univ : Finset (Fin q)).erase k,
          ENNReal.ofReal (2 * R) := by
        apply prod_congr rfl
        intro i hi
        simp only [B, if_neg (Finset.ne_of_mem_erase hi), Real.volume_Icc]
        congr 1
        ring
      _ = _ := by
        simp only [prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin]
  have hvol : volume (Set.univ.pi B) = ENNReal.ofReal (b - a) *
      (ENNReal.ofReal (2 * R)) ^ (q - 1) := by
    rw [volume_pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hprod]
    simp only [B, if_pos rfl, Real.volume_Icc]
  calc
    _ ≤ volume (f ⁻¹' Set.univ.pi B) := measure_mono hsub
    _ = Measure.map f volume (Set.univ.pi B) :=
      (Measure.map_apply f.continuous_of_finiteDimensional.measurable hB).symm
    _ = _ := by
      rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi
        (det_linearFormCoordinateMap_ne_zero ℓ k hk),
        Measure.smul_apply, smul_eq_mul, hvol]
      ac_rfl

theorem continuous_torusQuotient (q : ℕ) :
    Continuous (torusQuotient : (Fin q → ℝ) → UnitAddTorus (Fin q)) := by
  exact continuous_pi fun i =>
    (AddCircle.continuous_mk' 1).comp (continuous_apply i)

/-- The existing torus quotient is one-to-one on every half-open unit cube. -/
theorem torusQuotient_injOn_cube {q : ℕ} (b : Fin q → ℝ) :
    Set.InjOn (torusQuotient : (Fin q → ℝ) → UnitAddTorus (Fin q))
      (Set.univ.pi fun i => Set.Ioc (b i) (b i + 1)) := by
  intro x hx y hy hxy
  funext i
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc
    (hx i (Set.mem_univ i)) (hy i (Set.mem_univ i))).mp (congr_fun hxy i)

/-- Product Lebesgue measure on a unit cube pushes forward to the literal
product Haar probability used in `HaarGeneric`. -/
theorem measurePreserving_torusQuotient_cube {q : ℕ} (b : Fin q → ℝ) :
    MeasurePreserving (torusQuotient : (Fin q → ℝ) → UnitAddTorus (Fin q))
      (volume.restrict (Set.univ.pi fun i => Set.Ioc (b i) (b i + 1)))
      (LambertDigits.Averages.jointTorusHaar (Fin q)) := by
  have hcircle (i : Fin q) :
      MeasurePreserving ((↑) : ℝ → UnitAddCircle)
        (volume.restrict (Set.Ioc (b i) (b i + 1))) AddCircle.haarAddCircle := by
    simpa only [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
      using UnitAddCircle.measurePreserving_mk (b i)
  change MeasurePreserving _
    ((Measure.pi fun _ : Fin q => (volume : Measure ℝ)).restrict _)
    (Measure.pi fun _ : Fin q => AddCircle.haarAddCircle)
  rw [Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ hcircle

/-- On one such cube, compact sets and their torus images have equal mass. -/
theorem torusQuotient_image_volume_eq_of_subset_cube {q : ℕ}
    (b : Fin q → ℝ) {K : Set (Fin q → ℝ)} (hK : IsCompact K)
    (hsub : K ⊆ Set.univ.pi fun i => Set.Ioc (b i) (b i + 1)) :
    LambertDigits.Averages.jointTorusHaar (Fin q) (torusQuotient '' K) = volume K := by
  have hi := torusQuotient_injOn_cube b
  have hp := measurePreserving_torusQuotient_cube b
  have hm : MeasurableSet (torusQuotient '' K) :=
    (hK.image (continuous_torusQuotient q)).measurableSet
  have hpre : torusQuotient ⁻¹' (torusQuotient '' K) ∩
      (Set.univ.pi fun i => Set.Ioc (b i) (b i + 1)) = K := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hxy⟩, hx⟩
      have he : x = y := hi hx (hsub hy) hxy.symm
      simpa only [he] using hy
    · intro hx
      exact ⟨⟨x, hx, rfl⟩, hsub hx⟩
  rw [← hp.measure_preimage hm.nullMeasurableSet,
    Measure.restrict_apply (hm.preimage (continuous_torusQuotient q).measurable), hpre]

/-- A fixed compact ball needs only finitely many unit charts. Consequently
the quotient image of every compact subset is bounded by a fixed finite
multiple of its Euclidean volume. The factor is independent of that subset. -/
theorem exists_torusQuotient_image_volume_factor (q : ℕ) (R : ℝ) :
    ∃ N : ℕ, ∀ K : Set (Fin q → ℝ), IsCompact K →
      K ⊆ Metric.closedBall 0 R →
      LambertDigits.Averages.jointTorusHaar (Fin q) (torusQuotient '' K) ≤
        (N : ℝ≥0∞) * volume K := by
  classical
  have hcover : Metric.closedBall (0 : Fin q → ℝ) R ⊆
      ⋃ c : Fin q → ℝ, Metric.ball c (1 / 4 : ℝ) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : Fin q → ℝ) R).elim_finite_subcover
    (fun c : Fin q → ℝ => Metric.ball c (1 / 4 : ℝ)) (fun _ => Metric.isOpen_ball) hcover
  have hchart (c : Fin q → ℝ) : Metric.closedBall c (1 / 4 : ℝ) ⊆
      Set.univ.pi (fun i => Set.Ioc (c i - 1 / 2) ((c i - 1 / 2) + 1)) := by
    intro x hx i _
    have hn : ‖x - c‖ ≤ (1 / 4 : ℝ) := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hi : |x i - c i| ≤ (1 / 4 : ℝ) := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        (norm_le_pi_norm (x - c) i).trans hn
    rcases abs_le.mp hi with ⟨hil, hir⟩
    constructor <;> linarith
  refine ⟨t.card, ?_⟩
  intro K hK hsub
  have himage : torusQuotient '' K ⊆
      ⋃ c ∈ t, torusQuotient '' (K ∩ Metric.closedBall c (1 / 4 : ℝ)) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (ht (hsub hx))
    obtain ⟨hct, hxc⟩ := Set.mem_iUnion.mp hc
    exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr
      ⟨hct, ⟨x, ⟨hx, Metric.ball_subset_closedBall hxc⟩, rfl⟩⟩⟩
  calc
    _ ≤ LambertDigits.Averages.jointTorusHaar (Fin q)
        (⋃ c ∈ t, torusQuotient '' (K ∩ Metric.closedBall c (1 / 4 : ℝ))) :=
      measure_mono himage
    _ ≤ ∑ c ∈ t, LambertDigits.Averages.jointTorusHaar (Fin q)
        (torusQuotient '' (K ∩ Metric.closedBall c (1 / 4 : ℝ))) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ t, volume K := by
      apply sum_le_sum
      intro c _
      rw [torusQuotient_image_volume_eq_of_subset_cube (fun i => c i - 1 / 2)
        (hK.inter_right Metric.isClosed_closedBall) (fun _ hx => hchart c hx.2)]
      exact measure_mono Set.inter_subset_left
    _ = (t.card : ℝ≥0∞) * volume K := by simp only [sum_const, nsmul_eq_mul]

/-- The precise geometric conclusion needed for interval frequencies: a
fixed finite constant times interval length bounds the Haar mass of every
closed torus strip. No beta transformation or normality is assumed here. -/
theorem exists_stableSlab_haar_bound {q : ℕ}
    (ℓ : (Fin q → ℝ) →ₗ[ℝ] ℝ) (u : Fin q → ℝ) (hu : ℓ u = 1) (R : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ a b : ℝ,
      LambertDigits.Averages.jointTorusHaar (Fin q) (torusQuotient '' stableSlab ℓ R a b) ≤
        C * ENNReal.ofReal (b - a) := by
  obtain ⟨k, hk⟩ := exists_nonzero_linearForm_coefficient ℓ u hu
  obtain ⟨N, hN⟩ := exists_torusQuotient_image_volume_factor q R
  let D : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (linearFormCoordinateMap ℓ k))⁻¹| *
    (ENNReal.ofReal (2 * R)) ^ (q - 1)
  refine ⟨(N : ℝ≥0∞) * D, ?_, ?_⟩
  · dsimp [D]
    finiteness
  · intro a b
    calc
      _ ≤ (N : ℝ≥0∞) * volume (stableSlab ℓ R a b) :=
        hN _ (isCompact_stableSlab ℓ R a b) Set.inter_subset_left
      _ ≤ (N : ℝ≥0∞) * (D * ENNReal.ofReal (b - a)) :=
        mul_le_mul' le_rfl (stableSlab_volume_le ℓ k hk R a b)
      _ = _ := by ac_rfl

theorem torusPowerOrbit_as_quotient (β x : ℝ) (q n : ℕ) :
    torusPowerOrbit β x q n = torusQuotient ((β ^ n * x) • powerVector q β) := by
  funext i
  change ((β ^ (n + i.val) * x : ℝ) : UnitAddCircle) =
    (((β ^ n * x) * β ^ i.val : ℝ) : UnitAddCircle)
  apply congrArg (fun y : ℝ => (y : UnitAddCircle))
  rw [pow_add]
  ring

theorem continuous_torusPowerOrbit_start (β : ℝ) (q n : ℕ) :
    Continuous (fun x : ℝ => torusPowerOrbit β x q n) := by
  simp_rw [torusPowerOrbit_as_quotient]
  exact (continuous_torusQuotient q).comp
    ((continuous_const.mul continuous_id).smul continuous_const)

end LambertDigits.Pisot.Parry

#print axioms LambertDigits.Pisot.Parry.isCompact_stableSlab
#print axioms LambertDigits.Pisot.Parry.mem_stableSlab_of_split
#print axioms LambertDigits.Pisot.Parry.stableSlab_volume_le
#print axioms LambertDigits.Pisot.Parry.exists_torusQuotient_image_volume_factor
#print axioms LambertDigits.Pisot.Parry.exists_stableSlab_haar_bound
