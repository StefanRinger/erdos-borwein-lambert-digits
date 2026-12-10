import LambertDigits.Probability.ResidueClassesDilation
import LambertDigits.Probability.DilationBounds

/-! # Lemma for actual cardinality-normalized residue-class averages

The modulus q and residue r are fixed before the limit. The error 12q/Y
first vanishes with the scale index; only afterward is eta chosen small.
The one-sided statement requires the lower bound for every nearby dilation
family fixed in advance.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset
namespace LambertDigits.Probability
variable {T E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter T}

/-- The absolute residue-class formulation, already for eventually positive D. -/
theorem residue_classes_dilation_absolute_limit
    (a : ℕ → E) (ha : ∀ m, ‖a m‖ ≤ 1) (q : ℕ) (r : Fin q)
    (Y : T → ℝ) (D : T → ℕ) (b : E)
    (hY : Tendsto Y l atTop) (hD : ∀ᶠ t in l, 0 < D t)
    (hmittel : Tendsto (fun t => residueClassesDilationError a q r (D t) (Y t) b) l (𝓝 0)) :
    Tendsto (fun t => residueClassesMean a q r (Y t)) l (𝓝 b) := by
  have hkehr : Tendsto (fun t => 12 * (q : ℝ) / Y t) l (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := 12 * (q : ℝ))).mul (tendsto_inv_atTop_zero.comp hY)
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  let eta : ℝ := min (1 / 8) (eps / 40)
  have heta0 : 0 < eta := lt_min (by norm_num) (by positivity)
  have heta : eta ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hetaeps : 10 * eta < eps := by
    have h := min_le_right (1 / 8 : ℝ) (eps / 40)
    change eta ≤ eps / 40 at h
    linarith
  have hfehler : Tendsto
      (fun t => residueClassesDilationError a q r (D t) (Y t) b / eta) l (𝓝 0) := by
    simpa using hmittel.div_const eta
  have hoben : Tendsto (fun t => 10 * eta + 12 * (q : ℝ) / Y t +
      residueClassesDilationError a q r (D t) (Y t) b / eta) l (𝓝 (10 * eta)) := by
    simpa using ((tendsto_const_nhds (x := 10 * eta)).add hkehr).add hfehler
  filter_upwards [hY.eventually (eventually_ge_atTop (2 * (q : ℝ))), hD,
    hoben.eventually (eventually_lt_nhds hetaeps)] with t hYt hDt ht
  rw [dist_eq_norm]
  exact (residue_classes_dilation_abs_finite a ha q r hYt hDt heta0 heta b).trans_lt ht

/-- The real one-sided residue-class formulation with dilations restricted in advance. -/
theorem residue_classes_dilation_one_sided_limit [NeBot l]
    (a : ℕ → ℝ) (ha : ∀ m, ‖a m‖ ≤ 1) (q : ℕ) (r : Fin q)
    (Y : T → ℝ) (D : T → ℕ) (b : ℝ)
    (hY : Tendsto Y l atTop) (hD : ∀ᶠ t in l, 0 < D t)
    (hmittel : ∀ eta : ℝ, 0 < eta → eta < 1 / 4 →
      b ≤ liminf (fun t => residueClassesDilationMean a q r (D t) (Y t) eta) l) :
    b ≤ liminf (fun t => residueClassesMean a q r (Y t)) l := by
  have hYq : ∀ᶠ t in l, 2 * (q : ℝ) ≤ Y t :=
    hY.eventually (eventually_ge_atTop (2 * (q : ℝ)))
  have hbounded : ∀ᶠ t in l, |residueClassesMean a q r (Y t)| ≤ 1 :=
    Eventually.of_forall (fun t => residue_classes_mean_norm a ha q r (Y t))
  have hupper : IsBoundedUnder (· ≤ ·) l (fun t => residueClassesMean a q r (Y t)) :=
    ⟨1, hbounded.mono (fun _ ht => (abs_le.mp ht).2)⟩
  have hlower : IsBoundedUnder (· ≥ ·) l (fun t => residueClassesMean a q r (Y t)) :=
    ⟨-1, hbounded.mono (fun _ ht => (abs_le.mp ht).1)⟩
  apply (le_liminf_iff hupper.isCoboundedUnder_flip hlower).mpr
  intro y hy
  let eta : ℝ := min (1 / 8) ((b - y) / 40)
  have heta0 : 0 < eta := lt_min (by norm_num) (by positivity)
  have heta4 : eta < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have heta2 : eta ≤ 1 / 2 := by linarith
  have hetaerr : 10 * eta ≤ (b - y) / 4 := by
    have h := min_le_right (1 / 8 : ℝ) ((b - y) / 40)
    change eta ≤ (b - y) / 40 at h
    linarith
  have hmbound : IsBoundedUnder (· ≥ ·) l
      (fun t => residueClassesDilationMean a q r (D t) (Y t) eta) := by
    refine ⟨-1, ?_⟩
    change ∀ᶠ t in l, -1 ≤ residueClassesDilationMean a q r (D t) (Y t) eta
    filter_upwards [hD] with t hDt
    exact (abs_le.mp (residue_classes_dilation_mean_abs_le_one a ha q r hDt heta0 (by linarith))).1
  have hm : ∀ᶠ t in l, y + (b - y) / 2 <
      residueClassesDilationMean a q r (D t) (Y t) eta :=
    eventually_lt_of_lt_liminf
      ((show y + (b - y) / 2 < b by linarith).trans_le (hmittel eta heta0 heta4)) hmbound
  have hkehr : Tendsto (fun t => 12 * (q : ℝ) / Y t) l (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := 12 * (q : ℝ))).mul (tendsto_inv_atTop_zero.comp hY)
  have hk : ∀ᶠ t in l, 12 * (q : ℝ) / Y t < (b - y) / 4 :=
    hkehr.eventually (eventually_lt_nhds (by linarith))
  filter_upwards [hYq, hD, hm, hk] with t hYt hDt hmt hkt
  have h := residue_classes_dilation_one_sided_finite a ha q r hYt hDt heta0 heta2
  linarith

/-- The paper formulation with its assumed D→∞. -/
theorem lemma314_residue_classes_absolute
    (a : ℕ → E) (ha : ∀ m, ‖a m‖ ≤ 1) (q : ℕ) (r : Fin q)
    (Y : T → ℝ) (D : T → ℕ) (b : E)
    (hY : Tendsto Y l atTop) (hD : Tendsto D l atTop)
    (hmittel : Tendsto (fun t => residueClassesDilationError a q r (D t) (Y t) b) l (𝓝 0)) :
    Tendsto (fun t => residueClassesMean a q r (Y t)) l (𝓝 b) :=
  residue_classes_dilation_absolute_limit a ha q r Y D b hY
    (hD.eventually (eventually_gt_atTop 0)) hmittel

/-- The paper formulation of the one-sided statement, including every fixed upper subfamily. -/
theorem lemma314_residue_classes_one_sided [NeBot l]
    (a : ℕ → ℝ) (ha : ∀ m, ‖a m‖ ≤ 1) (q : ℕ) (r : Fin q)
    (Y : T → ℝ) (D : T → ℕ) (b : ℝ)
    (hY : Tendsto Y l atTop) (hD : Tendsto D l atTop)
    (hmittel : ∀ eta : ℝ, 0 < eta → eta < 1 / 4 →
      b ≤ liminf (fun t => residueClassesDilationMean a q r (D t) (Y t) eta) l) :
    b ≤ liminf (fun t => residueClassesMean a q r (Y t)) l :=
  residue_classes_dilation_one_sided_limit a ha q r Y D b hY
    (hD.eventually (eventually_gt_atTop 0)) hmittel

#print axioms lemma314_residue_classes_absolute
#print axioms lemma314_residue_classes_one_sided
end LambertDigits.Probability
