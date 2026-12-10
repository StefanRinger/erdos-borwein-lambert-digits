import LambertDigits.Pisot.Transfer.Basis

/-!
# Companion algebra and the canonical expanding projection

The characteristic polynomial is recovered from the actual nonzero power
eigenvector and the integer minimal polynomial. The trace-vector projection
uses the already proved stable conjugate recurrence and its convergence.
-/

noncomputable section
open Filter
open scoped Topology Matrix

namespace LambertDigits.Pisot.Transfer

theorem companion_charpoly_eq_minpoly {β : ℝ} (hβ : IsIntegral ℤ β) :
    (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)).charpoly = minpoly ℤ β := by
  let A : Matrix (Fin (LambertDigits.Pisot.Geometry.pisotDegree β)) (Fin (LambertDigits.Pisot.Geometry.pisotDegree β)) ℤ :=
    LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)
  let w := LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β
  have hw : w ≠ 0 := LambertDigits.Pisot.Geometry.powerVector_ne_zero (minpoly.natDegree_pos hβ) β
  have heig : A.map (Int.castRingHom ℝ) *ᵥ w = β • w :=
    LambertDigits.Pisot.Geometry.companionMatrix_mulVec_powerVector (minpoly ℤ β)
      (minpoly.monic hβ) β (minpoly.aeval ℤ β)
  have hroot : Polynomial.aeval β A.charpoly = 0 := by
    change A.charpoly.eval₂ (Int.castRingHom ℝ) β = 0
    rw [Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨w, hw, ?_⟩
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.diagonal_const_mulVec,
      heig, sub_self]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hβ)
    A.charpoly_monic (minpoly.isIntegrallyClosed_dvd hβ hroot) (by
      simp [Matrix.charpoly_natDegree_eq_dim, LambertDigits.Pisot.Geometry.pisotDegree])

theorem companion_isPisotMatrix {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    IsPisotMatrix (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)) β := by
  rw [IsPisotMatrix, companion_charpoly_eq_minpoly hβ.2.1]
  refine ⟨hβ.1, minpoly.irreducible hβ.2.1, ?_, hβ.2.2⟩
  exact minpoly.aeval_algHom ℤ (IsScalarTower.toAlgHom ℤ ℝ ℂ) β

/-- Actual matrix powers of the trace vector split into the power eigenline
and the already constructed stable conjugate sum. -/
theorem companion_pow_trace {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) (n : ℕ) :
    (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)).map (Int.castRingHom ℝ) ^ n *ᵥ
      (fun i => (LambertDigits.Pisot.Geometry.pisotTraceVector hβ i : ℝ)) =
      β ^ n • LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β +
        LambertDigits.Pisot.Geometry.pisotStableSums hβ n := by
  let A : Matrix (Fin (LambertDigits.Pisot.Geometry.pisotDegree β)) (Fin (LambertDigits.Pisot.Geometry.pisotDegree β)) ℝ :=
    (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)).map (Int.castRingHom ℝ)
  have heig : A *ᵥ LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β =
      β • LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β :=
    LambertDigits.Pisot.Geometry.companionMatrix_mulVec_powerVector (minpoly ℤ β)
      (minpoly.monic hβ.2.1) β (minpoly.aeval ℤ β)
  change A ^ n *ᵥ (fun i => (LambertDigits.Pisot.Geometry.pisotTraceVector hβ i : ℝ)) = _
  induction n with
  | zero =>
      simp only [pow_zero, Matrix.one_mulVec, one_smul]
      funext i
      exact LambertDigits.Pisot.Geometry.pisotTraceVector_real_decomposition hβ i
  | succ n ih =>
      change (A ^ (n + 1)) *ᵥ _ = _
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add,
        Matrix.mulVec_smul, heig, smul_smul]
      rw [show A *ᵥ LambertDigits.Pisot.Geometry.pisotStableSums hβ n =
        LambertDigits.Pisot.Geometry.pisotStableSums hβ (n + 1) from LambertDigits.Pisot.Geometry.pisotStableSums_recurrence hβ n]
      rw [pow_succ]

theorem companion_normalized_trace_tendsto {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    Tendsto (fun n : ℕ => (β ^ n)⁻¹ •
      ((LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)).map (Int.castRingHom ℝ) ^ n *ᵥ
        (fun i => (LambertDigits.Pisot.Geometry.pisotTraceVector hβ i : ℝ)))) atTop
      (𝓝 (LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β)) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ.1
  have hinv : Tendsto (fun n : ℕ => (β ^ n)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβ0.le)
        ((inv_lt_one₀ hβ0).mpr hβ.1)
  have hstable := hinv.smul (LambertDigits.Pisot.Geometry.pisotStableSums_tendsto_zero hβ)
  have hlim : Tendsto (fun n : ℕ =>
      LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β +
        (β ^ n)⁻¹ • LambertDigits.Pisot.Geometry.pisotStableSums hβ n) atTop
      (𝓝 (LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β)) := by
    simpa only [zero_smul, add_zero] using (tendsto_const_nhds
      (x := LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β)).add hstable
  apply hlim.congr'
  filter_upwards [] with n
  symm
  calc
    _ = (β ^ n)⁻¹ • (β ^ n • LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β +
        LambertDigits.Pisot.Geometry.pisotStableSums hβ n) :=
      congrArg (fun y : Fin (LambertDigits.Pisot.Geometry.pisotDegree β) → ℝ => (β ^ n)⁻¹ • y)
        (companion_pow_trace hβ n)
    _ = _ := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hβ0.ne'), one_smul]

theorem expandingPart_companion_trace {β : ℝ} (hβ : LambertDigits.Pisot.Geometry.IsPisot β) :
    expandingPart (LambertDigits.Pisot.Geometry.companionMatrix (minpoly ℤ β)) β
      (LambertDigits.Pisot.Geometry.pisotTraceVector hβ) = LambertDigits.Pisot.Geometry.powerVector (LambertDigits.Pisot.Geometry.pisotDegree β) β :=
  (companion_normalized_trace_tendsto hβ).limUnder_eq

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.companion_charpoly_eq_minpoly
#print axioms LambertDigits.Pisot.Transfer.companion_isPisotMatrix
#print axioms LambertDigits.Pisot.Transfer.companion_pow_trace
#print axioms LambertDigits.Pisot.Transfer.companion_normalized_trace_tendsto
#print axioms LambertDigits.Pisot.Transfer.expandingPart_companion_trace
