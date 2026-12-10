import LambertDigits.Pisot.Transfer.GeneralSpectrum

/-! # Identification and nonvanishing of the canonical expanding projection -/

noncomputable section
open Finset Filter LambertDigits.Pisot.Geometry LambertDigits.Averages.MatrixCore
open scoped Classical Matrix Topology
namespace LambertDigits.Pisot.Transfer
set_option backward.isDefEq.respectTransparency false

theorem realMatrixOrbit_eq_mulVec_pow {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (x : Fin q → ℝ) (n : ℕ) :
    realMatrixOrbit A x n = (A.map (Int.castRingHom ℝ)) ^ n *ᵥ x := by
  induction n with
  | zero => simp [realMatrixOrbit]
  | succ n ih =>
      rw [realMatrixOrbit_succ, ih, pow_succ', ← Matrix.mulVec_mulVec]
      rfl

theorem realMatrixOrbit_eq_integerEquiv {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (hdet : A.det ≠ 0) (x : Fin q → ℝ) (n : ℕ) :
    realMatrixOrbit A x n = (integerMatrixEquiv A hdet ^ n) x := by
  induction n with
  | zero => simp [realMatrixOrbit]
  | succ n ih =>
      rw [realMatrixOrbit_succ, ih, pow_succ', LinearEquiv.mul_apply,
        integerMatrixEquiv_apply]
      rfl

theorem realMatrixOrbit_integer {q : ℕ} (A : Matrix (Fin q) (Fin q) ℤ)
    (v : Fin q → ℤ) (n : ℕ) :
    realMatrixOrbit A (intVectorCast v) n = intVectorCast (A ^ n *ᵥ v) := by
  induction n with
  | zero => simp [realMatrixOrbit]
  | succ n ih =>
      rw [realMatrixOrbit_succ, ih, pow_succ', ← Matrix.mulVec_mulVec]
      exact realMatrixMap_integerVector A (A ^ n *ᵥ v)

theorem intVectorCast_eq_zero_of_norm_lt_one {q : ℕ} (v : Fin q → ℤ)
    (h : ‖intVectorCast v‖ < 1) : v = 0 := by
  ext i
  change v i = 0
  have hi := (norm_le_pi_norm (intVectorCast v) i).trans_lt h
  change ‖(v i : ℝ)‖ < 1 at hi
  rw [Real.norm_eq_abs] at hi
  have hh : (-1 : ℤ) < v i ∧ v i < 1 := by exact_mod_cast abs_lt.mp hi
  omega

namespace PisotSpectralData
variable {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}

theorem stableProjection_tendsto (D : PisotSpectralData A β) (x : Fin q → ℝ) :
    Tendsto (fun n => realMatrixOrbit A (D.stableProjection x) n) atTop (𝓝 0) := by
  have hh := ((tendsto_pow_atTop_nhds_zero_of_lt_one D.rho_pos.le D.rho_lt_one).const_mul
    D.bound).mul_const ‖x‖
  simp only [mul_zero,zero_mul] at hh
  exact squeeze_zero_norm (fun n => D.stableProjection_decay x n) hh

theorem orbit_split (D : PisotSpectralData A β) (x : Fin q → ℝ) (n : ℕ) :
    realMatrixOrbit A x n = β ^ n • D.expandingProjection x +
      realMatrixOrbit A (D.stableProjection x) n := by
  have hx : x = D.expandingProjection x + D.stableProjection x := by
    change x = D.expandingProjection x + (x - D.expandingProjection x)
    abel
  calc
    _ = (realMatrixMap A ^ n) (D.expandingProjection x + D.stableProjection x) :=
      congrArg (fun y => (realMatrixMap A ^ n) y) hx
    _ = _ := by
      rw [map_add]
      rw [show (realMatrixMap A ^ n) (D.expandingProjection x) = β ^ n • D.expandingProjection x
        from realMatrixOrbit_eigen A β _ (D.projection_eigen x) n]
      rfl

theorem normalized_tendsto (D : PisotSpectralData A β) (hβ : 1 < β) (x : Fin q → ℝ) :
    Tendsto (fun n : ℕ => (β ^ n)⁻¹ • realMatrixOrbit A x n) atTop
      (𝓝 (D.expandingProjection x)) := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  have hi : Tendsto (fun n : ℕ => (β ^ n)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr hβ0.le) ((inv_lt_one₀ hβ0).mpr hβ)
  have hh := (tendsto_const_nhds (x := D.expandingProjection x)).add
    (hi.smul (D.stableProjection_tendsto x))
  simp only [zero_smul,add_zero] at hh
  apply hh.congr'
  filter_upwards [] with n
  rw [D.orbit_split x n,smul_add,smul_smul,
    inv_mul_cancel₀ (pow_ne_zero n hβ0.ne'),one_smul]

theorem expandingPart_eq (D : PisotSpectralData A β) (hβ : 1 < β) (v : Fin q → ℤ) :
    expandingPart A β v = D.expandingProjection (intVectorCast v) := by
  have hh := D.normalized_tendsto hβ (intVectorCast v)
  simp only [realMatrixOrbit_eq_mulVec_pow] at hh
  exact hh.limUnder_eq

theorem projection_ne_zero (D : PisotSpectralData A β) (hdet : A.det ≠ 0)
    (v : Fin q → ℤ) (hv : v ≠ 0) : D.expandingProjection (intVectorCast v) ≠ 0 := by
  intro hzero
  have hs : D.stableProjection (intVectorCast v) = intVectorCast v := by
    change intVectorCast v - D.expandingProjection (intVectorCast v) = intVectorCast v
    rw [hzero,sub_zero]
  have ht := D.stableProjection_tendsto (intVectorCast v)
  rw [hs] at ht
  have hnorm : Tendsto (fun n => ‖realMatrixOrbit A (intVectorCast v) n‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using ht.norm
  have hn := (hnorm.eventually_lt_const zero_lt_one).exists
  obtain ⟨n,hn⟩ := hn
  have hz : A ^ n *ᵥ v = 0 := intVectorCast_eq_zero_of_norm_lt_one _ (by
    rwa [realMatrixOrbit_integer] at hn)
  have horb : realMatrixOrbit A (intVectorCast v) n = 0 := by
    rw [realMatrixOrbit_integer,hz]
    funext i
    change ((0 : ℤ) : ℝ) = 0
    exact Int.cast_zero
  rw [realMatrixOrbit_eq_integerEquiv A hdet] at horb
  have hvcast : intVectorCast v = 0 := (integerMatrixEquiv A hdet ^ n).injective
    (horb.trans (map_zero _).symm)
  apply hv
  ext i
  have hh := congrFun hvcast i
  change (v i : ℝ) = 0 at hh
  change v i = 0
  exact_mod_cast hh

end PisotSpectralData

theorem expandingPart_ne_zero {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (v : Fin q → ℤ) (hv : v ≠ 0) :
    expandingPart A β v ≠ 0 := by
  obtain ⟨D⟩ := hA.exists_spectralData
  rw [D.expandingPart_eq hA.1]
  exact D.projection_ne_zero hA.det_ne_zero v hv

theorem expandingPart_eigen {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (v : Fin q → ℤ) :
    realMatrixMap A (expandingPart A β v) = β • expandingPart A β v := by
  obtain ⟨D⟩ := hA.exists_spectralData
  rw [D.expandingPart_eq hA.1]
  exact D.projection_eigen (intVectorCast v)

theorem expandingPart_integerEquiv_eigen {q : ℕ}
    {A : Matrix (Fin q) (Fin q) ℤ} {β : ℝ}
    (hA : IsPisotMatrix A β) (v : Fin q → ℤ) :
    integerMatrixEquiv A hA.det_ne_zero (expandingPart A β v) =
      β • expandingPart A β v := by
  rw [integerMatrixEquiv_apply]
  exact expandingPart_eigen hA v

end LambertDigits.Pisot.Transfer

#print axioms LambertDigits.Pisot.Transfer.PisotSpectralData.expandingPart_eq
#print axioms LambertDigits.Pisot.Transfer.expandingPart_ne_zero
#print axioms LambertDigits.Pisot.Transfer.expandingPart_eigen
