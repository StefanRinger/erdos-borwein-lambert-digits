import LambertDigits.Rates.Pisot.DigitProjection
import LambertDigits.Pisot.Transfer.CubeStrip

/-! # Finite grids for the actual digit lifts

The grid has fixed size, independent of the word length. Closed endpoints
are retained in its last cell.
-/
noncomputable section
open Finset Filter Real LambertDigits.Pisot.Geometry LambertDigits.Pisot.Transfer
open scoped Classical Topology Matrix
namespace LambertDigits.Rates.Pisot
set_option backward.isDefEq.respectTransparency false

def boundedGridIndex {q : ℕ} (K : ℕ) (R : ℝ) (x : Fin q → ℝ)
    (hx : ‖x‖ ≤ R) : Fin q → Fin (⌊2*(K:ℝ)*R⌋₊+1) :=
  fun i => ⟨⌊(K:ℝ)*(x i+R)⌋₊, by
    have hi := (norm_le_pi_norm x i).trans hx
    rw [Real.norm_eq_abs] at hi
    have ht : (K:ℝ)*(x i+R) ≤ 2*(K:ℝ)*R := by
      nlinarith [abs_le.mp hi, Nat.cast_nonneg (α:=ℝ) K]
    exact (Nat.floor_mono ht).trans_lt (Nat.lt_succ_self _)⟩

theorem boundedGridIndex_close {q K : ℕ} (hK : 0<K) {R : ℝ}
    {x y : Fin q → ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (he : boundedGridIndex K R x hx=boundedGridIndex K R y hy) :
    ‖x-y‖ < 1/(K:ℝ) := by
  have hKr : (0:ℝ)<K := by exact_mod_cast hK
  apply (pi_norm_lt_iff (one_div_pos.mpr hKr)).mpr
  intro i
  have hxi := (norm_le_pi_norm x i).trans hx
  have hyi := (norm_le_pi_norm y i).trans hy
  rw [Real.norm_eq_abs] at hxi hyi
  have hf : ⌊(K:ℝ)*(x i+R)⌋₊=⌊(K:ℝ)*(y i+R)⌋₊ :=
    congrArg (fun f => (f i).val) he
  have ht := natFloor_eq_abs_sub_lt_one ((K:ℝ)*(x i+R)) ((K:ℝ)*(y i+R))
    (mul_nonneg hKr.le (by linarith [(abs_le.mp hxi).1]))
    (mul_nonneg hKr.le (by linarith [(abs_le.mp hyi).1])) hf
  have hid : (K:ℝ)*(x i+R)-(K:ℝ)*(y i+R)=(K:ℝ)*(x i-y i) := by ring
  rw [hid,abs_mul,abs_of_pos hKr] at ht
  simp only [Pi.sub_apply,Real.norm_eq_abs]
  exact (lt_div_iff₀ hKr).mpr (by simpa only [mul_comm] using ht)

def endpointGridIndex (K : ℕ) (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : Fin (K+1) :=
  ⟨⌊(K:ℝ)*t⌋₊, by
    have hf : ⌊(K:ℝ)*t⌋₊ ≤ K := by
      simpa only [mul_one,Nat.floor_natCast] using
        Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg K))
    omega⟩

theorem endpointGridIndex_close {K : ℕ} (hK : 0<K) {t u : ℝ}
    (ht : t∈Set.Icc (0:ℝ) 1) (hu : u∈Set.Icc (0:ℝ) 1)
    (he : endpointGridIndex K t ht=endpointGridIndex K u hu) :
    |t-u| < 1/(K:ℝ) := by
  have hKr : (0:ℝ)<K := by exact_mod_cast hK
  have hf : ⌊(K:ℝ)*t⌋₊=⌊(K:ℝ)*u⌋₊ := congrArg Fin.val he
  have hh := natFloor_eq_abs_sub_lt_one ((K:ℝ)*t) ((K:ℝ)*u)
    (mul_nonneg hKr.le ht.1) (mul_nonneg hKr.le hu.1) hf
  rw [←mul_sub,abs_mul,abs_of_pos hKr] at hh
  exact (lt_div_iff₀ hKr).mpr (by simpa only [mul_comm] using hh)

/-- A word fixes the expanding coordinate up to its final remainder.
The stable part is controlled by one fixed grid. -/
theorem spectral_digit_cell_close {q : ℕ} {A : Matrix (Fin q) (Fin q) ℤ}
    {β : ℝ} (hβ : 1≤β) (D : PisotSpectralData A β)
    (u x y : Fin q → ℝ) (r k K J : ℕ) (hK : 0<K) (hJ : 0<J) (hk : k≤r)
    (tx ty : ℝ)
    (hp : D.expandingProjection (x-y)=((β^r)⁻¹*(tx-ty)) • u)
    (hx : ‖x-y‖ ≤ 1/(K:ℝ)) (ht : |tx-ty| ≤ 1/(K:ℝ))
    (hsmall : (‖u‖+D.bound)/(K:ℝ)<1/(J:ℝ)) :
    ‖realMatrixOrbit A x k-realMatrixOrbit A y k‖ < 1/(J:ℝ) := by
  have hb : 0<β := zero_lt_one.trans_le hβ
  have hpow : β^k*(β^r)⁻¹ ≤ 1 := by
    rw [←div_eq_mul_inv]
    exact (div_le_one (pow_pos hb r)).mpr (pow_le_pow_right₀ hβ hk)
  have hpow0 : 0≤β^k*(β^r)⁻¹ := mul_nonneg (pow_nonneg hb.le _) (inv_nonneg.mpr (pow_nonneg hb.le _))
  have hs : ‖realMatrixOrbit A (D.stableProjection (x-y)) k‖ ≤ D.bound*‖x-y‖ := by
    exact (D.stableProjection_decay (x-y) k).trans (by
      have hr := pow_le_one₀ D.rho_pos.le D.rho_lt_one.le (n:=k)
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr D.bound_nonneg) (norm_nonneg (x-y)))
  have hm : ‖β^k • D.expandingProjection (x-y)‖ ≤ |tx-ty| * ‖u‖ := by
    rw [hp,smul_smul,norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,
      abs_of_nonneg (pow_nonneg hb.le _),abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hb.le _))]
    convert mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (abs_nonneg (tx-ty)) (norm_nonneg u)) using 1 <;> ring
  have he : realMatrixOrbit A x k-realMatrixOrbit A y k=realMatrixOrbit A (x-y) k := by
    change (realMatrixMap A^k) x-(realMatrixMap A^k) y=(realMatrixMap A^k) (x-y)
    exact (map_sub _ x y).symm
  rw [he,D.orbit_split]
  calc
    _ ≤ ‖β^k • D.expandingProjection (x-y)‖+‖realMatrixOrbit A (D.stableProjection (x-y)) k‖ := norm_add_le _ _
    _ ≤ |tx-ty| * ‖u‖+D.bound*‖x-y‖ := add_le_add hm hs
    _ ≤ (1/(K:ℝ))*‖u‖+D.bound*(1/(K:ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hx D.bound_nonneg)
    _ = (‖u‖+D.bound)/(K:ℝ) := by ring
    _ < _ := hsmall

#print axioms spectral_digit_cell_close
end LambertDigits.Rates.Pisot
