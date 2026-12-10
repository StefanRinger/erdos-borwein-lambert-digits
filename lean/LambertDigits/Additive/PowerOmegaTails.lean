import LambertDigits.Additive.PowerShiftDefinitions
import LambertDigits.Additive.NonlinearParameters
import LambertDigits.Collision.DistantPairs

/-! # The true high-exponent source tail for the nonlinear collision count -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Collision
open scoped Classical BigOperators Topology
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the existing
prime-factor moment bounds the actual omega tail by inclusion in Omega. -/
theorem omegaTailCardLe (S : Finset ℕ) (N K : ℕ)
    (hS : ∀n∈S,1≤n ∧ n≤N) {z : ℝ} (hz1 : 1<z) (hz2 : z<2) :
    (((S.filter (fun n => K<omega n)).card : ℕ) : ℝ)≤
      z^(-(K : ℝ))*(N : ℝ)*exp ((z-1)*∑p∈N.primesLE,(p : ℝ)⁻¹+momentError z) := by
  have hsub : S.filter (fun n => K<omega n) ⊆ S.filter (fun n => K<OmegaIn Set.univ n) := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1,
      (mem_filter.mp hn).2.trans_le (omega_le_OmegaIn_univ n)⟩
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (omega_exception_card_le S N K hS hz1 hz2)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), this literal
finite displacement cap retains the exact alpha exponent. -/
def powerSourceDisplacementCap (alpha X : ℝ) : ℕ :=
  powerValue alpha (Nat.log 2 ⌊2*X⌋₊)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), every actual
source in the inner dyadic window satisfies the same outer-scale cap. -/
theorem powerSourceDisplacementBound {alpha X u : ℝ} (ha : 0≤alpha) (huX : u≤X)
    (n : ℕ) (hn : n∈sample u) :
    powerOmegaShift alpha n≤powerSourceDisplacementCap alpha X := by
  have hnn := mem_Ioc.mp hn
  apply powerValueMonotone ha
  exact (omega_le_natLog (by omega : n≠0)).trans
    (Nat.log_mono_right (hnn.2.trans (Nat.floor_mono (by linarith))))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
bad-source probability is measured on the unchanged original source set. -/
def powerHighExponentDensity (alpha X u : ℝ) : ℝ :=
  (((sample u).filter (fun n => Nonlinear.exponentCap alpha X<omega n)).card : ℝ)/u

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the exact
finite partner bound multiplies the true high-exponent source probability. -/
def powerHighExponentLoss (alpha X u : ℝ) : ℝ :=
  2*((powerSourceDisplacementCap alpha X : ℝ)+1)*
    (((sample u).filter (fun n => Nonlinear.exponentCap alpha X<omega n)).card : ℝ)/u

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), an explicit
majorant uses the original exponent cap and only the existing moment. -/
def powerHighExponentMajorant (alpha X : ℝ) : ℝ :=
  4*((powerSourceDisplacementCap alpha X : ℝ)+1)*
    (3/2 : ℝ)^(-(Nonlinear.exponentCap alpha X : ℝ))*
    exp ((1/2 : ℝ)*primeReciprocal (3*X)+momentError (3/2))

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the true
high-omega probability obeys the existing moment uniformly for u≤X. -/
theorem powerHighExponentDensityLe (alpha : ℝ) {X u : ℝ} (hu : 1≤u) (huX : u≤X) :
    powerHighExponentDensity alpha X u≤
      2*(3/2 : ℝ)^(-(Nonlinear.exponentCap alpha X : ℝ))*
        exp ((1/2 : ℝ)*primeReciprocal (3*X)+momentError (3/2)) := by
  have hu0 : 0<u := by linarith
  have hS : ∀n∈sample u,1≤n ∧ n≤⌊2*u⌋₊ := by
    intro n hn
    have hh := mem_Ioc.mp hn
    exact ⟨by omega,hh.2⟩
  have hh := omegaTailCardLe (sample u) ⌊2*u⌋₊ (Nonlinear.exponentCap alpha X)
    hS (z := (3/2 : ℝ)) (by norm_num) (by norm_num)
  have hpsum : (∑p∈(⌊2*u⌋₊).primesLE,(p : ℝ)⁻¹)≤primeReciprocal (3*X) := by
    change primeReciprocal (2*u)≤primeReciprocal (3*X)
    exact prime_reciprocal_mono_far (by linarith)
  have hExp : exp (((3/2 : ℝ)-1)*∑p∈(⌊2*u⌋₊).primesLE,(p : ℝ)⁻¹+momentError (3/2))≤
      exp ((1/2 : ℝ)*primeReciprocal (3*X)+momentError (3/2)) := by
    apply exp_le_exp.mpr
    nlinarith
  have hfloor : (⌊2*u⌋₊ : ℝ)≤2*u := Nat.floor_le (by positivity)
  calc
    _ ≤ ((3/2 : ℝ)^(-(Nonlinear.exponentCap alpha X : ℝ))*(⌊2*u⌋₊ : ℝ)*
        exp (((3/2 : ℝ)-1)*∑p∈(⌊2*u⌋₊).primesLE,(p : ℝ)⁻¹+momentError (3/2)))/u :=
      div_le_div_of_nonneg_right hh hu0.le
    _ ≤ ((3/2 : ℝ)^(-(Nonlinear.exponentCap alpha X : ℝ))*(2*u)*
        exp ((1/2 : ℝ)*primeReciprocal (3*X)+momentError (3/2)))/u := by gcongr
    _ = _ := by field_simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)), the actual
ordered bad-source loss has the stated explicit outer-scale majorant. -/
theorem powerHighExponentLossLe (alpha : ℝ) {X u : ℝ} (hu : 1≤u) (huX : u≤X) :
    powerHighExponentLoss alpha X u≤powerHighExponentMajorant alpha X := by
  have hh := mul_le_mul_of_nonneg_left (powerHighExponentDensityLe alpha hu huX)
    (show 0≤2*((powerSourceDisplacementCap alpha X : ℝ)+1) by positivity)
  convert hh using 1 <;> simp only [powerHighExponentLoss,powerHighExponentDensity,powerHighExponentMajorant] <;> ring

end LambertDigits.Additive

#print axioms LambertDigits.Additive.powerHighExponentLossLe
