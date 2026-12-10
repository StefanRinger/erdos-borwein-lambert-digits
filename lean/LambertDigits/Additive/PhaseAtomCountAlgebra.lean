import LambertDigits.Additive.PhaseAtomTruncation
import LambertDigits.Additive.PhaseCountTestAlgebra

/-! # Exact phase atom tests and all-real prefix normalization -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
The genuine phase test is exactly the literal g/Y-normalized atom count. -/
theorem phaseAtomDyadicTest (w : ℕ → ℕ) (g : ℕ) (b : Fin g) (v : ℕ) (Y : ℝ) :
    (g : ℝ)*dyadicMean
        (phaseOutputTest (fun m => if H w m=v then 1 else 0) g b) Y =
      (g : ℝ)/Y*(phaseDyadicAtomCount w g b v Y : ℝ) := by
  have he (m : ℕ) :
      phaseOutputTest (fun m => if H w m=v then 1 else 0) g b m =
        if m%g=b.val ∧ H w m=v then (1 : ℝ) else 0 := by
    simp only [phaseOutputTest]
    split_ifs <;> simp_all
  simp only [dyadicMean,intervalSum,he,phaseDyadicAtomCount,card_filter,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  ring

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)).
An atom law on every real dyadic interval gives the same conditional
phase law on every real positive prefix. -/
theorem phaseAtomPrefixOfDyadic (w : ℕ → ℕ) {g : ℕ} (hg : 0 < g)
    (b : Fin g) (v : ℕ) (p : ℝ)
    (hdyadic : Tendsto (fun Y : ℝ =>
      (g : ℝ)/Y*(phaseDyadicAtomCount w g b v Y : ℝ)) atTop (𝓝 p)) :
    Tendsto (fun X : ℝ =>
      (g : ℝ)/X*(phasePrefixAtomCount w g b v X : ℝ)) atTop (𝓝 p) := by
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hraw : Tendsto (fun Y : ℝ =>
      (dyadicCount (fun m => m%g=b.val ∧ H w m=v) Y : ℝ)/Y)
      atTop (𝓝 (p/(g : ℝ))) := by
    convert hdyadic.div_const (g : ℝ) using 1
    funext Y
    simp only [dyadicCount,phaseDyadicAtomCount]
    field_simp
    congr 2
    congr 1
    ext m
    simp
  have hp := (LambertDigits.Correlation.Natural.natFrequencyReal_tendsto_of_dyadic
    (fun m => m%g=b.val ∧ H w m=v) (p/(g : ℝ)) hraw).const_mul (g : ℝ)
  convert hp using 1
  · funext X
    simp only [phasePrefixAtomCount,LambertDigits.Correlation.Natural.natFrequencyReal]
    ring
  · field_simp

end LambertDigits.Additive
