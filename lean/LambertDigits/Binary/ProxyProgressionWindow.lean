import LambertDigits.Binary.ProxyIntegerWindow
import LambertDigits.Binary.ProxyFiniteWindow

/-!
# Signed finite windows with a finer original progression

The selector period L is any positive multiple of the height period q.
The same finite translation carries both the literal source counts and
the selected progression. Its normalization is 1/L, while the Poisson
target continues to use the original height period q.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyProgressionWindow
open LambertDigits.Poisson.Hits LambertDigits.Digits.Laws ProxyPhaseCharacteristic ProxyIntegerWindow
set_option backward.isDefEq.respectTransparency false

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (hq : 0 < q)

def integerProgressionTest {v : ℕ} (ρ : Fin v → ℤ)
    (θ : Fin v → FiniteProxyLabel d sites k₀ q → ℝ) (L ψ m : ℕ) : ℂ :=
  if m % L = ψ then integerTest d sites k₀ hq ρ θ m else 0

theorem integer_progression_scale_tendsto {l : Filter ℝ} (hl : l ≤ atTop)
    (L : ℕ) (hL : 0 < L) (hqL : q ∣ L)
    (hrect : ∀ (R : ℕ), 0 < R →
      ∀ θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ, ∀ ψ : Fin L,
        Tendsto (scaleMean (fun m => if m % L = ψ.val then
          rectangleTest d sites k₀ hq θ m else 0)) l
          (𝓝 (rectangleLimit d sites k₀ θ ψ.val / (L : ℂ))))
    {v : ℕ} (ρ : Fin v → ℤ) (hρ : Function.Injective ρ)
    (θ : Fin v → FiniteProxyLabel d sites k₀ q → ℝ) (ψ : Fin L) :
    Tendsto (scaleMean (integerProgressionTest d sites k₀ hq ρ θ L ψ.val)) l
      (𝓝 (integerLimit d sites k₀ ρ θ ψ.val / (L : ℂ))) := by
  obtain ⟨s, R, hR, e, he⟩ := exists_shifted_window_embedding ρ hρ
  obtain ⟨χ, hphase⟩ := exists_phase_before_shift hL s ψ
  have hcL := shifted_phase_modEq s ψ χ hphase
  have hc : Int.ModEq (q : ℤ) ((χ.val + s : ℕ) : ℤ) (ψ.val : ℤ) :=
    hcL.of_dvd (by exact_mod_cast hqL)
  have hn (m : ℕ) : ‖integerProgressionTest d sites k₀ hq ρ θ L ψ.val m‖ ≤ 1 := by
    unfold integerProgressionTest integerTest
    split_ifs <;> simp
  apply scales_limit_of_shift _ hn hl s
  have hf : (fun m => integerProgressionTest d sites k₀ hq ρ θ L ψ.val (m + s)) =
      (fun m => if m % L = χ.val then
        rectangleTest d sites k₀ hq (liftTheta d sites k₀ e θ) m else 0) := by
    funext m
    unfold integerProgressionTest
    simp only [hphase m, rectangleTest_lift d sites k₀ hq ρ θ s e he m]
  rw [hf, ← rectangleLimit_lift_of_modEq d sites k₀ ρ θ s e he ψ.val χ.val hc]
  exact hrect R (by omega) (liftTheta d sites k₀ e θ) χ

/-- The same statement on an actual finite set of signed offsets, useful
for the union of the finitely many correction-mark translates. -/
theorem finset_progression_scale_tendsto {l : Filter ℝ} (hl : l ≤ atTop)
    (L : ℕ) (hL : 0 < L) (hqL : q ∣ L)
    (hrect : ∀ (R : ℕ), 0 < R →
      ∀ θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ, ∀ ψ : Fin L,
        Tendsto (scaleMean (fun m => if m % L = ψ.val then
          rectangleTest d sites k₀ hq θ m else 0)) l
          (𝓝 (rectangleLimit d sites k₀ θ ψ.val / (L : ℂ))))
    (J : Finset ℤ) (θ : J → FiniteProxyLabel d sites k₀ q → ℝ) (ψ : Fin L) :
    Tendsto (scaleMean (fun m => if m % L = ψ.val then
      ProxyFiniteWindow.finsetTest d sites k₀ hq J θ m else 0)) l
      (𝓝 (ProxyFiniteWindow.finsetLimit d sites k₀ J θ ψ.val / (L : ℂ))) := by
  let e := (Fintype.equivFin J).symm
  let ρ : Fin (Fintype.card J) → ℤ := fun i => (e i).val
  have hρ : Function.Injective ρ := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  have hh := integer_progression_scale_tendsto d sites k₀ hq hl L hL hqL hrect
    ρ hρ (fun i => θ (e i)) ψ
  have htest (m : ℕ) : integerProgressionTest d sites k₀ hq ρ (fun i => θ (e i)) L ψ.val m =
      (if m % L = ψ.val then ProxyFiniteWindow.finsetTest d sites k₀ hq J θ m else 0) := by
    unfold integerProgressionTest integerTest ProxyFiniteWindow.finsetTest
    congr 2
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hlimit : integerLimit d sites k₀ ρ (fun i => θ (e i)) ψ.val =
      ProxyFiniteWindow.finsetLimit d sites k₀ J θ ψ.val := by
    unfold integerLimit ProxyFiniteWindow.finsetLimit
    congr 1
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [funext htest, hlimit] at hh
  exact hh

#print axioms integer_progression_scale_tendsto
#print axioms finset_progression_scale_tendsto

end LambertDigits.Binary.ProxyProgressionWindow
