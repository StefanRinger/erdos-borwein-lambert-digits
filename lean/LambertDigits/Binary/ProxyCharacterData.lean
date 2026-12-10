import LambertDigits.Binary.ProxyWindowSources

/-!
# Literal finite-source characteristic functions

These definitions and elementary bounds are independent of the random
read field. Their unchanged bodies were moved from the local in-progress
characteristic bridge so that signed-window adapters can be checked before
the model reconstruction. The original public namespace is retained.
-/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology

namespace LambertDigits.Binary.ProxyPhaseCharacteristic
open LambertDigits.Digits.Laws
set_option backward.isDefEq.respectTransparency false

variable {a q : ℕ} (d : GeneralLocalData a) (sites : Finset ℕ) (k₀ : ℕ) (hq : 0 < q)

instance allCountFinite (m : ℤ) (γ : FiniteProxyLabel d sites k₀ q) :
    Finite {n : ℕ // 0 < n ∧ proxyHeight 1 q n = m ∧
      finiteProxySourceLabel d sites k₀ hq n = γ} := by
  apply Set.Finite.to_subtype
  apply (finite_proxyHeight_fiber 1 q m).subset
  intro n hn
  exact ⟨hn.1, hn.2.1⟩

def allCount (m : ℤ) (γ : FiniteProxyLabel d sites k₀ q) : ℕ :=
  Nat.card {n : ℕ // 0 < n ∧ proxyHeight 1 q n = m ∧
    finiteProxySourceLabel d sites k₀ hq n = γ}

def rectangleTest {R : ℕ} (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ) (m : ℕ) : ℂ :=
  phaseChar (∑ j : Fin R, ∑ γ : FiniteProxyLabel d sites k₀ q,
    θ j γ * (allCount d sites k₀ hq ((m : ℤ) + j.val + 1) γ : ℝ))

def phaseTest {R : ℕ} (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ)
    (ψ m : ℕ) : ℂ := if m % q = ψ then rectangleTest d sites k₀ hq θ m else 0

theorem phaseTest_norm_le {R : ℕ} (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ)
    (ψ m : ℕ) : ‖phaseTest d sites k₀ hq θ ψ m‖ ≤ 1 := by
  unfold phaseTest rectangleTest
  split_ifs <;> simp

def rectangleLimit {R : ℕ} (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ) (ψ : ℕ) : ℂ :=
  Complex.exp (∑ j : Fin R, ∑ γ : FiniteProxyLabel d sites k₀ q,
    (if γ.2.val = (ψ + j.val + 1) % q then
      ((q : ℝ) * finiteProxyDensity d sites k₀ q γ : ℂ) else 0) * (phaseChar (θ j γ) - 1))

theorem rectangleLimit_mod {R : ℕ} (θ : Fin R → FiniteProxyLabel d sites k₀ q → ℝ) (ψ : ℕ) :
    rectangleLimit d sites k₀ θ (ψ % q) = rectangleLimit d sites k₀ θ ψ := by
  unfold rectangleLimit
  congr 1
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro γ _
  simp only [Nat.add_mod, Nat.mod_mod]

#print axioms allCountFinite
#print axioms phaseTest_norm_le
#print axioms rectangleLimit_mod

end LambertDigits.Binary.ProxyPhaseCharacteristic
