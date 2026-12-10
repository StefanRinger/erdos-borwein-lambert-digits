import LambertDigits.NumberFields.Galois.ModelColumns

/-! The joint type moment theorem gives continuity of entire model families. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical Topology
namespace LambertDigits.NumberFields.Galois
open LambertDigits.Binary

/-- Local convergence with one growth majorant implies convergence of the model. -/
theorem proxy_model_family_tendsto {c t : ℕ} (D : GeneralLocalData (c ^ t))
    (D' : ℕ → GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (r : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hS : ∀ n, (D' n).S₀ = D.S₀) (hK : ∀ n, (D' n).K ≤ D.K)
    (hE : ∀ n, exceptionalGrowthConstant (D' n) ≤ exceptionalGrowthConstant D)
    (hw : ∀ T : LocalType, (∀ p ∈ T.1.support, Nat.Prime p) →
      ∀ᶠ n : ℕ in atTop, typeWeight (D' n) T = typeWeight D T)
    (ψ : ℕ) :
    Tendsto (fun n => proxyCircleLaw (r := r) (D' n) ψ) atTop
      (𝓝 (proxyCircleLaw (r := r) D ψ)) := by
  apply LambertDigits.Digits.Laws.finiteMeasure_tendsto_of_circleFourier
  intro h
  obtain ⟨C, hC, hbound⟩ := exists_typeColumnDifference_bound D hc r hr ht ψ h
  have hcol (ρ : Fin r) :
      Tendsto (fun n : ℕ => ∑' T : LocalType, typeColumnDifference D (D' n) ψ h ρ T)
        atTop (𝓝 (0 : ℂ)) := by
    have hpoint (T : LocalType) :
        Tendsto (fun n => typeColumnDifference D (D' n) ψ h ρ T) atTop (𝓝 (0 : ℂ)) := by
      have hz : ∀ᶠ n : ℕ in atTop, typeColumnDifference D (D' n) ψ h ρ T = 0 := by
        by_cases hd : typeDensity D (phasePeriod r t) T = 0
        · exact Eventually.of_forall (fun n =>
            typeColumnDifference_zero_of_density D (D' n) (hS n) ψ h ρ T hd)
        · have hp : ∀ p ∈ T.1.support, Nat.Prime p :=
            fun p hpm => typeDensity_ne_zero_support_prime D (phasePeriod_pos ht) hd hpm
          filter_upwards [hw T hp] with n hn
          exact typeColumnDifference_zero D (D' n) (hS n) ψ h ρ T hn
      have heq : (fun n => typeColumnDifference D (D' n) ψ h ρ T) =ᶠ[atTop]
          (fun _ => (0 : ℂ)) := hz
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)).congr' heq.symm
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (f := fun n T => typeColumnDifference D (D' n) ψ h ρ T)
      (g := fun _ => (0 : ℂ))
      (bound := fun T => C * (typeDensity D (phasePeriod r t) T * typeHeight T))
      ((typeDensity_height_summable D (phasePeriod_pos ht)).mul_left C) hpoint
      (Eventually.of_forall (fun n T => hbound (D' n) (hS n) (hK n) (hE n) ρ T))
  have hs := proxy_fourier_summable D hc hr ht ψ h
  have hs' (n : ℕ) := proxy_fourier_summable (D' n) hc hr ht ψ h
  have hsum : Tendsto (fun n : ℕ =>
      ∑ ρ : Fin r, ∑' T : LocalType, typeColumnDifference D (D' n) ψ h ρ T)
      atTop (𝓝 (0 : ℂ)) := by
    simpa only [sum_const_zero] using tendsto_finsetSum
      (x := atTop) (univ : Finset (Fin r)) (fun ρ _ => hcol ρ)
  have hdiff : Tendsto (fun n : ℕ =>
      (∑' i : ProxyIndex r, proxyFourierTerm D ψ h i) -
        ∑' i : ProxyIndex r, proxyFourierTerm (D' n) ψ h i) atTop (𝓝 (0 : ℂ)) := by
    convert hsum using 1
    funext n
    rw [← hs.tsum_sub (hs' n), tsum_proxyIndex_type_order (hs.sub (hs' n)), tsum_fintype]
    rfl
  have hexp : Tendsto (fun n : ℕ => ∑' i : ProxyIndex r, proxyFourierTerm (D' n) ψ h i)
      atTop (𝓝 (∑' i : ProxyIndex r, proxyFourierTerm D ψ h i)) := by
    simpa only [sub_sub_self, sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
        ∑' i : ProxyIndex r, proxyFourierTerm D ψ h i) atTop
        (𝓝 (∑' i : ProxyIndex r, proxyFourierTerm D ψ h i))).sub hdiff
  change Tendsto (fun n : ℕ => LambertDigits.Digits.Laws.circleFourier
    (proxyCircleMeasure (r := r) (D' n) ψ) h) atTop
    (𝓝 (LambertDigits.Digits.Laws.circleFourier (proxyCircleMeasure (r := r) D ψ) h))
  simpa only [proxyCircleMeasure_fourier _ hc hr ht ψ h, Function.comp_def] using
    (Complex.continuous_exp.tendsto _).comp hexp

#print axioms proxy_model_family_tendsto
end LambertDigits.NumberFields.Galois
