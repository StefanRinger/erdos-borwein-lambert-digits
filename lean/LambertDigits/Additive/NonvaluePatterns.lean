import LambertDigits.Additive.Laws

/-! # Exact nonvalue patterns on arbitrary finite sets of targets

The exact statement follows from the already proved joint Poisson law.
The lower-bound argument without the additive-shift estimate is separate.
-/

noncomputable section
open Filter Finset LambertDigits.Additive.Model
open scoped BigOperators Classical Topology
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(iii)), the
literal all-zero pattern on a finite nonempty set has frequency exp(-|F|)
both under positive-prefix sampling and on every real dyadic scale. -/
theorem nonvaluePatternLaws (hAS : LambertDigits.Correlation.Interface.FullyActiveCorrelationBound)
    {w : ℕ → ℕ} (hw : Class w) (F : Finset ℕ) (_hF : F.Nonempty) :
    Tendsto (LambertDigits.Correlation.Natural.natFrequencyReal (fun m => ∀ f ∈ F, H w (m + f) = 0))
      atTop (𝓝 (Real.exp (-(F.card : ℝ)))) ∧
    Tendsto (LambertDigits.Digits.Laws.realScaleMean
      (fun m => if ∀ f ∈ F, H w (m + f) = 0 then 1 else 0))
      atTop (𝓝 (Real.exp (-(F.card : ℝ)))) := by
  let e : Fin F.card ≃ ↥F :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card ↥F = F.card)).symm
  let rho : Fin F.card → ℤ := fun i => ((e i).val : ℤ)
  have hrho : Function.Injective rho := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    change ((e i).val : ℤ) = ((e j).val : ℤ) at hij
    exact_mod_cast hij
  have heval (m : ℕ) (i : Fin F.card) :
      LambertDigits.Poisson.Hits.countAtShift (H w) rho m i = H w (m + (e i).val) := by
    unfold LambertDigits.Poisson.Hits.countAtShift rho
    congr 1
  have hpattern (m : ℕ) :
      LambertDigits.Poisson.Hits.countAtShift (H w) rho m = (fun _ : Fin F.card => 0) ↔
        ∀ f ∈ F, H w (m + f) = 0 := by
    constructor
    · intro h f hf
      have hv := congrFun h (e.symm ⟨f, hf⟩)
      rw [heval] at hv
      simpa only [Equiv.apply_symm_apply] using hv
    · intro h
      funext i
      rw [heval]
      exact h (e i).val (e i).property
  have hprod :
      (∏ _i : Fin F.card, Real.exp (-1) / (Nat.factorial 0 : ℝ)) =
        Real.exp (-(F.card : ℝ)) := by
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, prod_const,
      card_univ, Fintype.card_fin, ← Real.exp_nat_mul, mul_neg_one]
  have hnat := (additiveJointLaws hAS hw rho hrho).2.2 (fun _ => 0)
  have hdyad := additiveDyadicVectorAtoms hAS hw rho hrho (fun _ => 0)
  have hpred : (fun m => LambertDigits.Poisson.Hits.countAtShift (H w) rho m =
      (fun _ : Fin F.card => 0)) = (fun m => ∀ f ∈ F, H w (m + f) = 0) :=
    funext (fun m => propext (hpattern m))
  rw [hpred, hprod] at hnat
  refine ⟨hnat, ?_⟩
  simpa only [hpattern, hprod] using hdyad

end LambertDigits.Additive

#print axioms LambertDigits.Additive.nonvaluePatternLaws
