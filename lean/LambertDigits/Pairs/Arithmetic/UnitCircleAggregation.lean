import LambertDigits.Pairs.Arithmetic.UnitCircleWindow
import LambertDigits.NumberFields.Galois.UnitDensities
import LambertDigits.Pairs.Arithmetic.UnitResidueWindows

/-! # The finite U-residue prediction is exactly the pure circle window

For J≤rR, replacing U by U modulo (c^r)^R changes no Fourier phase
in the window. The actual class densities are inserted through the
established density aggregation; no independent product of classes
is postulated.
-/
noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.NumberFields.Galois.UnitCircle
open LambertDigits.Binary
variable {c t : ℕ} (d : PartiallyActiveData c t)

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem markDensity_phaseIndex (r : ℕ) (u v : ℤ) :
    d.markDensity r u (d.phaseIndex v) = d.markDensity r u v := by
  unfold PartiallyActiveData.markDensity
  rw [d.phaseIndex_cast, Int.emod_emod]

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
def residueFin (G : ℕ) (hG : 0 < G) (u : ℤ) : Fin G :=
  ⟨(u % G).toNat, by
    have h₀ := Int.emod_nonneg u (by exact_mod_cast hG.ne' : (G : ℤ) ≠ 0)
    have h₁ := Int.emod_lt_of_pos u (by exact_mod_cast hG : (0 : ℤ) < G)
    omega⟩

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem residueFin_cast (G : ℕ) (hG : 0 < G) (u : ℤ) :
    ((residueFin G hG u).val : ℤ) = u % G :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hG.ne'))

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem sum_residue_filter (G : ℕ) (hG : 0 < G) (F : ℤ → ℂ) (hF : F 0 = 0) (u : ℤ) :
    (∑ γ : Fin G, if u ≠ 0 ∧ u % G = (γ.val : ℤ) then F u else 0) = F u := by
  by_cases hu : u = 0
  · simp [hu, hF]
  · let γ₀ := residueFin G hG u
    rw [sum_eq_single γ₀]
    · simp only [hu, ne_eq, not_false_eq_true, true_and, residueFin_cast, ite_true, γ₀]
    · intro γ hγ hne
      have hn : u % G ≠ (γ.val : ℤ) := by
        intro he
        apply hne
        apply Fin.ext
        exact_mod_cast he.symm.trans (residueFin_cast G hG u).symm
      simp [hn]
    · simp

include d in
/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem windowPhase_eq_unit (r R : ℕ) (h : ℤ) (j u : ℤ) (hj : j ≤ (r * R : ℕ))
    (γ : Fin ((c ^ r) ^ R)) (hγ : u % ((c ^ r) ^ R : ℕ) = (γ.val : ℤ)) :
    LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((u : ℝ) * (c : ℝ) ^ (-j))) =
      LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((γ.val : ℝ) * (c : ℝ) ^ (-j))) := by
  have hh := phaseChar_integer_weight_mod (by have := d.two_le_c; omega : 0 < c)
    (r * R) (-j) h u (by omega)
  rw [pow_mul, hγ] at hh
  simpa only [Int.cast_natCast, mul_comm ((c : ℝ) ^ (-j))] using hh

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem column_aggregate (r R ψ : ℕ) (hr : 0 < r) (h : ℤ) (j : ℤ)
    (hj : j ≤ (r * R : ℕ)) :
    (∑ γ : Fin ((c ^ r) ^ R), (windowRate d r R ψ j γ : ℂ) *
      (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((γ.val : ℝ) * (c : ℝ) ^ (-j))) - 1)) =
      ∑' u : ℤ, (rate d r ψ (j,u) : ℂ) *
        (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * jump c (j,u)) - 1) := by
  let F : ℤ → ℂ := fun u => (rate d r ψ (j,u) : ℂ) *
    (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * jump c (j,u)) - 1)
  let P : Fin ((c ^ r) ^ R) → ℤ → Prop := fun γ u =>
    u ≠ 0 ∧ u % ((c ^ r) ^ R : ℕ) = (γ.val : ℤ)
  have hF : Summable F :=
    (poissonCircleFourierTerm_summable (rate d r ψ) (jump c) (budget_summable d hr ψ) h).prod_factor j
  have hz : F 0 = 0 := by simp [F, jump, LambertDigits.Digits.Laws.phaseChar_zero]
  have hs (γ : Fin ((c ^ r) ^ R)) : Summable (fun u => if P γ u then F u else 0) := by
    apply hF.norm.of_norm_bounded
    intro u
    split_ifs
    · rfl
    · simp
  have hc (γ : Fin ((c ^ r) ^ R)) :
      (windowRate d r R ψ j γ : ℂ) *
        (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * ((γ.val : ℝ) * (c : ℝ) ^ (-j))) - 1) =
        ∑' u : ℤ, if P γ u then F u else 0 := by
    unfold windowRate
    rw [d.classDensity_aggregate_marks r R γ.val _ (d.phaseIndex_lt _),
      Complex.ofReal_mul, Complex.ofReal_tsum, ← tsum_mul_left, ← tsum_mul_right]
    apply tsum_congr
    intro u
    by_cases hu : P γ u
    · have huc : u ≠ 0 ∧ u % ((c ^ r) ^ R : ℕ) = (γ.val : ℤ) := hu
      simp only [P, ne_eq, huc.1, huc.2, not_false_eq_true, true_and, and_true, ite_true]
      rw [markDensity_phaseIndex]
      dsimp only [F, jump]
      rw [← Complex.ofReal_mul, ← rate_coe d r ψ (j,u),
        windowPhase_eq_unit d r R h j u hj γ huc.2]
    · have huc : ¬(u ≠ 0 ∧ u % ((c ^ r) ^ R : ℕ) = (γ.val : ℤ)) := hu
      simp only [huc, ite_false, Complex.ofReal_zero, mul_zero, zero_mul, P]
  simp_rw [hc]
  rw [← Summable.tsum_finsetSum (fun γ (_ : γ ∈ (univ : Finset (Fin ((c ^ r) ^ R)))) => hs γ)]
  apply tsum_congr
  intro u
  exact sum_residue_filter ((c ^ r) ^ R) (PartiallyActiveUField.modulus_pos d r R) F hz u

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem windowExponent_eq_full (r R ψ : ℕ) (hr : 0 < r) (h : ℤ) (J : ℕ)
    (hJR : J ≤ r * R) :
    windowExponent d r R ψ h J = fullWindowExponent d r ψ h J := by
  unfold windowExponent fullWindowExponent
  apply sum_congr rfl
  intro j hj
  exact column_aggregate d r R ψ hr h j
    ((mem_Ioc.mp hj).2.trans (by exact_mod_cast hJR))

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem windowExp_eq_full (r R ψ : ℕ) (hr : 0 < r) (h : ℤ) (J : ℕ)
    (hJR : J ≤ r * R) :
    windowExp d r R ψ h J = Complex.exp (fullWindowExponent d r ψ h J) := by
  rw [windowExp, windowExponent_eq_full d r R ψ hr h J hJR]

/-- Paper: cor:res-natural-conditional (Corollary 3.10).
-/
theorem windowExp_tendsto {r : ℕ} (hr : 0 < r) (ψ : ℕ) (h : ℤ)
    (R J : ℕ → ℕ) (hJ : Tendsto J atTop atTop)
    (hJR : ∀ᶠ n : ℕ in atTop, J n ≤ r * R n) :
    Tendsto (fun n : ℕ => windowExp d r (R n) ψ h (J n)) atTop
      (𝓝 (LambertDigits.Digits.Laws.circleFourier (d.circleMeasure r ψ) h)) := by
  apply ((fullWindowExp_tendsto d hr ψ h).comp hJ).congr'
  exact hJR.mono (fun n hn => (windowExp_eq_full d r (R n) ψ hr h (J n) hn).symm)

#print axioms column_aggregate
#print axioms windowExp_tendsto
end LambertDigits.NumberFields.Galois.UnitCircle
