import LambertDigits.Additive.PhaseNonvalueCounts
import LambertDigits.Additive.PhaseConstants

/-! # Exact phase summation and the natural nonvalue lower bound -/
noncomputable section
open Filter Finset Real LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators Topology
set_option backward.isDefEq.respectTransparency false
namespace LambertDigits.Additive

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), a finite
arithmetic set is partitioned exactly by its genuine target residues. -/
theorem phasePartitionCount (s : Finset ℕ) (p : ℕ → Prop) {g : ℕ} (hg : 0 < g) :
    (∑ b : Fin g, ((s.filter (fun m => m%g=b.val ∧ p m)).card : ℝ)) =
      ((s.filter p).card : ℝ) := by
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  by_cases hp : p m
  · simp only [hp,and_true,ite_true]
    rw [Fin.sum_univ_eq_sum_range (fun b => if m%g=b then (1 : ℝ) else 0)]
    simp [eq_comm,Nat.mod_lt m hg]
  · simp [hp]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the phase
dyadic nonvalue counts sum to the unrestricted arithmetic count. -/
theorem phaseDyadicVoidCountSum (w : ℕ → ℕ) {g : ℕ} (hg : 0 < g) (Y : ℝ) :
    (∑ b : Fin g, (phaseDyadicVoidCount w g b Y : ℝ)) = (Vdyadic w Y : ℝ) := by
  unfold phaseDyadicVoidCount LambertDigits.Additive.Model.Vdyadic dyadicCount
  convert phasePartitionCount (Ioc ⌊Y⌋₊ ⌊2*Y⌋₊) (fun m => H w m=0) hg using 1
  · apply sum_congr rfl
    intro b hb
    apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
    ext m
    simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the phase
prefix nonvalue counts sum to the unrestricted arithmetic count. -/
theorem phasePrefixVoidCountSum (w : ℕ → ℕ) {g : ℕ} (hg : 0 < g) (X : ℝ) :
    (∑ b : Fin g, (phasePrefixVoidCount w g b X : ℝ)) = (V w X : ℝ) := by
  unfold phasePrefixVoidCount LambertDigits.Additive.Model.V prefixCount
  convert phasePartitionCount (Icc 1 ⌊X⌋₊) (fun m => H w m=0) hg using 1
  · apply sum_congr rfl
    intro b hb
    apply congrArg (fun s : Finset ℕ => (s.card : ℝ))
    ext m
    simp

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), exact
summation of the normalized phase bounds on every real dyadic scale. -/
theorem phaseVoidDyadicLowerFromPhases (w : ℕ → ℕ) {g : ℕ} (hg : 0 < g)
    (hphase : ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop, ∀ b : Fin g,
      Real.exp (-(g : ℝ)*shiftResidueDensity w g b)-ε ≤
        (g : ℝ)/Y*(phaseDyadicVoidCount w g b Y : ℝ)) :
    dyadicLowerBound w (phaseVoidConstant w g) := by
  intro ε hε
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.1
    ((hphase ε hε).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max 1 Y₀,le_max_left _ _,fun Y hY => ?_⟩
  have h := hY₀ Y ((le_max_right _ _).trans hY)
  have hYpos : 0 < Y := by linarith [h.2]
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hs := sum_le_sum (fun b (_ : b ∈ (univ : Finset (Fin g))) => h.1 b)
  rw [sum_sub_distrib,←mul_sum,phaseDyadicVoidCountSum w hg Y] at hs
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have he : (∑ b : Fin g, Real.exp (-(g : ℝ)*shiftResidueDensity w g b)) =
      (g : ℝ)*phaseVoidConstant w g := by
    unfold phaseVoidConstant
    field_simp
  rw [he] at hs
  have hmul := mul_le_mul_of_nonneg_right hs hYpos.le
  have he2 : ((g : ℝ)/Y*(Vdyadic w Y : ℝ))*Y =
      (g : ℝ)*(Vdyadic w Y : ℝ) := by field_simp
  rw [he2] at hmul
  have hfactor : (g : ℝ)*((phaseVoidConstant w g-ε)*Y) ≤
      (g : ℝ)*(Vdyadic w Y : ℝ) := by nlinarith
  exact (mul_le_mul_iff_right₀ hgR).mp hfactor

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(i)), the actual
summed dyadic bound gives the corresponding lower natural density. -/
theorem voidPrefixLowerOfDyadic (w : ℕ → ℕ) (d : ℝ)
    (hlocal : dyadicLowerBound w d) : globalLowerBound w d := by
  apply global_lower_of_dyadic_increment (fun X => (V w X : ℝ)) d
    (fun X => Nat.cast_nonneg _)
  intro ε hε
  obtain ⟨Y₀,hY₀,h⟩ := hlocal ε hε
  refine ⟨Y₀,hY₀,fun Y hY => ?_⟩
  have hp : (V w Y : ℝ)+(Vdyadic w Y : ℝ)=(V w (2*Y) : ℝ) := by
    exact_mod_cast prefixCount_add_dyadicCount (fun m => H w m=0) Y
      (show 0 ≤ Y by linarith)
  have hh := h Y hY
  linarith

end LambertDigits.Additive
#print axioms LambertDigits.Additive.phaseVoidDyadicLowerFromPhases
#print axioms LambertDigits.Additive.voidPrefixLowerOfDyadic
