import LambertDigits.Normality.Divergence.ZeroHeightMean

/-! # Actual residue data for the divergence class -/

noncomputable section
open Filter Finset LambertDigits.Resonance.ZeroBlocks
open scoped BigOperators Topology Classical
set_option backward.isDefEq.respectTransparency false

namespace LambertDigits.Normality.Divergence
namespace MStarDataDiv

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
def heightComponent {a : ℕ} (d : MStarDataDiv a) (w b : ℕ) : Option ↥d.S₀ → ℕ
  | none => LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (supportExponent w) b
  | some p => cappedValuation p (supportExponent w p) b

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem cappedRestExponent_le_components {a : ℕ} (d : MStarDataDiv a) (w b : ℕ) :
    d.cappedRestExponent w b ≤ ∑ i : Option ↥d.S₀, d.heightComponent w b i := by
  rw [Fintype.sum_option]
  simp only [heightComponent]
  have h := d.ordinary_cappedRestExponent_le w b
  calc
    _ ≤ LambertDigits.Digits.Foundation.Resonant.cappedSmallRepeatedWeight w (supportExponent w) b +
        ∑ p ∈ d.S₀, cappedValuation p (supportExponent w p) b := by
      unfold cappedRestExponent
      omega
    _ = _ := by
      congr 1
      exact (Finset.sum_coe_sort d.S₀
        (fun p : ℕ => cappedValuation p (supportExponent w p) b)).symm

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem mean_exp_heightComponent_le {a : ℕ} (d : MStarDataDiv a) {w : ℕ}
    (hS : ∀ p ∈ d.S₀, p ≤ w) {s : ℝ} (hs : 0 ≤ s)
    (hsmall : Real.exp s ≤ 3 / 2) (i : Option ↥d.S₀) :
    (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), Real.exp (s * d.heightComponent w b i)) ≤
        Real.exp 9 + 4 := by
  cases i with
  | none =>
    exact (mean_exp_cappedRepeatedWeight_le hs hsmall w).trans (by linarith)
  | some p =>
    have hp := d.S₀_prime p p.property
    have hpw : p.val ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hS p p.property, hp⟩
    exact (mean_exp_cappedValuation_le hp (supportExponent_pos w p)
      (supportModulus_pos w) (supportExponent_power_dvd hpw) hsmall).trans
        (by linarith [Real.exp_pos (9 : ℝ)])

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem exists_residueHeight_exponentialMoment {a c : ℕ} (d : MStarDataDiv a) (hc : 2 ≤ c) :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∀ w : ℕ,
      (∀ p ∈ d.S₀, p ≤ w) → ∀ j : ℕ,
      (1 / (supportModulus w : ℝ)) *
        (∑ b ∈ range (supportModulus w), Real.exp (θ * d.residueHeight c w (b + j))) ≤ C := by
  let M : ℝ := Fintype.card (Option ↥d.S₀)
  let k : ℝ := Real.log d.K / Real.log (c : ℝ)
  let A : ℝ := 1 + Real.log d.growthConstant / Real.log (c : ℝ)
  let s : ℝ := Real.log (3 / 2 : ℝ)
  let θ : ℝ := s / (k * M)
  have hM : 0 < M := by dsimp [M]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Option ↥d.S₀))
  have hk : 0 < k := div_pos
    (Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) d.two_le_K))
    (Real.log_pos (by exact_mod_cast (show 1 < c by omega)))
  have hs : 0 < s := Real.log_pos (by norm_num)
  have hθ : 0 < θ := div_pos hs (mul_pos hk hM)
  have hscale : θ * k * M = s := by dsimp [θ]; field_simp
  have hsmall : Real.exp s ≤ 3 / 2 := (Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)).le
  let C := Real.exp (θ * A) * M * (Real.exp 9 + 4)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨θ, C, hθ, hC, ?_⟩
  intro w hS j
  have hpoint (b : ℕ) : Real.exp (θ * d.residueHeight c w b) ≤
      Real.exp (θ * A) *
        ∑ i : Option ↥d.S₀, Real.exp (s * d.heightComponent w b i) := by
    have hrest : (d.cappedRestExponent w b : ℝ) ≤
        ∑ i : Option ↥d.S₀, (d.heightComponent w b i : ℝ) := by
      exact_mod_cast d.cappedRestExponent_le_components w b
    have hh : (d.residueHeight c w b : ℝ) ≤
        A + k * ∑ i : Option ↥d.S₀, (d.heightComponent w b i : ℝ) :=
      (d.residueHeight_le_log_bound hc w b).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrest hk.le))
    have he : Real.exp ((θ * k) * ∑ i : Option ↥d.S₀, (d.heightComponent w b i : ℝ)) ≤
        ∑ i : Option ↥d.S₀, Real.exp (s * d.heightComponent w b i) := by
      have hex := exp_sum_le_sum_exp_card
        (fun i : Option ↥d.S₀ => (d.heightComponent w b i : ℝ)) (mul_nonneg hθ.le hk.le)
      change Real.exp ((θ * k) * ∑ i : Option ↥d.S₀, (d.heightComponent w b i : ℝ)) ≤
        ∑ i : Option ↥d.S₀, Real.exp ((θ * k) * M * d.heightComponent w b i) at hex
      simpa only [hscale] using hex
    calc
      _ ≤ Real.exp (θ * (A + k * ∑ i : Option ↥d.S₀, (d.heightComponent w b i : ℝ))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hθ.le)
      _ = Real.exp (θ * A) *
          Real.exp ((θ * k) * ∑ i : Option ↥d.S₀, (d.heightComponent w b i : ℝ)) := by
        rw [show θ * (A + k * ∑ i : Option ↥d.S₀, (d.heightComponent w b i : ℝ)) =
          θ * A + (θ * k) * ∑ i : Option ↥d.S₀, (d.heightComponent w b i : ℝ) by ring,
          Real.exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
  have hmean : (1 / (supportModulus w : ℝ)) *
      (∑ b ∈ range (supportModulus w), Real.exp (θ * d.residueHeight c w b)) ≤ C := by
    calc
      _ ≤ (1 / (supportModulus w : ℝ)) *
          (∑ b ∈ range (supportModulus w), Real.exp (θ * A) *
            ∑ i : Option ↥d.S₀, Real.exp (s * d.heightComponent w b i)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum (fun b hb => hpoint b)) (by positivity)
      _ = Real.exp (θ * A) * ((1 / (supportModulus w : ℝ)) *
          ∑ b ∈ range (supportModulus w),
            ∑ i : Option ↥d.S₀, Real.exp (s * d.heightComponent w b i)) := by
        rw [← mul_sum]
        ring
      _ = Real.exp (θ * A) *
          ∑ i : Option ↥d.S₀, (1 / (supportModulus w : ℝ)) *
            ∑ b ∈ range (supportModulus w), Real.exp (s * d.heightComponent w b i) := by
        rw [sum_comm, mul_sum]
      _ ≤ Real.exp (θ * A) * ∑ _i : Option ↥d.S₀, (Real.exp 9 + 4) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum (fun i hi => d.mean_exp_heightComponent_le hS hs.le hsmall i))
          (Real.exp_pos _).le
      _ = C := by simp only [sum_const, card_univ, nsmul_eq_mul]; dsimp [C, M]; ring
  have hperiod (b : ℕ) :
      Real.exp (θ * d.residueHeight c w (b + supportModulus w)) =
        Real.exp (θ * d.residueHeight c w b) := by
    rw [d.residueHeight_eq_of_modEq hS
      (by simp [Nat.ModEq] : Nat.ModEq (supportModulus w) (b + supportModulus w) b) c]
  rw [LambertDigits.Digits.Foundation.Resonant.sum_periodic_block (supportModulus w)
    (fun b => Real.exp (θ * d.residueHeight c w b)) hperiod j]
  exact hmean

/-- Paper: app:zero-blocks (Appendix F.4). Copied local residue argument for the divergence data.
-/
theorem exists_residueHeight_maximal_bound {a c : ℕ} (d : MStarDataDiv a) (hc : 2 ≤ c) :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∀ w : ℕ,
      (∀ p ∈ d.S₀, p ≤ w) → ∀ J : Finset ℕ, ∀ H : ℝ,
      (1 / (supportModulus w : ℝ)) *
        (((range (supportModulus w)).filter
          (fun b => ∃ j ∈ J, H < (d.residueHeight c w (b + j) : ℝ))).card : ℝ) ≤
        (J.card : ℝ) * C * Real.exp (-θ * H) := by
  obtain ⟨θ, C, hθ, hC, hmoment⟩ := d.exists_residueHeight_exponentialMoment hc
  refine ⟨θ, C, hθ, hC, ?_⟩
  intro w hS J H
  have hsingle (j : ℕ) : (1 / (supportModulus w : ℝ)) *
      (((range (supportModulus w)).filter
        (fun b => H < (d.residueHeight c w (b + j) : ℝ))).card : ℝ) ≤
        C * Real.exp (-θ * H) := by
    let f := fun b : ℕ => Real.exp (θ * d.residueHeight c w (b + j))
    have hm := LambertDigits.Digits.Foundation.Resonant.residue_bad_mass_le_mean
      (supportModulus_pos w) f (fun b hb => (Real.exp_pos _).le)
      (Real.exp_pos (θ * H)) (hmoment w hS j)
    have heq : (range (supportModulus w)).filter
        (fun b => H < (d.residueHeight c w (b + j) : ℝ)) =
        (range (supportModulus w)).filter (fun b => Real.exp (θ * H) < f b) := by
      apply filter_congr
      intro b hb
      dsimp [f]
      rw [Real.exp_lt_exp]
      constructor
      · intro h
        exact mul_lt_mul_of_pos_left h hθ
      · intro h
        exact (mul_lt_mul_iff_of_pos_left hθ).mp h
    rw [heq]
    calc
      _ ≤ C / Real.exp (θ * H) := by
        convert hm using 1 <;> congr
      _ = _ := by rw [neg_mul, Real.exp_neg]; ring
  have hu := LambertDigits.Digits.Foundation.Resonant.height_union_card_le (range (supportModulus w)) J
    (fun b j => H < (d.residueHeight c w (b + j) : ℝ))
  have hur : (((range (supportModulus w)).filter
      (fun b => ∃ j ∈ J, H < (d.residueHeight c w (b + j) : ℝ))).card : ℝ) ≤
      ∑ j ∈ J, (((range (supportModulus w)).filter
        (fun b => H < (d.residueHeight c w (b + j) : ℝ))).card : ℝ) := by exact_mod_cast hu
  calc
    _ ≤ (1 / (supportModulus w : ℝ)) *
        ∑ j ∈ J, (((range (supportModulus w)).filter
          (fun b => H < (d.residueHeight c w (b + j) : ℝ))).card : ℝ) :=
      mul_le_mul_of_nonneg_left hur (by positivity)
    _ = ∑ j ∈ J, (1 / (supportModulus w : ℝ)) *
        (((range (supportModulus w)).filter
          (fun b => H < (d.residueHeight c w (b + j) : ℝ))).card : ℝ) := by rw [mul_sum]
    _ ≤ ∑ _j ∈ J, C * Real.exp (-θ * H) := sum_le_sum (fun j hj => hsingle j)
    _ = _ := by simp; ring

#check @heightComponent
#print axioms heightComponent
#check @cappedRestExponent_le_components
#print axioms cappedRestExponent_le_components
#check @mean_exp_heightComponent_le
#print axioms mean_exp_heightComponent_le
#check @exists_residueHeight_exponentialMoment
#print axioms exists_residueHeight_exponentialMoment
#check @exists_residueHeight_maximal_bound
#print axioms exists_residueHeight_maximal_bound

end MStarDataDiv
end LambertDigits.Normality.Divergence
