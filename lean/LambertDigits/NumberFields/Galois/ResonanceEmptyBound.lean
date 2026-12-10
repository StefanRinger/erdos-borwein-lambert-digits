import LambertDigits.Arithmetic.Model.KernelBound

/-!
# The finite void limit at the actual support intensity

The intensity-one specialization fixes intensity one. Here the original
finite void kernel is applied at every fixed intensity ρ∈[0,1]. A single
continuity argument controls the exponential at (κ,α)=(ρ,1).
-/

noncomputable section
open LambertDigits.Arithmetic.Model
open scoped Topology BigOperators

namespace LambertDigits.NumberFields.Galois

theorem empty_lower_bound_at_support_intensity (hKern : kernelContractEmpty)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 4 < B ∧ ∃ e : ℝ, 0 < e ∧
      ∀ {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
        (I c mStar : ℕ) (m : S → Fin k → ℕ),
        Geometry F I c mStar m → 0 < J →
        ∀ η : ℝ, 0 < η → η ≤ Real.exp (-6) →
        (∀ s i a, F.referenceHitMass s i a ≤ η) →
        0 ≤ F.Kbar → F.b ≤ ρ + e → F.deltaVoid I c B ≤ e →
        4 * B * F.s2Star I mStar η / J ≤ e →
          Real.exp (-ρ) - ε ≤ F.empty := by
  let f : ℝ × ℝ → ℝ := fun x => Real.exp (-(x.1 + binaryEntropy x.2) / x.2)
  have hf : ContinuousAt f (ρ, 1) := by
    have hf1 : ContinuousAt (fun x : ℝ × ℝ => x.1) (ρ, 1) := continuous_fst.continuousAt
    have hf2 : ContinuousAt (fun x : ℝ × ℝ => x.2) (ρ, 1) := continuous_snd.continuousAt
    exact Real.continuous_exp.continuousAt.comp
      ((hf1.add (continuous_binary_entropy.continuousAt.comp hf2)).neg.div hf2 (by norm_num))
  obtain ⟨a, ha, hcont⟩ := Metric.continuousAt_iff.mp hf ε hε
  let q := min (a / 2) (1 / 4)
  have hq : 0 < q := lt_min (by positivity) (by norm_num)
  have hqa : q < a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hq4 : q ≤ 1 / 4 := min_le_right _ _
  let B := Real.exp (4 / q + 5)
  have hB : 4 < B := by
    have he := Real.add_one_le_exp (4 / q + 5)
    have hh : 0 < 4 / q := by positivity
    dsimp only [B]
    linarith
  have hlog : Real.log B = 4 / q + 5 := Real.log_exp _
  have hlogpos : 0 < Real.log B := Real.log_pos (by linarith)
  let e := q / 16
  have he : 0 < e := by dsimp only [e]; positivity
  refine ⟨B, hB, e, he, ?_⟩
  intro S inst J k F I c mStar m hgeo hJ η hη hsmall hmass hK hb hDelta hS
  have hη1 : η < 1 := hsmall.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hS0 := F.s2_star_nonneg I mStar hη hη1 hK
  have hDelta0 := F.deltaVoid_nonneg I c (by linarith : 0 ≤ B) hK
  have hcost0 : 0 ≤ 4 * B * F.s2Star I mStar η / J := by positivity
  have hkap0 : 0 ≤ F.kappaVoid I c mStar η B := by
    unfold ReadField.kappaVoid
    linarith [F.b_nonneg]
  have hkap : F.kappaVoid I c mStar η B ≤ ρ + 3 * e := by
    unfold ReadField.kappaVoid
    linarith
  have hkap2 : F.kappaVoid I c mStar η B ≤ 2 := by
    dsimp only [e] at hkap
    linarith
  have hfrac : F.kappaVoid I c mStar η B / Real.log B ≤ q / 2 := by
    apply (div_le_iff₀ hlogpos).mpr
    rw [hlog]
    have hh : q / 2 * (4 / q + 5) = 2 + 5 * q / 2 := by field_simp; ring
    rw [hh]
    linarith
  have hdouble : 8 * B * F.s2Star I mStar η / J =
      2 * (4 * B * F.s2Star I mStar η / J) := by ring
  have hgap0 : 0 ≤ 1 - F.alphaVoid I c mStar η B := by
    unfold ReadField.alphaVoid
    rw [hdouble]
    linarith [div_nonneg hkap0 hlogpos.le]
  have hgap : 1 - F.alphaVoid I c mStar η B < q := by
    unfold ReadField.alphaVoid
    rw [hdouble]
    dsimp only [e] at hS
    linarith
  have halpha : 1 / 2 ≤ F.alphaVoid I c mStar η B := by linarith
  have halpha0 : 0 < F.alphaVoid I c mStar η B := by linarith
  have hdist : dist (ρ + 3 * e, F.alphaVoid I c mStar η B) (ρ, 1) < a := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    apply max_lt
    · have h3e : 0 ≤ 3 * e := by positivity
      rw [show ρ + 3 * e - ρ = 3 * e by ring, abs_of_nonneg h3e]
      dsimp only [e]
      linarith
    · rw [abs_sub_comm, abs_of_nonneg hgap0]
      exact hgap.trans hqa
  have hvalue := hcont hdist
  have hbase : f (ρ, 1) = Real.exp (-ρ) := by simp [f, binary_entropy_one]
  rw [hbase, Real.dist_eq] at hvalue
  have hnear : Real.exp (-ρ) - ε ≤ f (ρ + 3 * e, F.alphaVoid I c mStar η B) := by
    have hh := (abs_lt.mp hvalue).1
    linarith
  have hmono : f (ρ + 3 * e, F.alphaVoid I c mStar η B) ≤
      Real.exp (-(F.kappaVoid I c mStar η B +
        binaryEntropy (F.alphaVoid I c mStar η B)) / F.alphaVoid I c mStar η B) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by linarith) halpha0.le
  exact hnear.trans (hmono.trans (hKern F I c mStar m hgeo hJ η hη hsmall hmass B hB halpha))

end LambertDigits.NumberFields.Galois

#print axioms LambertDigits.NumberFields.Galois.empty_lower_bound_at_support_intensity
