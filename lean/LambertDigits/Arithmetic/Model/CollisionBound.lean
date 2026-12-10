import LambertDigits.Arithmetic.Model.KernelRates
import LambertDigits.Arithmetic.Model.IntensityLowerValue

/-!
# The limiting conclusion from the unchanged collision contract S-K

Target intensity is constant one, L=1 and A=3. This module establishes
no core theorem; S-K remains a visible theorem parameter. Normalization
separates the average hit value b from the two arithmetic errors
already controlled.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators

namespace LambertDigits.Arithmetic.Model

theorem ReadField.f_target_one_div {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) :
    F.fTarget (fun _ _ => 1) / J = F.b := by
  simp only [ReadField.fTarget, ReadField.b, one_mul]

theorem ReadField.q_target_one {S : Type} [Fintype S] {J k : ℕ}
    (F : ReadField S J k) : F.qTarget (fun _ _ => 1) = J := by
  simp only [ReadField.qTarget, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [← sum_mul, F.π_sum, one_mul]

/-- A finite normalized consequence of S-K with upper incidence ratio
    two. The square root contains exactly the fixed choice A=3. -/
theorem collision_norm_lower_bound (hKern : kernelContractCollision)
    {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
    (I c mStar : ℕ) (m : S → Fin k → ℕ)
    (hgeo : Geometry F I c mStar m) (hJ : 0 < J)
    (eta : ℝ) (heta : 0 < eta) (hsmall : eta ≤ Real.exp (-6))
    (hmass : ∀ s i a, F.referenceHitMass s i a ≤ eta)
    (sigma chi : ℝ) (hchi : 0 ≤ chi)
    (hI : (I : ℝ) / J ≤ 2)
    (hS : F.s2Star I mStar eta / J ≤ sigma)
    (hK : (c : ℝ) * F.Kbar / J ≤ chi) :
    2 * F.b - 1 - sigma - 2 * chi - 4 * Real.sqrt (6 * chi) ≤ F.Ptwo / J := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hII : (I : ℝ) ≤ 2 * J := (div_le_iff₀ hJr).mp hI
  have hKK : (c : ℝ) * F.Kbar ≤ chi * J := (div_le_iff₀ hJr).mp hK
  have hnum : (c : ℝ) * 3 * I * F.Kbar ≤ (6 * chi) * (J : ℝ) ^ 2 := by
    have h := mul_le_mul hKK hII (Nat.cast_nonneg I)
      (by positivity : 0 ≤ chi * (J : ℝ))
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hnum
  rw [Real.sqrt_mul (by positivity : 0 ≤ 6 * chi),
    Real.sqrt_sq (Nat.cast_nonneg J)] at hsqrt
  have hsqrt' : Real.sqrt ((c : ℝ) * 3 * I * F.Kbar) / J ≤ Real.sqrt (6 * chi) :=
    (div_le_iff₀ hJr).mpr hsqrt
  have hraw := hKern F I c mStar m hgeo hJ eta heta hsmall hmass
    1 (fun _ _ => 1) (fun _ _ => by norm_num) 3 (by norm_num)
  have hnorm := div_le_div_of_nonneg_right hraw hJr.le
  have heq :
      (2 * F.fTarget (fun _ _ => 1) - F.qTarget (fun _ _ => 1) -
        F.s2Star I mStar eta -
        2 * (c * F.Kbar + 2 * Real.sqrt (c * 3 * I * F.Kbar))) / J =
      2 * F.b - 1 - F.s2Star I mStar eta / J -
        2 * ((c : ℝ) * F.Kbar / J) -
        4 * (Real.sqrt ((c : ℝ) * 3 * I * F.Kbar) / J) := by
    rw [F.q_target_one, ← F.f_target_one_div]
    field_simp [hJr.ne']
    <;> ring
  rw [heq] at hnorm
  linarith

/-- An explicit epsilon-delta criterion for S-K. The choice
    δ=min(ε/10, ε²/384) controls all linear and square root errors. -/
theorem collision_lower_bound_at_small_errors (hKern : kernelContractCollision)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ {S : Type} [Fintype S] {J k : ℕ} (F : ReadField S J k)
        (I c mStar : ℕ) (m : S → Fin k → ℕ),
        Geometry F I c mStar m → 0 < J →
        ∀ eta : ℝ, 0 < eta → eta ≤ Real.exp (-6) →
        (∀ s i a, F.referenceHitMass s i a ≤ eta) →
        (I : ℝ) / J ≤ 2 → 1 - delta ≤ F.b →
        F.s2Star I mStar eta / J ≤ delta →
        (c : ℝ) * F.Kbar / J ≤ delta →
          1 - ε ≤ F.Ptwo / J := by
  let delta : ℝ := min (ε / 10) (ε ^ 2 / 384)
  have hd : 0 < delta := lt_min (by positivity) (by positivity)
  have hlin : 5 * delta ≤ ε / 2 := by
    have h := min_le_left (ε / 10) (ε ^ 2 / 384)
    dsimp [delta]
    linarith
  have hsq : 6 * delta ≤ (ε / 8) ^ 2 := by
    have h := min_le_right (ε / 10) (ε ^ 2 / 384)
    dsimp [delta]
    nlinarith
  have hroot : Real.sqrt (6 * delta) ≤ ε / 8 := by
    have hs := Real.sq_sqrt (by positivity : 0 ≤ 6 * delta)
    have hn := Real.sqrt_nonneg (6 * delta)
    nlinarith
  refine ⟨delta, hd, ?_⟩
  intro S inst J k F I c mStar m hgeo hJ eta heta hsmall hmass hI hb hS hK
  have h := collision_norm_lower_bound hKern F I c mStar m hgeo hJ eta heta
    hsmall hmass delta delta hd.le hI hS hK
  linarith

open PaperParameter PaperArray

/-- All arithmetic errors become small uniformly in the chosen coupling.
    Only the intensity lower bound, to be established separately, remains
    visible as a local premise here. Unlike the void conclusion, the
    collision conclusion requires this lower bound. -/
theorem model_collision_threshold_with_intensity
    (hKollision : kernelContractCollision)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hTeiler : divisorDensityLemmaA5)
    (η : ℝ) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ delta : ℝ, 0 < delta ∧ ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ gut : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        1 - delta ≤ (kernelField Y η gut K).b →
          1 - ε ≤ (kernelField Y η gut K).Ptwo / J Y η := by
  obtain ⟨C, hC, hTeiler⟩ := hTeiler
  obtain ⟨delta, hd, hlast⟩ :=
    collision_lower_bound_at_small_errors hKollision ε hε
  obtain ⟨Yd, hYd⟩ := dvd_q_threshold
  have hη1 : η ≤ 1 := by linarith
  have hratio := (tendsto_order.mp normalization_tendsto).2 2 (by norm_num)
  have hs2 := (normS2_tendsto C η).eventually (ge_mem_nhds hd)
  have hcK := (norm_codegree_budget_tendsto C η).eventually (ge_mem_nhds hd)
  have heta := eta0_tendsto.eventually (ge_mem_nhds (Real.exp_pos (-6)))
  have hready : ∀ᶠ Y : ℝ in atTop,
      ∀ gut : Fin (Q Y) → Prop,
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        1 - delta ≤ (kernelField Y η gut K).b →
          1 - ε ≤ (kernelField Y η gut K).Ptwo / J Y η := by
    filter_upwards [eventually_ge_atTop Yd, D_tendsto.eventually_ge_atTop 3,
      eventually_x0_lt_ell, hratio, hs2, hcK, heta,
      poisson_mean_tendsto.eventually_ge_atTop 2,
      nu_tendsto.eventually_ge_atTop 16, eventually_log_eta0_lower]
      with Y hdy hD hm hr hs hc he hμ hν hlog
    intro gut K hb
    have hdQ : ∀ d : ℕ, 0 < d → d ≤ D Y → d ∣ Q Y := by
      intro d hd hdD
      apply hYd Y hdy d hd
      have hself : D Y ≤ D Y ^ 2 := by nlinarith [D_pos Y]
      exact hdD.trans hself
    have hJ : 0 < J Y η := J_pos Y hη hη1 hm
    have hnorm := normalization_eq Y η hη hη1 hm
    have hI : (I Y η : ℝ) / J Y η ≤ 2 := by rw [hnorm]; exact hr.le
    have hrho : divisorDensity (D Y) ≤ C * rhoMajorant Y := hTeiler (D Y) hD
    have hK := kernel_field_norm_budget hBudget hProjektion hC.le hη hηhalf hdQ hm hr.le
      hrho gut K
    have hcKbound := kernel_field_norm_codegree_budget hC.le hη gut K hK
    have hgeo := kernel_field_geometry Y η hηhalf hdQ gut K
    have hμpos : 0 < poissonMean Y := by linarith
    have heta0 : 0 < eta0 Y := eta0_pos hμpos
    have hden : 0 < Real.log (1 / eta0 Y) := by linarith
    have hm1 : 0 ≤ m1 Y := Real.rpow_nonneg (by linarith) _
    have hfloor : (mStar Y : ℝ) ≤ m1 Y := Nat.floor_le hm1
    have hS : (kernelField Y η gut K).s2Star (I Y η) (mStar Y) (eta0 Y) / J Y η ≤
        normS2 C η Y :=
      S2_norm_le (kernelField Y η gut K) (I Y η) (mStar Y)
        (normBudget_nonneg hC.le hη Y) hK hfloor hm1 hI hden
    exact hlast (kernelField Y η gut K) (I Y η) (codegree Y) (mStar Y)
      (arrayMultiplicity Y η gut) hgeo hJ (eta0 Y) heta0 he
      (kernel_field_atom hBudget hProjektion Y η gut K hμ)
      hI hb (hS.trans hs) (hcKbound.trans hc)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hready
  refine ⟨delta, hd, max 1 Y₀, le_max_left _ _, ?_⟩
  intro Y hY
  exact hY₀ Y ((le_max_right _ _).trans hY)

/-- The closed model collision lower bound for the full dyadic dilation
    family. Apart from S-K, S-B, S-P and the corresponding statement, no arithmetic error or intensity
    input remains in the theorem statement. The coupling itself remains
    visible; its existence comes from Lemma.
-/
theorem model_collision_threshold (hKollision : kernelContractCollision)
    (hBudget : kernelContractBudget) (hProjektion : kernelContractProjection)
    (hTeiler : divisorDensityLemmaA5) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ K : ∀ s : Fin (Q Y), ModelCoupling Y s,
        1 - ε ≤ (kernelField Y (1 / 2) (goodClass Y) K).Ptwo / J Y (1 / 2) := by
  obtain ⟨delta, hd, Yk, hYk, hk⟩ :=
    model_collision_threshold_with_intensity hKollision hBudget hProjektion hTeiler
      (1 / 2) (by norm_num) le_rfl ε hε
  obtain ⟨Yb, hYb, hb⟩ := PaperArray.model_intensity_lower_value_threshold delta hd
  refine ⟨max Yk Yb, hYk.trans (le_max_left _ _), ?_⟩
  intro Y hY K
  exact hk Y ((le_max_left _ _).trans hY) (goodClass Y) K
    (hb Y ((le_max_right _ _).trans hY) K)

#print axioms collision_norm_lower_bound
#print axioms collision_lower_bound_at_small_errors
#print axioms model_collision_threshold_with_intensity
#print axioms model_collision_threshold

end LambertDigits.Arithmetic.Model
