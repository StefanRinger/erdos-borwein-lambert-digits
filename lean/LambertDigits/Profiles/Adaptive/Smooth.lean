import LambertDigits.Profiles.Adaptive.LocalClass
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Filter.AtTopBot.Floor

/-! # Floors of smooth profiles on arbitrary positive root windows -/
noncomputable section
open Real Filter Set
open scoped Classical Topology
namespace LambertDigits.Profiles.Adaptive

/-- Paper: lem:floors (Lemma 8.2), the directed derivative comparison. -/
structure SmoothProfile (φ : ℝ → ℝ) (N : ℕ) (c G : ℝ) : Prop where
  widthPos : 0 < c
  gammaGeOne : 1 ≤ G
  differentiable : ∀ x : ℝ, (N : ℝ) ≤ x → DifferentiableAt ℝ φ x
  derivativePos : ∀ x : ℝ, (N : ℝ) ≤ x → 0 < deriv φ x
  comparison : ∀ x x' : ℝ, (N : ℝ) ≤ x → (N : ℝ) ≤ x' →
    |x - x'| ≤ c * sqrt x → deriv φ x' ≤ G * deriv φ x

/-- Only sufficiently large integer arguments must realize the smooth floor. -/
def IntegerRealization (φ : ℝ → ℝ) (ψ : ℕ → ℤ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ψ k = ⌊φ (k : ℝ)⌋

/-- The integer spread in Theorem.
-/
def SpreadDiverges (s : ℕ → ℝ) : Prop :=
  Tendsto (fun v : ℕ => s v * sqrt (v : ℝ)) atTop atTop

/-- Paper: lem:floors (Lemma 8.2), monotonicity on the full real tail. -/
theorem SmoothProfile.monotoneOn {φ : ℝ → ℝ} {N : ℕ} {c G : ℝ}
    (hφ : SmoothProfile φ N c G) : MonotoneOn φ (Ici (N : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (N : ℝ))
  · intro x hx
    exact (hφ.differentiable x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hφ.differentiable x (interior_subset hx)).differentiableWithinAt
  · intro x hx
    exact (hφ.derivativePos x (interior_subset hx)).le

/-- Paper: lem:floors (Lemma 8.2).
The real two-sided variation estimate on the exact natural K window. -/
theorem smoothWindowVariationBounds {φ : ℝ → ℝ} {N : ℕ} {c G : ℝ}
    (hφ : SmoothProfile φ N c G) {v a b : ℕ} (hNv : N ≤ v)
    (hva : v ≤ a) (hab : a < b)
    (hb : (b : ℝ) ≤ (v : ℝ)+c * sqrt (v : ℝ)) :
    deriv φ (v : ℝ)/G*((b : ℝ)-(a : ℝ)) ≤ φ (b : ℝ)-φ (a : ℝ) ∧
      φ (b : ℝ)-φ (a : ℝ) ≤ G*deriv φ (v : ℝ)*((b : ℝ)-(a : ℝ)) := by
  have hNvR : (N : ℝ) ≤ v := by exact_mod_cast hNv
  have hvaR : (v : ℝ) ≤ a := by exact_mod_cast hva
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hG : 0 < G := lt_of_lt_of_le zero_lt_one hφ.gammaGeOne
  have hcont : ContinuousOn φ (Icc (a : ℝ) (b : ℝ)) := by
    intro x hx
    exact (hφ.differentiable x (hNvR.trans (hvaR.trans hx.1))).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (Ioo (a : ℝ) (b : ℝ)) := by
    intro x hx
    exact (hφ.differentiable x (hNvR.trans (hvaR.trans hx.1.le))).differentiableWithinAt
  obtain ⟨ξ,hξ,hMVT⟩ := exists_deriv_eq_slope φ habR hcont hdiff
  have hvξ : (v : ℝ) ≤ ξ := hvaR.trans hξ.1.le
  have hNξ : (N : ℝ) ≤ ξ := hNvR.trans hvξ
  have hdist : |(v : ℝ)-ξ| ≤ c * sqrt (v : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hvξ)]
    linarith [hξ.2]
  have hdist' : |ξ-(v : ℝ)| ≤ c * sqrt ξ := by
    rw [abs_sub_comm]
    exact hdist.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvξ) hφ.widthPos.le)
  have hupper := hφ.comparison (v : ℝ) ξ hNvR hNξ hdist
  have hlower : deriv φ (v : ℝ)/G ≤ deriv φ ξ := by
    apply (div_le_iff₀ hG).mpr
    simpa only [mul_comm] using hφ.comparison ξ (v : ℝ) hNξ hNvR hdist'
  have hlen : 0 < (b : ℝ)-(a : ℝ) := sub_pos.mpr habR
  have heq : deriv φ ξ*((b : ℝ)-(a : ℝ)) = φ (b : ℝ)-φ (a : ℝ) :=
    (eq_div_iff hlen.ne').mp hMVT
  constructor
  · calc
      _ ≤ deriv φ ξ*((b : ℝ)-(a : ℝ)) := mul_le_mul_of_nonneg_right hlower hlen.le
      _ = _ := heq
  · rw [← heq]
    exact mul_le_mul_of_nonneg_right hupper hlen.le

/-- Paper: lem:floors (Lemma 8.2).
Smooth floors, with arbitrary finitely many initial integer values, satisfy
the unmodified K:slope class with precisely Gamma=G. -/
theorem smoothFloorProfile {φ : ℝ → ℝ} {ψ : ℕ → ℤ} {N : ℕ} {c G : ℝ}
    (hφ : SmoothProfile φ N c G) (hψ : IntegerRealization φ ψ) :
    ∃ Nψ : ℕ, N ≤ Nψ ∧
      ProfileClass ψ Nψ c G (fun v : ℕ => deriv φ (v : ℝ)) := by
  obtain ⟨N₀,hN₀⟩ := Filter.eventually_atTop.mp hψ
  let Nψ := max N N₀
  have hNψ : N ≤ Nψ := le_max_left N N₀
  have hfloor : ∀ n : ℕ, Nψ ≤ n → ψ n = ⌊φ (n : ℝ)⌋ := by
    intro n hn
    exact hN₀ n ((le_max_right N N₀).trans hn)
  have hmono : MonotoneOn ψ (Ici Nψ) := by
    intro a ha b hb hab
    rw [hfloor a ha, hfloor b hb]
    apply Int.floor_mono
    apply hφ.monotoneOn
    · change (N : ℝ) ≤ (a : ℝ)
      exact_mod_cast hNψ.trans ha
    · change (N : ℝ) ≤ (b : ℝ)
      exact_mod_cast hNψ.trans hb
    · exact_mod_cast hab
  refine ⟨Nψ,hNψ,⟨hφ.widthPos,hφ.gammaGeOne,Or.inl hmono,?_,?_⟩⟩
  · intro v hv
    exact (hφ.derivativePos (v : ℝ) (by exact_mod_cast hNψ.trans hv)).le
  · intro v hv a b hva hab hb
    have ha : Nψ ≤ a := hv.trans hva
    have hbN : Nψ ≤ b := ha.trans hab.le
    have hvar := smoothWindowVariationBounds hφ (hNψ.trans hv) hva hab hb
    have hψab : (ψ a : ℝ) ≤ ψ b := by exact_mod_cast hmono ha hbN hab.le
    unfold variation
    rw [abs_of_nonneg (sub_nonneg.mpr hψab), hfloor a ha, hfloor b hbN]
    have hfa := Int.floor_le (φ (a : ℝ))
    have hfb := Int.floor_le (φ (b : ℝ))
    have hfa' := Int.lt_floor_add_one (φ (a : ℝ))
    have hfb' := Int.lt_floor_add_one (φ (b : ℝ))
    constructor <;> linarith [hvar.1,hvar.2]

/-- Paper: lem:floors (Lemma 8.2), comparison with the preceding integer.
The window requirement is explicit, so every positive c is allowed. -/
theorem smoothSpreadFloorLe {φ : ℝ → ℝ} {N : ℕ} {c G : ℝ}
    (hφ : SmoothProfile φ N c G) {x : ℝ}
    (hNx : (N : ℝ) ≤ x) (hx0 : 0 ≤ x) (hwindow : 1 ≤ c * sqrt x) :
    deriv φ (⌊x⌋₊ : ℝ) * sqrt (⌊x⌋₊ : ℝ) ≤
      G * (deriv φ x * sqrt x) := by
  have hnN : N ≤ ⌊x⌋₊ := Nat.le_floor hNx
  have hNn : (N : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hnN
  have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hdiff : |x - (⌊x⌋₊ : ℝ)| ≤ c * sqrt x := by
    rw [abs_of_nonneg (sub_nonneg.mpr hnx)]
    have hone : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  have hderiv : deriv φ (⌊x⌋₊ : ℝ) ≤ G * deriv φ x :=
    hφ.comparison x (⌊x⌋₊ : ℝ) hNx hNn hdiff
  have hG : 0 ≤ G := le_trans zero_le_one hφ.gammaGeOne
  calc
    _ ≤ (G * deriv φ x) * sqrt x :=
      mul_le_mul hderiv (Real.sqrt_le_sqrt hnx) (Real.sqrt_nonneg _)
        (mul_nonneg hG (hφ.derivativePos x hNx).le)
    _ = _ := by ring

/-- Paper: lem:floors (Lemma 8.2), restriction of the real divergence criterion. -/
theorem smoothSpreadRealToNat {φ : ℝ → ℝ}
    (h : Tendsto (fun x : ℝ => deriv φ x * sqrt x) atTop atTop) :
    SpreadDiverges (fun n : ℕ => deriv φ (n : ℝ)) :=
  h.comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)

/-- Paper: lem:floors (Lemma 8.2), the criterion holds through all real arguments. -/
theorem smoothSpreadNatToReal {φ : ℝ → ℝ} {N : ℕ} {c G : ℝ}
    (hφ : SmoothProfile φ N c G)
    (h : SpreadDiverges (fun n : ℕ => deriv φ (n : ℝ))) :
    Tendsto (fun x : ℝ => deriv φ x * sqrt x) atTop atTop := by
  change Tendsto (fun n : ℕ => deriv φ (n : ℝ) * sqrt (n : ℝ)) atTop atTop at h
  have hfloor : Tendsto
      (fun x : ℝ => deriv φ (⌊x⌋₊ : ℝ) * sqrt (⌊x⌋₊ : ℝ)) atTop atTop :=
    h.comp (tendsto_nat_floor_atTop : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop)
  have hwin : ∀ᶠ x : ℝ in atTop, 1 ≤ c * sqrt x :=
    (Filter.Tendsto.const_mul_atTop hφ.widthPos Real.tendsto_sqrt_atTop).eventually_ge_atTop 1
  have hcomparison : ∀ᶠ x : ℝ in atTop,
      deriv φ (⌊x⌋₊ : ℝ) * sqrt (⌊x⌋₊ : ℝ) ≤ G * (deriv φ x * sqrt x) := by
    filter_upwards [eventually_ge_atTop (N : ℝ), eventually_ge_atTop (0 : ℝ), hwin]
      with x hNx hx0 hw
    exact smoothSpreadFloorLe hφ hNx hx0 hw
  have hscaled : Tendsto (fun x : ℝ => G * (deriv φ x * sqrt x)) atTop atTop :=
    tendsto_atTop_mono' atTop hcomparison hfloor
  exact hscaled.atTop_of_const_mul₀ (lt_of_lt_of_le zero_lt_one hφ.gammaGeOne)

/-- Paper: lem:floors (Lemma 8.2), exact equivalence of the natural and real spread criteria. -/
theorem smoothSpreadNatIffReal {φ : ℝ → ℝ} {N : ℕ} {c G : ℝ}
    (hφ : SmoothProfile φ N c G) :
    SpreadDiverges (fun n : ℕ => deriv φ (n : ℝ)) ↔
      Tendsto (fun x : ℝ => deriv φ x * sqrt x) atTop atTop :=
  ⟨smoothSpreadNatToReal hφ, smoothSpreadRealToNat⟩

/-- Paper: lem:floors (Lemma 8.2), the full profile-class and limit adapter.
The normality consequence is supplied only once Theorem is closed.
-/
theorem smoothFloorAdapter {φ : ℝ → ℝ} {ψ : ℕ → ℤ} {N : ℕ} {c G : ℝ}
    (hφ : SmoothProfile φ N c G) (hψ : IntegerRealization φ ψ) :
    (∃ Nψ : ℕ, N ≤ Nψ ∧
      ProfileClass ψ Nψ c G (fun v : ℕ => deriv φ (v : ℝ))) ∧
    (SpreadDiverges (fun n : ℕ => deriv φ (n : ℝ)) ↔
      Tendsto (fun x : ℝ => deriv φ x * sqrt x) atTop atTop) :=
  ⟨smoothFloorProfile hφ hψ, smoothSpreadNatIffReal hφ⟩

/-- Paper: app:profile-comparison (Appendix F.10.1) and lem:floors (Lemma 8.2),
including every arbitrarily prescribed finite initial value.
-/
theorem smoothFloorExponentialGrowth {φ : ℝ → ℝ} {ψ : ℕ → ℤ} {N : ℕ} {c G : ℝ}
    (hφ : SmoothProfile φ N c G) (hψ : IntegerRealization φ ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |(ψ n : ℝ)| ≤ C * (2 : ℝ)^n := by
  obtain ⟨Nψ, _, hclass⟩ := smoothFloorProfile hφ hψ
  exact hclass.exponentialGrowth

end LambertDigits.Profiles.Adaptive
#print axioms LambertDigits.Profiles.Adaptive.smoothFloorAdapter
#print axioms LambertDigits.Profiles.Adaptive.smoothFloorExponentialGrowth
