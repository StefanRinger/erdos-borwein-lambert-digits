import LambertDigits.Probability.Endpoints

/-!
# The S-W conclusion on arbitrary scale filters

The arithmetic parameters are valid only at large scales. The error
is therefore defined for every prescribed window family; a valid
window scheme is required only eventually. The limit filter can be
`atTop ⊓ 𝓟 𝒴` directly. Neither a new scale set nor passage to a
selected sequence is needed.

The core S-W statement is an established imported theorem. The two
error inputs remain separate: the remainder quantity and the
antipinning bound.
-/

noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset

namespace LambertDigits.Poisson.Hits

/-- The absolute conditional error for a family not yet equipped with
geometric proofs. The absolute value precedes every average. -/
def windowErrorFamily {S : Type*} [Fintype S] {J k r : ℕ}
    (F : LambertDigits.Probability.ReadField S J k) (V : S → Finset (Fin r → Fin J))
    (lam : S → Fin J → ℝ) (theta : Fin r → ℝ) : ℝ :=
  ∑ s, F.π s * ((∑ w ∈ V s,
    ‖F.windowChar s w theta - F.poissonKernel s w lam theta‖) / (V s).card)

theorem window_error_family_nonneg {S : Type*} [Fintype S] {J k r : ℕ}
    (F : LambertDigits.Probability.ReadField S J k) (V : S → Finset (Fin r → Fin J))
    (lam : S → Fin J → ℝ) (theta : Fin r → ℝ) :
    0 ≤ windowErrorFamily F V lam theta := by
  apply Finset.sum_nonneg
  intro s _
  apply mul_nonneg (F.π_nonneg s)
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)

@[simp] theorem window_error_family_schema {S : Type*} [Fintype S] {J k r : ℕ}
    (F : LambertDigits.Probability.ReadField S J k) {kappa bw : ℝ}
    (W : LambertDigits.Probability.WindowScheme F r kappa bw)
    (lam : S → Fin J → ℝ) (theta : Fin r → ℝ) :
    windowErrorFamily F W.window lam theta = F.windowError W lam theta := rfl

/-- Direct epsilon-delta use of S-W on an arbitrary filter.
The Fourier parameters may even vary with the scale index. -/
theorem window_error_tendsto_sw {α : Type*} (l : Filter α)
    {S : α → Type*} [∀ a, Fintype (S a)] {J k I c mStar : α → ℕ}
    (F : ∀ a, LambertDigits.Probability.ReadField (S a) (J a) (k a))
    (m : ∀ a, S a → Fin (k a) → ℕ)
    {r : ℕ} (L bw kappa : ℝ)
    (hr : 0 < r) (hL : 0 < L) (hbw : 0 < bw) (hkappa : 0 < kappa)
    (V : ∀ a, S a → Finset (Fin r → Fin (J a)))
    (lam : ∀ a, S a → Fin (J a) → ℝ) (eta u v : α → ℝ)
    (theta : α → Fin r → ℝ)
    (hG : ∀ᶠ a in l, LambertDigits.Probability.Geometry (F a) (I a) (c a) (mStar a) (m a))
    (hJ : ∀ᶠ a in l, 0 < J a)
    (heta0 : ∀ᶠ a in l, 0 < eta a)
    (heta6 : ∀ᶠ a in l, eta a ≤ Real.exp (-6))
    (href : ∀ᶠ a in l, (F a).smallReference (eta a))
    (hW : ∀ᶠ a in l, ∃ W : LambertDigits.Probability.WindowScheme (F a) r kappa bw,
      W.window = V a)
    (hlam0 : ∀ᶠ a in l, ∀ s b, 0 ≤ lam a s b)
    (hlamL : ∀ᶠ a in l, ∀ s b, lam a s b ≤ L)
    (hrest : ∀ᶠ a in l,
      (F a).restA (I a) (c a) (L + 2) ((F a).s2Star (I a) (mStar a) (eta a))
        (lam a) ≤ u a * (J a : ℝ))
    (hS2 : ∀ᶠ a in l,
      (F a).s2Star (I a) (mStar a) (eta a) ≤ v a * (J a : ℝ))
    (hu : Tendsto u l (𝓝 0)) (hv : Tendsto v l (𝓝 0)) :
    Tendsto (fun a => windowErrorFamily (F a) (V a) (lam a) (theta a))
      l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, hSW⟩ :=
    LambertDigits.Probability.S_W r L bw kappa (epsilon / 2) hr hL hbw hkappa (half_pos hepsilon)
  have hue : ∀ᶠ a in l, u a < delta := (tendsto_order.mp hu).2 delta hdelta
  have hve : ∀ᶠ a in l, v a < delta := (tendsto_order.mp hv).2 delta hdelta
  filter_upwards [hG, hJ, heta0, heta6, href, hW, hlam0, hlamL, hrest, hS2, hue, hve]
    with a hGa hJa heta0a heta6a hrefa hWa hlam0a hlamLa hresta hS2a hua hva
  obtain ⟨W, hWa⟩ := hWa
  have hrest' :
      (F a).restA (I a) (c a) (L + 2) ((F a).s2Star (I a) (mStar a) (eta a))
        (lam a) ≤ delta * (J a : ℝ) :=
    hresta.trans (mul_le_mul_of_nonneg_right hua.le (Nat.cast_nonneg _))
  have hS2' : (F a).s2Star (I a) (mStar a) (eta a) ≤ delta * (J a : ℝ) :=
    hS2a.trans (mul_le_mul_of_nonneg_right hva.le (Nat.cast_nonneg _))
  have hbound := hSW (S a) (J a) (k a) (F a) (I a) (c a) (mStar a) (m a)
    hGa hJa (eta a) heta0a heta6a hrefa W (lam a) hlam0a hlamLa hrest' hS2' (theta a)
  have heq : windowErrorFamily (F a) (V a) (lam a) (theta a) =
      (F a).windowError W (lam a) (theta a) := by
    rw [← hWa]
    rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (window_error_family_nonneg (F a) (V a) (lam a) (theta a)), heq]
  exact hbound.trans_lt (half_lt_self hepsilon)

#print axioms window_error_tendsto_sw

end LambertDigits.Poisson.Hits
