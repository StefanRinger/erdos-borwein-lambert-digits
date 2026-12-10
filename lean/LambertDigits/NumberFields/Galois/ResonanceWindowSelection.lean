import LambertDigits.Poisson.Hits.WindowRates

/-! # Absolute error transfer to preselected window subfamilies -/
noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical
namespace LambertDigits.NumberFields.Galois.WindowSelection

theorem nonneg_mean_subset_le {A : Type*} [DecidableEq A]
    (V W : Finset A) (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) (hsub : W ⊆ V)
    (K : ℝ) (hK : 0 < K) (hcard : (V.card : ℝ) / K ≤ W.card) :
    (∑ a ∈ W, f a) / W.card ≤ K * ((∑ a ∈ V, f a) / V.card) := by
  by_cases hV : V = ∅
  · have hW : W = ∅ := subset_empty.mp (hV ▸ hsub)
    simp only [hV, hW, sum_empty, card_empty, Nat.cast_zero, zero_div, mul_zero, le_refl]
  have hVpos : (0 : ℝ) < V.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hV)
  have hWpos : (0 : ℝ) < W.card := lt_of_lt_of_le (div_pos hVpos hK) hcard
  have hcount : (V.card : ℝ) ≤ K * W.card := by
    have hh := (div_le_iff₀ hK).mp hcard
    linarith
  have hsum : (∑ a ∈ W, f a) ≤ ∑ a ∈ V, f a :=
    sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hf a)
  have hsum0 : 0 ≤ ∑ a ∈ V, f a := sum_nonneg (fun a _ => hf a)
  calc
    _ ≤ (∑ a ∈ V, f a) / W.card := div_le_div_of_nonneg_right hsum hWpos.le
    _ ≤ K * ((∑ a ∈ V, f a) / V.card) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hWpos hVpos).mpr
      nlinarith [mul_le_mul_of_nonneg_right hcount hsum0]

theorem weighted_nonneg_mean_subset_le {S A : Type*} [Fintype S] [DecidableEq A]
    (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s) (V W : S → Finset A)
    (f : S → A → ℝ) (hf : ∀ s a, 0 ≤ f s a)
    (K : ℝ) (hK : 0 < K)
    (hsub : ∀ s, W s ⊆ V s) (hcard : ∀ s, ((V s).card : ℝ) / K ≤ (W s).card) :
    (∑ s, π s * ((∑ a ∈ W s, f s a) / (W s).card)) ≤
      K * ∑ s, π s * ((∑ a ∈ V s, f s a) / (V s).card) := by
  calc
    _ ≤ ∑ s, π s * (K * ((∑ a ∈ V s, f s a) / (V s).card)) :=
      sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left
        (nonneg_mean_subset_le (V s) (W s) (f s) (hf s) (hsub s) K hK (hcard s)) (hπ s))
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro s _; ring

theorem window_error_subset_le {S : Type*} [Fintype S] {J k R : ℕ}
    (F : LambertDigits.Probability.ReadField S J k) (V W : S → Finset (Fin R → Fin J))
    (lam : S → Fin J → ℝ) (θ : Fin R → ℝ) (K : ℝ) (hK : 0 < K)
    (hsub : ∀ s, W s ⊆ V s) (hcard : ∀ s, ((V s).card : ℝ) / K ≤ (W s).card) :
    LambertDigits.Poisson.Hits.windowErrorFamily F W lam θ ≤
      K * LambertDigits.Poisson.Hits.windowErrorFamily F V lam θ :=
  weighted_nonneg_mean_subset_le F.π F.π_nonneg V W
    (fun s w => ‖F.windowChar s w θ - F.poissonKernel s w lam θ‖)
    (fun _ _ => norm_nonneg _) K hK hsub hcard

/-- This version also applies after restoring the actual arithmetic
window characteristic, since it requires only a nonnegative error. -/
theorem weighted_nonneg_mean_subset_tendsto {α : Type*} {l : Filter α}
    {S A : α → Type*} [∀ a, Fintype (S a)] [∀ a, DecidableEq (A a)]
    (π : ∀ a, S a → ℝ) (hπ : ∀ a s, 0 ≤ π a s)
    (V W : ∀ a, S a → Finset (A a))
    (f : ∀ a, S a → A a → ℝ) (hf : ∀ a s x, 0 ≤ f a s x)
    (K : ℝ) (hK : 0 < K)
    (hselection : ∀ᶠ a in l, (∀ s, W a s ⊆ V a s) ∧
      ∀ s, ((V a s).card : ℝ) / K ≤ (W a s).card)
    (hfull : Tendsto (fun a => ∑ s, π a s *
      ((∑ x ∈ V a s, f a s x) / (V a s).card)) l (𝓝 0)) :
    Tendsto (fun a => ∑ s, π a s *
      ((∑ x ∈ W a s, f a s x) / (W a s).card)) l (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun a =>
    sum_nonneg (fun s _ => mul_nonneg (hπ a s)
      (div_nonneg (sum_nonneg (fun x _ => hf a s x)) (Nat.cast_nonneg _))))) _
    (by simpa only [mul_zero] using hfull.const_mul K)
  filter_upwards [hselection] with a ha
  exact weighted_nonneg_mean_subset_le (π a) (hπ a) (V a) (W a) (f a) (hf a)
    K hK ha.1 ha.2

/-- The norm is taken before either mean. Consequently any fixed
positive-density selection preserves the full simultaneous limit. -/
theorem window_error_subset_tendsto {α : Type*} {l : Filter α}
    {S : α → Type*} [∀ a, Fintype (S a)] {J k : α → ℕ} {R : ℕ}
    (F : ∀ a, LambertDigits.Probability.ReadField (S a) (J a) (k a))
    (V W : ∀ a, S a → Finset (Fin R → Fin (J a)))
    (lam : ∀ a, S a → Fin (J a) → ℝ) (θ : α → Fin R → ℝ)
    (K : ℝ) (hK : 0 < K)
    (hselection : ∀ᶠ a in l, (∀ s, W a s ⊆ V a s) ∧
      ∀ s, ((V a s).card : ℝ) / K ≤ (W a s).card)
    (hfull : Tendsto (fun a => LambertDigits.Poisson.Hits.windowErrorFamily (F a) (V a) (lam a) (θ a))
      l (𝓝 0)) :
    Tendsto (fun a => LambertDigits.Poisson.Hits.windowErrorFamily (F a) (W a) (lam a) (θ a)) l (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun a =>
    LambertDigits.Poisson.Hits.window_error_family_nonneg (F a) (W a) (lam a) (θ a))) _
    (by simpa only [mul_zero] using hfull.const_mul K)
  filter_upwards [hselection] with a ha
  exact window_error_subset_le (F a) (V a) (W a) (lam a) (θ a) K hK ha.1 ha.2

#print axioms weighted_nonneg_mean_subset_le
#print axioms weighted_nonneg_mean_subset_tendsto
#print axioms window_error_subset_tendsto
end LambertDigits.NumberFields.Galois.WindowSelection
