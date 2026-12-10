import LambertDigits.Poisson.Hits.WindowBound

/-!
# From positive pair excess and the first moment to S-W

The pair hypothesis is exclusively the positive part of `P₂-Qλ`.
The remainder is controlled by this one sided pair quantity, the
absolute weighted first moment error, and separate budget and
antipinning rates. All limit statements apply directly on arbitrary filters.
-/

noncomputable section
open scoped BigOperators Classical Topology
open Filter Finset

namespace LambertDigits.Poisson.Hits

theorem kernel_dv_div_eq {S : Type*} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Probability.ReadField S J k) (I c : ℕ) (A : ℝ) (hJ : 0 < J) :
    F.DV I c A / J = (c : ℝ) * F.Kbar / J +
      2 * Real.sqrt (A * ((I : ℝ) / J) * ((c : ℝ) * F.Kbar / J)) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have he : A * ((I : ℝ) / J) * ((c : ℝ) * F.Kbar / J) =
      ((c : ℝ) * A * I * F.Kbar) / (J : ℝ) ^ 2 := by ring
  rw [he, Real.sqrt_div' _ (sq_nonneg (J : ℝ)), Real.sqrt_sq hJr.le]
  unfold LambertDigits.Probability.ReadField.DV
  ring

/-- The rest algebra uses only an upper pair error, never its absolute value. -/
theorem kernel_remainder_a_div_le {S : Type*} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Probability.ReadField S J k) (I c : ℕ) (A B : ℝ)
    (lam : S → Fin J → ℝ) :
    F.restA I c A B lam / J ≤
      max 0 ((F.P2 - F.Qlambda lam) / J) +
      2 * |(F.Flambda lam - F.Qlambda lam) / J| + B / J + 2 * (F.DV I c A / J) := by
  have hp := le_max_right (0 : ℝ) ((F.P2 - F.Qlambda lam) / J)
  have hf := neg_le_abs ((F.Flambda lam - F.Qlambda lam) / J)
  calc
    F.restA I c A B lam / J = (F.P2 - F.Qlambda lam) / J -
        2 * ((F.Flambda lam - F.Qlambda lam) / J) + B / J + 2 * (F.DV I c A / J) := by
      unfold LambertDigits.Probability.ReadField.restA
      ring
    _ ≤ _ := by linarith

/-- The exact normalized majorant supplied to the finite S-W theorem. -/
def windowRemainderMajorant {S : Type*} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Probability.ReadField S J k) (I c mStar : ℕ) (L eta : ℝ)
    (lam : S → Fin J → ℝ) : ℝ :=
  max 0 ((F.P2 - F.Qlambda lam) / J) +
    2 * |(F.Flambda lam - F.Qlambda lam) / J| +
    F.s2Star I mStar eta / J +
    2 * ((c : ℝ) * F.Kbar / J +
      2 * Real.sqrt ((L + 2) * ((I : ℝ) / J) * ((c : ℝ) * F.Kbar / J)))

theorem kernel_remainder_a_le_majorant {S : Type*} [Fintype S] {J k : ℕ}
    (F : LambertDigits.Probability.ReadField S J k) (I c mStar : ℕ) (L eta : ℝ)
    (lam : S → Fin J → ℝ) (hJ : 0 < J) :
    F.restA I c (L + 2) (F.s2Star I mStar eta) lam ≤
      windowRemainderMajorant F I c mStar L eta lam * (J : ℝ) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  apply (div_le_iff₀ hJr).mp
  simpa only [windowRemainderMajorant, kernel_dv_div_eq F I c (L + 2) hJ] using
    kernel_remainder_a_div_le F I c (L + 2) (F.s2Star I mStar eta) lam

theorem window_remainder_majorant_tendsto {α : Type*} (l : Filter α)
    {S : α → Type*} [∀ a, Fintype (S a)] {J k I c mStar : α → ℕ}
    (F : ∀ a, LambertDigits.Probability.ReadField (S a) (J a) (k a))
    (lam : ∀ a, S a → Fin (J a) → ℝ) (L B : ℝ) (eta : α → ℝ)
    (hI : Tendsto (fun a => (I a : ℝ) / J a) l (𝓝 B))
    (hK : Tendsto (fun a => (c a : ℝ) * (F a).Kbar / J a) l (𝓝 0))
    (hS2 : Tendsto (fun a => (F a).s2Star (I a) (mStar a) (eta a) / J a) l (𝓝 0))
    (hfirst : Tendsto (fun a => ((F a).Flambda (lam a) - (F a).Qlambda (lam a)) / J a)
      l (𝓝 0))
    (hpair : Tendsto (fun a => max 0 (((F a).P2 - (F a).Qlambda (lam a)) / J a))
      l (𝓝 0)) :
    Tendsto (fun a => windowRemainderMajorant (F a) (I a) (c a) (mStar a) L (eta a) (lam a))
      l (𝓝 0) := by
  have hp := (hI.const_mul (L + 2)).mul hK
  simp only [mul_zero] at hp
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hp
  simp only [Real.sqrt_zero] at hs
  have hdv := hK.add (hs.const_mul 2)
  have hf := hfirst.abs.const_mul 2
  have hh := ((hpair.add hf).add hS2).add (hdv.const_mul 2)
  simpa only [windowRemainderMajorant, Function.comp_def, abs_zero, mul_zero, add_zero] using hh

/-- Direct S-W conclusion from the normalized arithmetic inputs. All data
conditions need hold only eventually, and the scale filter stays unchanged. -/
theorem window_error_tendsto_moments {α : Type*} (l : Filter α)
    {S : α → Type*} [∀ a, Fintype (S a)] {J k I c mStar : α → ℕ}
    (F : ∀ a, LambertDigits.Probability.ReadField (S a) (J a) (k a))
    (m : ∀ a, S a → Fin (k a) → ℕ)
    {r : ℕ} (L bw kappa B : ℝ)
    (hr : 0 < r) (hL : 0 < L) (hbw : 0 < bw) (hkappa : 0 < kappa)
    (V : ∀ a, S a → Finset (Fin r → Fin (J a)))
    (lam : ∀ a, S a → Fin (J a) → ℝ) (eta : α → ℝ)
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
    (hI : Tendsto (fun a => (I a : ℝ) / J a) l (𝓝 B))
    (hK : Tendsto (fun a => (c a : ℝ) * (F a).Kbar / J a) l (𝓝 0))
    (hS2 : Tendsto (fun a => (F a).s2Star (I a) (mStar a) (eta a) / J a) l (𝓝 0))
    (hfirst : Tendsto (fun a => ((F a).Flambda (lam a) - (F a).Qlambda (lam a)) / J a)
      l (𝓝 0))
    (hpair : Tendsto (fun a => max 0 (((F a).P2 - (F a).Qlambda (lam a)) / J a))
      l (𝓝 0)) :
    Tendsto (fun a => windowErrorFamily (F a) (V a) (lam a) (theta a))
      l (𝓝 0) := by
  apply window_error_tendsto_sw l F m L bw kappa hr hL hbw hkappa V lam eta
    (fun a => windowRemainderMajorant (F a) (I a) (c a) (mStar a) L (eta a) (lam a))
    (fun a => (F a).s2Star (I a) (mStar a) (eta a) / J a) theta
    hG hJ heta0 heta6 href hW hlam0 hlamL
  · filter_upwards [hJ] with a ha
    exact kernel_remainder_a_le_majorant (F a) (I a) (c a) (mStar a) L (eta a) (lam a) ha
  · filter_upwards [hJ] with a ha
    exact (div_mul_cancel₀ _ (by exact_mod_cast ha.ne' : (J a : ℝ) ≠ 0)).symm.le
  · exact window_remainder_majorant_tendsto l F lam L B eta hI hK hS2 hfirst hpair
  · exact hS2

#print axioms kernel_dv_div_eq
#print axioms kernel_remainder_a_le_majorant
#print axioms window_remainder_majorant_tendsto
#print axioms window_error_tendsto_moments

end LambertDigits.Poisson.Hits
