import LambertDigits.Profiles.Adaptive.WindowComparison
import LambertDigits.Profiles.Adaptive.Definitions

/-! # Finite root-window chains and the root-increment criterion -/

noncomputable section
open Finset Filter Real
open scoped Classical Topology BigOperators

namespace LambertDigits.Profiles.Adaptive

/-- Paper: app:profile-comparison (Appendix F.10.1).
Absolute profile variation satisfies the triangle inequality.
-/
theorem variationTriangle (ψ : ℕ → ℤ) (a b d : ℕ) :
    variation ψ a d ≤ variation ψ a b + variation ψ b d := by
  simpa only [variation, add_comm] using
    abs_sub_le (ψ d : ℝ) (ψ b : ℝ) (ψ a : ℝ)

/-- Paper: app:profile-comparison (Appendix F.10.1).
On either monotone tail, increasing the right endpoint cannot decrease variation.
-/
theorem ProfileClass.variationMonoRight
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {v w u : ℕ}
    (hv : N ≤ v) (hvw : v ≤ w) (hwu : w ≤ u) :
    variation ψ v w ≤ variation ψ v u := by
  have hw : N ≤ w := hv.trans hvw
  have hu : N ≤ u := hw.trans hwu
  rcases hK.monotoneTail with hm | ha
  · have hvw' : (ψ v : ℝ) ≤ (ψ w : ℝ) := by exact_mod_cast hm hv hw hvw
    have hwu' : (ψ w : ℝ) ≤ (ψ u : ℝ) := by exact_mod_cast hm hw hu hwu
    simp only [variation, abs_of_nonneg (sub_nonneg.mpr hvw'),
      abs_of_nonneg (sub_nonneg.mpr (hvw'.trans hwu'))]
    linarith
  · have hvw' : (ψ w : ℝ) ≤ (ψ v : ℝ) := by exact_mod_cast ha hv hw hvw
    have hwu' : (ψ u : ℝ) ≤ (ψ w : ℝ) := by exact_mod_cast ha hw hu hwu
    simp only [variation, abs_of_nonpos (sub_nonpos.mpr hvw'),
      abs_of_nonpos (sub_nonpos.mpr (hwu'.trans hvw'))]
    linarith

/-- Paper: app:profile-comparison (Appendix F.10.1).
A finite path with geometrically bounded increments has a geometric
endpoint bound; there is no factor equal to the path length.
-/
theorem variationAlongPathBound (ψ : ℕ → ℤ) (v : ℕ → ℕ) {A Q : ℝ}
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (r : ℕ)
    (hstep : ∀ j, j < r → variation ψ (v j) (v (j + 1)) ≤ A * Q ^ j) :
    variation ψ (v 0) (v r) ≤ A * (Q ^ r - 1) := by
  induction r with
  | zero => simp [variation]
  | succ r ih =>
      have hprev := ih (fun j hj => hstep j (by omega))
      have hlast := hstep r (by omega)
      have hpow : 0 ≤ Q ^ r := pow_nonneg (by linarith) r
      have hgrowth : 2 * (A * Q ^ r) ≤ Q * (A * Q ^ r) :=
        mul_le_mul_of_nonneg_right hQ (mul_nonneg hA hpow)
      have htriangle := variationTriangle ψ (v 0) (v r) (v (r + 1))
      rw [pow_succ]
      nlinarith

/-- Paper: app:profile-comparison (Appendix F.10.1), thm:K (Theorem 8.1).
The lower bound uses the shorter interval of length
`floor(min(c,1) * sqrt v)`, so it also applies when `c < 1`.
-/
theorem ProfileClass.rootVariationLowerBound
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) {v : ℕ} (hv : N ≤ v)
    (hscale : 2 ≤ min c 1 * Real.sqrt (v : ℝ)) :
    ((min c 1 / 2) / Γ) * (s v * Real.sqrt (v : ℝ)) - 1 ≤
      variation ψ v (v + ⌊Real.sqrt (v : ℝ)⌋₊) := by
  let d : ℝ := min c 1
  let L : ℕ := ⌊d * Real.sqrt (v : ℝ)⌋₊
  have hd : 0 < d := lt_min hK.widthPos zero_lt_one
  have hΓ : 0 < Γ := lt_of_lt_of_le zero_lt_one hK.gammaGeOne
  have hLpos : 0 < L := by
    have h : 1 ≤ L := Nat.le_floor (by
      simp only [Nat.cast_one]
      change (1 : ℝ) ≤ d * Real.sqrt (v : ℝ)
      linarith)
    omega
  have hLle : (L : ℝ) ≤ d * Real.sqrt (v : ℝ) := Nat.floor_le (by positivity)
  have hdle : d * Real.sqrt (v : ℝ) ≤ c * Real.sqrt (v : ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
  have hwin : ((v + L : ℕ) : ℝ) ≤ (v : ℝ) + c * Real.sqrt (v : ℝ) := by
    simp only [Nat.cast_add]
    linarith
  have hlo := (hK.window v hv v (v + L) le_rfl (by omega) hwin).1
  have hhalf : d * Real.sqrt (v : ℝ) / 2 ≤ (L : ℝ) := by
    have hfloor := Nat.lt_floor_add_one (d * Real.sqrt (v : ℝ))
    change d * Real.sqrt (v : ℝ) < (L : ℝ) + 1 at hfloor
    change 2 ≤ d * Real.sqrt (v : ℝ) at hscale
    linarith
  have hprod := mul_le_mul_of_nonneg_left hhalf (div_nonneg (hK.slopeNonneg v hv) hΓ.le)
  have hfloorle : L ≤ ⌊Real.sqrt (v : ℝ)⌋₊ := by
    apply Nat.floor_mono
    have h := mul_le_mul_of_nonneg_right (min_le_right c (1 : ℝ)) (Real.sqrt_nonneg (v : ℝ))
    simpa only [one_mul] using h
  have hmono := hK.variationMonoRight hv (Nat.le_add_right v L)
    (Nat.add_le_add_left hfloorle v)
  have hlower : s v / Γ * (L : ℝ) - 1 ≤ variation ψ v (v + L) := by
    simpa only [Nat.cast_add, add_sub_cancel_left] using hlo
  calc
    ((min c 1 / 2) / Γ) * (s v * Real.sqrt (v : ℝ)) - 1 =
        s v / Γ * (d * Real.sqrt (v : ℝ) / 2) - 1 := by dsimp [d]; ring
    _ ≤ s v / Γ * (L : ℝ) - 1 := sub_le_sub_right hprod 1
    _ ≤ variation ψ v (v + L) := hlower
    _ ≤ _ := hmono

/-- Paper: app:profile-comparison (Appendix F.10.1), thm:K (Theorem 8.1).
Divergent spread implies divergent root-length variation for every `c > 0`.
-/
theorem ProfileClass.rootVariationDivergesOfSpread
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    RootVariationDiverges ψ := by
  have hd : 0 < min c 1 := lt_min hK.widthPos zero_lt_one
  have hΓ : 0 < Γ := lt_of_lt_of_le zero_lt_one hK.gammaGeOne
  have hfactor : 0 < (min c 1 / 2) / Γ := div_pos (div_pos hd (by norm_num)) hΓ
  have hsmall : Tendsto (fun v : ℕ => min c 1 * Real.sqrt (v : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hd
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply Filter.tendsto_atTop.mpr
  intro M
  filter_upwards [eventually_ge_atTop N, hsmall.eventually_ge_atTop 2,
    hs.eventually_ge_atTop ((M + 1) / ((min c 1 / 2) / Γ))] with v hv hscale hspread
  have hbound := hK.rootVariationLowerBound hv hscale
  have hmul := (div_le_iff₀ hfactor).mp hspread
  linarith

/-- Paper: app:profile-comparison (Appendix F.10.1).
The affine slope recurrence has an explicit geometric bound. Its additive
term is retained, so this lemma also applies to bounded initial spread.
-/
theorem affineRecurrenceGeometricBound {x : ℕ → ℝ} {A D C : ℝ}
    (hA : 1 ≤ A) (hD : 0 ≤ D) (hC : 0 ≤ C) (hzero : x 0 ≤ C)
    (hstep : ∀ j, x (j + 1) ≤ A * x j + D) (j : ℕ) :
    x j ≤ (C + D) * (2 * A) ^ j := by
  induction j with
  | zero => simpa only [pow_zero, mul_one] using hzero.trans (le_add_of_nonneg_right hD)
  | succ j ih =>
      have hCD : 0 ≤ C + D := add_nonneg hC hD
      have hpow : 1 ≤ (2 * A) ^ j := one_le_pow₀ (by linarith)
      have hterm : C + D ≤ (C + D) * (2 * A) ^ j := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hCD
      have htermA : (C + D) * (2 * A) ^ j ≤ A * ((C + D) * (2 * A) ^ j) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hA
          (mul_nonneg hCD (pow_nonneg (by linarith) j))
      have hdom : D ≤ A * ((C + D) * (2 * A) ^ j) :=
        (le_add_of_nonneg_left hC).trans (hterm.trans htermA)
      calc
        x (j + 1) ≤ A * x j + D := hstep j
        _ ≤ A * ((C + D) * (2 * A) ^ j) + D :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) le_rfl
        _ ≤ A * ((C + D) * (2 * A) ^ j) + A * ((C + D) * (2 * A) ^ j) :=
          add_le_add le_rfl hdom
        _ = (C + D) * (2 * A) ^ (j + 1) := by rw [pow_succ]; ring

/-- Paper: app:profile-comparison (Appendix F.10.1).
The actual integer path in steps of at most H, stopped at its target.
-/
def forwardWindowPath (v u H j : ℕ) : ℕ := min (v + j * H) u

/-- Paper: app:profile-comparison (Appendix F.10.1).
-/
theorem forwardWindowPathStarts {v u : ℕ} (hvu : v ≤ u) (H : ℕ) :
    forwardWindowPath v u H 0 = v := by simp [forwardWindowPath, min_eq_left hvu]

/-- Paper: app:profile-comparison (Appendix F.10.1).
-/
theorem forwardWindowPathBounds {v u : ℕ} (hvu : v ≤ u) (H j : ℕ) :
    v ≤ forwardWindowPath v u H j ∧ forwardWindowPath v u H j ≤ u := by
  unfold forwardWindowPath
  exact ⟨le_min (Nat.le_add_right _ _) hvu, min_le_right _ _⟩

/-- Paper: app:profile-comparison (Appendix F.10.1).
-/
theorem forwardWindowPathStep (v u H j : ℕ) :
    forwardWindowPath v u H j ≤ forwardWindowPath v u H (j + 1) ∧
      forwardWindowPath v u H (j + 1) ≤ forwardWindowPath v u H j + H := by
  simp only [forwardWindowPath, Nat.add_mul, Nat.one_mul]
  omega

/-- Paper: app:profile-comparison (Appendix F.10.1).
-/
theorem forwardWindowPathEnds {v u H r : ℕ} (hcover : u ≤ v + r * H) :
    forwardWindowPath v u H r = u := min_eq_right hcover

/-- Paper: app:profile-comparison (Appendix F.10.1).
A fixed number `ceil(3/c)` of integer root-window steps covers the full
root increment, even when `c < 1`.
-/
theorem rootWindowStepCountCovers {c : ℝ} (hc : 0 < c) (V : ℕ) :
    ⌊Real.sqrt (V : ℝ)⌋₊ ≤ ⌈3 / c⌉₊ * ⌈c * Real.sqrt (V : ℝ) / 3⌉₊ := by
  have hR : (3 : ℝ) ≤ (⌈3 / c⌉₊ : ℝ) * c :=
    (div_le_iff₀ hc).mp (Nat.le_ceil (3 / c))
  have hH : c * Real.sqrt (V : ℝ) / 3 ≤ (⌈c * Real.sqrt (V : ℝ) / 3⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hmulR := mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg (V : ℝ))
  have hmulH := mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg ⌈3 / c⌉₊)
  have hcover : Real.sqrt (V : ℝ) ≤
      (⌈3 / c⌉₊ : ℝ) * (⌈c * Real.sqrt (V : ℝ) / 3⌉₊ : ℝ) := by nlinarith
  exact_mod_cast (Nat.floor_le (Real.sqrt_nonneg (V : ℝ))).trans hcover

/-- Paper: app:profile-comparison (Appendix F.10.1).
The actual stopped integer path satisfies the scaled affine recurrence.
Consequently every slope on it has an explicit geometric bound from the
initial spread; no divergent-spread premise is needed.
-/
theorem ProfileClass.forwardPathScaledSlopeBound
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ V : ℕ in atTop, ∀ u : ℕ, V ≤ u →
      s V * Real.sqrt (V : ℝ) ≤ C → ∀ j : ℕ,
      s (forwardWindowPath V u ⌈c * Real.sqrt (V : ℝ) / 3⌉₊ j) * Real.sqrt (V : ℝ) ≤
        (C + 4 * Γ / c) * (2 * Γ ^ 2) ^ j := by
  filter_upwards [hK.slopeComparisonsEventually, eventually_ge_atTop (1 : ℕ)]
    with V hcompare hV
  intro u hu hspread
  let H : ℕ := ⌈c * Real.sqrt (V : ℝ) / 3⌉₊
  let path : ℕ → ℕ := forwardWindowPath V u H
  let x : ℕ → ℝ := fun j => s (path j) * Real.sqrt (V : ℝ)
  have hroot : 0 < Real.sqrt (V : ℝ) := Real.sqrt_pos.mpr
    (by exact_mod_cast (show 0 < V by omega))
  have hpath (j : ℕ) : V ≤ path j := (forwardWindowPathBounds hu H j).1
  have hband (j : ℕ) : 3 * (V : ℝ) / 4 - 1 ≤ (path j : ℝ) := by
    have h := hpath j
    have hr : (V : ℝ) ≤ (path j : ℝ) := by exact_mod_cast h
    have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg V
    linarith
  have hxzero : x 0 ≤ C := by
    simpa only [x, path, forwardWindowPathStarts hu] using hspread
  have hxstep (j : ℕ) : x (j + 1) ≤ Γ ^ 2 * x j + 4 * Γ / c := by
    have hstep := forwardWindowPathStep V u H j
    have hstep1 : (path j : ℝ) ≤ (path (j + 1) : ℝ) := by exact_mod_cast hstep.1
    have hstep2 : (path (j + 1) : ℝ) ≤ (path j : ℝ) + (H : ℝ) := by
      exact_mod_cast hstep.2
    have hdist : |(path j : ℝ) - (path (j + 1) : ℝ)| ≤ (H : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hstep1)]
      linarith
    have hcomp := (hcompare (path j) (path (j + 1)) (hband j) (hband (j + 1)) hdist).1
    have hscaled := mul_le_mul_of_nonneg_right hcomp hroot.le
    have hcancel : (4 * Γ / (c * Real.sqrt (V : ℝ))) * Real.sqrt (V : ℝ) = 4 * Γ / c := by
      rw [← div_div, div_mul_cancel₀ _ hroot.ne']
    rw [add_mul, hcancel] at hscaled
    simpa only [x, mul_assoc] using hscaled
  exact affineRecurrenceGeometricBound
    (by nlinarith [hK.gammaGeOne] : 1 ≤ Γ ^ 2)
    (div_nonneg (by linarith [hK.gammaGeOne]) hK.widthPos.le) hC hxzero hxstep

/-- Paper: app:profile-comparison (Appendix F.10.1), thm:K (Theorem 8.1).
A bounded initial spread gives a uniform bound for the full root-length
increment. The actual path has `ceil(3/c)` steps, not an assumed window
of length `sqrt V`.
-/
theorem ProfileClass.rootVariationBoundEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, ∀ᶠ V : ℕ in atTop,
      s V * Real.sqrt (V : ℝ) ≤ C →
        variation ψ V (V + ⌊Real.sqrt (V : ℝ)⌋₊) ≤ K := by
  let Q : ℝ := 2 * Γ ^ 2
  let A : ℝ := Γ * c * (C + 4 * Γ / c) + 1
  let R : ℕ := ⌈3 / c⌉₊
  have hΓ : 0 ≤ Γ := le_trans zero_le_one hK.gammaGeOne
  have hc : 0 ≤ c := hK.widthPos.le
  have hD : 0 ≤ 4 * Γ / c := div_nonneg (by positivity) hK.widthPos.le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hQ : 2 ≤ Q := by dsimp [Q]; nlinarith [hK.gammaGeOne]
  refine ⟨A * Q ^ R, ?_⟩
  have hscaleLimit : Tendsto (fun V : ℕ => c * Real.sqrt (V : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hK.widthPos
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hK.forwardPathScaledSlopeBound C hC, eventually_ge_atTop N,
    hscaleLimit.eventually_ge_atTop 2] with V hslope hNV hscale
  intro hspread
  let H : ℕ := ⌈c * Real.sqrt (V : ℝ) / 3⌉₊
  let u : ℕ := V + ⌊Real.sqrt (V : ℝ)⌋₊
  let path : ℕ → ℕ := forwardWindowPath V u H
  have hu : V ≤ u := Nat.le_add_right _ _
  have hH : (H : ℝ) ≤ c * Real.sqrt (V : ℝ) := by
    have hceil : (H : ℝ) < c * Real.sqrt (V : ℝ) / 3 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hstep (j : ℕ) : variation ψ (path j) (path (j + 1)) ≤ A * Q ^ j := by
    have hpath := forwardWindowPathStep V u H j
    have hlow : V ≤ path j := (forwardWindowPathBounds hu H j).1
    have hNpath : N ≤ path j := hNV.trans hlow
    have hsnonneg : 0 ≤ s (path j) := hK.slopeNonneg (path j) hNpath
    have hmain : s (path j) * Real.sqrt (V : ℝ) ≤
        (C + 4 * Γ / c) * Q ^ j := hslope u hu hspread j
    have hpow : 1 ≤ Q ^ j := one_le_pow₀ (by linarith)
    by_cases heq : path j = path (j + 1)
    · rw [heq, variation, sub_self, abs_zero]
      exact mul_nonneg hA (pow_nonneg (by linarith) j)
    · have hlt : path j < path (j + 1) := by
        change path j ≤ path (j + 1) ∧ path (j + 1) ≤ path j + H at hpath
        omega
      have hnext : (path (j + 1) : ℝ) ≤ (path j : ℝ) + (H : ℝ) := by
        exact_mod_cast hpath.2
      have hsqrt : c * Real.sqrt (V : ℝ) ≤ c * Real.sqrt (path j : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hlow)) hK.widthPos.le
      have hwin : (path (j + 1) : ℝ) ≤ (path j : ℝ) + c * Real.sqrt (path j : ℝ) := by
        linarith
      have hupper := (hK.window (path j) hNpath (path j) (path (j + 1))
        le_rfl hlt hwin).2
      have hlen : (path (j + 1) : ℝ) - (path j : ℝ) ≤ c * Real.sqrt (V : ℝ) := by
        linarith
      calc
        variation ψ (path j) (path (j + 1)) ≤
            Γ * s (path j) * ((path (j + 1) : ℝ) - (path j : ℝ)) + 1 := hupper
        _ ≤ Γ * s (path j) * (c * Real.sqrt (V : ℝ)) + 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hlen (mul_nonneg hΓ hsnonneg)) le_rfl
        _ = (Γ * c) * (s (path j) * Real.sqrt (V : ℝ)) + 1 := by ring
        _ ≤ (Γ * c) * ((C + 4 * Γ / c) * Q ^ j) + 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hmain (mul_nonneg hΓ hK.widthPos.le)) le_rfl
        _ ≤ (Γ * c) * ((C + 4 * Γ / c) * Q ^ j) + Q ^ j := add_le_add le_rfl hpow
        _ = A * Q ^ j := by dsimp [A]; ring
  have hstart : path 0 = V := forwardWindowPathStarts hu H
  have hcover : u ≤ V + R * H := Nat.add_le_add_left (rootWindowStepCountCovers hK.widthPos V) V
  have hend : path R = u := forwardWindowPathEnds hcover
  have hchain := variationAlongPathBound ψ path hA hQ R (fun j _ => hstep j)
  rw [hstart, hend] at hchain
  exact hchain.trans (mul_le_mul_of_nonneg_left (by linarith : Q ^ R - 1 ≤ Q ^ R) hA)

/-- Paper: app:profile-comparison (Appendix F.10.1), reverse direction of the
root-increment criterion in thm:K (Theorem 8.1).
-/
theorem ProfileClass.spreadDivergesOfRootVariation
    {ψ : ℕ → ℤ} {s : ℕ → ℝ} {Γ c : ℝ} {N : ℕ}
    (hK : ProfileClass ψ N c Γ s) (hroot : RootVariationDiverges ψ) :
    SpreadDiverges s := by
  by_contra hs
  obtain ⟨v, C, hv, hbound⟩ := boundedSpreadOfNotDiverges hs
  obtain ⟨K, hKbound⟩ := hK.rootVariationBoundEventually (max C 0) (le_max_right C 0)
  have hupper : ∀ᶠ i : ℕ in atTop,
      variation ψ (v i) (v i + ⌊Real.sqrt (v i : ℝ)⌋₊) ≤ K := by
    filter_upwards [hv.eventually hKbound] with i hi
    exact hi ((hbound i).trans (le_max_left C 0))
  have hlower : ∀ᶠ i : ℕ in atTop,
      K < variation ψ (v i) (v i + ⌊Real.sqrt (v i : ℝ)⌋₊) :=
    (hroot.comp hv).eventually_gt_atTop K
  obtain ⟨i, hi, h'i⟩ := (hupper.and hlower).exists
  exact (not_lt_of_ge hi) h'i

/-- Paper: app:profile-comparison (Appendix F.10.1), the complete root-increment
criterion stated in thm:K (Theorem 8.1), for every fixed c > 0.
-/
theorem ProfileClass.spreadDivergesIffRootVariation
    {ψ : ℕ → ℤ} {s : ℕ → ℝ} {Γ c : ℝ} {N : ℕ}
    (hK : ProfileClass ψ N c Γ s) :
    SpreadDiverges s ↔ RootVariationDiverges ψ :=
  ⟨hK.rootVariationDivergesOfSpread, hK.spreadDivergesOfRootVariation⟩

#print axioms variationTriangle
#print axioms ProfileClass.variationMonoRight
#print axioms variationAlongPathBound
#print axioms ProfileClass.rootVariationLowerBound
#print axioms ProfileClass.rootVariationDivergesOfSpread
#print axioms affineRecurrenceGeometricBound
#print axioms forwardWindowPathStarts
#print axioms forwardWindowPathBounds
#print axioms forwardWindowPathStep
#print axioms forwardWindowPathEnds
#print axioms rootWindowStepCountCovers
#print axioms ProfileClass.forwardPathScaledSlopeBound
#print axioms ProfileClass.rootVariationBoundEventually
#print axioms ProfileClass.spreadDivergesOfRootVariation
#print axioms ProfileClass.spreadDivergesIffRootVariation

end LambertDigits.Profiles.Adaptive
