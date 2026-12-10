/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.SIInput
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.Proposition
import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.CompletionInterface



namespace LambertDigits.Correlation.Construction

open Filter
open LambertDigits.Correlation.Interface
open scoped Topology

noncomputable section

/-- The four size comparisons used to combine completion with P;
all are purely numerical. -/
structure TopPrefixRange (X L A L₀ : ℝ) (A₀ : ℕ) : Prop where
  X_two : 2 ≤ X
  L_large : max 2 L₀ ≤ L
  small_primes : lam X ^ A < L
  prefix_lower : Real.exp (L ^ A₀) ≤ Real.sqrt X / 2
  supply_upper : Real.exp L ≤ X ^ (2 : ℕ)
  gap_upper : L ^ (1 / 100 : ℝ) ≤ Real.sqrt X / 2

/-- The good factor already has unit prime values throughout the supply
interval. The other conditions permit P at every required prefix. -/
theorem topPrefixRange_eventually {b A : ℝ} (hb : 0 < b) (hA : 1 ≤ A)
    (L₀ : ℝ) (A₀ : ℕ) :
    ∀ᶠ X : ℝ in atTop, TopPrefixRange X (siScale b X) A L₀ A₀ := by
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_siScale hb).eventually (eventually_ge_atTop (max 2 L₀)),
    lam_power_lt_siScale hb hA, shortIntervalRange_eventually hb,
    siScale_power_le_third_log b (A₀ : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (6 * Real.log 2))]
    with X hX hL hsmall hgeom hscale hlog
  have hX0 : 0 < X := by linarith
  have hLone : 1 ≤ siScale b X := hgeom.L_one
  have hL0 : 0 ≤ siScale b X := by linarith
  have hprefix : Real.exp ((siScale b X) ^ A₀) ≤ Real.sqrt X / 2 := by
    have hscale' : (siScale b X) ^ A₀ ≤ Real.log X / 3 := by
      simpa only [Real.rpow_natCast] using hscale
    have hlogsmall : Real.log (Real.sqrt X / 2) = Real.log X / 2 - Real.log 2 := by
      rw [Real.log_div (Real.sqrt_pos.2 hX0).ne' (by norm_num), Real.log_sqrt hX0.le]
    calc
      Real.exp ((siScale b X) ^ A₀) ≤ Real.exp (Real.log (Real.sqrt X / 2)) := by
        apply Real.exp_le_exp.mpr
        rw [hlogsmall]
        linarith
      _ = Real.sqrt X / 2 := Real.exp_log (by positivity)
  have hsqrtX : Real.sqrt X ≤ X :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hsupply : Real.exp (siScale b X) ≤ X ^ (2 : ℕ) := by
    calc
      Real.exp (siScale b X) ≤ Real.exp (2 * siScale b X) :=
        Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.sqrt X / 8 := hgeom.short_le_lower
      _ ≤ Real.sqrt X := by linarith [Real.sqrt_nonneg X]
      _ ≤ X := hsqrtX
      _ ≤ X ^ (2 : ℕ) := by nlinarith [sq_nonneg (X - 1)]
  have hgap : (siScale b X) ^ (1 / 100 : ℝ) ≤ Real.sqrt X / 2 := by
    calc
      (siScale b X) ^ (1 / 100 : ℝ) ≤ siScale b X := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hLone (show (1 / 100 : ℝ) ≤ 1 by norm_num)
      _ ≤ Real.exp (2 * siScale b X) := by
        linarith [Real.add_one_le_exp (2 * siScale b X)]
      _ ≤ Real.sqrt X / 8 := hgeom.short_le_lower
      _ ≤ Real.sqrt X / 2 := by linarith [Real.sqrt_nonneg X]
  exact ⟨hX, hL, hsmall, hprefix, hsupply, hgap⟩

/-- The integer prime-square bound with K=⌊L⌋ costs at most 16x/L. -/
lemma topPrefix_completion_error {L x : ℝ} {h : ℕ} (hL : 2 ≤ L)
    (hx : 0 ≤ x) (hh : (h : ℝ) ≤ x) :
    4 * ((⌊x⌋₊ + h : ℕ) : ℝ) / (⌊L⌋₊ : ℝ) ≤ 16 * x / L := by
  have hL0 : 0 < L := by linarith
  have hfloor : L / 2 ≤ (⌊L⌋₊ : ℝ) := by
    have hf := Nat.lt_floor_add_one L
    linarith
  have hfloor0 : (0 : ℝ) < ⌊L⌋₊ := (by positivity : 0 < L / 2).trans_le hfloor
  have hnum : ((⌊x⌋₊ + h : ℕ) : ℝ) ≤ 2 * x := by
    rw [Nat.cast_add]
    linarith [Nat.floor_le hx]
  calc
    4 * ((⌊x⌋₊ + h : ℕ) : ℝ) / (⌊L⌋₊ : ℝ) ≤
        4 * (2 * x) / (⌊L⌋₊ : ℝ) := by gcongr
    _ ≤ 4 * (2 * x) / (L / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfloor
    _ = 16 * x / L := by field_simp [hL0.ne'] <;> ring

lemma topPrefix_inverse_le_saving {L τ : ℝ} (hL : 1 ≤ L) (hτ : τ ≤ 1) :
    L⁻¹ ≤ L ^ (-τ) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)

lemma topPrefix_saving_eq (b τ X : ℝ) :
    (siScale b X) ^ (-τ) = Real.exp (-(b * τ * Real.sqrt (lam X))) := by
  rw [siScale, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

/-- The prefix statement follows from (SI) and P. Local power completion
is deterministic for the good factor and independently random
for the second factor. -/
theorem activePrefixBound_of_si_propP (hsi : ShortIntervalInput) (hP : PropP) :
    ActivePrefixBound := by
  obtain ⟨A₀, τ, Cₚ, L₀, hA₀, hτ, hτsmall, hCₚ, hL₀, hPbound⟩ := hP
  obtain ⟨b, B₀, hb, hB₀, hSI⟩ := hsi (A₀ : ℝ) (by exact_mod_cast hA₀)
  let C : ℝ := Cₚ * (1 + B₀) + 16
  have hBone : 0 < 1 + B₀ := by linarith
  have hC : 0 < C := by dsimp [C]; nlinarith [mul_pos hCₚ hBone]
  refine ⟨b, τ, C, hb, hτ, hτsmall, hC, ?_⟩
  intro A hA
  obtain ⟨Xsi, hXsi⟩ := hSI A hA
  obtain ⟨Xnum, hXnum⟩ := eventually_atTop.mp (topPrefixRange_eventually hb hA L₀ A₀)
  refine ⟨max Xsi Xnum, ?_⟩
  intro X hXX₀ fMinus fPlus ϑ hfMinus hfPlus hactive haway h ℓ r hh hhmax hℓ hℓmax x hxlo hxhi
  have hnum := hXnum X ((le_max_right _ _).trans hXX₀)
  have hsiX := (hXsi X ((le_max_left _ _).trans hXX₀)).2
  let L : ℝ := siScale b X
  have hLtwo : 2 ≤ L := (le_max_left _ _).trans hnum.L_large
  have hLone : 1 ≤ L := by linarith
  have hLL₀ : L₀ ≤ L := (le_max_right _ _).trans hnum.L_large
  have hx0 : 0 ≤ x := (div_nonneg (Real.sqrt_nonneg X) (by norm_num)).trans hxlo
  have hLx : (h : ℝ) ≤ x := hhmax.trans (hnum.gap_upper.trans hxlo)
  have hPstart : Real.exp (L ^ A₀) ≤ x := hnum.prefix_lower.trans hxlo
  let P := completionPrimes L
  have hmain : ‖pPrefix fMinus fPlus h ℓ r x‖ ≤
      Cₚ * (1 + B₀) * x * L ^ (-τ) +
        4 * ((⌊x⌋₊ + h : ℕ) : ℝ) / (⌊L⌋₊ : ℝ) := by
    rcases hactive with hlower | hupper
    · have hpower := powerCompletion_unitBoundedMultiplicative fMinus hfMinus P
      have hactivePower := powerCompletion_fullyActive hlower P
      have hpotPower := powerCompletion_powerOnReserveInterval_of_fullyActive
        hfMinus.2.1 hlower hnum.small_primes.le hnum.supply_upper
      apply pPrefix_completion_transfer_lower fMinus fPlus hfMinus hfPlus L x hLone h ℓ r
        (Cₚ * (1 + B₀) * x * L ^ (-τ))
      intro ω
      have hrandom := randomCompletion_unitBoundedMultiplicative fPlus hfPlus P ω
      have hpotRandom := randomCompletion_powerOnReserveInterval fPlus hfPlus.2.1 L ω
      apply hPbound L hLL₀ x hPstart h ℓ r hh hhmax hℓ hℓmax
        (powerCompletion fMinus P) (randomCompletion fPlus P ω)
        hpower hrandom hpotPower hpotRandom B₀ hB₀
      intro η hηlo hηhi
      exact Or.inl (hsiX (powerCompletion fMinus P) ϑ hpower hactivePower haway
        x hxlo hxhi η hηlo hηhi)
    · have hpower := powerCompletion_unitBoundedMultiplicative fPlus hfPlus P
      have hactivePower := powerCompletion_fullyActive hupper P
      have hpotPower := powerCompletion_powerOnReserveInterval_of_fullyActive
        hfPlus.2.1 hupper hnum.small_primes.le hnum.supply_upper
      apply pPrefix_completion_transfer_upper fMinus fPlus hfMinus hfPlus L x hLone h ℓ r
        (Cₚ * (1 + B₀) * x * L ^ (-τ))
      intro ω
      have hrandom := randomCompletion_unitBoundedMultiplicative fMinus hfMinus P ω
      have hpotRandom := randomCompletion_powerOnReserveInterval fMinus hfMinus.2.1 L ω
      apply hPbound L hLL₀ x hPstart h ℓ r hh hhmax hℓ hℓmax
        (randomCompletion fMinus P ω) (powerCompletion fPlus P)
        hrandom hpower hpotRandom hpotPower B₀ hB₀
      intro η hηlo hηhi
      exact Or.inr (hsiX (powerCompletion fPlus P) ϑ hpower hactivePower haway
        x hxlo hxhi η hηlo hηhi)
  have herr := topPrefix_completion_error hLtwo hx0 hLx
  have hinv := topPrefix_inverse_le_saving hLone (show τ ≤ 1 by linarith)
  have herr' : 16 * x / L ≤ 16 * x * L ^ (-τ) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  calc
    ‖pPrefix fMinus fPlus h ℓ r x‖ ≤ Cₚ * (1 + B₀) * x * L ^ (-τ) +
        4 * ((⌊x⌋₊ + h : ℕ) : ℝ) / (⌊L⌋₊ : ℝ) := hmain
    _ ≤ Cₚ * (1 + B₀) * x * L ^ (-τ) + 16 * x / L := add_le_add (le_refl _) herr
    _ ≤ Cₚ * (1 + B₀) * x * L ^ (-τ) + 16 * x * L ^ (-τ) :=
      add_le_add (le_refl _) herr'
    _ = C * x * Real.exp (-(b * τ * Real.sqrt (lam X))) := by
      rw [← topPrefix_saving_eq b τ X]
      dsimp [C, L]
      ring

/-- The correlation reduction has exactly Proposition P
as its remaining analytic input. -/
theorem activePrefixBound_of_propP (hprim : PrimeDistanceInput) (hP : PropP) :
    ActivePrefixBound :=
  activePrefixBound_of_si_propP (shortIntervalInput_of_mrt hprim) hP

end
end LambertDigits.Correlation.Construction
