import LambertDigits.Binary.TruncationBudget
import LambertDigits.Binary.FourierTruncation
import LambertDigits.Foundations.Canonical.Binary.ProxyCircle
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Convergence of the actual truncated Poisson circle models

A fixed possible type is eventually unchanged. For Fourier convergence we
first sum the whole bilateral column orbit. The uniform orbit budget then
supplies the integrable type majorant `π_T D_*(T)`; no pointwise column
majorant or first absolute moment of the rational weights is assumed.
-/

noncomputable section
open Filter Finset
open scoped BigOperators Topology NNReal Classical

namespace LambertDigits.Binary

theorem typeWeight_cut_eq_of_bounds {a : ℕ} (d : GeneralLocalData a)
    (sites : Finset ℕ) (k : ℕ) (T : LocalType)
    (hsite : ∀ p ∈ T.1.support, p ∉ d.S₀ → p ∈ sites)
    (hval : ∀ p ∈ d.S₀ ∪ T.1.support, T.1 p ≤ k) :
    typeWeight (d.cut sites k) T = typeWeight d T := by
  unfold typeWeight
  dsimp only [GeneralLocalData.cut]
  congr 1
  · apply prod_congr rfl
    intro p hp
    rw [if_pos (hval p (mem_union.mpr (Or.inl hp)))]
  · apply prod_congr rfl
    intro p hp
    have hpk : p ∈ sites ∧ T.1 p ≤ k :=
      ⟨hsite p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2,
        hval p (mem_union.mpr (Or.inr (mem_sdiff.mp hp).1))⟩
    simp [hpk]

/-- A fixed possible type is exactly retained by all sufficiently large
prime and valuation cutoffs along the explicit diagonal `k=2P`. -/
theorem typeWeight_cut_diagonal_eventually_eq {a : ℕ} (d : GeneralLocalData a)
    (T : LocalType) (hprime : ∀ p ∈ T.1.support, Nat.Prime p) :
    ∀ᶠ P : ℕ in atTop, typeWeight (d.cut P.primesLE (2 * P)) T = typeWeight d T := by
  filter_upwards [eventually_ge_atTop
    (max (T.1.support.sup id) ((d.S₀ ∪ T.1.support).sup (fun p => T.1 p)))] with P hP
  apply typeWeight_cut_eq_of_bounds
  · intro p hp hpS
    apply Nat.mem_primesLE.mpr
    exact ⟨(Finset.le_sup (f := id) hp).trans ((le_max_left _ _).trans hP), hprime p hp⟩
  · intro p hp
    have hv : T.1 p ≤ P :=
      (Finset.le_sup (f := fun p => T.1 p) hp).trans ((le_max_right _ _).trans hP)
    omega

def cutFourierSlice {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k ψ : ℕ) (h : ℤ) (ρ : Fin r) (T : LocalType) : ℂ :=
  ∑' j : ℤ, (proxyFourierTerm d ψ h (j, ρ, T) -
    proxyFourierTerm (d.cut sites k) ψ h (j, ρ, T))

theorem proxyJump_sub_cut {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k : ℕ) (i : ProxyIndex r) :
    proxyJump d i - proxyJump (d.cut sites k) i =
      ((c ^ r : ℕ) : ℝ) ^ (-i.1) * cutDifference d sites k i.2.1 i.2.2 := by
  unfold proxyJump cutDifference
  ring

/-- The Fourier error of one coordinate is controlled by its circle distance. -/
theorem norm_proxyFourierTerm_sub_cut_le {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (sites : Finset ℕ) (k ψ : ℕ) (h : ℤ) (i : ProxyIndex r) :
    ‖proxyFourierTerm d ψ h i - proxyFourierTerm (d.cut sites k) ψ h i‖ ≤
      ((2 * Real.pi * |(h : ℝ)|) * ((t : ℝ) / r)) *
        typeDensity d (phasePeriod r t) i.2.2 *
          circleOrbitNorm (c ^ r) (cutDifference d sites k i.2.1 i.2.2) (-i.1) := by
  have hphase : ‖LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyJump d i) -
      LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyJump (d.cut sites k) i)‖ ≤
      (2 * Real.pi * |(h : ℝ)|) *
        circleOrbitNorm (c ^ r) (cutDifference d sites k i.2.1 i.2.2) (-i.1) := by
    rw [norm_phaseChar_difference, ← mul_sub, proxyJump_sub_cut]
    exact norm_phaseChar_int_mul_sub_one_le_circle h _
  have heq : proxyFourierTerm d ψ h i - proxyFourierTerm (d.cut sites k) ψ h i =
      (proxyRate d ψ i : ℂ) * (LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyJump d i) -
        LambertDigits.Digits.Laws.phaseChar ((h : ℝ) * proxyJump (d.cut sites k) i)) := by
    simp only [proxyFourierTerm, proxyRate_cut]
    ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (NNReal.coe_nonneg _)]
  have hnonneg : 0 ≤ (2 * Real.pi * |(h : ℝ)|) *
      circleOrbitNorm (c ^ r) (cutDifference d sites k i.2.1 i.2.2) (-i.1) := by
    unfold circleOrbitNorm
    positivity
  calc
    _ ≤ (proxyRate d ψ i : ℝ) * ((2 * Real.pi * |(h : ℝ)|) *
        circleOrbitNorm (c ^ r) (cutDifference d sites k i.2.1 i.2.2) (-i.1)) :=
      mul_le_mul_of_nonneg_left hphase (NNReal.coe_nonneg _)
    _ ≤ (((t : ℝ) / r) * typeDensity d (phasePeriod r t) i.2.2) *
        ((2 * Real.pi * |(h : ℝ)|) *
          circleOrbitNorm (c ^ r) (cutDifference d sites k i.2.1 i.2.2) (-i.1)) :=
      mul_le_mul_of_nonneg_right (proxyRate_le_density d ψ i) hnonneg
    _ = _ := by ring

/-- After summing all columns, the common majorant depends only on the type
height and is uniform in both cutoffs and in the subcell. -/
theorem exists_cutFourierSlice_bound {c r t : ℕ} (d : GeneralLocalData (c ^ t))
    (hc : 2 ≤ c) (hr : 1 ≤ r) (hq : 0 < phasePeriod r t) (ψ : ℕ) (h : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (sites : Finset ℕ) (k : ℕ) (ρ : Fin r) (T : LocalType),
      ‖cutFourierSlice d sites k ψ h ρ T‖ ≤
        C * (typeDensity d (phasePeriod r t) T * typeHeight T) := by
  obtain ⟨K, hK, hbound⟩ := exists_uniform_cut_orbit_budget d hc hr
  let A : ℝ := (2 * Real.pi * |(h : ℝ)|) * ((t : ℝ) / r)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A * K, mul_nonneg hA hK, ?_⟩
  intro sites k ρ T
  by_cases hzero : typeDensity d (phasePeriod r t) T = 0
  · simp [cutFourierSlice, proxyFourierTerm, proxyRate, typeDensity_cut, hzero]
  · have hp : ∀ p ∈ T.1.support, Nat.Prime p :=
      fun p hp => typeDensity_ne_zero_support_prime d hq hzero hp
    obtain ⟨hs, hsum⟩ := hbound sites k ρ T hp
    let F : ℤ → ℝ := fun j =>
      circleOrbitNorm (c ^ r) (cutDifference d sites k ρ T) (-j)
    have hsF : Summable F := hs.comp_injective (Equiv.neg ℤ).injective
    have hsumF : (∑' j : ℤ, F j) ≤ K * typeHeight T := by
      rw [show (∑' j : ℤ, F j) = ∑' j : ℤ,
        circleOrbitNorm (c ^ r) (cutDifference d sites k ρ T) j from
          (Equiv.neg ℤ).tsum_eq (circleOrbitNorm (c ^ r) (cutDifference d sites k ρ T))]
      exact hsum
    have hdom : Summable (fun j : ℤ =>
        (A * typeDensity d (phasePeriod r t) T) * F j) := hsF.mul_left _
    have hnorm : Summable (fun j : ℤ =>
        ‖proxyFourierTerm d ψ h (j, ρ, T) -
          proxyFourierTerm (d.cut sites k) ψ h (j, ρ, T)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun j => norm_proxyFourierTerm_sub_cut_le d sites k ψ h (j, ρ, T)) hdom
    unfold cutFourierSlice
    calc
      _ ≤ ∑' j : ℤ, ‖proxyFourierTerm d ψ h (j, ρ, T) -
          proxyFourierTerm (d.cut sites k) ψ h (j, ρ, T)‖ :=
        norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' j : ℤ, (A * typeDensity d (phasePeriod r t) T) * F j :=
        hnorm.tsum_le_tsum (fun j =>
          norm_proxyFourierTerm_sub_cut_le d sites k ψ h (j, ρ, T)) hdom
      _ = (A * typeDensity d (phasePeriod r t) T) * ∑' j : ℤ, F j := tsum_mul_left
      _ ≤ (A * typeDensity d (phasePeriod r t) T) * (K * typeHeight T) :=
        mul_le_mul_of_nonneg_left hsumF (mul_nonneg hA (typeDensity_nonneg d _ _))
      _ = _ := by ring

/-- For one fixed type the complete column error is eventually zero. -/
theorem cutFourierSlice_diagonal_eventually_zero {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hq : 0 < phasePeriod r t)
    (ψ : ℕ) (h : ℤ) (ρ : Fin r) (T : LocalType) :
    ∀ᶠ P : ℕ in atTop, cutFourierSlice d P.primesLE (2 * P) ψ h ρ T = 0 := by
  by_cases hzero : typeDensity d (phasePeriod r t) T = 0
  · exact Eventually.of_forall (fun P => by
      simp [cutFourierSlice, proxyFourierTerm, proxyRate, typeDensity_cut, hzero])
  · have hp : ∀ p ∈ T.1.support, Nat.Prime p :=
      fun p hp => typeDensity_ne_zero_support_prime d hq hzero hp
    filter_upwards [typeWeight_cut_diagonal_eventually_eq d T hp] with P hP
    simp only [cutFourierSlice, proxyFourierTerm, proxyRate_cut, proxyJump, hP, sub_self,
      tsum_zero]

/-- Tannery's theorem is applied over literal types after the entire column
orbit has been summed. -/
theorem cutFourierSlice_tsum_diagonal_tendsto_zero {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r)
    (hq : 0 < phasePeriod r t) (ψ : ℕ) (h : ℤ) (ρ : Fin r) :
    Tendsto (fun P : ℕ => ∑' T : LocalType,
      cutFourierSlice d P.primesLE (2 * P) ψ h ρ T) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_cutFourierSlice_bound d hc hr hq ψ h
  let f : ℕ → LocalType → ℂ := fun P T => cutFourierSlice d P.primesLE (2 * P) ψ h ρ T
  let bound : LocalType → ℝ := fun T => C * (typeDensity d (phasePeriod r t) T * typeHeight T)
  have hab (T : LocalType) : Tendsto (fun P => f P T) atTop (𝓝 (0 : ℂ)) := by
    have heq : (fun P : ℕ => f P T) =ᶠ[atTop] (fun _ => (0 : ℂ)) :=
      cutFourierSlice_diagonal_eventually_zero d hq ψ h ρ T
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)).congr' heq.symm
  have hb : ∀ᶠ P : ℕ in atTop, ∀ T : LocalType, ‖f P T‖ ≤ bound T :=
    Eventually.of_forall (fun P T => hbound P.primesLE (2 * P) ρ T)
  have hlim := tendsto_tsum_of_dominated_convergence
    (f := f) (g := fun _ => (0 : ℂ)) (bound := bound)
    ((typeDensity_height_summable d hq).mul_left C) hab hb
  simpa only [tsum_zero] using hlim

private def proxyTypeOrderEquiv (r : ℕ) : ProxyIndex r ≃ Fin r × LocalType × ℤ where
  toFun i := (i.2.1, i.2.2, i.1)
  invFun i := (i.2.2, i.1, i.2.1)
  left_inv i := by rfl
  right_inv i := by rfl

/-- An absolutely convergent proxy sum may be grouped by subcell and type,
with its whole column sum innermost. -/
theorem tsum_proxyIndex_type_order {r : ℕ} {f : ProxyIndex r → ℂ} (hf : Summable f) :
    (∑' i : ProxyIndex r, f i) = ∑' ρ : Fin r, ∑' T : LocalType, ∑' j : ℤ, f (j, ρ, T) := by
  let e := proxyTypeOrderEquiv r
  have hprod : Summable (fun x : Fin r × LocalType × ℤ => f (x.2.2, x.1, x.2.1)) :=
    hf.comp_injective e.symm.injective
  calc
    _ = ∑' x : Fin r × LocalType × ℤ, f (x.2.2, x.1, x.2.1) :=
      (e.symm.tsum_eq f).symm
    _ = ∑' ρ : Fin r, ∑' x : LocalType × ℤ, f (x.2, ρ, x.1) := hprod.tsum_prod
    _ = _ := tsum_congr (fun ρ => (hprod.prod_factor ρ).tsum_prod)

/-- Convergence of the full, absolutely convergent Fourier exponent. -/
theorem proxyFourierExponent_cut_diagonal_tendsto {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (ψ : ℕ) (h : ℤ) :
    Tendsto (fun P : ℕ => ∑' i : ProxyIndex r,
      proxyFourierTerm (d.cut P.primesLE (2 * P)) ψ h i) atTop
      (𝓝 (∑' i : ProxyIndex r, proxyFourierTerm d ψ h i)) := by
  have hq := phasePeriod_pos (r := r) ht
  have hs := proxy_fourier_summable d hc hr ht ψ h
  have hscut (P : ℕ) := proxy_fourier_summable (d.cut P.primesLE (2 * P)) hc hr ht ψ h
  have hsumlim : Tendsto (fun P : ℕ => ∑ ρ : Fin r, ∑' T : LocalType,
      cutFourierSlice d P.primesLE (2 * P) ψ h ρ T) atTop (𝓝 (0 : ℂ)) := by
    simpa only [sum_const_zero] using
      (tendsto_finsetSum (x := atTop) (univ : Finset (Fin r))
        (fun ρ _ => cutFourierSlice_tsum_diagonal_tendsto_zero d hc hr hq ψ h ρ))
  have hdiff : Tendsto (fun P : ℕ =>
      (∑' i : ProxyIndex r, proxyFourierTerm d ψ h i) -
        ∑' i : ProxyIndex r, proxyFourierTerm (d.cut P.primesLE (2 * P)) ψ h i)
      atTop (𝓝 (0 : ℂ)) := by
    convert hsumlim using 1
    funext P
    rw [← hs.tsum_sub (hscut P), tsum_proxyIndex_type_order (hs.sub (hscut P)), tsum_fintype]
    rfl
  have hfinal := (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
    ∑' i : ProxyIndex r, proxyFourierTerm d ψ h i) atTop
      (𝓝 (∑' i : ProxyIndex r, proxyFourierTerm d ψ h i))).sub hdiff
  simpa only [sub_sub_self, sub_zero] using hfinal

/-- Fourier convergence of the literal cutoff probability laws. -/
theorem proxyCircleMeasure_cut_diagonal_fourier_tendsto {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (ψ : ℕ) (h : ℤ) :
    Tendsto (fun P : ℕ => LambertDigits.Digits.Laws.circleFourier
      (proxyCircleMeasure (r := r) (d.cut P.primesLE (2 * P)) ψ) h) atTop
      (𝓝 (LambertDigits.Digits.Laws.circleFourier (proxyCircleMeasure (r := r) d ψ) h)) := by
  have hh := (Complex.continuous_exp.tendsto _).comp
    (proxyFourierExponent_cut_diagonal_tendsto d hc hr ht ψ h)
  simpa only [proxyCircleMeasure_fourier _ hc hr ht ψ h, Function.comp_def] using hh

/-- The actual truncated Poisson circle models converge weakly to the full
model, with no correlation assumption. -/
theorem proxyCircleLaw_cut_diagonal_tendsto {c r t : ℕ}
    (d : GeneralLocalData (c ^ t)) (hc : 2 ≤ c) (hr : 1 ≤ r) (ht : 1 ≤ t) (ψ : ℕ) :
    Tendsto (fun P : ℕ => proxyCircleLaw (r := r) (d.cut P.primesLE (2 * P)) ψ) atTop
      (𝓝 (proxyCircleLaw (r := r) d ψ)) := by
  apply LambertDigits.Digits.Laws.finiteMeasure_tendsto_of_circleFourier
  intro h
  exact proxyCircleMeasure_cut_diagonal_fourier_tendsto d hc hr ht ψ h

#print axioms typeWeight_cut_diagonal_eventually_eq
#print axioms exists_cutFourierSlice_bound
#print axioms cutFourierSlice_tsum_diagonal_tendsto_zero
#print axioms proxyFourierExponent_cut_diagonal_tendsto
#print axioms proxyCircleLaw_cut_diagonal_tendsto

end LambertDigits.Binary
