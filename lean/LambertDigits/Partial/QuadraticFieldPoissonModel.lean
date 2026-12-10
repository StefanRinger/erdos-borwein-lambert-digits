import LambertDigits.Partial.QuadraticFieldModel

/-! # The printed Poisson rates of the actual quadratic model

The unit density is taken from the literal ideal-divisor coefficient,
after removing its full power of three. For degree two the phase condition
is trivial, and every allowed original coordinate has rate pi_u / r. -/

noncomputable section
open Filter Finset
open scoped Classical NumberField Topology
set_option backward.isDefEq.respectTransparency false
universe u
namespace LambertDigits.Partial

variable (K : Type u) [Field K] [NumberField K]

/-- Paper: cor:galois-ternary (Corollary G.6), the density of the
literal original unit mark U = g_K / 3^v_3(g_K). Its natural-limit
interpretation is proved by `quadraticUnitProportionTendsto`.
-/
def quadraticUnitDensity (u : ℤ) : ℝ :=
  LambertDigits.Resonance.ZeroBlocks.supportDensity (fun n =>
    if (ordCompl[3] (LambertDigits.Applications.Classical.idealDivisorCount K n) : ℤ) = u then 1 else 0)

/-- Paper: cor:galois-ternary (Corollary G.6), the phase-mark density
of the actual quadratic data is exactly the printed unit density.
-/
theorem quadraticMarkDensity (hdegree : Module.finrank ℚ K = 2)
    (r : ℕ) (u φ : ℤ) :
    (quadraticIdealData K hdegree).markDensity r u φ =
      quadraticUnitDensity K u := by
  unfold LambertDigits.NumberFields.Galois.PartiallyActiveData.markDensity quadraticUnitDensity
  apply LambertDigits.Resonance.ZeroBlocks.supportDensity_congr
  intro n hn
  rw [quadraticIdealDataUnitMark K hdegree hn]
  simp

/-- Paper: cor:galois-ternary (Corollary G.6), pi_u is a genuine
natural density of the original unit-mark event, not only a lower density.
-/
theorem quadraticUnitProportionTendsto (hdegree : Module.finrank ℚ K = 2)
    (u : ℤ) :
    Tendsto (LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n =>
      (ordCompl[3] (LambertDigits.Applications.Classical.idealDivisorCount K n) : ℤ) = u))
      atTop (𝓝 (quadraticUnitDensity K u)) := by
  have h := (quadraticIdealData K hdegree).markProportion_tendsto 1 u 0
  rw [quadraticMarkDensity K hdegree] at h
  convert h using 1
  funext N
  unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion
  congr 2
  apply congrArg Finset.card
  ext n
  simp only [mem_filter]
  by_cases hn : n ∈ Ioc 0 N
  · simp only [hn, true_and]
    rw [quadraticIdealDataUnitMark K hdegree (mem_Ioc.mp hn).1]
    simp
  · simp [hn]

/-- Paper: cor:galois-ternary (Corollary G.6), the literal mean
pi_u / r of every original Poisson coordinate in column j+1 and subcell
rho, independently of the position phase.
-/
theorem quadraticPoissonRate (hdegree : Module.finrank ℚ K = 2)
    (r ψ j : ℕ) (ρ : Fin r) (u : ℤ) (hu : u ≠ 0)
    (hcoprime : Nat.Coprime u.natAbs 3) :
    (quadraticIdealData K hdegree).rate r ψ (j, ρ, u) =
      Real.toNNReal (quadraticUnitDensity K u / (r : ℝ)) := by
  rw [LambertDigits.NumberFields.Galois.PartiallyActiveData.rate, if_pos ⟨hu, hcoprime⟩,
    quadraticMarkDensity K hdegree]
  congr 1
  push_cast
  ring

/-- Paper: cor:galois-ternary (Corollary G.6), only positive original
unit marks have positive density. This removes the zero-rate auxiliary
integer coordinates from the printed Poisson description.
-/
theorem quadraticUnitDensityZeroOfNonpositive
    (hdegree : Module.finrank ℚ K = 2) (u : ℤ) (hu : u ≤ 0) :
    quadraticUnitDensity K u = 0 := by
  have hzero : LambertDigits.Resonance.ZeroBlocks.predicateProportion (fun n =>
      (ordCompl[3] (LambertDigits.Applications.Classical.idealDivisorCount K n) : ℤ) = u) =
      fun _ => 0 := by
    funext N
    unfold LambertDigits.Resonance.ZeroBlocks.predicateProportion
    rw [div_eq_zero_iff]
    left
    norm_cast
    apply Finset.card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro n hn heq
    have hpos : (0 : ℤ) <
        (ordCompl[3] (LambertDigits.Applications.Classical.idealDivisorCount K n) : ℕ) := by
      exact_mod_cast Nat.ordCompl_pos 3
        (LambertDigits.Applications.Classical.idealDivisorCount_pos K (mem_Ioc.mp hn).1).ne'
    push_cast at hpos heq
    omega
  have h := quadraticUnitProportionTendsto K hdegree u
  rw [hzero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- Paper: cor:galois-ternary (Corollary G.6), the original Poisson
coordinates at nonpositive marks have rate zero.
-/
theorem quadraticPoissonRateZeroOfNonpositive
    (hdegree : Module.finrank ℚ K = 2) (r ψ j : ℕ) (ρ : Fin r)
    (u : ℤ) (hu : u ≤ 0) :
    (quadraticIdealData K hdegree).rate r ψ (j, ρ, u) = 0 := by
  unfold LambertDigits.NumberFields.Galois.PartiallyActiveData.rate
  split_ifs
  · rw [quadraticMarkDensity K hdegree,
      quadraticUnitDensityZeroOfNonpositive K hdegree u hu]
    simp
  · rfl

/-- Paper: cor:galois-ternary (Corollary G.6), the complete literal
Poisson rate: pi_u / r for positive marks coprime to three, zero otherwise.
-/
theorem quadraticPoissonRateExact (hdegree : Module.finrank ℚ K = 2)
    (r ψ j : ℕ) (ρ : Fin r) (u : ℤ) :
    (quadraticIdealData K hdegree).rate r ψ (j, ρ, u) =
      if 0 < u ∧ Nat.Coprime u.natAbs 3 then
        Real.toNNReal (quadraticUnitDensity K u / (r : ℝ)) else 0 := by
  by_cases hu : 0 < u
  · by_cases hc : Nat.Coprime u.natAbs 3
    · rw [if_pos ⟨hu, hc⟩]
      exact quadraticPoissonRate K hdegree r ψ j ρ u (ne_of_gt hu) hc
    · simp [LambertDigits.NumberFields.Galois.PartiallyActiveData.rate, hc]
  · rw [quadraticPoissonRateZeroOfNonpositive K hdegree r ψ j ρ u (le_of_not_gt hu)]
    simp [hu]

end LambertDigits.Partial

#print axioms LambertDigits.Partial.quadraticMarkDensity
#print axioms LambertDigits.Partial.quadraticUnitProportionTendsto
#print axioms LambertDigits.Partial.quadraticPoissonRate
#print axioms LambertDigits.Partial.quadraticUnitDensityZeroOfNonpositive
#print axioms LambertDigits.Partial.quadraticPoissonRateZeroOfNonpositive
#print axioms LambertDigits.Partial.quadraticPoissonRateExact
