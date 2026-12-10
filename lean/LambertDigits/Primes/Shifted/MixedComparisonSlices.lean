import LambertDigits.Primes.Shifted.MixedPatternIntegrality
import LambertDigits.Primes.Shifted.MixedComparisonGrowth
import LambertDigits.Primes.Shifted.SmallSliceFinite

/-! # The mixed comparison isolates the coefficients on unit indices

The second divisor kernel vanishes only at the unit centers. It is
retained in both complete filters and in every off-center coefficient.
-/

noncomputable section
open Filter Finset LambertDigits.Pisot.Geometry LambertDigits.Divisors
open scoped Classical BigOperators Topology
namespace LambertDigits.Primes.Shifted
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- A coefficient supported away from units has zero top slice at
every positive unit center. -/
theorem sliceSum_zero_on_unit_centers {e : ℕ → ℤ} {d m p v : ℕ}
    (he : ∀ a : ℕ, 0<a → Nat.Coprime a d → e a=0)
    (hmd : Nat.Coprime m d) : LambertDigits.Thin.sliceSum e p v m=0 := by
  unfold LambertDigits.Thin.sliceSum
  apply sum_eq_zero
  intro a ha
  have had := (mem_filter.mp ha).1
  exact he a (Nat.pos_of_mem_divisors had)
    (hmd.of_dvd_left (Nat.dvd_of_mem_divisors had))

/-- The actual first-comparison kernel difference is absolutely summable. -/
theorem comparison_difference_summable {β α : ℝ} (hβ : IsPisot β)
    (hα : 0<α) {c : ℕ → ℤ} (hc : HasLargeDivisorMoment c α)
    (χ : ℤ → ℤ) (hχ : ∀ z, |(χ z : ℝ)|≤1)
    (d j : ℕ) {m p v : ℕ} (hm : 0<m) (hp : p.Prime)
    (hv : 1≤v) (hmv : m.factorization p=v) :
    Summable (fun h : ℤ=>traceKernel hβ (h+(j : ℤ))*
      (comparisonCoefficientDifference c χ d m p v h : ℝ)) := by
  obtain ⟨B,hB,k,hbound⟩ := comparison_difference_polynomial_growth hα hc χ
    (by norm_num : (0 : ℝ)<1) hχ
  exact traceKernel_mul_summable_of_polynomial hβ _
    (show 0≤B*((m : ℝ)+2)^k by positivity) k
    (hbound d m p v hm hp hv hmv) j

/-- The mixed difference is the difference of the two combined
literal filters, with both summands kept together. -/
theorem mixed_comparison_filter_difference {β α : ℝ} (hβ : IsPisot β)
    (hα : 0<α) {c e : ℕ → ℤ}
    (hc : HasLargeDivisorMoment c α) (he : HasLargeDivisorMoment e α)
    (χ ψ : ℤ → ℤ) (hχ : ∀ z, |(χ z : ℝ)|≤1) (hψ : ∀ z, |(ψ z : ℝ)|≤1)
    (d j : ℕ) {m p v : ℕ} (hm : 0<m) (hp : p.Prime)
    (hv : 1≤v) (hmv : m.factorization p=v) :
    (∑' h : ℤ, traceKernel hβ (h+(j : ℤ))*(mixedComparisonDifference c e χ ψ d m p v h : ℝ)) =
      (patternTraceFilter hβ c (baseResidues m) (comparisonDivisor m (centerShift p v)) χ d j+
        patternTraceFilter hβ e (baseResidues m) (comparisonDivisor m (centerShift p v)) ψ d j)-
      (patternTraceFilter hβ c (changedResidues m p v) (comparisonDivisor m (centerShift p v)) χ d j+
        patternTraceFilter hβ e (changedResidues m p v) (comparisonDivisor m (centerShift p v)) ψ d j) := by
  simp only [mixedComparisonDifference, Int.cast_add, mul_add]
  rw [(comparison_difference_summable hβ hα hc χ hχ d j hm hp hv hmv).tsum_add
    (comparison_difference_summable hβ hα he ψ hψ d j hm hp hv hmv)]
  rw [comparison_filter_difference hβ hα hc χ (by norm_num) hχ d j hm hp hv hmv,
    comparison_filter_difference hβ hα he ψ (by norm_num) hψ d j hm hp hv hmv]
  ring

/-- Fibonacci subsums: field membership of the combined two-kernel
series forces arbitrarily small logarithmic slices of its unit part.
-/
theorem small_slices_of_mixed_field {β α : ℝ} (hβ : IsPisot β)
    {c e : ℕ → ℤ} (hα : 0<α) (hα1 : α≤1)
    (hc : HasLargeDivisorMoment c α) (he : HasLargeDivisorMoment e α)
    (hcb : ∀ a, |(c a : ℝ)|≤1) (heb : ∀ a, |(e a : ℝ)|≤1)
    (χ ψ : ℤ → ℤ) (d : ℕ) (hd : 0<d)
    (hχp : Function.Periodic χ (d : ℤ)) (hψp : Function.Periodic ψ (d : ℤ))
    (hχ : ∀ z, |(χ z : ℝ)|≤1) (hψ : ∀ z, |(ψ z : ℝ)|≤1)
    (hχunit : ∀ z : ZMod d, IsUnit z → χ (z.val : ℤ)≠0)
    (heunit : ∀ a : ℕ, 0<a → Nat.Coprime a d → e a=0)
    (hx : betaSeries β (fun n : ℕ=>χ (n : ℤ)*fullDivisorSum c n+ψ (n : ℤ)*fullDivisorSum e n) ∈
      IntermediateField.adjoin ℚ ({β} : Set ℝ)) : HasEventuallySmallLogSlices c d := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨q,hq,hint⟩ := two_pattern_integrality_of_field hβ hα hα1 hc he χ ψ d hd
    hχp hψp hχ hψ hx
  let I : ℕ → Type := fun m=>{pv : ℕ×ℕ // Nat.Coprime m d ∧
    pv.1.Prime ∧ 1≤pv.2 ∧ m.factorization pv.1=pv.2}
  let δ : (m : ℕ) → I m → ℤ → ℤ :=
    fun m i h=>mixedComparisonDifference c e χ ψ d m i.val.1 i.val.2 h
  have hgrowth : ∀ κ : ℝ, 0<κ → ∃ C : ℝ, 0<C ∧
      ∀ m : ℕ, 0<m → ∀ i : I m, ∀ h : ℤ,
        |(δ m i h : ℝ)|≤C*((m : ℝ)+2)^κ*(1+(h.natAbs : ℝ))^κ := by
    intro κ hκ
    obtain ⟨C,hC,hb⟩ := mixed_comparison_subpolynomial c e χ ψ hcb heb hχ hψ hκ
    exact ⟨C,hC,fun m hm i h=>hb d m i.val.1 i.val.2 hm i.property.2.1
      i.property.2.2.1 i.property.2.2.2 h⟩
  intro ε hε
  filter_upwards [subpolynomial_window_isolation hβ hq δ hgrowth hε] with m hiso
  intro hm hmd p v hp hv hmv hlarge
  let i : I m := ⟨(p,v),hmd,hp,hv,hmv⟩
  have hz : δ m i 0=0 := by
    apply hiso i ((p^v : ℕ) : ℝ) hlarge
    · intro h hh hwindow
      have hw : 3*h.natAbs<p^v := by exact_mod_cast hwindow
      dsimp only [δ, i, mixedComparisonDifference, comparisonCoefficientDifference]
      rw [comparison_coefficients_agree c χ hm hmd hp hv hmv h hh hw,
        comparison_coefficients_agree e ψ hm hmd hp hv hmv h hh hw]
      ring
    · intro j hj
      let D := comparisonDivisor m (centerShift p v)
      have hD (h : ℤ) : 0<D h := comparisonDivisor_pos hm _ h
      have hpm : p∣m := (hp.dvd_iff_one_le_factorization hm.ne').mpr (by omega)
      have hbound (h : ℤ) : (D h : ℝ)≤(8*((m : ℝ)+2)^6)*(1+(h.natAbs : ℝ))^6 :=
        comparisonDivisor_real_bound hm hp hv hmv h
      obtain ⟨z,hz⟩ := hint (baseResidues m) (baseResidues_compatible m) D hD
        (fun h a ha=>base_pattern_divisor_bound m (centerShift p v) h a ha)
        (8*((m : ℝ)+2)^6) (by positivity) 6 hbound j
      obtain ⟨z',hz'⟩ := hint (changedResidues m p v) (changedResidues_compatible m p v) D hD
        (fun h a ha=>changed_pattern_divisor_bound m p v hp hpm h a ha)
        (8*((m : ℝ)+2)^6) (by positivity) 6 hbound j
      refine ⟨z-z',?_⟩
      change (q : ℝ)*(∑' h : ℤ, traceKernel hβ (h+(j : ℤ))*
        (mixedComparisonDifference c e χ ψ d m p v h : ℝ)) = _
      rw [mixed_comparison_filter_difference hβ hα hc he χ ψ hχ hψ d j hm hp hv hmv,
        mul_sub, hz, hz', Int.cast_sub]
  change mixedComparisonDifference c e χ ψ d m p v 0=0 at hz
  rw [mixedComparisonDifference, comparisonCoefficientDifference,
    comparison_coefficients_center_sub c χ hm hmd hp hv hmv,
    comparisonCoefficientDifference,
    comparison_coefficients_center_sub e ψ hm hmd hp hv hmv,
    sliceSum_zero_on_unit_centers heunit hmd, mul_zero, add_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (hχunit (baseResidues m d) (baseResidues_isUnit m d hmd))

/-- Fibonacci subsums: the unit-supported bounded component of
a two-kernel moment series in the Pisot field has finite support.
-/
theorem finite_unit_support_of_mixed_field {β α : ℝ} (hβ : IsPisot β)
    {c e : ℕ → ℤ} (hα : 0<α) (hα1 : α≤1)
    (hc : HasLargeDivisorMoment c α) (he : HasLargeDivisorMoment e α)
    (hcb : ∀ a, |(c a : ℝ)|≤1) (heb : ∀ a, |(e a : ℝ)|≤1)
    (χ ψ : ℤ → ℤ) (d : ℕ) (hd : 0<d)
    (hχp : Function.Periodic χ (d : ℤ)) (hψp : Function.Periodic ψ (d : ℤ))
    (hχ : ∀ z, |(χ z : ℝ)|≤1) (hψ : ∀ z, |(ψ z : ℝ)|≤1)
    (hχunit : ∀ z : ZMod d, IsUnit z → χ (z.val : ℤ)≠0)
    (hcunit : ∀ a : ℕ, 0<a → c a≠0 → Nat.Coprime a d)
    (heunit : ∀ a : ℕ, 0<a → Nat.Coprime a d → e a=0)
    (hx : betaSeries β (fun n : ℕ=>χ (n : ℤ)*fullDivisorSum c n+ψ (n : ℤ)*fullDivisorSum e n) ∈
      IntermediateField.adjoin ℚ ({β} : Set ℝ)) : (Function.support c).Finite :=
  finite_support_of_small_slices hcunit (small_slices_of_mixed_field hβ hα hα1 hc he
    hcb heb χ ψ d hd hχp hψp hχ hψ hχunit heunit hx)

end LambertDigits.Primes.Shifted
#print axioms LambertDigits.Primes.Shifted.sliceSum_zero_on_unit_centers
#print axioms LambertDigits.Primes.Shifted.comparison_difference_summable
#print axioms LambertDigits.Primes.Shifted.mixed_comparison_filter_difference
#print axioms LambertDigits.Primes.Shifted.small_slices_of_mixed_field
#print axioms LambertDigits.Primes.Shifted.finite_unit_support_of_mixed_field
