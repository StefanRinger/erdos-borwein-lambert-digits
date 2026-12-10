import LambertDigits.Partial.GaussianUnitValuations
import LambertDigits.Partial.GaussianUnitSeriesTails

/-! # Exact local geometric probabilities for the Gaussian unit one -/
noncomputable section
open Filter Finset
open scoped Classical BigOperators Topology
namespace LambertDigits.Partial

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the actual local valuation indicator with its geometric density weight.
-/
def gaussianUnitLocalTerm (p v : ℕ) : ℝ :=
  if gaussianUnitExponentAllowed p v then ((p : ℝ)⁻¹)^v else 0

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the full local geometric probability of the literal unit-one event.
-/
def gaussianUnitLocalProbability (p : ℕ) : ℝ :=
  (1-(p:ℝ)⁻¹) * ∑' v : ℕ, gaussianUnitLocalTerm p v

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the retained local probability includes the whole final valuation tail.
-/
def gaussianUnitLocalCappedProbability (p k : ℕ) : ℝ :=
  (1-(p:ℝ)⁻¹) * ∑ v ∈ range k, gaussianUnitLocalTerm p v + gaussianUnitLocalTerm p k

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the literal local event has a summable geometric density series.
-/
theorem gaussianUnitLocalTermSummable {p : ℕ} (hp : 2 ≤ p) :
    Summable (gaussianUnitLocalTerm p) := by
  have hpR : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  apply Summable.of_nonneg_of_le
    (fun v => by unfold gaussianUnitLocalTerm; split_ifs <;> positivity)
    (fun v => show gaussianUnitLocalTerm p v ≤ ((p:ℝ)⁻¹)^v by
      unfold gaussianUnitLocalTerm; split_ifs <;> first | exact le_rfl | positivity)
  exact (hasSum_geometric_of_lt_one (by positivity : (0:ℝ) ≤ (p:ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ hpR)).summable

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
at each fixed prime the capped local probabilities converge to their full geometric probability.
-/
theorem gaussianUnitLocalCappedTendsto {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (gaussianUnitLocalCappedProbability p) atTop
      (𝓝 (gaussianUnitLocalProbability p)) := by
  have hs := (gaussianUnitLocalTermSummable hp).hasSum.tendsto_sum_nat
  have ht := (gaussianUnitLocalTermSummable hp).tendsto_atTop_zero
  change Tendsto (fun k => (1-(p:ℝ)⁻¹) * ∑ v ∈ range k, gaussianUnitLocalTerm p v +
    gaussianUnitLocalTerm p k) atTop (𝓝 (gaussianUnitLocalProbability p))
  simpa only [gaussianUnitLocalProbability, add_zero] using
    (hs.const_mul (1-(p:ℝ)⁻¹)).add ht

private theorem sparseMapInjective {d : ℕ} (hd : 0 < d) (e : ℕ) :
    Function.Injective (fun k : ℕ => d*(3^k-1)+e) := by
  apply StrictMono.injective
  apply strictMono_nat_of_lt_succ
  intro k
  have hpos : 0 < (3:ℕ)^k := pow_pos (by decide) k
  have hpow : 3^k-1 < 3^(k+1)-1 := by rw [pow_succ]; omega
  have := Nat.mul_lt_mul_of_pos_left hpow hd
  omega

private def sparseTerm (q : ℝ) (d e v : ℕ) : ℝ :=
  if ∃ k : ℕ, v = d*(3^k-1)+e then q^v else 0

private theorem sparseTermSum (q : ℝ) {d : ℕ} (hd : 0 < d) (e : ℕ) :
    (∑' v : ℕ, sparseTerm q d e v) = ∑' k : ℕ, q^(d*(3^k-1)+e) := by
  have h := (sparseMapInjective hd e).tsum_eq
    (f := sparseTerm q d e) (by
      intro v hv
      by_cases he : ∃ k : ℕ, v = d*(3^k-1)+e
      · obtain ⟨k, hk⟩ := he
        exact ⟨k, hk.symm⟩
      · exact False.elim (hv (by simp only [sparseTerm, if_neg he])))
  rw [← h]
  apply tsum_congr
  intro k
  simp only [sparseTerm, if_pos (show ∃ j : ℕ,
    d*(3^k-1)+e = d*(3^j-1)+e from ⟨k, rfl⟩)]

private theorem sparseTermSummable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (d e : ℕ) : Summable (sparseTerm q d e) := by
  apply Summable.of_nonneg_of_le
    (fun v => by unfold sparseTerm; split_ifs <;> positivity)
    (fun v => show sparseTerm q d e v ≤ q^v by
      unfold sparseTerm; split_ifs <;> first | exact le_rfl | positivity)
  exact (hasSum_geometric_of_lt_one hq0 hq1).summable

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the ramified local probability is exactly one half times the displayed sparse series.
-/
theorem gaussianUnitLocalProbabilityTwo :
    gaussianUnitLocalProbability 2 = (1/2:ℝ) * gaussianUnitLocalSeries 2 1 := by
  have he : gaussianUnitLocalTerm 2 = fun v => sparseTerm ((2:ℝ)⁻¹) 1 0 v := by
    funext v
    simp only [gaussianUnitLocalTerm, gaussianUnitExponentAllowed, ite_true,
      sparseTerm, one_mul, Nat.add_zero, Nat.cast_ofNat]
  rw [gaussianUnitLocalProbability, he, sparseTermSum _ (by decide : 0 < (1:ℕ)) 0]
  simp only [gaussianUnitLocalSeries, Nat.add_zero]
  norm_num

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the exact split-prime probability is the squarefree factor one minus p^(-2).
-/
theorem gaussianUnitLocalProbabilitySplit {p : ℕ} (hmod : p % 4 = 1) :
    gaussianUnitLocalProbability p = 1-((p:ℝ)⁻¹)^2 := by
  have hp2 : p ≠ 2 := by omega
  have he : (∑' v : ℕ, gaussianUnitLocalTerm p v) = 1+(p:ℝ)⁻¹ := by
    rw [tsum_eq_sum (s := range 2)]
    · norm_num [Finset.sum_range_succ, gaussianUnitLocalTerm,
        gaussianUnitExponentAllowed, hp2, hmod]
    · intro v hv
      have hv2 : ¬v ≤ 1 := by simp only [mem_range] at hv; omega
      simp only [gaussianUnitLocalTerm, gaussianUnitExponentAllowed,
        if_neg hp2, if_pos hmod, if_neg hv2]
  rw [gaussianUnitLocalProbability, he]
  ring

/-- Paper: eq:gaussian-unit-mass (Equation G.6; Corollary),
the exact inert-prime probability includes both neighboring valuation branches.
-/
theorem gaussianUnitLocalProbabilityInert {p : ℕ} (hp : 2 ≤ p) (hmod : p % 4 = 3) :
    gaussianUnitLocalProbability p =
      (1-((p:ℝ)⁻¹)^2) * gaussianUnitLocalSeries p 2 := by
  have hp2 : p ≠ 2 := by omega
  have hp1 : ¬p % 4 = 1 := by omega
  have hpR : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have he : gaussianUnitLocalTerm p = fun v =>
      sparseTerm ((p:ℝ)⁻¹) 2 0 v + sparseTerm ((p:ℝ)⁻¹) 2 1 v := by
    funext v
    simp only [gaussianUnitLocalTerm, gaussianUnitExponentAllowed,
      if_neg hp2, if_neg hp1, sparseTerm, Nat.add_zero, exists_or]
    by_cases h0 : ∃ k : ℕ, v = 2*(3^k-1)
    · have h1 : ¬∃ k : ℕ, v = 2*(3^k-1)+1 := by
        rintro ⟨j, hj⟩
        obtain ⟨k, hk⟩ := h0
        omega
      simp only [h0, h1, true_or, ite_true, ite_false, add_zero]
    · simp only [h0, false_or, ite_false, zero_add]
  have hs0 := sparseTermSummable (by positivity : (0:ℝ) ≤ (p:ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ hpR) 2 0
  have hs1 := sparseTermSummable (by positivity : (0:ℝ) ≤ (p:ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ hpR) 2 1
  rw [gaussianUnitLocalProbability, he, hs0.tsum_add hs1,
    sparseTermSum _ (by decide : 0 < (2:ℕ)) 0,
    sparseTermSum _ (by decide : 0 < (2:ℕ)) 1]
  simp only [Nat.add_zero, pow_succ, tsum_mul_right]
  change (1-(p:ℝ)⁻¹) * (gaussianUnitLocalSeries p 2 +
    gaussianUnitLocalSeries p 2 * (p:ℝ)⁻¹) = _
  ring

end LambertDigits.Partial
#print axioms LambertDigits.Partial.gaussianUnitLocalTermSummable
#print axioms LambertDigits.Partial.gaussianUnitLocalCappedTendsto
#print axioms LambertDigits.Partial.gaussianUnitLocalProbabilityTwo
#print axioms LambertDigits.Partial.gaussianUnitLocalProbabilitySplit
#print axioms LambertDigits.Partial.gaussianUnitLocalProbabilityInert
