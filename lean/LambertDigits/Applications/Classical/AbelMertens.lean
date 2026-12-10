import LambertDigits.Applications.Classical.AbelMertensTail

/-!
# From the actual prime Abel sum to the Mertens law

The uniform comparison is obtained from the proved head and tail bounds.
Only the Abel asymptotic for the chosen prime set is a theorem parameter;
the transfer itself does not assume a Tauberian theorem.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators Classical
namespace LambertDigits.Applications.Classical

theorem primeAbelTail_nonneg (P : Set ℕ) (x σ : ℝ) :
    0 ≤ primeAbelTail P x σ := by
  apply tsum_nonneg
  intro n
  split_ifs <;> first | exact le_rfl | exact selectedPrimeDirichletTerm_nonneg _ _ _

/-- Splitting the genuine convergent Dirichlet sum at the actual real cutoff. -/
theorem selectedPrimeDirichletSum_sub_tail (P : Set ℕ) {x σ : ℝ}
    (hx : 0 ≤ x) (hσ : 0 < σ) :
    selectedPrimeDirichletSum P (1+σ) - primeAbelTail P x σ =
      ∑ p ∈ (⌊x⌋₊).primesLE.filter (fun p => p ∈ P), (p : ℝ)^(-(1+σ)) := by
  let S := (⌊x⌋₊).primesLE.filter (fun p => p ∈ P)
  rw [selectedPrimeDirichletSum_eq_tsum, primeAbelTail,
    ← (summable_selectedPrimeDirichletTerm P (by linarith : 1 < 1+σ)).tsum_sub
      (summable_primeAbelTail_terms P x hσ)]
  calc
    (∑' n : ℕ, (selectedPrimeDirichletTerm P (1+σ) n -
        (if x < (n : ℝ) then selectedPrimeDirichletTerm P (1+σ) n else 0))) =
        ∑ n ∈ S, (selectedPrimeDirichletTerm P (1+σ) n -
          if x < (n : ℝ) then selectedPrimeDirichletTerm P (1+σ) n else 0) := by
      apply tsum_eq_sum
      intro n hn
      by_cases hnx : x < (n : ℝ)
      · simp [hnx]
      · have hnot : ¬ (n.Prime ∧ n ∈ P) := by
          rintro ⟨hp, hP⟩
          apply hn
          exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
            ⟨(Nat.le_floor_iff hx).mpr (le_of_not_gt hnx), hp⟩, hP⟩
        simp [hnx, selectedPrimeDirichletTerm, hnot]
    _ = _ := by
      apply sum_congr rfl
      intro n hn
      obtain ⟨hnprime, hnP⟩ := mem_filter.mp hn
      obtain ⟨hnx, hnprime⟩ := Nat.mem_primesLE.mp hnprime
      have hnx' : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hnx
      simp [selectedPrimeDirichletTerm, hnprime, hnP, not_lt.mpr hnx']

private theorem reciprocal_sub_rpow (p σ : ℝ) (hp : 0 < p) :
    p⁻¹ - p^(-(1+σ)) = (1-p^(-σ))/p := by
  rw [show -(1+σ) = -σ + (-1 : ℝ) by ring, Real.rpow_add hp, Real.rpow_neg_one]
  ring

/-- Exact signed error identity; head and tail retain their original meanings. -/
theorem activePrimeReciprocalSum_sub_abel (P : Set ℕ) {x σ : ℝ}
    (hx : 0 ≤ x) (hσ : 0 < σ) :
    LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x - selectedPrimeDirichletSum P (1+σ) =
      primeAbelHeadError P x σ - primeAbelTail P x σ := by
  have hs := selectedPrimeDirichletSum_sub_tail P hx hσ
  have hh : LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x -
      (∑ p ∈ (⌊x⌋₊).primesLE.filter (fun p => p ∈ P), (p : ℝ)^(-(1+σ))) =
      primeAbelHeadError P x σ := by
    unfold LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum primeAbelHeadError
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    have hpp := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    exact reciprocal_sub_rpow p σ (by exact_mod_cast hpp.pos)
  linarith

/-- The full Abel/truncation comparison is bounded uniformly over all prime subsets. -/
theorem exists_uniform_primeAbel_comparison :
    ∃ C X : ℝ, 0 ≤ C ∧ Real.exp 1 ≤ X ∧ ∀ (P : Set ℕ) (x : ℝ), X ≤ x →
      |LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x -
        selectedPrimeDirichletSum P (1+1/Real.log x)| ≤ C := by
  obtain ⟨C₀, X, hC₀, hX, htail⟩ := exists_uniform_primeAbelTail_bound
  refine ⟨Real.log 4+5+C₀, X, by positivity, hX, ?_⟩
  intro P x hx
  have hxe := hX.trans hx
  have hexp : 1 < Real.exp (1 : ℝ) := by
    simpa using Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num)
  have hx1 : 1 < x := hexp.trans_le hxe
  have hlog : 0 < Real.log x := Real.log_pos hx1
  rw [activePrimeReciprocalSum_sub_abel P (zero_lt_one.trans hx1).le
    (one_div_pos.mpr hlog)]
  calc
    _ ≤ |primeAbelHeadError P x (1/Real.log x)| +
        |primeAbelTail P x (1/Real.log x)| := abs_sub _ _
    _ = primeAbelHeadError P x (1/Real.log x) +
        primeAbelTail P x (1/Real.log x) := by
      rw [abs_of_nonneg (primeAbelHeadError_nonneg P (one_div_pos.mpr hlog).le),
        abs_of_nonneg (primeAbelTail_nonneg P x (1/Real.log x))]
    _ ≤ _ := add_le_add (primeAbelHeadError_le P hxe) (htail P x hx)

/-- The exact evaluation point approaches the pole from the right. -/
theorem tendsto_one_add_inv_log_nhdsGT :
    Tendsto (fun x : ℝ => 1+1/Real.log x) atTop (𝓝[>] 1) := by
  have hi : Tendsto (fun x : ℝ => 1/Real.log x) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlim : Tendsto (fun x : ℝ => 1+1/Real.log x) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hi
  refine tendsto_nhdsWithin_iff.mpr ⟨hlim, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact lt_add_of_pos_right 1 (one_div_pos.mpr (Real.log_pos hx))

/-- The universal Abel→Mertens step, with no new standard-theory hypothesis. -/
theorem activeMertens_of_primeAbelBound (P : Set ℕ) (κ : ℝ)
    (hAbel : PrimeAbelBound P κ) : LambertDigits.Resonance.ZeroBlocks.ActiveMertens P κ := by
  obtain ⟨C₁, X, hC₁, hX, hcompare⟩ := exists_uniform_primeAbel_comparison
  obtain ⟨C₂, hC₂, hAbel⟩ := hAbel
  have hAlong := tendsto_one_add_inv_log_nhdsGT.eventually hAbel
  refine ⟨C₁+C₂, add_nonneg hC₁ hC₂, ?_⟩
  filter_upwards [eventually_ge_atTop X, hAlong] with x hx hax
  have hax' : |selectedPrimeDirichletSum P (1+1/Real.log x) -
      κ*Real.log (Real.log x)| ≤ C₂ := by
    simpa only [add_sub_cancel_left, one_div_one_div] using hax
  calc
    |LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x - κ*Real.log (Real.log x)| ≤
        |LambertDigits.Resonance.ZeroBlocks.activePrimeReciprocalSum P x -
          selectedPrimeDirichletSum P (1+1/Real.log x)| +
        |selectedPrimeDirichletSum P (1+1/Real.log x) - κ*Real.log (Real.log x)| :=
      abs_sub_le _ _ _
    _ ≤ _ := add_le_add (hcompare P x hx) hax'

end LambertDigits.Applications.Classical

#print axioms LambertDigits.Applications.Classical.activePrimeReciprocalSum_sub_abel
#print axioms LambertDigits.Applications.Classical.exists_uniform_primeAbel_comparison
#check @LambertDigits.Applications.Classical.activeMertens_of_primeAbelBound
#print axioms LambertDigits.Applications.Classical.activeMertens_of_primeAbelBound
