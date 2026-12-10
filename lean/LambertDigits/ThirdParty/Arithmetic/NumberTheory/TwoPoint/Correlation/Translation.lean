/- Module paths and namespaces were relocated; see PROVENANCE.md. -/

import LambertDigits.ThirdParty.Arithmetic.NumberTheory.TwoPoint.Correlation.Proposition



namespace LambertDigits.Correlation.Construction

open LambertDigits.Correlation.Interface Finset
open scoped BigOperators
noncomputable section

lemma extendByZero_norm_le_one {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (n : ℤ) :
    ‖extendByZero g n‖ ≤ 1 := by
  unfold extendByZero
  split_ifs
  · exact hg _
  · simp

lemma extendByZero_eq_zero_of_nonpos (g : ℕ → ℂ) {n : ℤ} (hn : n ≤ 0) :
    extendByZero g n = 0 := by
  simp [extendByZero, not_lt.mpr hn]

lemma progressionCorrelationSum_swap (f g : ℕ → ℂ) (h₁ h₂ b : ℤ) (ℓ U V : ℕ) :
    progressionCorrelationSum f g h₁ h₂ b ℓ U V = progressionCorrelationSum g f h₂ h₁ b ℓ U V := by
  unfold progressionCorrelationSum
  apply sum_congr rfl
  intro n hn
  exact mul_comm _ _

lemma residue_class_add_iff (n b m ℓ : ℤ) :
    (n + m) % ℓ = (b + m) % ℓ ↔ n % ℓ = b % ℓ := by
  change (n + m ≡ b + m [ZMOD ℓ]) ↔ (n ≡ b [ZMOD ℓ])
  exact ⟨Int.ModEq.add_right_cancel' m, Int.ModEq.add_right m⟩

/-- The progression test is moved into the summand. -/
def zProgTerm (f g : ℕ → ℂ) (h : ℕ) (ℓ : ℕ) (b n : ℤ) : ℂ :=
  if n % (ℓ : ℤ) = b % (ℓ : ℤ) then extendByZero f n * extendByZero g (n + (h : ℤ)) else 0

lemma zProgTerm_nonpos (f g : ℕ → ℂ) (h ℓ : ℕ) (b : ℤ)
    {n : ℤ} (hn : n ≤ 0) : zProgTerm f g h ℓ b n = 0 := by
  simp [zProgTerm, extendByZero_eq_zero_of_nonpos f hn]

lemma zProgTerm_norm_le_one {f g : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (h ℓ : ℕ) (b n : ℤ) : ‖zProgTerm f g h ℓ b n‖ ≤ 1 := by
  unfold zProgTerm
  split_ifs
  · rw [norm_mul]
    simpa using mul_le_mul (extendByZero_norm_le_one hf n) (extendByZero_norm_le_one hg _)
      (norm_nonneg _) zero_le_one
  · simp

lemma sum_nat_Ioc_eq_int (F : ℤ → ℂ) (U V : ℕ) :
    (∑ n ∈ Ioc U V, F (n : ℤ)) = ∑ n ∈ Ioc (U : ℤ) (V : ℤ), F n := by
  classical
  refine sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hUn, hnV⟩ := mem_Ioc.mp hn
    exact mem_Ioc.mpr ⟨by exact_mod_cast hUn, by exact_mod_cast hnV⟩
  · intro n hn n' hn' heq
    exact_mod_cast heq
  · intro n hn
    have hn0 : 0 ≤ n := le_trans (by positivity : (0 : ℤ) ≤ U) (mem_Ioc.mp hn).1.le
    refine ⟨n.toNat, ?_, Int.toNat_of_nonneg hn0⟩
    obtain ⟨hUn, hnV⟩ := mem_Ioc.mp hn
    rw [mem_Ioc]
    constructor <;> omega
  · intro n hn
    rfl

lemma sum_int_Ioc_add (F : ℤ → ℂ) (U V m : ℤ) :
    (∑ n ∈ Ioc (U + m) (V + m), F n) = ∑ n ∈ Ioc U V, F (n + m) := by
  rw [← map_add_right_Ioc, sum_map]
  rfl

/-- Exact translation before applying any prefix bound. -/
lemma progressionCorrelationSum_translation (f g : ℕ → ℂ) (h ℓ U V : ℕ) (b m : ℤ) :
    progressionCorrelationSum f g m (m + (h : ℤ)) b ℓ U V =
      ∑ n ∈ Ioc ((U : ℤ) + m) ((V : ℤ) + m), zProgTerm f g h ℓ (b + m) n := by
  rw [sum_int_Ioc_add, ← sum_nat_Ioc_eq_int]
  unfold progressionCorrelationSum
  rw [sum_filter]
  apply sum_congr rfl
  intro n hn
  simp only [zProgTerm, residue_class_add_iff, add_assoc]

/-- Integer prefixes: negative cutoffs give the empty sum. -/
def zPrefix (F : ℤ → ℂ) (T : ℤ) : ℂ := ∑ n ∈ Ioc 0 T, F n

lemma zPrefix_interval (F : ℤ → ℂ) (hF : ∀ n ≤ 0, F n = 0)
    {U V : ℤ} (hUV : U ≤ V) (hV : 0 ≤ V) :
    (∑ n ∈ Ioc U V, F n) = zPrefix F V - zPrefix F U := by
  by_cases hU : 0 ≤ U
  · have hs : zPrefix F U + ∑ n ∈ Ioc U V, F n = zPrefix F V := by
      unfold zPrefix
      rw [← sum_union (Ioc_disjoint_Ioc_of_le (le_refl U)), Ioc_union_Ioc_eq_Ioc hU hUV]
    exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using hs)
  · have hU0 : U ≤ 0 := le_of_lt (lt_of_not_ge hU)
    have hz : (∑ n ∈ Ioc U 0, F n) = 0 := by
      apply sum_eq_zero
      intro n hn
      exact hF n (mem_Ioc.mp hn).2
    have he : zPrefix F U = 0 := by
      unfold zPrefix
      rw [Ioc_eq_empty_of_le hU0, sum_empty]
    rw [he, sub_zero, zPrefix, ← Ioc_union_Ioc_eq_Ioc hU0 hV,
      sum_union (Ioc_disjoint_Ioc_of_le (le_refl (0 : ℤ))), hz, zero_add]

lemma zPrefix_norm_le {F : ℤ → ℂ} (hF : ∀ n, ‖F n‖ ≤ 1) (T : ℤ) :
    ‖zPrefix F T‖ ≤ |(T : ℝ)| := by
  unfold zPrefix
  calc
    ‖∑ n ∈ Ioc 0 T, F n‖ ≤ ∑ n ∈ Ioc 0 T, ‖F n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ioc 0 T, (1 : ℝ) := sum_le_sum (fun n _ => hF n)
    _ = ((T.toNat : ℕ) : ℝ) := by simp
    _ ≤ |(T : ℝ)| := by
      by_cases hT : 0 ≤ T
      · have he : ((T.toNat : ℕ) : ℝ) = (T : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hT
        rw [he, abs_of_nonneg (by exact_mod_cast hT)]
      · rw [Int.toNat_of_nonpos (le_of_lt (lt_of_not_ge hT))]
        simpa using abs_nonneg (T : ℝ)

/-- The entire initial boundary segment costs at most |m|,
independently of the modulus. -/
lemma progressionCorrelationSum_translation_prefix_error
    {f g : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    (h ℓ V : ℕ) (b m : ℤ) (hV : 0 ≤ (V : ℤ) + m) :
    ‖progressionCorrelationSum f g m (m + (h : ℤ)) b ℓ 0 V‖ ≤
      ‖zPrefix (zProgTerm f g h ℓ (b + m)) ((V : ℤ) + m)‖ + |(m : ℝ)| := by
  rw [progressionCorrelationSum_translation, Nat.cast_zero, zero_add,
    zPrefix_interval _ (fun n hn => zProgTerm_nonpos f g h ℓ (b + m) hn)
      (by omega) hV]
  exact (norm_sub_le _ _).trans
    (add_le_add (le_refl _) (zPrefix_norm_le (zProgTerm_norm_le_one hf hg h ℓ (b + m)) m))

lemma zPrefix_zProgTerm_nat (f g : ℕ → ℂ) (h ℓ : ℕ) (b : ℤ) (N : ℕ) :
    zPrefix (zProgTerm f g h ℓ b) (N : ℤ) = pPrefix f g h ℓ b (N : ℝ) := by
  unfold zPrefix pPrefix progressionCorrelationSum
  rw [Nat.floor_natCast, sum_filter]
  have hsum := sum_nat_Ioc_eq_int (zProgTerm f g h ℓ b) 0 N
  simp only [Nat.cast_zero] at hsum
  rw [← hsum]
  apply sum_congr rfl
  intro n hn
  simp [zProgTerm]

lemma zPrefix_zProgTerm_int (f g : ℕ → ℂ) (h ℓ : ℕ) (b T : ℤ) (hT : 0 ≤ T) :
    zPrefix (zProgTerm f g h ℓ b) T = pPrefix f g h ℓ b (T : ℝ) := by
  have hTi : ((T.toNat : ℕ) : ℤ) = T := Int.toNat_of_nonneg hT
  have hTr : ((T.toNat : ℕ) : ℝ) = (T : ℝ) := by exact_mod_cast hTi
  simpa only [hTi, hTr] using zPrefix_zProgTerm_nat f g h ℓ b T.toNat

/-- The dyadic sum is the difference of the actual translated prefixes,
with no additional initial boundary segment. -/
lemma progressionCorrelationSum_translation_interval (f g : ℕ → ℂ)
    (h ℓ U V : ℕ) (b m : ℤ) (hUV : U ≤ V) (hU : 0 ≤ (U : ℤ) + m) :
    progressionCorrelationSum f g m (m + (h : ℤ)) b ℓ U V =
      pPrefix f g h ℓ (b + m) (((V : ℤ) + m : ℤ) : ℝ) -
      pPrefix f g h ℓ (b + m) (((U : ℤ) + m : ℤ) : ℝ) := by
  have hUVz : (U : ℤ) ≤ V := by exact_mod_cast hUV
  have hV : 0 ≤ (V : ℤ) + m := by omega
  rw [progressionCorrelationSum_translation,
    zPrefix_interval _ (fun n hn => zProgTerm_nonpos f g h ℓ (b + m) hn)
      (by omega) hV,
    zPrefix_zProgTerm_int f g h ℓ (b + m) _ hV,
    zPrefix_zProgTerm_int f g h ℓ (b + m) _ hU]

end
end LambertDigits.Correlation.Construction
