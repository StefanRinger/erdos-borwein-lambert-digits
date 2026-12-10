import LambertDigits.Resonance.SplitFibres
import LambertDigits.Resonance.CoverageBands
import LambertDigits.MultiValue.Model.PoissonLocalMass

/-! # Bottom mass for two colours on the resonant lattice -/

noncomputable section
open Filter Finset Real
open LambertDigits.MultiValue.Model
open LambertDigits.Digits.Foundation.PoissonCells
open LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice.SplitPoisson

def modelCard (μ : Fin 2 → ℝ) (t r L₀ : ℕ) (v : ℤ) (j : ℕ) (z : Counts) : Option ℤ :=
  if z 0 ∈ window (μ 0 / (μ 0 + μ 1)) (min (μ 0) (μ 1)) L₀ (z 0 + z 1)
  then some (cardSize t r v j (z 0 + z 1)) else none

variable {μ : Fin 2 → ℝ}

theorem means_nonneg (D : Parameters) (h₀ : μ 0 = D.a) (h₁ : μ 1 = D.b) :
    ∀ i, 0 ≤ μ i := by
  intro i
  fin_cases i
  · exact (show 0 ≤ μ 0 by rw [h₀]; exact D.left_pos.le)
  · exact (show 0 ≤ μ 1 by rw [h₁]; exact D.right_pos.le)

/-- Distinct totals give disjoint fibres, including after truncation. -/
theorem fibres_lower (D : Parameters) (h₀ : μ 0 = D.a) (h₁ : μ 1 = D.b)
    (J : Finset ℤ) (E : Set Counts)
    (hJ : ∀ z ∈ J, 0 ≤ z ∧ |(z : ℝ) - (D.a + D.b)| ≤ 4 * sqrt (D.a + D.b) ∧
      fibre D.p D.m D.L z.toNat ⊆ E) :
    (J.card : ℝ) * (D.c / (2 * sqrt (D.a + D.b))) ≤
      weightedEventMass (poissonProductWeight μ) E := by
  have hμ := means_nonneg D h₀ h₁
  have hn := poissonProductWeight_nonneg hμ
  have hs := (hasSum_poissonProductWeight hμ).summable
  induction J using Finset.induction_on generalizing E with
  | empty => simpa using weightedEventMass_nonneg hn E
  | @insert z J hz ih =>
    obtain ⟨hz₀, hz₁, hz₂⟩ := hJ z (mem_insert_self _ _)
    let A := fibre D.p D.m D.L z.toNat
    have hA : D.c / (2 * sqrt (D.a + D.b)) ≤ weightedEventMass (poissonProductWeight μ) A := by
      apply fibre_mass_lower D h₀ h₁
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz₀]; exact hz₁
    have hB := ih (E \ A) (by
      intro k hk
      obtain ⟨hk₀, hk₁, hk₂⟩ := hJ k (mem_insert_of_mem hk)
      refine ⟨hk₀, hk₁, fun v hv => ⟨hk₂ hv, fun ha => ?_⟩⟩
      have he := hv.1.symm.trans ha.1
      exact hz (show z ∈ J by rwa [show z = k by omega]))
    have hU := weightedEventMass_union_add_inter hs A (E \ A)
    have inter : A ∩ (E \ A) = ∅ := by ext v; simp
    have union : A ∪ (E \ A) = E := Set.union_sdiff_cancel hz₂
    rw [inter, union, weightedEventMass_empty, add_zero] at hU
    rw [card_insert_of_notMem hz, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
      hU]
    exact add_le_add hA hB

def centre (μ : Fin 2 → ℝ) (t r : ℕ) (v : ℤ) (j : ℕ) : ℝ :=
  (t : ℝ) * (μ 0 + μ 1 + v) - (j : ℝ) * r

/-- A total whose card and mean lie in the same cell is central. -/
theorem same_cell {b H M z : ℝ} {t : ℕ}
    (ht : 1 ≤ t) (hM : 16 ≤ M) (hH : H ≤ sqrt M)
    {u : ℝ} (hu : b ≤ (t : ℝ) * M + u) (hu' : (t : ℝ) * M + u < b + H)
    (hz : b ≤ (t : ℝ) * z + u) (hz' : (t : ℝ) * z + u < b + H) :
    0 ≤ z ∧ |z - M| ≤ 4 * sqrt M := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hl : |z - M| ≤ sqrt M := by
    have ha := le_mul_of_one_le_left (abs_nonneg (z - M)) ht'
    apply le_trans ha
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ t by positivity), ← abs_mul, abs_le]
    constructor <;> linarith
  have hs := sqrt_nonneg M
  have hsq := sq_sqrt (show 0 ≤ M by linarith)
  exact ⟨by nlinarith [(abs_le.mp hl).1], by linarith⟩

/-- Lattice points of any strip of length at least one spacing inside
a cell. Both endpoints and the centre may be nonintegral. -/
theorem strip_mass (D : Parameters) (h₀ : μ 0 = D.a) (h₁ : μ 1 = D.b)
    {b H α l w : ℝ} {t : ℕ} (ht : 1 ≤ t) (hl : (t : ℝ) ≤ l)
    (hH : H ≤ sqrt (D.a + D.b)) (hH' : sqrt (D.a + D.b) / 2 ≤ H)
    (hα : b ≤ (t : ℝ) * (D.a + D.b) + α)
    (hα' : (t : ℝ) * (D.a + D.b) + α < b + H)
    (hw : b ≤ w) (hw' : w + l ≤ b + H)
    (E : Set Counts) (hE : ∀ z : ℕ, w ≤ (t : ℝ) * z + α →
      (t : ℝ) * z + α < w + l → fibre D.p D.m D.L z ⊆ E) :
    D.c / (8 * (t : ℝ)) * l / H ≤ weightedEventMass (poissonProductWeight μ) E := by
  let J := halfOpenIntegerWindow ((w - α) / t) (l / t)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hl' : 1 ≤ l / t := (one_le_div ht').mpr hl
  have hcard : l / t / 2 ≤ (J.card : ℝ) := halfOpenIntegerWindow_card_ge_half _ _ hl'
  have hs := sqrt_pos.mpr (add_pos D.left_pos D.right_pos)
  have hHp : 0 < H := by linarith
  calc
    _ = l / (t : ℝ) / 2 * (D.c / (2 * (2 * H))) := by field_simp; ring
    _ ≤ (J.card : ℝ) * (D.c / (2 * sqrt (D.a + D.b))) :=
      mul_le_mul hcard (div_le_div_of_nonneg_left D.hc.le (by positivity) (by linarith))
        (div_nonneg D.hc.le (by positivity)) (by positivity)
    _ ≤ _ := by
      apply fibres_lower D h₀ h₁ J
      intro z hz
      obtain ⟨hz₀, hz₁⟩ := (mem_halfOpenIntegerWindow _ _ _).mp hz
      rw [← add_div] at hz₁
      have hlow : w ≤ (t : ℝ) * z + α := by linarith [(div_le_iff₀ ht').mp hz₀]
      have hupp : (t : ℝ) * z + α < w + l := by linarith [(lt_div_iff₀ ht').mp hz₁]
      obtain ⟨hzp, hzc⟩ := same_cell ht D.hab hH hα hα' (hw.trans hlow) (hupp.trans_le hw')
      have hzpi : 0 ≤ z := by exact_mod_cast hzp
      refine ⟨hzpi, hzc, hE _ ?_ ?_⟩ <;> rw [← Int.cast_natCast z.toNat, Int.toNat_of_nonneg hzpi] <;>
        assumption

theorem modelBottom_mass (D : Parameters) (h₀ : μ 0 = D.a) (h₁ : μ 1 = D.b)
    {b H k : ℝ} {t r L₀ j i : ℕ} {v : ℤ}
    (hL : (L₀ : ℝ) = D.L) (ht : 1 ≤ t) (htL : t ≤ L₀) (hk : 0 ≤ k)
    (hH : H ≤ sqrt (μ 0 + μ 1)) (hH' : sqrt (μ 0 + μ 1) / 2 ≤ H)
    (hα : b ≤ centre μ t r v j) (hα' : centre μ t r v j < b + H)
    (hi : ((i + 1 : ℕ) : ℝ) * (k + (4 * (t : ℝ) + 1) * L₀) ≤ H) :
    D.c / (8 * (t : ℝ)) * L₀ / H ≤ weightedEventMass (poissonProductWeight μ)
      {z | modelCard μ t r L₀ v j z ∈ modelBottom b k t L₀ i} := by
  let α := (t : ℝ) * v - (j : ℝ) * r
  let w := b + (i : ℝ) * (k + (4 * (t : ℝ) + 1) * L₀) + 2 * (t : ℝ) * L₀
  have ce : centre μ t r v j = (t : ℝ) * (D.a + D.b) + α := by
    unfold centre α
    rw [h₀, h₁]
    ring
  rw [ce] at hα hα'
  rw [h₀, h₁] at hH hH'
  have hw : b ≤ w := le_trans (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))
  have hw' : w + L₀ ≤ b + H := by
    push_cast at hi
    dsimp [w]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (Nat.cast_nonneg (α := ℝ) L₀)]
  refine strip_mass D h₀ h₁ ht (by exact_mod_cast htL) hH hH' hα hα' hw hw' _
    (fun z hlow hupp u hu => ?_)
  obtain ⟨hu₁, hu₂⟩ := hu
  change u 0 + u 1 = z at hu₁
  have hsize : (cardSize t r v j z : ℝ) = (t : ℝ) * z + α := by
    unfold cardSize α
    push_cast
    ring
  refine ⟨cardSize t r v j z, ?_, hsize.symm ▸ hlow, hsize.symm ▸ hupp⟩
  unfold modelCard
  rw [hu₁, h₀, h₁, hL]
  exact ite_eq_left hu₂

/-- Uniform data for any pair of sufficiently large means. -/
theorem parameters_exist :
    ∃ M : ℝ, ∀ μ : Fin 2 → ℝ, 2 ≤ μ 0 → 2 ≤ μ 1 → M ≤ μ 0 + μ 1 →
      ∀ L₀ : ℕ, 2 ≤ L₀ → ∃ D : Parameters,
        μ 0 = D.a ∧ μ 1 = D.b ∧ (L₀ : ℝ) = D.L ∧ D.c = fixedRadiusPoissonConstant 4 := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (poisson_fixed_radius_lower_eventually 4 (by norm_num))
  refine ⟨max 16 M, fun μ ha hb hs L₀ hL => ?_⟩
  obtain ⟨h16, hμ⟩ := max_le_iff.mp hs
  exact ⟨⟨μ 0, μ 1, L₀, fixedRadiusPoissonConstant 4, ha, hb, h16, by exact_mod_cast hL,
    fixedRadiusPoissonConstant_pos 4, hM _ hμ⟩, rfl, rfl, rfl, rfl⟩

end LambertDigits.Resonance.Lattice.SplitPoisson
