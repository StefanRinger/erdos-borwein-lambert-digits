import LambertDigits.PrimeInputs.LargeHeightMellinTail
import LambertDigits.Foundations.Canonical.PrimeInputs.LargeHeightRates

/-! # Uniformly vanishing right Mellin tail at the paper parameters -/

noncomputable section
open Filter
open scoped Topology

namespace LambertDigits.PrimeInputs

/-- One absolute X threshold works simultaneously for all moduli,
characters, twists and positive endpoints up to X. -/
theorem eventually_mellin_block_tail_error_le_one :
    ∀ᶠ X : ℝ in atTop,
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t Y₀ Y₁ : ℝ),
        0 < Y₀ → Y₀ ≤ Y₁ → Y₁ ≤ X →
        mellinBlockTailError χ t (1 / Real.log X) Y₀ Y₁
          (4 * LambertDigits.Collision.lambda X) ≤ 1 := by
  obtain ⟨C, _hC, hbound⟩ := exists_mellinBlock_log_tail_bound
  filter_upwards [eventually_large_height_basis, eventually_mellinTail_rate_le_one C]
    with X hbase hrate
  rcases hbase with ⟨hX, hLam, _hQ, hlog⟩
  intro q χ t Y₀ Y₁ hY₀ hY hYX
  exact (hbound X (by linarith) hlog (by linarith) q χ t Y₀ Y₁ hY₀ hY hYX).trans hrate

#print axioms eventually_mellin_block_tail_error_le_one

end LambertDigits.PrimeInputs
