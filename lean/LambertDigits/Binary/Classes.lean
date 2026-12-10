import LambertDigits.Binary.Foundations
import LambertDigits.Resonance.ZeroBlocks.Coefficients

/-! The introduction's class is `IsM`. Its all-active signed-local witness
below is a small adapter, without altering the existing `IsMStar` class. -/

noncomputable section
namespace LambertDigits.Binary

def generalDataOfM {a : ℕ} (d : LambertDigits.Resonance.ZeroBlocks.MData a) : GeneralLocalData a where
  two_le_a := d.two_le_a
  S₀ := ∅
  S₀_prime := by simp
  G := fun _ v => (d.G v : ℤ)
  H := fun _ _ => 1
  G_zero := by intro p hp hn; simp [d.G_zero]
  G_one := by intro p hp hn; simp [d.G_one]
  H_zero := by simp
  K := d.K
  two_le_K := d.two_le_K
  C := fun _ => 1
  one_le_C := by simp
  G_growth := by
    intro p hp hn v
    simpa using d.growth v
  H_growth := by simp

theorem generalDataOfM_coeff {a : ℕ} (d : LambertDigits.Resonance.ZeroBlocks.MData a) (n : ℕ) :
    (generalDataOfM d).coeff n = d.coeff n := by
  simp [GeneralLocalData.coeff, generalDataOfM, LambertDigits.Resonance.ZeroBlocks.MData.coeff]

theorem generalData_of_IsM {a : ℕ} {g : ℕ → ℤ} (hg : LambertDigits.Resonance.ZeroBlocks.IsM a g) :
    ∃ d : GeneralLocalData a, ∀ n : ℕ, 0 < n → g n = d.coeff n := by
  obtain ⟨d, hd⟩ := hg
  refine ⟨generalDataOfM d, ?_⟩
  intro n hn
  rw [generalDataOfM_coeff]
  exact hd n hn

#print axioms generalDataOfM_coeff
#print axioms generalData_of_IsM

end LambertDigits.Binary
