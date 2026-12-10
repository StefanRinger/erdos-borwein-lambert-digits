import LambertDigits.Resonance.SplitAtoms
import LambertDigits.Resonance.SplitGuards
import LambertDigits.Resonance.CoverageMask

/-! # The two-colour pivot on the actual finite remainder code -/

noncomputable section
open Filter Finset Real
open scoped Classical Topology BigOperators
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential

namespace LambertDigits.Resonance.Lattice.SplitPoisson

variable {a : Fin 2 → ℕ} (d : MultiValueData a) (S : Scales)

def zeroCounts : PaperSelection d (S.c ^ S.r) S.θ :=
  fun _ _ _ _ _ => ⟨0, Nat.zero_lt_succ _⟩

def uses (Y : ℕ) (D : Parameters) : Prop :=
  Fits (S.grid d Y) D (d.classWindowMass Y) (MembershipParameters.center d Y) ∧
    D.c = fixedRadiusPoissonConstant 4

local notation "C₀" => paperData d (S.c ^ S.r) S.θ (zeroCounts d S)

def readCounts (Y s : ℕ) (p : (C₀).PaperProtocolValue Y s)
    (x : (C₀).Source Y) : (C₀).PivotRecord Y :=
  if h : ∃ D, uses d S Y D then
    pivotCounts (S.grid d Y) h.choose (C₀) Y s (records (C₀) Y s p)
      (MembershipParameters.center d Y) x
  else fun _ => ⟨0, Nat.zero_lt_succ _⟩

def pivot : PaperSelection d (S.c ^ S.r) S.θ := readCounts d S

theorem readCounts_eq {Y : ℕ} (h : ∃ D, uses d S Y D) (s : ℕ)
    (p : (C₀).PaperProtocolValue Y s) :
    readCounts d S Y s p = pivotCounts (S.grid d Y) h.choose (C₀) Y s
        (records (C₀) Y s p) (MembershipParameters.center d Y) := by
  funext x
  rw [readCounts, dite_eq_left h]

local notation "B" => S.c ^ S.r
local notation "C" => paperData d B S.θ (pivot d S)

theorem pivot_eq {Y : ℕ} (h : ∃ D, uses d S Y D) (s : ℕ) (w : (C).Remainder Y s) :
    (C).pivotCounts Y s w =
      pivotCounts (S.grid d Y) h.choose (C) Y s
        (siteRecord d B S.θ (pivot d S) Y s w) (MembershipParameters.center d Y) := by
  rw [← records_decode]
  exact readCounts_eq d S h s (((C).paperProtocol Y s).decode w)

theorem dominates (hfits : ∀ᶠ Y in atTop, ∃ D, uses d S Y D) :
    S.Dominates d (pivot d S) (S.splitCardModel d) (fun _ _ => Set.univ) := by
  filter_upwards [hfits] with Y h
  intro s _ w x r
  rw [pivot_eq d S h s w]
  exact row_dominates h.choose_spec.1 s r ((C).L Y) (siteRecord d B S.θ (pivot d S) Y s w r)
    ((C).rowSource Y s r x)

end LambertDigits.Resonance.Lattice.SplitPoisson
