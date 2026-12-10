import LambertDigits.Profiles.Adaptive.PositiveFiniteVariation
import LambertDigits.Profiles.Adaptive.PositiveMultiplicativeComparison

/-! # The complete compared variation on a growing central interval -/

noncomputable section
open Filter Real
open scoped Topology

namespace LambertDigits.Profiles.Adaptive

/-- Paper: app:profile-comparison (Appendix F.10.1), prop:positive
(Proposition F.32). The literal two-sided K:slope estimate after at most
2r+1 root-window pieces, with F=Gamma Q^r and Q=2 Gamma squared.
-/
theorem ProfileClass.centeredVariationBoundsEventually
    {ψ : ℕ → ℤ} {N : ℕ} {c Γ : ℝ} {s : ℕ → ℝ}
    (hK : ProfileClass ψ N c Γ s) (hs : SpreadDiverges s) :
    ∀ᶠ V : ℕ in atTop, ∀ a b r : ℕ,
      3*(V : ℝ)/4-1 ≤ (a : ℝ) → (b : ℝ) ≤ 5*(V : ℝ)/4+1 → a ≤ b →
      V ≤ a+r*⌈c*sqrt (V : ℝ)/3⌉₊ →
      b ≤ V+r*⌈c*sqrt (V : ℝ)/3⌉₊ →
        s V/(Γ*(2*Γ^2)^r)*((b : ℝ)-(a : ℝ))-(2*(r : ℝ)+1) ≤ variation ψ a b ∧
        variation ψ a b ≤ Γ*(2*Γ^2)^r*s V*((b : ℝ)-(a : ℝ))+(2*(r : ℝ)+1) := by
  have hscaleLimit : Tendsto (fun V : ℕ => c*sqrt (V : ℝ)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hK.widthPos
  filter_upwards [hK.centeredMultiplicativeSlopeBoundsEventually hs,
    eventually_ge_atTop (max 40 (2*(N+1))),hscaleLimit.eventually_ge_atTop 120]
      with V hslopes hV hscale
  intro a b r ha hb hab hback hforward
  let H : ℕ := ⌈c*sqrt (V : ℝ)/3⌉₊
  let path : ℕ → ℕ := centeredWindowPath a b H
  have hV40 : 40 ≤ V := (le_max_left _ _).trans hV
  have hVN : 2*(N+1) ≤ V := (le_max_right _ _).trans hV
  have hVNr : 2*((N : ℝ)+1) ≤ (V : ℝ) := by exact_mod_cast hVN
  have haN : N ≤ a := by exact_mod_cast (show (N : ℝ) ≤ (a : ℝ) by linarith)
  have hbounds (j : ℕ) : a ≤ path j ∧ path j ≤ b := by
    simpa only [Nat.min_eq_left hab,Nat.max_eq_right hab] using
      centeredWindowPathBounds a b H j
  have hmono : Monotone path := by
    intro i j hij
    simp only [path,centeredWindowPath,if_pos hab]
    exact min_le_min (Nat.add_le_add_left (Nat.mul_le_mul_right H hij) a) le_rfl
  have hstart : path 0 = a := centeredWindowPathStarts a b H
  have hreach : b ≤ a+(2*r)*H := by
    calc
      b ≤ V+r*H := hforward
      _ ≤ (a+r*H)+r*H := Nat.add_le_add_right hback (r*H)
      _ = a+(2*r)*H := by ring
  have hend : path (2*r) = b := centeredWindowPathEnds hreach
    (hab.trans (Nat.le_add_right _ _))
  have hbands (j : ℕ) :
      3*(V : ℝ)/4-1 ≤ (path j : ℝ) ∧ (path j : ℝ) ≤ 5*(V : ℝ)/4+1 := by
    have hlo : (a : ℝ) ≤ path j := by exact_mod_cast (hbounds j).1
    have hhi : (path j : ℝ) ≤ b := by exact_mod_cast (hbounds j).2
    exact ⟨ha.trans hlo,hhi.trans hb⟩
  have htransport (j : ℕ) :
      s V/(2*Γ^2)^r ≤ s (path j) ∧ s (path j) ≤ (2*Γ^2)^r*s V :=
    hslopes (path j) r (hbands j).1 (hbands j).2
      ((hbounds j).2.trans hforward)
      (hback.trans (Nat.add_le_add_right (hbounds j).1 (r*H)))
  have hlocal (j : ℕ) :
      s V/(Γ*(2*Γ^2)^r)*((path (j+1) : ℝ)-(path j : ℝ))-1 ≤
        variation ψ (path j) (path (j+1)) ∧
      variation ψ (path j) (path (j+1)) ≤
        Γ*(2*Γ^2)^r*s V*((path (j+1) : ℝ)-(path j : ℝ))+1 := by
    have hstep := (centeredWindowPathStep a b H j).1
    have hdist : (path (j+1) : ℝ)-(path j : ℝ) ≤ (H : ℝ) := by
      have h := (show (path (j+1) : ℝ) ≤ (path j : ℝ)+(H : ℝ) by exact_mod_cast hstep)
      linarith
    have hl := hK.shortCentralVariationBounds hV40 hscale
      (haN.trans (hbounds j).1) (hbands j).1 (hmono (Nat.le_succ j)) hdist
      (htransport j).1 (htransport j).2
    simpa only [div_div,mul_comm,mul_left_comm,mul_assoc] using hl
  have hchain := hK.increasingPathVariationBounds path
    (by simpa only [hstart] using haN) hmono
    (s V/(Γ*(2*Γ^2)^r)) (Γ*(2*Γ^2)^r*s V) (2*r) (fun j _ => hlocal j)
  simp only [hstart,hend,Nat.cast_mul,Nat.cast_ofNat] at hchain
  constructor <;> linarith

end LambertDigits.Profiles.Adaptive

#print axioms LambertDigits.Profiles.Adaptive.ProfileClass.centeredVariationBoundsEventually
