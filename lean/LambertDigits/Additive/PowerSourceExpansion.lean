import LambertDigits.Additive.PowerPairExpansion
import LambertDigits.Additive.GeneralSourceCollisions

/-! # Exact nonlinear source collisions and exponent pairs -/
noncomputable section
open Finset LambertDigits.Arithmetic.Model LambertDigits.Additive.Model
open scoped Classical BigOperators
namespace LambertDigits.Additive
set_option backward.isDefEq.respectTransparency false

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the actual exponent-pair sources with both endpoints retained. -/
def boundedPowerPairSources (alpha : ℝ) (S : Finset ℕ) (kl : ℕ×ℕ) : Finset ℕ :=
  S.filter (fun n => omega n=kl.1 ∧ omega (n+powerPairGap alpha kl)=kl.2 ∧
    n+powerPairGap alpha kl∈S)

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
an original oriented collision determines its exact positive exponent gap. -/
theorem powerCollisionGapIdentity (alpha : ℝ) {p q : ℕ}
    (hpq : p<q) (he : shift (powerOmegaShift alpha) p=
      shift (powerOmegaShift alpha) q) :
    powerValue alpha (omega q)<powerValue alpha (omega p) ∧
      p+powerPairGap alpha (omega p,omega q)=q := by
  change p+powerValue alpha (omega p)=q+powerValue alpha (omega q) at he
  dsimp only [powerPairGap,Prod.fst,Prod.snd]
  omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the positive exponent orientation reconstructs a genuine original collision. -/
theorem powerPairReconstructsCollision {alpha : ℝ} {K n : ℕ} {kl : ℕ×ℕ}
    (hkl : kl∈powerExponentPairs alpha K) (hn : omega n=kl.1)
    (hnb : omega (n+powerPairGap alpha kl)=kl.2) :
    n<n+powerPairGap alpha kl ∧
      shift (powerOmegaShift alpha) n=
        shift (powerOmegaShift alpha) (n+powerPairGap alpha kl) := by
  have hg := powerPairGapPos hkl
  have hp := (mem_filter.mp hkl).2
  constructor
  · omega
  · change n+powerValue alpha (omega n)=
      (n+powerPairGap alpha kl)+powerValue alpha (omega (n+powerPairGap alpha kl))
    rw [hn,hnb]
    unfold powerPairGap
    omega

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the finite exponent expansion counts exactly the original unordered
collisions after the genuine exponent cutoff. -/
theorem powerPairSourceExpansion (alpha : ℝ) (K : ℕ) (S : Finset ℕ) :
    (plusPairsF (powerOmegaShift alpha) (S.filter (fun n => omega n≤K))).card=
      ∑kl∈powerExponentPairs alpha K,(boundedPowerPairSources alpha S kl).card := by
  let T := ((powerExponentPairs alpha K)×ˢS).filter
    (fun p => omega p.2=p.1.1 ∧ omega (p.2+powerPairGap alpha p.1)=p.1.2 ∧
      p.2+powerPairGap alpha p.1∈S)
  have ht : T.card=∑kl∈powerExponentPairs alpha K,(boundedPowerPairSources alpha S kl).card := by
    simp only [T,boundedPowerPairSources,card_filter,sum_product]
  rw [←ht]
  symm
  apply card_bij (fun p _ => (p.2,p.2+powerPairGap alpha p.1))
  · intro p hp
    obtain ⟨hp,hn,hnb,hq⟩ := mem_filter.mp hp
    obtain ⟨hkl,hnS⟩ := mem_product.mp hp
    have hb := powerExponentPairBounds hkl
    have hc := powerPairReconstructsCollision hkl hn hnb
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨hnS,by simpa only [Prod.fst,hn] using hb.1⟩,
        mem_filter.mpr ⟨hq,by simpa only [Prod.snd,hnb] using hb.2⟩⟩,hc⟩
  · intro p hp q hq he
    obtain ⟨hp,hn,hnb,hpS⟩ := mem_filter.mp hp
    obtain ⟨hq,hm,hmb,hqS⟩ := mem_filter.mp hq
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    dsimp only at he1 he2
    have hk : p.1.1=q.1.1 := by rw [←hn,←hm,he1]
    have hl : p.1.2=q.1.2 := by rw [←hnb,←hmb,he2]
    exact Prod.ext (Prod.ext hk hl) he1
  · intro p hp
    obtain ⟨hp,hpq,he⟩ := mem_filter.mp hp
    obtain ⟨hpn,hqn⟩ := mem_product.mp hp
    obtain ⟨hpS,hpk⟩ := mem_filter.mp hpn
    obtain ⟨hqS,hqk⟩ := mem_filter.mp hqn
    obtain ⟨hpow,hgap⟩ := powerCollisionGapIdentity alpha hpq he
    have hkl : (omega p.1,omega p.2)∈powerExponentPairs alpha K := by
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,hpow⟩
    refine ⟨((omega p.1,omega p.2),p.1),?_,?_⟩
    · apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨hkl,hpS⟩,rfl,?_,?_⟩
      · simpa only [hgap]
      · simpa only [hgap] using hqS
    · exact Prod.ext rfl hgap

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
the literal ordered source count is exactly twice the correctly
oriented exponent expansion, with both source endpoints present. -/
theorem orderedPowerSourceExpansion (alpha : ℝ) (K : ℕ) (S : Finset ℕ) :
    (orderedSourcePairs (powerOmegaShift alpha) (S.filter (fun n => omega n≤K))).card=
      2*∑kl∈powerExponentPairs alpha K,(boundedPowerPairSources alpha S kl).card := by
  rw [orderedSourcePairCardEqTwice,powerPairSourceExpansion]

/-- Paper: cor:additive-shift-extensions (Corollary 4.5(ii)),
requiring the second source endpoint removes at most the actual gap
from any fixed exponent-pair count. -/
theorem powerPairSourceEndpointBound (alpha : ℝ) (kl : ℕ×ℕ) (u : ℝ) :
    ((sample u).filter (fun n => omega n=kl.1 ∧
      omega (n+powerPairGap alpha kl)=kl.2)).card≤
      (boundedPowerPairSources alpha (sample u) kl).card+powerPairGap alpha kl := by
  let b := powerPairGap alpha kl
  let S := (sample u).filter (fun n => omega n=kl.1 ∧ omega (n+b)=kl.2)
  have hsplit := card_filter_add_card_filter_not (s:=S) (fun n => n+b∈sample u)
  have hi : S.filter (fun n => n+b∈sample u)=boundedPowerPairSources alpha (sample u) kl := by
    ext n
    simp only [S,b,boundedPowerPairSources,mem_filter]
    tauto
  have ho : S.filter (fun n => ¬n+b∈sample u)⊆Ioc (⌊2*u⌋₊-b) ⌊2*u⌋₊ := by
    intro n hn
    obtain ⟨hn,hnout⟩ := mem_filter.mp hn
    have hns := (mem_filter.mp hn).1
    change n∈Ioc ⌊u⌋₊ ⌊2*u⌋₊ at hns
    have hnmem := mem_Ioc.mp hns
    change ¬n+b∈Ioc ⌊u⌋₊ ⌊2*u⌋₊ at hnout
    simp only [mem_Ioc] at hnout ⊢
    omega
  have hb := card_le_card ho
  rw [Nat.card_Ioc] at hb
  rw [hi] at hsplit
  change S.card≤_+b
  omega

end LambertDigits.Additive
