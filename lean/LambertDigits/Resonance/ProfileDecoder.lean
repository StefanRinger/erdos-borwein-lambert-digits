import LambertDigits.Resonance.ProfileReadout

/-! # One decoder for both the multiplicative and invariant families -/

noncomputable section
open Filter Finset
open scoped Classical BigOperators

namespace LambertDigits.Resonance.Lattice
open LambertDigits.MultiValue.Model
open LambertDigits.MultiValue.Model.Exponential
open LambertDigits.Resonance.ZeroBlocks
open LambertDigits.Digits.Foundation.EntropyTransfer

variable {rank D r m n : ℕ} {a : Fin rank → ℕ} {d : MultiValueData a}
variable {P : Fin rank → Finset ℕ} {W : PaperRestRecord rank D} {z : Fin rank → ℕ}
variable {b : Fin rank} {ψ u : ℕ → ℤ}

/-- On nonsquarefree inputs, either the same product is used or the coefficient
is determined by the two multisets of positive prime exponents. -/
def Admissible (d : MultiValueData a) (b : Fin rank) (ψ u : ℕ → ℤ) : Prop :=
  ∃ f : ℕ → ℕ, IsCountOn (d.P b) f ∧
    ((∀ n : ℕ, 0 < n → u n = ψ (f n) * d.coeff n) ∨
      (OtherClass d b ∧ Extension (d.P b) (fun n => ψ (f n) * d.coeff n) u))

theorem Admissible.same_value (hu : Admissible d b ψ u) (hw : Window d D P r)
    (hm : Realizes d P r W z m) (hn : Realizes d P r W z n) : u m = u n := by
  obtain ⟨f,hf,hprod | ⟨hb,he⟩⟩ := hu
  · apply Int.cast_injective (α := ℝ)
    rw [hprod m hm.pos, hprod n hn.pos, hm.count_eq hn hw hf, Int.cast_mul, Int.cast_mul,
      hm.coeff_eq hw, hn.coeff_eq hw]
  · exact he.2.1 m n hm.pos hn.pos (hm.exponents_eq hn hw b) (hm.exponents_compl_eq hn hw hb)

theorem Admissible.clean_value (hu : Admissible d b ψ u) (hw : Window d D P r)
    (hn : Realizes d P r W z n) (hc : Clean W r) :
    (u n : ℝ) = pureValue d b ψ W.outsideClassCount z := by
  obtain ⟨f,hf,he⟩ := hu
  have hu' : u n = ψ (f n) * d.coeff n := by
    rcases he with hprod | ⟨_,he⟩
    · exact hprod n hn.pos
    · exact he.2.2 n hn.pos (hn.squarefree hw hc)
  rw [hu', Int.cast_mul, hn.count_clean hw hc hf, hn.coeff_eq hw, hc.value hw, pureValue]
  simp_rw [pow_add, prod_mul_distrib]
  ring

/-- For clean records the formula is prescribed even for synthetic counts.
For other records an arbitrary realizing quotient suffices. -/
def decode (d : MultiValueData a) (b : Fin rank) (ψ u : ℕ → ℤ)
    (P : Fin rank → Finset ℕ) (W : PaperRestRecord rank D) (r : ℕ) (z : Fin rank → ℕ) : ℝ :=
  if Clean W r then pureValue d b ψ W.outsideClassCount z
  else if h : ∃ n, Realizes d P r W z n then (u h.choose : ℝ) else 0

theorem Admissible.decode_eq (hu : Admissible d b ψ u) (hw : Window d D P r)
    (hn : Realizes d P r W z n) :
    (u n : ℝ) = decode d b ψ u P W r z := by
  unfold decode
  split_ifs with hc hx
  · exact hu.clean_value hw hn hc
  · rw [hu.same_value hw hn hx.choose_spec]
  · exact (hx ⟨n,hn⟩).elim

variable {B : ℕ} {θ : ℕ → ℝ} {pivot : PaperSelection d B θ}

def siteDecoder (d : MultiValueData a) (B : ℕ) (θ : ℕ → ℝ) (pivot : PaperSelection d B θ)
    (b : Fin rank) (ψ u : ℕ → ℤ) : SiteFunction (paperData d B θ pivot) :=
  fun Y s w r j z =>
    decode d b ψ u ((paperData d B θ pivot).primes Y) (siteRecord d B θ pivot Y s w r j) r z

theorem siteDecoder_clean :
    OnCleanSites d B θ pivot b ψ (siteDecoder d B θ pivot b ψ u) := by
  intro Y s w r j z hc
  simp only [siteDecoder, decode, hc, ↓reduceIte]

theorem Admissible.reads (hu : Admissible d b ψ u) (hB : 2 ≤ B)
    (hθ : ∀ᶠ Y in atTop, 0 < θ Y ∧ θ Y < 1) :
    Reads (paperData d B θ pivot) (siteDecoder d B θ pivot b ψ u) u := by
  let C := paperData d B θ pivot
  have hframe := (paperData_arithmetic_inputs d hB θ pivot hθ).2.2
  have hS := C.exceptional_primes_small_of_paperParameters (paperData_parameters d B θ pivot)
  filter_upwards [hframe.dilation_dvd_modulus, hframe.small_dilations, hS] with Y hQ hw hS
  intro s _ n hn r j
  have hm : 0 < ceilIndex (r : ℕ) n + (j : ℕ) := Nat.add_pos_right _ (mem_Ioc.mp j.2).1
  have hwindow : Window d (C.D Y) (C.primes Y) r := by
    refine ⟨C.dilation_pos r, (mem_Ioc.mp r.2).2, hS, ?_, ?_⟩
    · exact fun i p hp => ((mem_activePrimeWindow (d.P i) (C.w Y) p (C.z Y)).mp hp).2.1
    · exact fun i p hp =>
        hw.trans_lt ((mem_activePrimeWindow (d.P i) (C.w Y) p (C.z Y)).mp hp).2.2.1
  unfold siteDecoder
  apply hu.decode_eq hwindow
  have hread := C.actual_read_numerator Y s n r j (hQ r) hn
  refine ⟨hm, ?_, ?_⟩
  · rw [siteRecord_actual d B θ pivot Y s n hn r j, hread]
  · rw [← hread]
    rfl

end LambertDigits.Resonance.Lattice
