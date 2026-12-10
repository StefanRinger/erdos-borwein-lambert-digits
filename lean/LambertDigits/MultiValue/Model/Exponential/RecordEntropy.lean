import LambertDigits.MultiValue.Model.Exponential.RemainderRecords
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.RemainderEntropy

/-! # Exact entropy of class-labelled repeated prime records

The Boolean label is replaced by
an optional prime-class index. The resulting coding constant is exactly
4 (rank + 1) K². Exceptional local values remain in the small-prime record.
-/

noncomputable section
open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer
open scoped Classical
namespace LambertDigits.MultiValue.Model
namespace MultiValueData

def majorantBase {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) : ℕ := ⌈d.K⌉₊

/-- The integer coding majorant.
-/
theorem two_le_majorantBase {rank : ℕ} {a : Fin rank → ℕ} (d : MultiValueData a) : 2 ≤ d.majorantBase := by
  have h : (2 : ℝ) ≤ (d.majorantBase : ℝ) :=
    d.two_le_K.trans (Nat.le_ceil d.K)
  exact_mod_cast h

end MultiValueData
namespace Exponential.RecordEntropy
open LambertDigits.Resonance.Geometry.Converse.RemainderEntropy
variable {rank : ℕ}

abbrev RepeatDatum (rank : ℕ) := ℕ × Option (Fin rank) × ℕ
abbrev RepeatRecord (rank : ℕ) := Multiset (RepeatDatum rank)

def payloadBound (K v : ℕ) : ℕ := K ^ (2 * (v - 1))

def profileAlphabet (rank K : ℕ) : List ℕ → Finset (RepeatRecord rank)
  | [] => {0}
  | v :: vs => (univ : Finset (Option (Fin rank))).biUnion fun b =>
      (range (payloadBound K v + 1)).biUnion fun h =>
        (profileAlphabet rank K vs).image (fun r => (v, b, h) ::ₘ r)

def profileCapacity (rank K : ℕ) : List ℕ → ℕ
  | [] => 1
  | v :: vs => ((rank + 1) * (payloadBound K v + 1)) * profileCapacity rank K vs

def valuationProfile (r : RepeatRecord rank) : List ℕ :=
  (r.map Prod.fst).sort (· ≤ ·)

def excessWeight (r : RepeatRecord rank) : ℕ := (r.map (fun x => x.1 - 1)).sum

theorem profileCapacity_pos (rank K : ℕ) (vs : List ℕ) : 0 < profileCapacity rank K vs := by
  induction vs with
  | nil => simp [profileCapacity]
  | cons v vs ih => exact Nat.mul_pos (by unfold payloadBound; positivity) ih

theorem card_profileAlphabet_le (rank K : ℕ) (vs : List ℕ) :
    (profileAlphabet rank K vs).card ≤ profileCapacity rank K vs := by
  induction vs with
  | nil => simp [profileAlphabet, profileCapacity]
  | cons v vs ih =>
      have hinner (b : Option (Fin rank)) :
          ((range (payloadBound K v + 1)).biUnion fun h =>
            (profileAlphabet rank K vs).image (fun r => (v, b, h) ::ₘ r)).card ≤
            (payloadBound K v + 1) * (profileAlphabet rank K vs).card := by
        simpa only [card_range] using
          (card_biUnion_le_card_mul (range (payloadBound K v + 1))
            (fun h => (profileAlphabet rank K vs).image (fun r => (v, b, h) ::ₘ r))
            (profileAlphabet rank K vs).card (fun _ _ => card_image_le))
      have houter := card_biUnion_le_card_mul (univ : Finset (Option (Fin rank)))
        (fun b => (range (payloadBound K v + 1)).biUnion fun h =>
          (profileAlphabet rank K vs).image (fun r => (v, b, h) ::ₘ r))
        ((payloadBound K v + 1) * (profileAlphabet rank K vs).card) (fun b _ => hinner b)
      have hcard : (univ : Finset (Option (Fin rank))).card = rank + 1 := by simp
      rw [hcard] at houter
      change (profileAlphabet rank K (v :: vs)).card ≤ _ at houter
      exact houter.trans (by
        change (rank + 1) * ((payloadBound K v + 1) * (profileAlphabet rank K vs).card) ≤
          ((rank + 1) * (payloadBound K v + 1)) * profileCapacity rank K vs
        rw [← mul_assoc]
        exact Nat.mul_le_mul_left _ ih)

theorem mem_profileAlphabet (rank K : ℕ) (vs : List ℕ) (r : RepeatRecord rank)
    (hprofile : r.map Prod.fst = (vs : Multiset ℕ))
    (hbound : ∀ x ∈ r, x.2.2 ≤ payloadBound K x.1) :
    r ∈ profileAlphabet rank K vs := by
  induction vs generalizing r with
  | nil =>
      have hr : r = 0 := Multiset.map_eq_zero.mp hprofile
      simp [hr, profileAlphabet]
  | cons v vs ih =>
      change r.map Prod.fst = v ::ₘ (vs : Multiset ℕ) at hprofile
      obtain ⟨x, hx, hv, hrest⟩ :=
        (Multiset.map_eq_cons Prod.fst r (vs : Multiset ℕ) v).mpr hprofile
      rcases x with ⟨v', b, h⟩
      dsimp at hv
      subst v'
      have hval := hbound (v, b, h) hx
      change h ≤ payloadBound K v at hval
      have hm : r.erase (v, b, h) ∈ profileAlphabet rank K vs :=
        ih _ hrest (fun x hmem => hbound x (Multiset.mem_of_mem_erase hmem))
      refine mem_biUnion.mpr ⟨b, mem_univ _, mem_biUnion.mpr
        ⟨h, mem_range.mpr (by omega), mem_image.mpr ⟨r.erase (v, b, h), hm, ?_⟩⟩⟩
      exact Multiset.cons_erase hx

theorem valuationProfile_map (r : RepeatRecord rank) :
    (valuationProfile r : Multiset ℕ) = r.map Prod.fst :=
  Multiset.sort_eq _ _

theorem valuationProfile_valid (r : RepeatRecord rank)
    (hvalid : ∀ x ∈ r, 2 ≤ x.1) : ∀ v ∈ valuationProfile r, 2 ≤ v := by
  intro v hv
  have hm : v ∈ r.map Prod.fst := (Multiset.mem_sort (· ≤ ·)).mp hv
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hm
  exact hvalid x hx

theorem profileWeight_valuationProfile (r : RepeatRecord rank) :
    profileWeight (valuationProfile r) = excessWeight r := by
  have h := congrArg (fun m : Multiset ℕ => (m.map (fun v => v - 1)).sum)
    (valuationProfile_map r)
  simpa only [Multiset.map_coe, Multiset.sum_coe, Multiset.map_map,
    Function.comp_def, profileWeight, excessWeight] using h

theorem payload_choices_le {K v : ℕ} (hK : 1 ≤ K) (hv : 2 ≤ v) :
    (rank + 1) * (payloadBound K v + 1) ≤ (2 * (rank + 1) * K ^ 2) ^ (v - 1) := by
  have hs : 1 ≤ v - 1 := by omega
  have hpow : 1 ≤ payloadBound K v := one_le_pow₀ hK
  have hfour : 2 * (rank + 1) ≤ (2 * (rank + 1) : ℕ) ^ (v - 1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 2 * (rank + 1)) hs
  calc
    (rank + 1) * (payloadBound K v + 1) ≤ (2 * (rank + 1)) * payloadBound K v := by nlinarith
    _ ≤ (2 * (rank + 1) : ℕ) ^ (v - 1) * payloadBound K v := Nat.mul_le_mul_right _ hfour
    _ = (2 * (rank + 1) * K ^ 2) ^ (v - 1) := by simp only [payloadBound, mul_pow, pow_mul]

theorem profileCapacity_le {K : ℕ} (hK : 1 ≤ K) (vs : List ℕ)
    (hvalid : ∀ v ∈ vs, 2 ≤ v) :
    profileCapacity rank K vs ≤ (2 * (rank + 1) * K ^ 2) ^ profileWeight vs := by
  induction vs with
  | nil => simp [profileCapacity, profileWeight]
  | cons v vs ih =>
      have hv := hvalid v (by simp)
      have ht := ih (fun x hx => hvalid x (by simp [hx]))
      have hh := Nat.mul_le_mul (payload_choices_le (rank := rank) hK hv) ht
      simpa only [profileCapacity, profileWeight, List.map_cons, List.sum_cons, pow_add] using hh

theorem log_profileCapacity_le {K : ℕ} (hK : 1 ≤ K) (vs : List ℕ)
    (hvalid : ∀ v ∈ vs, 2 ≤ v) :
    log (profileCapacity rank K vs : ℝ) ≤
      (profileWeight vs : ℝ) * log (2 * (rank + 1) * K ^ 2 : ℕ) := by
  have hp : (0 : ℝ) < profileCapacity rank K vs := Nat.cast_pos.mpr (profileCapacity_pos rank K vs)
  have hb : (profileCapacity rank K vs : ℝ) ≤ ((2 * (rank + 1) * K ^ 2) ^ profileWeight vs : ℕ) := by
    exact_mod_cast profileCapacity_le hK vs hvalid
  have h := Real.log_le_log hp hb
  simpa only [Nat.cast_pow, Real.log_pow] using h

/-- Finite Gibbs for the genuine decorated record. The only intermediate
cost is the entropy of the actual valuation profile, not prime identities. -/
theorem entropy_repeated_le_profile {Ω : Type*} (S : Sample Ω)
    {K : ℕ} (hK : 1 ≤ K) (R : Ω → RepeatRecord rank)
    (hvalid : ∀ i ∈ S.s, ∀ x ∈ R i, 2 ≤ x.1)
    (hbound : ∀ i ∈ S.s, ∀ x ∈ R i, x.2.2 ≤ payloadBound K x.1) :
    S.H R ≤ S.H (fun i => valuationProfile (R i)) +
      S.expectation (fun i => (excessWeight (R i) : ℝ)) * log (2 * (rank + 1) * K ^ 2 : ℕ) := by
  let Q : List ℕ → RepeatRecord rank → ℝ := fun vs r =>
    if r ∈ profileAlphabet rank K vs then 1 / (profileCapacity rank K vs : ℝ) else 0
  have hmem (i : Ω) (hi : i ∈ S.s) : R i ∈ profileAlphabet rank K (valuationProfile (R i)) :=
    mem_profileAlphabet rank K _ _ (valuationProfile_map _).symm (hbound i hi)
  have hQ : ∀ vs r, 0 ≤ Q vs r := by
    intro vs r
    dsimp [Q]
    split_ifs <;> positivity
  have hrows : ∀ vs, ∑ r ∈ S.s.image R, Q vs r ≤ 1 := by
    intro vs
    dsimp only [Q]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    have hcard : ((S.s.image R).filter (fun r => r ∈ profileAlphabet rank K vs)).card ≤
        profileCapacity rank K vs :=
      (card_le_card (fun r hr => (mem_filter.mp hr).2)).trans (card_profileAlphabet_le rank K vs)
    exact (div_le_one (Nat.cast_pos.mpr (profileCapacity_pos rank K vs))).mpr (by exact_mod_cast hcard)
  have hpos : ∀ i ∈ S.s, 0 < S.w i → 0 < Q (valuationProfile (R i)) (R i) := by
    intro i hi _
    dsimp only [Q]
    rw [if_pos (hmem i hi)]
    exact one_div_pos.mpr (Nat.cast_pos.mpr (profileCapacity_pos _ _ _))
  have h := S.conditional_crossEntropy_ge (fun i => valuationProfile (R i)) R Q hQ hrows hpos
  have hdet : S.H R ≤ S.H (fun i => (valuationProfile (R i), R i)) :=
    S.H_le_of_determined _ _ (fun _ _ _ _ he => congrArg Prod.snd he)
  have hcost : S.expectation (fun i => -log (Q (valuationProfile (R i)) (R i))) ≤
      S.expectation (fun i => (excessWeight (R i) : ℝ)) * log (2 * (rank + 1) * K ^ 2 : ℕ) := by
    unfold Sample.expectation
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    dsimp only [Q]
    rw [if_pos (hmem i hi), one_div, log_inv, neg_neg]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (S.w_nonneg i hi)
    simpa only [profileWeight_valuationProfile] using
      log_profileCapacity_le hK _ (valuationProfile_valid _ (hvalid i hi))
  exact hdet.trans (h.trans (add_le_add le_rfl hcost))

/-- The actual profile is encoded in exactly the total positive excess.
Sorting only chooses a canonical representative; no prime is recorded. -/
theorem entropy_profile_le_mean {Ω : Type*} (S : Sample Ω) (R : Ω → RepeatRecord rank)
    (hvalid : ∀ i ∈ S.s, ∀ x ∈ R i, 2 ≤ x.1)
    {mu : ℝ} (hmu : 0 < mu)
    (hmean : S.expectation (fun i => (excessWeight (R i) : ℝ)) ≤ mu) :
    S.H (fun i => valuationProfile (R i)) ≤ natMeanEntropyBound mu + mu * log 2 := by
  let X : Ω → List ℕ := fun i => (valuationProfile (R i)).map (fun v => v - 2)
  have hdet : S.H (fun i => valuationProfile (R i)) ≤ S.H X := by
    apply S.H_le_of_determined
    intro i hi j hj he
    have hh := congrArg (List.map (fun x : ℕ => x + 2)) he
    dsimp only [X] at hh
    rwa [profile_sub_two_reconstruct _ (valuationProfile_valid _ (hvalid j hj)),
      profile_sub_two_reconstruct _ (valuationProfile_valid _ (hvalid i hi))] at hh
  have hlen : S.expectation (fun i => (unaryLength (X i) : ℝ)) =
      S.expectation (fun i => (excessWeight (R i) : ℝ)) := by
    apply sum_congr rfl
    intro i hi
    dsimp only [X]
    rw [unaryLength_profile_sub_two _ (valuationProfile_valid _ (hvalid i hi)),
      profileWeight_valuationProfile]
  have hm : S.expectation (fun i => (unaryLength (X i) : ℝ)) ≤ mu := hlen.trans_le hmean
  exact hdet.trans (S.H_le_code_mean_bound X unaryLength 2 (by decide)
    unaryEncoder unaryEncoder_injective hmu hm)

/-- the exact repeated-record budget includes all
rank + 1 labels and the prime-dependent numerical payload.
-/
theorem entropy_repeated_le_mean {Ω : Type*} (S : Sample Ω)
    {K : ℕ} (hK : 1 ≤ K) (R : Ω → RepeatRecord rank)
    (hvalid : ∀ i ∈ S.s, ∀ x ∈ R i, 2 ≤ x.1)
    (hbound : ∀ i ∈ S.s, ∀ x ∈ R i, x.2.2 ≤ payloadBound K x.1)
    {mu : ℝ} (hmu : 0 < mu)
    (hmean : S.expectation (fun i => (excessWeight (R i) : ℝ)) ≤ mu) :
    S.H R ≤ natMeanEntropyBound mu + mu * log (4 * (rank + 1) * K ^ 2 : ℕ) := by
  have hbase : 0 < 2 * (rank + 1) * K ^ 2 := by positivity
  have hlog : 0 ≤ log (2 * (rank + 1) * K ^ 2 : ℕ) := log_nonneg (by exact_mod_cast hbase)
  have hsplit : log (4 * (rank + 1) * K ^ 2 : ℕ) = log 2 + log (2 * (rank + 1) * K ^ 2 : ℕ) := by
    rw [show 4 * (rank + 1) * K ^ 2 = 2 * (2 * (rank + 1) * K ^ 2) by ring, Nat.cast_mul]
    exact log_mul (by norm_num) (by exact_mod_cast hbase.ne')
  calc
    S.H R ≤ S.H (fun i => valuationProfile (R i)) +
        S.expectation (fun i => (excessWeight (R i) : ℝ)) * log (2 * (rank + 1) * K ^ 2 : ℕ) :=
      entropy_repeated_le_profile S hK R hvalid hbound
    _ ≤ (natMeanEntropyBound mu + mu * log 2) + mu * log (2 * (rank + 1) * K ^ 2 : ℕ) :=
      add_le_add (entropy_profile_le_mean S R hvalid hmu hmean)
        (mul_le_mul_of_nonneg_right hmean hlog)
    _ = _ := by rw [hsplit]; ring

/-- Exact decorated remainder coding.
-/
theorem value_le_payloadBound {a : Fin rank → ℕ} (d : MultiValueData a) {v h : ℕ}
    (hv : 2 ≤ v) (hh : (h : ℝ) ≤ d.K ^ v) :
    h ≤ payloadBound d.majorantBase v := by
  have hK : 0 ≤ d.K := by linarith [d.two_le_K]
  have hceil : (h : ℝ) ≤ (d.majorantBase : ℝ) ^ v :=
    hh.trans (pow_le_pow_left₀ hK (Nat.le_ceil d.K) v)
  have hn : h ≤ d.majorantBase ^ v := by exact_mod_cast hceil
  exact hn.trans (Nat.pow_le_pow_right
    (by have := d.two_le_majorantBase; omega) (by omega : v ≤ 2 * (v - 1)))

/-- Exact decorated remainder coding.
-/
theorem entropy_mstar_repeated_le_mean {Ω : Type*} (S : Sample Ω)
    {a : Fin rank → ℕ} (d : MultiValueData a) (R : Ω → RepeatRecord rank)
    (hvalid : ∀ i ∈ S.s, ∀ x ∈ R i, 2 ≤ x.1)
    (hgrowth : ∀ i ∈ S.s, ∀ x ∈ R i, (x.2.2 : ℝ) ≤ d.K ^ x.1)
    {mu : ℝ} (hmu : 0 < mu)
    (hmean : S.expectation (fun i => (excessWeight (R i) : ℝ)) ≤ mu) :
    S.H R ≤ natMeanEntropyBound mu + mu * log (4 * (rank + 1) * d.majorantBase ^ 2 : ℕ) := by
  apply entropy_repeated_le_mean S (by have := d.two_le_majorantBase; omega)
    R hvalid _ hmu hmean
  intro i hi x hx
  exact value_le_payloadBound d (hvalid i hi x hx) (hgrowth i hi x hx)

/-- Exact decorated remainder coding.
-/
theorem excessWeight_paperRestRecord {a : Fin rank → ℕ} (d : MultiValueData a)
    (D : ℕ) (P : Fin rank → Finset ℕ) (n : ℕ) :
    excessWeight (paperRestRecord d D P n).repeatedLarge =
      ∑ p ∈ paperLargePrimes D n, (n.factorization p - 1) := by
  unfold excessWeight paperRestRecord
  simp only [Multiset.map_map, Function.comp_def, Finset.sum_map_val]
  unfold paperRepeatedPrimes
  rw [sum_filter]
  apply sum_congr rfl
  intro p hp
  split_ifs with hv
  · rfl
  · omega

end Exponential.RecordEntropy
end LambertDigits.MultiValue.Model
