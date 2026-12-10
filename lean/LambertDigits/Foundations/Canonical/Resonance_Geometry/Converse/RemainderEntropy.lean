import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.Framework
import LambertDigits.Foundations.Canonical.Resonance_Geometry.Converse.PaperRemainder
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.NatMeanEntropy
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.VariableLengthEntropy
import LambertDigits.Resonance.Geometry.IndependentFoundation.EntropyTransfer.FiniteRemainderRange
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.OfFn

/-!
# Entropy of the actual decorated repeated-prime record

The recorded datum is (valuation, active bit, numerical local factor).
Prime identities and window flags are absent. The local factors may vary
with the prime. The proof counts the genuine decorated record alphabet,
then applies finite Gibbs and an explicit binary composition code.
-/

namespace LambertDigits.Resonance.Geometry.Converse.RemainderEntropy

open Finset Real LambertDigits.Digits.Foundation.EntropyTransfer LambertDigits.Resonance.ZeroBlocks
open scoped Classical
noncomputable section

abbrev RepeatDatum := ℕ × Bool × ℕ
abbrev RepeatRecord := Multiset RepeatDatum

def payloadBound (K v : ℕ) : ℕ := K ^ (2 * (v - 1))

def profileAlphabet (K : ℕ) : List ℕ → Finset RepeatRecord
  | [] => {0}
  | v :: vs => (univ : Finset Bool).biUnion fun b =>
      (range (payloadBound K v + 1)).biUnion fun h =>
        (profileAlphabet K vs).image (fun r => (v, b, h) ::ₘ r)

def profileCapacity (K : ℕ) : List ℕ → ℕ
  | [] => 1
  | v :: vs => (2 * (payloadBound K v + 1)) * profileCapacity K vs

def profileWeight (vs : List ℕ) : ℕ := (vs.map (fun v => v - 1)).sum

def valuationProfile (r : RepeatRecord) : List ℕ :=
  (r.map Prod.fst).sort (· ≤ ·)

def excessWeight (r : RepeatRecord) : ℕ := (r.map (fun x => x.1 - 1)).sum

theorem profileCapacity_pos (K : ℕ) (vs : List ℕ) : 0 < profileCapacity K vs := by
  induction vs with
  | nil => simp [profileCapacity]
  | cons v vs ih => exact Nat.mul_pos (by unfold payloadBound; positivity) ih

theorem card_profileAlphabet_le (K : ℕ) (vs : List ℕ) :
    (profileAlphabet K vs).card ≤ profileCapacity K vs := by
  induction vs with
  | nil => simp [profileAlphabet, profileCapacity]
  | cons v vs ih =>
      have hinner (b : Bool) :
          ((range (payloadBound K v + 1)).biUnion fun h =>
            (profileAlphabet K vs).image (fun r => (v, b, h) ::ₘ r)).card ≤
            (payloadBound K v + 1) * (profileAlphabet K vs).card := by
        simpa only [card_range] using
          (card_biUnion_le_card_mul (range (payloadBound K v + 1))
            (fun h => (profileAlphabet K vs).image (fun r => (v, b, h) ::ₘ r))
            (profileAlphabet K vs).card (fun _ _ => card_image_le))
      have houter := card_biUnion_le_card_mul (univ : Finset Bool)
        (fun b => (range (payloadBound K v + 1)).biUnion fun h =>
          (profileAlphabet K vs).image (fun r => (v, b, h) ::ₘ r))
        ((payloadBound K v + 1) * (profileAlphabet K vs).card) (fun b _ => hinner b)
      have hcard : (univ : Finset Bool).card = 2 := by decide
      rw [hcard] at houter
      change (profileAlphabet K (v :: vs)).card ≤ _ at houter
      exact houter.trans (by
        change 2 * ((payloadBound K v + 1) * (profileAlphabet K vs).card) ≤
          (2 * (payloadBound K v + 1)) * profileCapacity K vs
        rw [← mul_assoc]
        exact Nat.mul_le_mul_left _ ih)

theorem mem_profileAlphabet (K : ℕ) (vs : List ℕ) (r : RepeatRecord)
    (hprofile : r.map Prod.fst = (vs : Multiset ℕ))
    (hbound : ∀ x ∈ r, x.2.2 ≤ payloadBound K x.1) :
    r ∈ profileAlphabet K vs := by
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
      have hm : r.erase (v, b, h) ∈ profileAlphabet K vs :=
        ih _ hrest (fun x hmem => hbound x (Multiset.mem_of_mem_erase hmem))
      refine mem_biUnion.mpr ⟨b, mem_univ _, mem_biUnion.mpr
        ⟨h, mem_range.mpr (by omega), mem_image.mpr ⟨r.erase (v, b, h), hm, ?_⟩⟩⟩
      exact Multiset.cons_erase hx

theorem valuationProfile_map (r : RepeatRecord) :
    (valuationProfile r : Multiset ℕ) = r.map Prod.fst :=
  Multiset.sort_eq _ _

theorem valuationProfile_valid (r : RepeatRecord)
    (hvalid : ∀ x ∈ r, 2 ≤ x.1) : ∀ v ∈ valuationProfile r, 2 ≤ v := by
  intro v hv
  have hm : v ∈ r.map Prod.fst := (Multiset.mem_sort (· ≤ ·)).mp hv
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hm
  exact hvalid x hx

theorem profileWeight_valuationProfile (r : RepeatRecord) :
    profileWeight (valuationProfile r) = excessWeight r := by
  have h := congrArg (fun m : Multiset ℕ => (m.map (fun v => v - 1)).sum)
    (valuationProfile_map r)
  simpa only [Multiset.map_coe, Multiset.sum_coe, Multiset.map_map,
    Function.comp_def, profileWeight, excessWeight] using h

theorem payload_choices_le {K v : ℕ} (hK : 1 ≤ K) (hv : 2 ≤ v) :
    2 * (payloadBound K v + 1) ≤ (4 * K ^ 2) ^ (v - 1) := by
  have hs : 1 ≤ v - 1 := by omega
  have hpow : 1 ≤ payloadBound K v := one_le_pow₀ hK
  have hfour : 4 ≤ (4 : ℕ) ^ (v - 1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 4) hs
  calc
    2 * (payloadBound K v + 1) ≤ 4 * payloadBound K v := by omega
    _ ≤ (4 : ℕ) ^ (v - 1) * payloadBound K v := Nat.mul_le_mul_right _ hfour
    _ = (4 * K ^ 2) ^ (v - 1) := by simp only [payloadBound, mul_pow, pow_mul]

theorem profileCapacity_le {K : ℕ} (hK : 1 ≤ K) (vs : List ℕ)
    (hvalid : ∀ v ∈ vs, 2 ≤ v) :
    profileCapacity K vs ≤ (4 * K ^ 2) ^ profileWeight vs := by
  induction vs with
  | nil => simp [profileCapacity, profileWeight]
  | cons v vs ih =>
      have hv := hvalid v (by simp)
      have ht := ih (fun x hx => hvalid x (by simp [hx]))
      have hh := Nat.mul_le_mul (payload_choices_le hK hv) ht
      simpa only [profileCapacity, profileWeight, List.map_cons, List.sum_cons, pow_add] using hh

/-- The MStar growth hypothesis is K^v. At repeated primes its exponent is
bounded by 2(v-1), including the exact equality case v=2. -/
theorem value_le_payloadBound {a : ℕ} (d : MStarData a) {v h : ℕ}
    (hv : 2 ≤ v) (hh : (h : ℝ) ≤ d.K ^ v) :
    h ≤ payloadBound d.majorantBase v := by
  have hK : 0 ≤ d.K := by linarith [d.two_le_K]
  have hceil : (h : ℝ) ≤ (d.majorantBase : ℝ) ^ v :=
    hh.trans (pow_le_pow_left₀ hK (Nat.le_ceil d.K) v)
  have hn : h ≤ d.majorantBase ^ v := by exact_mod_cast hceil
  exact hn.trans (Nat.pow_le_pow_right
    (by have := d.two_le_majorantBase; omega) (by omega : v ≤ 2 * (v - 1)))

theorem log_profileCapacity_le {K : ℕ} (hK : 1 ≤ K) (vs : List ℕ)
    (hvalid : ∀ v ∈ vs, 2 ≤ v) :
    log (profileCapacity K vs : ℝ) ≤
      (profileWeight vs : ℝ) * log (4 * K ^ 2 : ℕ) := by
  have hp : (0 : ℝ) < profileCapacity K vs := Nat.cast_pos.mpr (profileCapacity_pos K vs)
  have hb : (profileCapacity K vs : ℝ) ≤ ((4 * K ^ 2) ^ profileWeight vs : ℕ) := by
    exact_mod_cast profileCapacity_le hK vs hvalid
  have h := Real.log_le_log hp hb
  simpa only [Nat.cast_pow, Real.log_pow] using h

/-- Finite Gibbs for the genuine decorated record. The only intermediate
cost is the entropy of the actual valuation profile, not prime identities. -/
theorem entropy_repeated_le_profile {Ω : Type*} (S : Sample Ω)
    {K : ℕ} (hK : 1 ≤ K) (R : Ω → RepeatRecord)
    (hvalid : ∀ i ∈ S.s, ∀ x ∈ R i, 2 ≤ x.1)
    (hbound : ∀ i ∈ S.s, ∀ x ∈ R i, x.2.2 ≤ payloadBound K x.1) :
    S.H R ≤ S.H (fun i => valuationProfile (R i)) +
      S.expectation (fun i => (excessWeight (R i) : ℝ)) * log (4 * K ^ 2 : ℕ) := by
  let Q : List ℕ → RepeatRecord → ℝ := fun vs r =>
    if r ∈ profileAlphabet K vs then 1 / (profileCapacity K vs : ℝ) else 0
  have hmem (i : Ω) (hi : i ∈ S.s) : R i ∈ profileAlphabet K (valuationProfile (R i)) :=
    mem_profileAlphabet K _ _ (valuationProfile_map _).symm (hbound i hi)
  have hQ : ∀ vs r, 0 ≤ Q vs r := by
    intro vs r
    dsimp [Q]
    split_ifs <;> positivity
  have hrows : ∀ vs, ∑ r ∈ S.s.image R, Q vs r ≤ 1 := by
    intro vs
    dsimp only [Q]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    have hcard : ((S.s.image R).filter (fun r => r ∈ profileAlphabet K vs)).card ≤
        profileCapacity K vs :=
      (card_le_card (fun r hr => (mem_filter.mp hr).2)).trans (card_profileAlphabet_le K vs)
    exact (div_le_one (Nat.cast_pos.mpr (profileCapacity_pos K vs))).mpr (by exact_mod_cast hcard)
  have hpos : ∀ i ∈ S.s, 0 < S.w i → 0 < Q (valuationProfile (R i)) (R i) := by
    intro i hi _
    dsimp only [Q]
    rw [if_pos (hmem i hi)]
    exact one_div_pos.mpr (Nat.cast_pos.mpr (profileCapacity_pos _ _))
  have h := S.conditional_crossEntropy_ge (fun i => valuationProfile (R i)) R Q hQ hrows hpos
  have hdet : S.H R ≤ S.H (fun i => (valuationProfile (R i), R i)) :=
    S.H_le_of_determined _ _ (fun _ _ _ _ he => congrArg Prod.snd he)
  have hcost : S.expectation (fun i => -log (Q (valuationProfile (R i)) (R i))) ≤
      S.expectation (fun i => (excessWeight (R i) : ℝ)) * log (4 * K ^ 2 : ℕ) := by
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

/-- A positive composition part x+1 is x zeros followed by one. -/
def unaryEncode : List ℕ → List (Fin 2)
  | [] => []
  | x :: xs => List.replicate x 0 ++ (1 :: unaryEncode xs)

def unaryDecode (pending : ℕ) : List (Fin 2) → List ℕ
  | [] => []
  | b :: bs => if b = 0 then unaryDecode (pending + 1) bs
      else pending :: unaryDecode 0 bs

theorem unaryDecode_zero_prefix (pending count : ℕ) (bs : List (Fin 2)) :
    unaryDecode pending (List.replicate count 0 ++ bs) =
      unaryDecode (pending + count) bs := by
  induction count generalizing pending with
  | zero => simp
  | succ count ih =>
      simp only [List.replicate_succ, List.cons_append, unaryDecode, if_true]
      rw [ih]
      congr 1
      omega

theorem unaryDecode_unaryEncode (xs : List ℕ) : unaryDecode 0 (unaryEncode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [unaryEncode, unaryDecode_zero_prefix]
      simp only [unaryDecode, show (1 : Fin 2) ≠ 0 by decide, if_false, Nat.zero_add, ih]

theorem unaryEncode_injective : Function.Injective unaryEncode := by
  intro xs ys h
  simpa only [unaryDecode_unaryEncode] using congrArg (unaryDecode 0) h

def unaryLength (xs : List ℕ) : ℕ := (unaryEncode xs).length

theorem unaryLength_eq (xs : List ℕ) : unaryLength xs = (xs.map (fun x => x + 1)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [unaryLength, unaryEncode, List.length_append, List.length_replicate,
        List.length_cons, List.map_cons, List.sum_cons] at *
      omega

def unaryFunction (xs : List ℕ) : Fin (unaryLength xs) → Fin 2 :=
  (unaryEncode xs).get

def unaryEncoder (n : ℕ) (xs : {xs : List ℕ // unaryLength xs = n}) : Fin n → Fin 2 :=
  fun i => unaryFunction xs.val (Fin.cast xs.property.symm i)

theorem unaryEncoder_injective (n : ℕ) : Function.Injective (unaryEncoder n) := by
  intro xs ys h
  apply Subtype.ext
  apply unaryEncode_injective
  have he (u : {xs : List ℕ // unaryLength xs = n}) :
      List.ofFn (unaryEncoder n u) = unaryEncode u.val := by
    have hh := List.ofFn_congr u.property (unaryFunction u.val)
    unfold unaryEncoder
    rw [← hh]
    exact List.ofFn_get _
  rw [← he xs, ← he ys, h]

theorem profile_sub_two_reconstruct (vs : List ℕ) (hv : ∀ v ∈ vs, 2 ≤ v) :
    (vs.map (fun v => v - 2)).map (fun x => x + 2) = vs := by
  rw [List.map_map]
  calc
    _ = vs.map id := List.map_congr_left (fun v hmem => by
      dsimp
      have h := hv v hmem
      omega)
    _ = vs := List.map_id _

theorem unaryLength_profile_sub_two (vs : List ℕ) (hv : ∀ v ∈ vs, 2 ≤ v) :
    unaryLength (vs.map (fun v => v - 2)) = profileWeight vs := by
  rw [unaryLength_eq, List.map_map]
  unfold profileWeight
  congr 1
  exact List.map_congr_left (fun v hmem => by
    dsimp
    have h := hv v hmem
    omega)

/-- The actual profile is encoded in exactly the total positive excess.
Sorting only chooses a canonical representative; no prime is recorded. -/
theorem entropy_profile_le_mean {Ω : Type*} (S : Sample Ω) (R : Ω → RepeatRecord)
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

/-- The full paper-sized repeated-record budget. The active bit and the
prime-dependent numerical value are both included in the constant 8K². -/
theorem entropy_repeated_le_mean {Ω : Type*} (S : Sample Ω)
    {K : ℕ} (hK : 1 ≤ K) (R : Ω → RepeatRecord)
    (hvalid : ∀ i ∈ S.s, ∀ x ∈ R i, 2 ≤ x.1)
    (hbound : ∀ i ∈ S.s, ∀ x ∈ R i, x.2.2 ≤ payloadBound K x.1)
    {mu : ℝ} (hmu : 0 < mu)
    (hmean : S.expectation (fun i => (excessWeight (R i) : ℝ)) ≤ mu) :
    S.H R ≤ natMeanEntropyBound mu + mu * log (8 * K ^ 2 : ℕ) := by
  have hbase : 0 < 4 * K ^ 2 := by positivity
  have hlog : 0 ≤ log (4 * K ^ 2 : ℕ) := log_nonneg (by exact_mod_cast hbase)
  have hsplit : log (8 * K ^ 2 : ℕ) = log 2 + log (4 * K ^ 2 : ℕ) := by
    rw [show 8 * K ^ 2 = 2 * (4 * K ^ 2) by ring, Nat.cast_mul]
    exact log_mul (by norm_num) (by exact_mod_cast hbase.ne')
  calc
    S.H R ≤ S.H (fun i => valuationProfile (R i)) +
        S.expectation (fun i => (excessWeight (R i) : ℝ)) * log (4 * K ^ 2 : ℕ) :=
      entropy_repeated_le_profile S hK R hvalid hbound
    _ ≤ (natMeanEntropyBound mu + mu * log 2) + mu * log (4 * K ^ 2 : ℕ) :=
      add_le_add (entropy_profile_le_mean S R hvalid hmu hmean)
        (mul_le_mul_of_nonneg_right hmean hlog)
    _ = _ := by rw [hsplit]; ring

theorem entropy_mstar_repeated_le_mean {Ω : Type*} (S : Sample Ω)
    {a : ℕ} (d : MStarData a) (R : Ω → RepeatRecord)
    (hvalid : ∀ i ∈ S.s, ∀ x ∈ R i, 2 ≤ x.1)
    (hgrowth : ∀ i ∈ S.s, ∀ x ∈ R i, (x.2.2 : ℝ) ≤ d.K ^ x.1)
    {mu : ℝ} (hmu : 0 < mu)
    (hmean : S.expectation (fun i => (excessWeight (R i) : ℝ)) ≤ mu) :
    S.H R ≤ natMeanEntropyBound mu + mu * log (8 * d.majorantBase ^ 2 : ℕ) := by
  apply entropy_repeated_le_mean S (by have := d.two_le_majorantBase; omega)
    R hvalid _ hmu hmean
  intro i hi x hx
  exact value_le_payloadBound d (hvalid i hi x hx) (hgrowth i hi x hx)

/-- The code length is the literal excess-valuation sum over all large primes. -/
theorem excessWeight_paperRestRecord {a : ℕ} (d : MStarData a)
    (D : ℕ) (P : Finset ℕ) (n : ℕ) :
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

/-- This bound applies to the paper's actual Q-record, including G_p(v)
and the active bit. Its sole probabilistic hypothesis is an actual first moment. -/
theorem entropy_paperRepeated_le_mean {Ω : Type*} (S : Sample Ω)
    {a : ℕ} (d : MStarData a) (D : ℕ) (P : Finset ℕ) (n : Ω → ℕ)
    (hS : ∀ p ∈ d.S₀, p ≤ D) {mu : ℝ} (hmu : 0 < mu)
    (hmean : S.expectation (fun i =>
      ((∑ p ∈ paperLargePrimes D (n i), ((n i).factorization p - 1) : ℕ) : ℝ)) ≤ mu) :
    S.H (fun i => (paperRestRecord d D P (n i)).repeatedLarge) ≤
      natMeanEntropyBound mu + mu * log (8 * d.majorantBase ^ 2 : ℕ) := by
  apply entropy_mstar_repeated_le_mean S d _
    (fun i _ x hx => paperRestRecord_repeated_ge_two d D P (n i) hx)
    (fun i _ x hx => paperRestRecord_repeated_value_le d D P (n i) hS hx) hmu
  simpa only [excessWeight_paperRestRecord] using hmean

/-- The three fields reconstruct the actual record; this is a theorem,
not an external determinism assumption. -/
theorem entropy_paperRest_le_components {Ω : Type*} (S : Sample Ω)
    {D : ℕ} (R : Ω → PaperRestRecord D) :
    S.H R ≤ S.H (fun i => (R i).outsideActiveCount) +
      S.H (fun i => (R i).repeatedLarge) + S.H (fun i => (R i).smallValuations) := by
  have hdet : S.H R ≤ S.H (fun i =>
      ((R i).outsideActiveCount, ((R i).repeatedLarge, (R i).smallValuations))) := by
    apply S.H_le_of_determined
    intro i hi j hj he
    have ho := congrArg Prod.fst he
    have hr := congrArg (fun x : ℕ × (RepeatRecord × (Fin (D+1) → ℕ)) => x.2.1) he
    have hv := congrArg (fun x : ℕ × (RepeatRecord × (Fin (D+1) → ℕ)) => x.2.2) he
    cases hRi : R i
    cases hRj : R j
    simp only [hRi, hRj] at ho hr hv ⊢
    congr
  have hout := S.H_pair_le (fun i => (R i).outsideActiveCount)
    (fun i => ((R i).repeatedLarge, (R i).smallValuations))
  have hrest := S.H_pair_le (fun i => (R i).repeatedLarge)
    (fun i => (R i).smallValuations)
  linarith

/-- A finite-sample budget for the complete actual record, before the
paper's later Ecap compression of the small valuation vector. No prime
identities occur in the repeated-prime cost. -/
theorem entropy_paperRest_le_moments {Ω : Type*} (S : Sample Ω)
    {a : ℕ} (d : MStarData a) (D : ℕ) (P : Finset ℕ) (n : Ω → ℕ)
    (hS : ∀ p ∈ d.S₀, p ≤ D)
    {outsideMean repeatMean : ℝ} (houtside : 0 < outsideMean) (hrepeated : 0 < repeatMean)
    (smallMean : Fin (D+1) → ℝ) (hsmall : ∀ p, 0 < smallMean p)
    (houtsideMoment : S.expectation (fun i =>
      ((paperOutsideActivePrimes d D P (n i)).card : ℝ)) ≤ outsideMean)
    (hrepeatMoment : S.expectation (fun i =>
      ((∑ p ∈ paperLargePrimes D (n i), ((n i).factorization p - 1) : ℕ) : ℝ)) ≤ repeatMean)
    (hsmallMoment : ∀ p : Fin (D+1), S.expectation (fun i =>
      (((n i).factorization (p : ℕ)) : ℝ)) ≤ smallMean p) :
    S.H (fun i => paperRestRecord d D P (n i)) ≤
      (log (outsideMean + 1) + 1) +
      (natMeanEntropyBound repeatMean + repeatMean * log (8 * d.majorantBase ^ 2 : ℕ)) +
      ∑ p : Fin (D+1), natMeanEntropyBound (smallMean p) := by
  have ho := S.H_nat_le_log_of_mean
    (fun i => (paperRestRecord d D P (n i)).outsideActiveCount) houtside houtsideMoment
  have hr := entropy_paperRepeated_le_mean S d D P n hS hrepeated hrepeatMoment
  have hs : S.H (fun i => (paperRestRecord d D P (n i)).smallValuations) ≤
      ∑ p : Fin (D+1), natMeanEntropyBound (smallMean p) := by
    apply (S.H_fintype_pi_le_sum _).trans
    apply sum_le_sum
    intro p hp
    exact S.H_nat_le_of_mean _ (hsmall p) (hsmallMoment p)
  exact (entropy_paperRest_le_components S _).trans (add_le_add (add_le_add ho hr) hs)

/-- Exceptional values, including signed H_p(0), are determined by the
named small valuations. Their numerical size adds no entropy cost. -/
theorem entropy_exceptional_values_le_valuations {Ω : Type*} (S : Sample Ω)
    {a : ℕ} (d : MStarData a) (n : Ω → ℕ) :
    S.H (fun i => fun p : d.S₀ => d.H p ((n i).factorization p)) ≤
      ∑ p : d.S₀, S.H (fun i => (n i).factorization p) := by
  have hdet : S.H (fun i => fun p : d.S₀ => d.H p ((n i).factorization p)) ≤
      S.H (fun i => fun p : d.S₀ => (n i).factorization p) := by
    apply S.H_le_of_determined
    intro i hi j hj he
    funext p
    exact congrArg (d.H p) (congrFun he p)
  exact hdet.trans (S.H_fintype_pi_le_sum _)

/-- The possibly negative C* factor is fixed and nonzero. It is retained
in the coefficient formulas and has entropy zero. -/
theorem exceptional_zero_factor_ne_zero {a : ℕ} (d : MStarData a) :
    (∏ p ∈ d.S₀, d.H p 0) ≠ 0 := by
  simpa only [d.coeff_one] using d.coeff_one_ne_zero

theorem entropy_exceptional_zero_factor {Ω : Type*} (S : Sample Ω)
    {a : ℕ} (d : MStarData a) : S.H (fun _ => ∏ p ∈ d.S₀, d.H p 0) = 0 :=
  S.H_const _

#print axioms mem_profileAlphabet
#print axioms card_profileAlphabet_le
#print axioms value_le_payloadBound
#print axioms entropy_repeated_le_profile
#print axioms unaryEncoder_injective
#print axioms entropy_profile_le_mean
#print axioms entropy_repeated_le_mean
#print axioms entropy_mstar_repeated_le_mean
#print axioms excessWeight_paperRestRecord
#print axioms entropy_paperRepeated_le_mean
#print axioms entropy_paperRest_le_moments
#print axioms entropy_exceptional_values_le_valuations
#print axioms exceptional_zero_factor_ne_zero
#print axioms entropy_exceptional_zero_factor

end
end LambertDigits.Resonance.Geometry.Converse.RemainderEntropy
