import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Interval.Finset.Nat

/-! # Finite artificial unit marks

Distinct prime tags encode each nonneutral local category. The product code is
positive, coprime to the given base parameter, bounded, and recoverable from its
residue modulo a sufficiently large base power. Ordinary valuations zero and
one share the neutral category. At an exceptional prime no category is neutral,
so valuation zero receives its own tag.

This is the finite coding step of the paper. It does not assert a hitting law,
a Poisson limit, or the general finite-proxy correlation transfer.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace LambertDigits.Binary.FiniteEncoding

/-- A separate prime, larger than `c`, for every active category. -/
structure PrimeTags (A : Type*) (c : ℕ) where
  tag : A → ℕ
  injective : Function.Injective tag
  prime : ∀ a : A, Nat.Prime (tag a)
  large : ∀ a : A, c < tag a

theorem exists_primeTags (A : Type*) [Fintype A] (c : ℕ) :
    Nonempty (PrimeTags A c) := by
  classical
  let S : Set ℕ := {p | Nat.Prime p ∧ c < p}
  have hS : S.Infinite := by
    apply Set.infinite_iff_exists_gt.mpr
    intro n
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max n c + 1)
    refine ⟨p, ⟨hprime, ?_⟩, ?_⟩ <;> omega
  let e : ℕ ↪ S := hS.natEmbedding S
  let f : A → ℕ := fun a => (Fintype.equivFin A a).val
  have hf : Function.Injective f :=
    Fin.val_injective.comp (Fintype.equivFin A).injective
  refine ⟨⟨fun a => (e (f a)).val, ?_, ?_, ?_⟩⟩
  · intro a b hab
    exact hf (e.injective (Subtype.ext hab))
  · intro a
    exact (e (f a)).property.1
  · intro a
    exact (e (f a)).property.2

namespace PrimeTags

variable {A : Type*} {c : ℕ} (tags : PrimeTags A c)

/-- A finite subset is encoded by the product of its distinct prime tags. -/
def setCode (s : Finset A) : ℕ := ∏ a ∈ s, tags.tag a

theorem setCode_pos (s : Finset A) : 0 < tags.setCode s := by
  exact Finset.prod_pos (fun a _ => (tags.prime a).pos)

theorem setCode_coprime (hc : 0 < c) (s : Finset A) :
    Nat.Coprime (tags.setCode s) c := by
  apply Nat.coprime_prod_left_iff.mpr
  intro a _
  apply (tags.prime a).coprime_iff_not_dvd.mpr
  intro hdiv
  exact (not_le_of_gt (tags.large a)) (Nat.le_of_dvd hc hdiv)

theorem tag_dvd_setCode_iff (a : A) (s : Finset A) :
    tags.tag a ∣ tags.setCode s ↔ a ∈ s := by
  classical
  constructor
  · intro h
    obtain ⟨b, hb, hab⟩ := (tags.prime a).prime.dvd_finsetProd_iff tags.tag |>.mp h
    have heq : a = b := tags.injective
      ((Nat.prime_dvd_prime_iff_eq (tags.prime a) (tags.prime b)).mp hab)
    exact heq ▸ hb
  · intro ha
    exact Finset.dvd_prod_of_mem tags.tag ha

theorem setCode_injective : Function.Injective tags.setCode := by
  classical
  intro s t h
  ext a
  rw [← tags.tag_dvd_setCode_iff a s, ← tags.tag_dvd_setCode_iff a t, h]

/-- A uniform bound for every finite-subset code. -/
def bound [Fintype A] : ℕ := ∏ a : A, tags.tag a

theorem bound_pos [Fintype A] : 0 < tags.bound := by
  exact tags.setCode_pos Finset.univ

theorem setCode_le_bound [Fintype A] (s : Finset A) : tags.setCode s ≤ tags.bound := by
  apply Nat.le_of_dvd tags.bound_pos
  exact Finset.prod_dvd_prod_of_subset s Finset.univ tags.tag (Finset.subset_univ s)

theorem setCode_lt_basePower [Fintype A] {B : ℕ} (hB : 2 ≤ B)
    (s : Finset A) : tags.setCode s < B ^ tags.bound := by
  exact lt_of_le_of_lt (tags.setCode_le_bound s) (Nat.lt_pow_self (by omega))

theorem setCode_mod_basePower_injective [Fintype A] {B : ℕ} (hB : 2 ≤ B) :
    Function.Injective (fun s : Finset A => tags.setCode s % B ^ tags.bound) := by
  intro s t h
  apply tags.setCode_injective
  simpa only [Nat.mod_eq_of_lt (tags.setCode_lt_basePower hB s),
    Nat.mod_eq_of_lt (tags.setCode_lt_basePower hB t)] using h

end PrimeTags

/-- Ordinary valuations `0,1` share category zero; values `2,...,k` are
distinct; category `k` records all valuations above `k`. -/
def ordinaryCategory (k v : ℕ) : Fin (k + 1) :=
  ⟨min (v - 1) k, Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem ordinaryCategory_eq_zero_iff {k v : ℕ} (hk : 1 ≤ k) :
    ordinaryCategory k v = 0 ↔ v ≤ 1 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [ordinaryCategory, Fin.val_zero] at hv
    omega
  · intro hv
    apply Fin.ext
    simp only [ordinaryCategory, Fin.val_zero]
    omega

theorem ordinaryCategory_of_middle {k v : ℕ} (hv : 2 ≤ v) (hvk : v ≤ k) :
    (ordinaryCategory k v).val = v - 1 := by
  dsimp [ordinaryCategory]
  omega

theorem ordinaryCategory_of_overflow {k v : ℕ} (hvk : k < v) :
    (ordinaryCategory k v).val = k := by
  dsimp [ordinaryCategory]
  omega

/-- Exceptional valuations `0,...,k` are distinct; category `k+1` records
all valuations above `k`. In particular valuation zero is retained. -/
def exceptionalCategory (k v : ℕ) : Fin (k + 2) :=
  ⟨min v (k + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩

@[simp] theorem exceptionalCategory_zero (k : ℕ) : exceptionalCategory k 0 = 0 := by
  apply Fin.ext
  simp [exceptionalCategory]

theorem exceptionalCategory_of_le {k v : ℕ} (hv : v ≤ k) :
    (exceptionalCategory k v).val = v := by
  dsimp [exceptionalCategory]
  omega

theorem exceptionalCategory_of_overflow {k v : ℕ} (hv : k < v) :
    (exceptionalCategory k v).val = k + 1 := by
  dsimp [exceptionalCategory]
  omega

section Configurations

variable {ι : Type*} [Fintype ι] (κ : ι → Type*) [∀ i, Fintype (κ i)]

/-- `none` means that every category at this site has an active prime tag.
`some b` suppresses precisely the neutral category `b`. -/
abbrev ActiveTag (neutral : ∀ i, Option (κ i)) :=
  {a : Sigma κ // neutral a.1 ≠ some a.2}

instance activeTagFintype (neutral : ∀ i, Option (κ i)) : Fintype (ActiveTag κ neutral) := by
  classical
  exact inferInstanceAs (Fintype {a : Sigma κ // neutral a.1 ≠ some a.2})

/-- The set of active local categories present in a configuration. -/
def selectedTags (neutral : ∀ i, Option (κ i)) (x : ∀ i, κ i) :
    Finset (ActiveTag κ neutral) := by
  classical
  exact Finset.univ.filter (fun a => x a.val.1 = a.val.2)

theorem mem_selectedTags_iff (neutral : ∀ i, Option (κ i))
    (x : ∀ i, κ i) (a : ActiveTag κ neutral) :
    a ∈ selectedTags κ neutral x ↔ x a.val.1 = a.val.2 := by
  classical
  simp [selectedTags]

theorem selectedTags_injective (neutral : ∀ i, Option (κ i)) :
    Function.Injective (selectedTags κ neutral) := by
  classical
  intro x y hxy
  funext i
  by_cases hx : neutral i = some (x i)
  · by_cases hy : neutral i = some (y i)
    · exact Option.some.inj (hx.symm.trans hy)
    · let a : ActiveTag κ neutral := ⟨⟨i, y i⟩, hy⟩
      have ha : a ∈ selectedTags κ neutral y :=
        (mem_selectedTags_iff κ neutral y a).mpr rfl
      rw [← hxy] at ha
      exact (mem_selectedTags_iff κ neutral x a).mp ha
  · let a : ActiveTag κ neutral := ⟨⟨i, x i⟩, hx⟩
    have ha : a ∈ selectedTags κ neutral x :=
      (mem_selectedTags_iff κ neutral x a).mpr rfl
    rw [hxy] at ha
    exact ((mem_selectedTags_iff κ neutral y a).mp ha).symm

variable {κ} {c : ℕ} {neutral : ∀ i, Option (κ i)}

/-- The paper's artificial positive unit mark for finite local data. -/
def configurationCode (tags : PrimeTags (ActiveTag κ neutral) c) (x : ∀ i, κ i) : ℕ :=
  tags.setCode (selectedTags κ neutral x)

/-- The local factor: one for the neutral category, its own prime otherwise. -/
def localUnit (tags : PrimeTags (ActiveTag κ neutral) c) (i : ι) (b : κ i) : ℕ := by
  classical
  exact if h : neutral i = some b then 1 else tags.tag ⟨⟨i, b⟩, h⟩

theorem localUnit_of_active (tags : PrimeTags (ActiveTag κ neutral) c)
    (a : ActiveTag κ neutral) : localUnit tags a.val.1 a.val.2 = tags.tag a := by
  classical
  rw [localUnit, dif_neg a.property]

theorem localUnit_ne_one_iff (tags : PrimeTags (ActiveTag κ neutral) c)
    (i : ι) (b : κ i) : localUnit tags i b ≠ 1 ↔ neutral i ≠ some b := by
  classical
  by_cases h : neutral i = some b
  · simp [localUnit, h]
  · rw [localUnit, dif_neg h]
    exact iff_of_true (tags.prime ⟨⟨i, b⟩, h⟩).ne_one h

theorem configurationCode_eq_prod_localUnit (tags : PrimeTags (ActiveTag κ neutral) c)
    (x : ∀ i, κ i) : configurationCode tags x = ∏ i, localUnit tags i (x i) := by
  classical
  unfold configurationCode PrimeTags.setCode
  apply Finset.prod_bij_ne_one (fun a _ _ => a.val.1)
  · intro a ha hne
    exact Finset.mem_univ _
  · rintro ⟨⟨i, b⟩, hb⟩ hi htag ⟨⟨j, d⟩, hd⟩ hj htag' hij
    dsimp only at hij
    subst j
    have hb' : x i = b := (mem_selectedTags_iff κ neutral x _).mp hi
    have hd' : x i = d := (mem_selectedTags_iff κ neutral x _).mp hj
    apply Subtype.ext
    exact Sigma.ext rfl (heq_of_eq (hb'.symm.trans hd'))
  · intro i hi hne
    have hactive := (localUnit_ne_one_iff tags i (x i)).mp hne
    let a : ActiveTag κ neutral := ⟨⟨i, x i⟩, hactive⟩
    exact ⟨a, (mem_selectedTags_iff κ neutral x a).mpr rfl, (tags.prime a).ne_one, rfl⟩
  · intro a ha hne
    have hselected := (mem_selectedTags_iff κ neutral x a).mp ha
    rw [hselected, localUnit_of_active]

theorem configurationCode_pos (tags : PrimeTags (ActiveTag κ neutral) c) (x : ∀ i, κ i) :
    0 < configurationCode tags x :=
  tags.setCode_pos _

theorem configurationCode_coprime (tags : PrimeTags (ActiveTag κ neutral) c)
    (hc : 0 < c) (x : ∀ i, κ i) : Nat.Coprime (configurationCode tags x) c :=
  tags.setCode_coprime hc _

theorem configurationCode_injective (tags : PrimeTags (ActiveTag κ neutral) c) :
    Function.Injective (configurationCode tags) :=
  tags.setCode_injective.comp (selectedTags_injective κ neutral)

theorem tag_dvd_configurationCode_iff (tags : PrimeTags (ActiveTag κ neutral) c)
    (a : ActiveTag κ neutral) (x : ∀ i, κ i) :
    tags.tag a ∣ configurationCode tags x ↔ x a.val.1 = a.val.2 := by
  rw [configurationCode, tags.tag_dvd_setCode_iff, mem_selectedTags_iff]

theorem configurationCode_le_bound (tags : PrimeTags (ActiveTag κ neutral) c)
    (x : ∀ i, κ i) : configurationCode tags x ≤ tags.bound := by
  classical
  exact tags.setCode_le_bound _

theorem configurationCode_mod_injective (tags : PrimeTags (ActiveTag κ neutral) c)
    {B : ℕ} (hB : 2 ≤ B) :
    Function.Injective (fun x : ∀ i, κ i => configurationCode tags x % B ^ tags.bound) := by
  classical
  intro x y h
  apply selectedTags_injective κ neutral
  exact tags.setCode_mod_basePower_injective hB h

/-- An actual decoder, returning `none` only for residues outside the code image. -/
def decodeResidue (tags : PrimeTags (ActiveTag κ neutral) c) (B z : ℕ) :
    Option (∀ i, κ i) := by
  classical
  exact if h : ∃ x, configurationCode tags x % B ^ tags.bound = z then
    some (Classical.choose h) else none

theorem decodeResidue_code (tags : PrimeTags (ActiveTag κ neutral) c)
    {B : ℕ} (hB : 2 ≤ B) (x : ∀ i, κ i) :
    decodeResidue tags B (configurationCode tags x % B ^ tags.bound) = some x := by
  classical
  have hx : ∃ y,
    configurationCode tags y % B ^ tags.bound =
      configurationCode tags x % B ^ tags.bound := ⟨x, rfl⟩
  rw [decodeResidue, dif_pos hx]
  apply congrArg some
  exact configurationCode_mod_injective tags hB (Classical.choose_spec hx)

/-- A site with no neutral category contributes a prime even when its
distinguished valuation category is zero. -/
theorem active_site_tag_divides (tags : PrimeTags (ActiveTag κ neutral) c)
    (x : ∀ i, κ i) (i : ι) (hi : neutral i = none) :
    ∃ a : ActiveTag κ neutral,
      a.val = ⟨i, x i⟩ ∧ tags.tag a ∣ configurationCode tags x := by
  let a : ActiveTag κ neutral := ⟨⟨i, x i⟩, by simp [hi]⟩
  exact ⟨a, rfl, (tag_dvd_configurationCode_iff tags a x).mpr rfl⟩

/-- Existential form of the complete finite coding assertion. `R` can be
chosen positive, and decoding is exact already from the residue mod `B^R`. -/
theorem exists_finite_unit_code (neutral : ∀ i, Option (κ i))
    {c B : ℕ} (hc : 0 < c) (hB : 2 ≤ B) :
    ∃ U : (∀ i, κ i) → ℕ, ∃ R : ℕ,
      0 < R ∧
      (∀ x, 0 < U x ∧ Nat.Coprime (U x) c ∧ U x < B ^ R) ∧
      Function.Injective U ∧
      Function.Injective (fun x => U x % B ^ R) := by
  classical
  obtain ⟨tags⟩ := exists_primeTags (ActiveTag κ neutral) c
  refine ⟨configurationCode tags, tags.bound, tags.bound_pos, ?_,
    configurationCode_injective tags, configurationCode_mod_injective tags hB⟩
  intro x
  exact ⟨configurationCode_pos tags x, configurationCode_coprime tags hc x,
    tags.setCode_lt_basePower hB _⟩

end Configurations

/-- A common dependent category type for ordinary and exceptional sites. -/
abbrev ValuationCategory (S₀ : Finset ℕ) (k p : ℕ) :=
  Fin (if p ∈ S₀ then k + 2 else k + 1)

def valuationCategory (S₀ : Finset ℕ) (k p v : ℕ) : ValuationCategory S₀ k p :=
  ⟨if p ∈ S₀ then min v (k + 1) else min (v - 1) k, by
    split_ifs
    · exact Nat.lt_succ_of_le (min_le_right _ _)
    · exact Nat.lt_succ_of_le (min_le_right _ _)⟩

def valuationNeutral (S₀ : Finset ℕ) (k p : ℕ) : Option (ValuationCategory S₀ k p) :=
  if p ∈ S₀ then none else some ⟨0, by split_ifs <;> omega⟩

theorem valuationCategory_exceptional {S₀ : Finset ℕ} {k p v : ℕ}
    (hp : p ∈ S₀) : (valuationCategory S₀ k p v).val = min v (k + 1) := by
  simp [valuationCategory, hp]

theorem valuationCategory_ordinary {S₀ : Finset ℕ} {k p v : ℕ}
    (hp : p ∉ S₀) : (valuationCategory S₀ k p v).val = min (v - 1) k := by
  simp [valuationCategory, hp]

theorem valuationCategory_neutral_iff {S₀ : Finset ℕ} {k p v : ℕ}
    (hk : 1 ≤ k) :
    valuationNeutral S₀ k p = some (valuationCategory S₀ k p v) ↔
      p ∉ S₀ ∧ v ≤ 1 := by
  by_cases hp : p ∈ S₀
  · simp [valuationNeutral, hp]
  · simp only [valuationNeutral, hp, if_false, Option.some.injEq, not_false_eq_true, true_and]
    rw [Fin.ext_iff]
    simp only [valuationCategory, if_neg hp]
    omega

/-- The entire retained local valuation dataset on a finite set of sites. -/
abbrev FiniteValuationConfig (sites S₀ : Finset ℕ) (k : ℕ) :=
  ∀ p : sites, ValuationCategory S₀ k p.val

def finiteValuationConfig (sites S₀ : Finset ℕ) (k n : ℕ) :
    FiniteValuationConfig sites S₀ k :=
  fun p => valuationCategory S₀ k p.val (n.factorization p.val)

abbrev ValuationActiveTag (sites S₀ : Finset ℕ) (k : ℕ) :=
  ActiveTag (fun p : sites => ValuationCategory S₀ k p.val)
    (fun p : sites => valuationNeutral S₀ k p.val)

def valuationCode {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (n : ℕ) : ℕ :=
  configurationCode tags (finiteValuationConfig sites S₀ k n)

theorem valuationCode_pos {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (n : ℕ) :
    0 < valuationCode tags n := configurationCode_pos tags _

theorem valuationCode_coprime {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hc : 0 < c) (n : ℕ) :
    Nat.Coprime (valuationCode tags n) c := configurationCode_coprime tags hc _

theorem valuationCode_finite_range {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) :
    (Set.range (valuationCode tags)).Finite := by
  refine (Set.finite_range (configurationCode tags)).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨finiteValuationConfig sites S₀ k n, rfl⟩

theorem valuationCode_mod_eq_iff {sites S₀ : Finset ℕ} {k c B : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hB : 2 ≤ B) (m n : ℕ) :
    valuationCode tags m % B ^ tags.bound = valuationCode tags n % B ^ tags.bound ↔
      finiteValuationConfig sites S₀ k m = finiteValuationConfig sites S₀ k n := by
  constructor
  · intro h
    exact configurationCode_mod_injective tags hB h
  · intro h
    exact congrArg (fun x => configurationCode tags x % B ^ tags.bound) h

theorem decodeResidue_valuationCode {sites S₀ : Finset ℕ} {k c B : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c) (hB : 2 ≤ B) (n : ℕ) :
    decodeResidue tags B (valuationCode tags n % B ^ tags.bound) =
      some (finiteValuationConfig sites S₀ k n) := decodeResidue_code tags hB _

/-- Exceptional valuation zero is explicitly encoded by its own prime. -/
theorem exceptional_zero_has_tag {sites S₀ : Finset ℕ} {k c n : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (p : sites) (hp : p.val ∈ S₀) (hv : n.factorization p.val = 0) :
    ∃ a : ValuationActiveTag sites S₀ k,
      a.val.1 = p ∧ a.val.2.val = 0 ∧ tags.tag a ∣ valuationCode tags n := by
  let a : ValuationActiveTag sites S₀ k :=
    ⟨⟨p, finiteValuationConfig sites S₀ k n p⟩, by simp [valuationNeutral, hp]⟩
  refine ⟨a, rfl, ?_, (tag_dvd_configurationCode_iff tags a _).mpr rfl⟩
  simp [a, finiteValuationConfig, valuationCategory, hp, hv]

/-- Finite encoding specialized to the paper's retained valuation dataset.
No primality assumption on `sites` is needed for this combinatorial step. -/
theorem exists_valuation_unit_code (sites S₀ : Finset ℕ) (k : ℕ)
    {c B : ℕ} (hc : 0 < c) (hB : 2 ≤ B) :
    ∃ U : ℕ → ℕ, ∃ R : ℕ,
      0 < R ∧ (Set.range U).Finite ∧
      (∀ n, 0 < U n ∧ Nat.Coprime (U n) c ∧ U n < B ^ R) ∧
      (∀ m n, U m % B ^ R = U n % B ^ R ↔
        finiteValuationConfig sites S₀ k m = finiteValuationConfig sites S₀ k n) := by
  obtain ⟨tags⟩ := exists_primeTags (ValuationActiveTag sites S₀ k) c
  refine ⟨valuationCode tags, tags.bound, tags.bound_pos,
    valuationCode_finite_range tags, ?_, valuationCode_mod_eq_iff tags hB⟩
  intro n
  exact ⟨valuationCode_pos tags n, valuationCode_coprime tags hc n,
    tags.setCode_lt_basePower hB _⟩

/-- The finite data is determined by this fixed prime-power modulus. -/
def valuationPeriod (sites : Finset ℕ) (k : ℕ) : ℕ :=
  ∏ p ∈ sites, p ^ (k + 1)

theorem valuationPeriod_pos {sites : Finset ℕ} (k : ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) : 0 < valuationPeriod sites k := by
  exact Finset.prod_pos (fun p hp => pow_pos (hprime p hp).pos _)

theorem truncated_factorization_eq_of_modEq {p m n L : ℕ} (hp : Nat.Prime p)
    (hm : m ≠ 0) (hn : n ≠ 0) (hmod : Nat.ModEq (p ^ L) m n) :
    min (m.factorization p) L = min (n.factorization p) L := by
  have hle (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
      (h : Nat.ModEq (p ^ L) a b) :
      min (a.factorization p) L ≤ min (b.factorization p) L := by
    apply le_min _ (min_le_right _ _)
    apply (hp.pow_dvd_iff_le_factorization hb).mp
    apply (h.dvd_iff (pow_dvd_pow p (min_le_right (a.factorization p) L))).mp
    exact (hp.pow_dvd_iff_le_factorization ha).mpr (min_le_left _ _)
  exact le_antisymm (hle m n hm hn hmod) (hle n m hn hm hmod.symm)

theorem valuationCategory_eq_of_modEq {S₀ : Finset ℕ} {k p m n : ℕ}
    (hp : Nat.Prime p) (hm : m ≠ 0) (hn : n ≠ 0)
    (hmod : Nat.ModEq (p ^ (k + 1)) m n) :
    valuationCategory S₀ k p (m.factorization p) =
      valuationCategory S₀ k p (n.factorization p) := by
  have htrunc := truncated_factorization_eq_of_modEq hp hm hn hmod
  apply Fin.ext
  by_cases hpS : p ∈ S₀
  · simpa only [valuationCategory, if_pos hpS] using htrunc
  · simp only [valuationCategory, if_neg hpS]
    omega

theorem finiteValuationConfig_eq_of_modEq {sites S₀ : Finset ℕ} {k m n : ℕ}
    (hprime : ∀ p ∈ sites, Nat.Prime p) (hm : m ≠ 0) (hn : n ≠ 0)
    (hmod : Nat.ModEq (valuationPeriod sites k) m n) :
    finiteValuationConfig sites S₀ k m = finiteValuationConfig sites S₀ k n := by
  funext p
  apply valuationCategory_eq_of_modEq (hprime p.val p.property) hm hn
  exact hmod.of_dvd (Finset.dvd_prod_of_mem (fun p => p ^ (k + 1)) p.property)

/-- Periodicity is stated on positive arguments: Lean sets `0.factorization=0`,
so a claim of unshifted periodicity at the junk input zero would be false. -/
theorem finiteValuationConfig_add_period {sites S₀ : Finset ℕ} {k n : ℕ}
    (hprime : ∀ p ∈ sites, Nat.Prime p) (hn : 0 < n) :
    finiteValuationConfig sites S₀ k (n + valuationPeriod sites k) =
      finiteValuationConfig sites S₀ k n := by
  apply finiteValuationConfig_eq_of_modEq hprime (by omega) (by omega)
  simp [Nat.ModEq]

theorem finiteValuationConfig_shift_periodic {sites S₀ : Finset ℕ} (k : ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) :
    Function.Periodic (fun n => finiteValuationConfig sites S₀ k (n + 1))
      (valuationPeriod sites k) := by
  intro n
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    finiteValuationConfig_add_period (S₀ := S₀) (k := k) hprime
      (show 0 < n + 1 by omega)

theorem valuationCode_add_period {sites S₀ : Finset ℕ} {k c n : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (hprime : ∀ p ∈ sites, Nat.Prime p) (hn : 0 < n) :
    valuationCode tags (n + valuationPeriod sites k) = valuationCode tags n := by
  exact congrArg (configurationCode tags) (finiteValuationConfig_add_period hprime hn)

theorem valuationCode_shift_periodic {sites S₀ : Finset ℕ} {k c : ℕ}
    (tags : PrimeTags (ValuationActiveTag sites S₀ k) c)
    (hprime : ∀ p ∈ sites, Nat.Prime p) :
    Function.Periodic (fun n => valuationCode tags (n + 1)) (valuationPeriod sites k) := by
  intro n
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    valuationCode_add_period tags hprime (show 0 < n + 1 by omega)

/-- The source residue, retained in the paper's finite type bookkeeping. -/
def finiteValuationLabel (sites S₀ : Finset ℕ) (k q n : ℕ) :
    FiniteValuationConfig sites S₀ k × ℕ :=
  (finiteValuationConfig sites S₀ k n, n % q)

theorem finiteValuationLabel_eq_of_modEq {sites S₀ : Finset ℕ} {k q m n : ℕ}
    (hprime : ∀ p ∈ sites, Nat.Prime p) (hm : m ≠ 0) (hn : n ≠ 0)
    (hmod : Nat.ModEq (q * valuationPeriod sites k) m n) :
    finiteValuationLabel sites S₀ k q m = finiteValuationLabel sites S₀ k q n := by
  apply Prod.ext
  · exact finiteValuationConfig_eq_of_modEq hprime hm hn
      (hmod.of_dvd (dvd_mul_left _ _))
  · exact hmod.of_dvd (dvd_mul_right _ _)

theorem finiteValuationLabel_shift_periodic {sites S₀ : Finset ℕ} (k q : ℕ)
    (hprime : ∀ p ∈ sites, Nat.Prime p) :
    Function.Periodic (fun n => finiteValuationLabel sites S₀ k q (n + 1))
      (q * valuationPeriod sites k) := by
  intro n
  apply finiteValuationLabel_eq_of_modEq hprime (by omega) (by omega)
  change (n + q * valuationPeriod sites k + 1) % (q * valuationPeriod sites k) =
    (n + 1) % (q * valuationPeriod sites k)
  rw [show n + q * valuationPeriod sites k + 1 =
    (n + 1) + q * valuationPeriod sites k by omega]
  simp

#print axioms exists_primeTags
#print axioms PrimeTags.setCode_injective
#print axioms selectedTags_injective
#print axioms configurationCode_eq_prod_localUnit
#print axioms exists_finite_unit_code
#print axioms decodeResidue_code
#print axioms exists_valuation_unit_code
#print axioms exceptional_zero_has_tag
#print axioms finiteValuationConfig_shift_periodic
#print axioms finiteValuationLabel_shift_periodic

end LambertDigits.Binary.FiniteEncoding
