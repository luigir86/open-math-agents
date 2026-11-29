import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Constructions
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic.LinearCombination
import Mathlib.Order.Interval.Set.Monotone

-- Credit: @luigir86
-- Uses: #310051

namespace Erdos1052.H1
open Finset

/-- The factors on the right of the unitary-perfectness equation fund each
simple prime exactly once. -/
structure Configuration (c a u : ℕ) (S : Finset ℕ) : Prop where
  positive : 0 < c
  primes : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ 2^a*c
  balance : u * (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * ∏ p ∈ S, p

variable {c a u : ℕ} {S : Finset ℕ}

private theorem noSquare (h : Configuration c a u S) {q : ℕ} (hq : q ∈ S) :
    ¬ q*q ∣ (2*(2^a*c)) * ∏ p ∈ S, p := by
  obtain ⟨prime,large,away⟩ := h.primes q hq
  have co : q.Coprime (2*(2^a*c)) := prime.coprime_iff_not_dvd.mpr
    (fun hd => (prime.dvd_mul.mp hd).elim (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) away)
  have rest : q.Coprime (∏ p ∈ S.erase q, p) := Nat.coprime_prod_right_iff.mpr (by
    intro p hp
    obtain ⟨hne,mem⟩ := mem_erase.mp hp
    exact (Nat.coprime_primes prime (h.primes p mem).1).mpr (Ne.symm hne))
  intro hd
  rw [← Finset.mul_prod_erase S (fun x => x) hq] at hd
  have hd' : q*q ∣ q*((2*(2^a*c))*(∏ p ∈ S.erase q, p)) := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hd
  have hq' := Nat.dvd_of_mul_dvd_mul_left prime.pos hd'
  exact (prime.coprime_iff_not_dvd.mp (co.mul_right rest)) hq'

theorem uniqueParent (h : Configuration c a u S) {q p r : ℕ}
    (hq : q ∈ S) (hp : p ∈ S) (hr : r ∈ S)
    (hqp : q ∣ 1+p) (hqr : q ∣ 1+r) : p = r := by
  by_contra ne
  have sub : ({p,r} : Finset ℕ) ⊆ S := insert_subset hp (singleton_subset_iff.mpr hr)
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1+x) sub
  rw [Finset.prod_pair ne] at both
  apply noSquare h hq
  rw [← h.balance]
  exact ((Nat.mul_dvd_mul hqp hqr).trans both).trans (dvd_mul_left _ _)

theorem bottomDivisor (h : Configuration c a u S) {p : ℕ} (hp : p ∈ S)
    (bottom : ¬ ∃ q ∈ S, q ∣ 1+p) : ordCompl[2] (1+p) ∣ c := by
  have co : (1+p).Coprime (∏ q ∈ S, q) := Nat.coprime_prod_right_iff.mpr (by
    intro q hq
    exact ((h.primes q hq).1.coprime_iff_not_dvd.mpr (fun d => bottom ⟨q,hq,d⟩)).symm)
  have d : 1+p ∣ (2*(2^a*c))*(∏ q ∈ S, q) := by
    rw [← h.balance]
    exact (Finset.dvd_prod_of_mem (fun x => 1+x) hp).trans (dvd_mul_left _ _)
  have d' := co.dvd_of_dvd_mul_right d
  rw [← mul_assoc, ← pow_succ'] at d'
  have oddD := (Nat.ordCompl_dvd (1+p) 2).trans d'
  exact ((Nat.coprime_ordCompl Nat.prime_two (by omega : 1+p ≠ 0)).symm.pow_right _).dvd_of_dvd_mul_left oddD

private def dyadicPrefix (S : Finset ℕ) (k : ℕ) := S.filter (· ≤ 2^k)

private theorem halfStep (h : Configuration c a u S) {p q k : ℕ}
    (hp : p ∈ dyadicPrefix S (k+1)) (hq : q ∈ S) (hd : q ∣ 1+p) : q ∈ dyadicPrefix S k := by
  obtain ⟨mem,upper⟩ := mem_filter.mp hp
  obtain ⟨pp,lp,_⟩ := h.primes p mem
  obtain ⟨qp,lq,_⟩ := h.primes q hq
  have evenP := pp.odd_of_ne_two (by omega)
  have oddQ := qp.odd_of_ne_two (by omega)
  obtain ⟨m,hm⟩ := hd
  have two : 2 ≤ m := by
    by_contra! hn
    obtain ⟨v,hv⟩ := evenP
    obtain ⟨w,hw⟩ := oddQ
    have h01 : m = 0 ∨ m = 1 := by omega
    rcases h01 with rfl|rfl
    · simp at hm
    · simp at hm
      omega
  have le := Nat.mul_le_mul_left q two
  rw [pow_succ] at upper
  exact mem_filter.mpr ⟨hq,by omega⟩

/-- Uniform dyadic count, independent of the exponent a and of u. -/
theorem countDyadic (h : Configuration c a u S) (k : ℕ) :
    (S.filter (· ≤ 2^k)).card ≤ (c+1)*(k+2)^2 := by
  classical
  change (dyadicPrefix S k).card ≤ _
  induction k with
  | zero =>
    have empty : dyadicPrefix S 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨mem,upper⟩ := mem_filter.mp hp
      have := (h.primes p mem).2.1
      simp at upper
      omega
    simp [empty]
  | succ k ih =>
    let T := dyadicPrefix S (k+1)
    let hasChild := fun p => ∃ q ∈ S, q ∣ 1+p
    let child (p : ℕ) := if hh : hasChild p then hh.choose else 0
    have spec {p} (hp : hasChild p) : child p ∈ S ∧ child p ∣ 1+p := by
      simpa only [child, dif_pos hp] using hp.choose_spec
    have active : (T.filter hasChild).card ≤ (dyadicPrefix S k).card := by
      apply card_le_card_of_injOn child
      · intro p hp
        obtain ⟨mem,ex⟩ := mem_filter.mp hp
        exact halfStep h mem (spec ex).1 (spec ex).2
      · intro p hp r hr he
        obtain ⟨mp,ep⟩ := mem_filter.mp hp
        obtain ⟨mr,er⟩ := mem_filter.mp hr
        exact uniqueParent h (spec ep).1 (mem_filter.mp mp).1 (mem_filter.mp mr).1
          (spec ep).2 (he ▸ (spec er).2)
    let encoding (p : ℕ) := ((1+p).factorization 2, ordCompl[2] (1+p))
    have leaves : (T.filter (fun p => ¬ hasChild p)).card ≤
        ((range (k+3)) ×ˢ (range (c+1))).card := by
      apply card_le_card_of_injOn encoding
      · intro p hp
        obtain ⟨mem,stop⟩ := mem_filter.mp hp
        obtain ⟨ms,upper⟩ := mem_filter.mp mem
        have dv := bottomDivisor h ms stop
        have hc := Nat.le_of_dvd h.positive dv
        have powle := Nat.le_of_dvd (by omega : 0 < 1+p) (Nat.ordProj_dvd (1+p) 2)
        have H : 2^((1+p).factorization 2) < 2^(k+3) := by
          change 2^((1+p).factorization 2) ≤ 1+p at powle
          have pos := Nat.two_pow_pos (k+1)
          rw [show k+3 = (k+1)+1+1 by omega, pow_succ, pow_succ]
          omega
        exact mem_product.mpr ⟨mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp H),
          mem_range.mpr (show ordCompl[2] (1+p) < c+1 by omega)⟩
      · intro p _ r _ he
        have H := congrArg (fun z : ℕ × ℕ => 2^z.1*z.2) he
        change ordProj[2] (1+p)*ordCompl[2] (1+p) = ordProj[2] (1+r)*ordCompl[2] (1+r) at H
        simpa only [Nat.ordProj_mul_ordCompl_eq_self, Nat.add_right_inj] using H
    rw [card_product, card_range, card_range] at leaves
    have add := Finset.card_filter_add_card_filter_not (s := T) hasChild
    have bound : T.card ≤ (c+1)*(k+2)^2 + (k+3)*(c+1) := by omega
    apply bound.trans
    rw [Nat.mul_comm (k+3), ← Nat.mul_add]
    apply Nat.mul_le_mul_left
    simp only [pow_two, show k+1+2 = (k+2)+1 by omega, Nat.mul_add, Nat.add_mul,
      Nat.mul_one, Nat.one_mul]
    omega

/-- Summing the dyadic bounds telescopes exactly with this majorant. -/
noncomputable def tailBound (c k : ℕ) : ℝ :=
  (c+1 : ℝ) * (2*(k:ℝ)^2+16*k+36) / 2^k

private theorem tailStep (c k : ℕ) :
    (c+1 : ℝ)*((k:ℝ)+3)^2/2^k + tailBound c (k+1) = tailBound c k := by
  simp only [tailBound, Nat.cast_add, Nat.cast_one, pow_succ (2:ℝ) k]
  field_simp
  ring

private theorem truncatedTail (h : Configuration c a u S) (m k : ℕ) (T : Finset ℕ)
    (sub : T ⊆ S) (zone : ∀ p ∈ T, 2^k < p ∧ p ≤ 2^(k+m)) :
    ∑ p ∈ T, (1:ℝ)/p ≤ tailBound c k := by
  induction m generalizing k T with
  | zero =>
    have empty : T = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      obtain ⟨lo,hi⟩ := zone p hp
      simp only [Nat.add_zero] at hi
      omega)
    simp only [empty, sum_empty]
    unfold tailBound
    positivity
  | succ m ih =>
    let small := T.filter (· ≤ 2^(k+1))
    let big := T.filter (fun p => ¬ p ≤ 2^(k+1))
    have smallSub : small ⊆ dyadicPrefix S (k+1) := by
      intro p hp
      obtain ⟨mem,upper⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub mem,upper⟩
    have card := (card_le_card smallSub).trans (countDyadic h (k+1))
    have cardR : (small.card : ℝ) ≤ (c+1 : ℝ)*((k:ℝ)+3)^2 := by
      exact_mod_cast (show small.card ≤ (c+1)*(k+3)^2 from card)
    have L : ∑ p ∈ small, (1:ℝ)/p ≤ (c+1 : ℝ)*((k:ℝ)+3)^2/2^k := calc
      _ ≤ ∑ _p ∈ small, (1:ℝ)/2^k := sum_le_sum (fun p hp => by
        have lo := (zone p (mem_filter.mp hp).1).1
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast lo.le)
      _ = (small.card : ℝ)/2^k := by simp [div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right cardR (by positivity)
    have R : ∑ p ∈ big, (1:ℝ)/p ≤ tailBound c (k+1) := by
      apply ih (k+1) big (fun _ hp => sub (mem_filter.mp hp).1)
      intro p hp
      obtain ⟨mem,lower⟩ := mem_filter.mp hp
      exact ⟨Nat.lt_of_not_ge lower, by simpa only [Nat.add_right_comm k 1 m, Nat.add_assoc]
        using (zone p mem).2⟩
    rw [← tailStep c k]
    have parts := sum_filter_add_sum_filter_not T (fun p => p ≤ 2^(k+1)) (fun p => (1:ℝ)/p)
    exact parts ▸ add_le_add L R

/-- The tail estimate holds uniformly for every subset of a configuration. -/
theorem reciprocalTail (h : Configuration c a u S) (k : ℕ) (T : Finset ℕ)
    (sub : T ⊆ S) (lower : ∀ p ∈ T, 2^k < p) :
    ∑ p ∈ T, (1:ℝ)/p ≤ tailBound c k := by
  apply truncatedTail h (T.sup id) k T sub
  intro p hp
  have mx : p ≤ T.sup id := Finset.le_sup (f:=id) hp
  exact ⟨lower p hp, (show p ≤ k+T.sup id by omega).trans Nat.lt_two_pow_self.le⟩

theorem tailBound_tendsto (c : ℕ) :
    Filter.Tendsto (tailBound c) Filter.atTop (nhds 0) := by
  have H (j : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt j (by norm_num : (1:ℝ) < 2)
  have lim := (((H 2).const_mul 2).add ((H 1).const_mul 16)).add ((H 0).const_mul 36)
  have scaled := lim.const_mul (c+1 : ℝ)
  simp only [mul_zero,add_zero] at scaled
  apply scaled.congr'
  filter_upwards with k
  simp only [tailBound,pow_one,pow_zero]
  ring

end Erdos1052.H1

namespace Erdos1052.H1
open Filter Set

/-- Simultaneously stabilize the two membership indicators for every prime
candidate; convergence here is eventually exact on each finite window. -/
theorem stabilize (inside outside : ℕ → Finset ℕ) :
    ∃ (φ : ℕ → ℕ) (C F : Set ℕ), StrictMono φ ∧ ∀ p,
    ∀ᶠ n in atTop, (p ∈ inside (φ n) ↔ p ∈ C) ∧ (p ∈ outside (φ n) ↔ p ∈ F) := by
  classical
  let w (n p : ℕ) : Bool × Bool := (decide (p ∈ inside n), decide (p ∈ outside n))
  obtain ⟨z, φ, mono, lim⟩ := CompactSpace.tendsto_subseq w
  refine ⟨φ, {p | (z p).1 = true}, {p | (z p).2 = true}, mono, ?_⟩
  intro p
  have ev := ((tendsto_pi_nhds.mp lim) p).eventually (isOpen_discrete _ |>.mem_nhds
    (Set.mem_singleton (z p)))
  filter_upwards [ev] with n hn
  change w (φ n) p = z p at hn
  have h₁ := congrArg Prod.fst hn
  have h₂ := congrArg Prod.snd hn
  change decide (p ∈ inside (φ n)) = (z p).1 at h₁
  change decide (p ∈ outside (φ n)) = (z p).2 at h₂
  simp only [← h₁, ← h₂, decide_eq_true_eq, and_self]

/-- Fewer than K off-chain primes below each successive cutoff leaves a
finite persistent off-chain set with fewer than K members. -/
theorem finiteOutside (outside : ℕ → Finset ℕ) (φ : ℕ → ℕ) (mono : StrictMono φ)
    (K : ℕ) (F : Set ℕ)
    (stabilizes : ∀ p, ∀ᶠ n in atTop, p ∈ outside (φ n) ↔ p ∈ F)
    (bad : ∀ j, ((outside j).filter (· ≤ j)).card < K) :
    ∃ f : Finset ℕ, (f : Set ℕ) = F ∧ f.card < K := by
  classical
  have bound (s : Finset ℕ) (sub : (s : Set ℕ) ⊆ F) : s.card < K := by
    have ev := (eventually_all_finset s).mpr (fun p hp =>
      (stabilizes p).mono (fun _n hn => hn.mpr (sub hp)))
    obtain ⟨n, hn, high⟩ := (ev.and (eventually_ge_atTop (s.sup id))).exists
    have incl : s ⊆ (outside (φ n)).filter (· ≤ φ n) := by
      intro p hp
      have mx : p ≤ s.sup id := Finset.le_sup (f:=id) hp
      exact Finset.mem_filter.mpr ⟨hn p hp, mx.trans (high.trans (mono.id_le n))⟩
    exact (Finset.card_le_card incl).trans_lt (bad _)
  have fin : F.Finite := by
    by_contra h
    obtain ⟨s,sub,card⟩ := (show F.Infinite from h).exists_subset_card_eq K
    exact (Nat.ne_of_lt (bound s sub)) card
  exact ⟨fin.toFinset,fin.coe_toFinset,bound _ (by simp)⟩

end Erdos1052.H1

namespace Erdos1052.H1

/-- Bounded odd remainders cannot follow an infinite strictly increasing ray
of odd primes. The collision is found modulo the initial prime. -/
theorem noOddRemainders (x t r : ℕ → ℕ) (B : ℕ)
    (prime : ∀ i, (x i).Prime) (large : 2 < x 0) (inc : StrictMono x)
    (ray : ∀ i, x (i+1)+1 = 2^(t i)*x i)
    (odd : ∀ i, Odd (r i)) (bounded : ∀ i, r i < B)
    (remStep : ∀ i, B+r (i+1) = 2^(t i)*r i) : False := by
  let p := x 0
  have pos : 0 < p := (prime 0).pos
  let color (i : ℕ) : Fin B × Fin p :=
    (⟨r i, bounded i⟩, ⟨x i % p, Nat.mod_lt _ pos⟩)
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite color
  have back {i j : ℕ} (state : r (i+1) = r (j+1))
      (same : x (i+1) ≡ x (j+1) [MOD p]) :
      r i = r j ∧ x i ≡ x j [MOD p] := by
    have hprod : 2^(t i)*r i = 2^(t j)*r j := by rw [← remStep, ← remStep, state]
    have ri := (Nat.ordCompl_pow_mul_of_not_dvd (m:=r i) (t i) Nat.prime_two
      (by simpa only [← even_iff_two_dvd, Nat.not_even_iff_odd] using odd i))
    have rj := (Nat.ordCompl_pow_mul_of_not_dvd (m:=r j) (t j) Nat.prime_two
      (by simpa only [← even_iff_two_dvd, Nat.not_even_iff_odd] using odd j))
    have hr : r i = r j := by rw [← ri, hprod, rj]
    have hrpos : 0 < r j := by obtain ⟨k,hk⟩ := odd j; omega
    rw [hr] at hprod
    have mult := Nat.eq_of_mul_eq_mul_right hrpos hprod
    have scaled := same.add_right 1
    rw [ray, ray, mult] at scaled
    have cop : p.Coprime 2 := (prime 0).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) large)
    exact ⟨hr,Nat.ModEq.cancel_left_of_coprime (cop.pow_right _).gcd_eq_one scaled⟩
  have descend (i d : ℕ) (eqR : r i = r (d+i)) (eqX : x i ≡ x (d+i) [MOD p]) :
      x 0 ≡ x d [MOD p] := by
    induction i with
    | zero => simpa using eqX
    | succ i ih =>
      obtain ⟨hr,hx⟩ := back (i:=i) (j:=d+i) eqR eqX
      exact ih hr hx
  have impossible {i j : ℕ} (lt : i < j) (hc : color i = color j) : False := by
    have hr := congrArg (fun v : Fin B × Fin p => v.1.val) hc
    have hx := congrArg (fun v : Fin B × Fin p => v.2.val) hc
    change r i = r j at hr
    change x i ≡ x j [MOD p] at hx
    let d := j-i
    have hdi : d+i = j := by dsimp [d]; omega
    have hit := descend i d (hdi.symm ▸ hr) (hdi.symm ▸ hx)
    have dvd : p ∣ x d := Nat.modEq_zero_iff_dvd.mp (hit.symm.trans Nat.modulus_modEq_zero)
    have ident := (prime d).dvd_iff_eq (prime 0).ne_one |>.mp dvd
    have strict := inc (show 0 < d by dsimp [d]; omega)
    exact strict.ne ident.symm
  rcases lt_or_gt_of_ne ne with h|h
  · exact impossible h eq
  · exact impossible h eq.symm

/-- No rational number can belong to every open dyadic interval
((x_i-1)/2^T_i, x_i/2^T_i) of an increasing prime ray. -/
theorem noRationalInIntervals (x t T : ℕ → ℕ) (A B : ℕ) (posB : 0 < B)
    (prime : ∀ i, (x i).Prime) (large : 2 < x 0) (inc : StrictMono x)
    (clock : StrictMono T) (tick : ∀ i, T (i+1) = T i + t i)
    (ray : ∀ i, x (i+1)+1 = 2^(t i)*x i)
    (box : ∀ i, A*2^(T i) < B*x i ∧ B*x i < A*2^(T i)+B) : False := by
  let v := B.factorization 2
  let D := ordCompl[2] B
  let s := v+1
  let y (i : ℕ) := x (s+i)
  let z (i : ℕ) := A*2^(T (s+i)-v)
  have fac : 2^v*D = B := Nat.ordProj_mul_ordCompl_eq_self _ _
  have high (i : ℕ) : v < T (s+i) := by
    have := clock.id_le (s+i)
    change s+i ≤ T (s+i) at this
    dsimp only [s] at this ⊢
    omega
  have scale (i : ℕ) : 2^v*z i = A*2^(T (s+i)) := by
    dsimp [z]
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (high i).le]
  have between (i : ℕ) : z i < D*y i ∧ D*y i < z i + D := by
    obtain ⟨hl,hr⟩ := box (s+i)
    rw [← scale, ← fac] at hl hr
    rw [mul_assoc] at hl
    rw [mul_assoc, ← Nat.mul_add] at hr
    exact ⟨Nat.lt_of_mul_lt_mul_left hl, Nat.lt_of_mul_lt_mul_left hr⟩
  have yMono : StrictMono y := fun _ _ h => inc (Nat.add_lt_add_left h s)
  have yLarge (i : ℕ) : 2 < y i := large.trans_le (inc.monotone (Nat.zero_le _))
  have zStep (i : ℕ) : z (i+1) = 2^(t (s+i))*z i := by
    dsimp [z]
    rw [← Nat.add_assoc s i 1, tick]
    have hc := high i
    rw [show T (s+i)+t (s+i)-v = t (s+i)+(T (s+i)-v) by omega, pow_add]
    ac_rfl
  have yStep (i : ℕ) : y (i+1)+1 = 2^(t (s+i))*y i := ray (s+i)
  let r (i : ℕ) := D*y i-z i
  have split (i : ℕ) : r i + z i = D*y i := Nat.sub_add_cancel (between i).1.le
  apply noOddRemainders y (fun i => t (s+i)) r D (fun i => prime _) (yLarge 0) yMono yStep
  · intro i
    have oddD : Odd D := Nat.not_even_iff_odd.mp (fun he => Nat.not_dvd_ordCompl
      Nat.prime_two posB.ne' (even_iff_two_dvd.mp he))
    have oddY := (prime (s+i)).odd_of_ne_two (Nat.ne_of_gt (yLarge i))
    have ev : Even (z i) := by
      apply even_iff_two_dvd.mpr
      apply dvd_mul_of_dvd_right _ A
      exact dvd_pow_self 2 (by have := high i; omega)
    exact Nat.Odd.sub_even (between i).1.le (oddD.mul oddY) ev
  · intro i
    have := between i
    dsimp [r]
    omega
  · intro i
    have ident : D*y (i+1)+D = 2^(t (s+i))*(D*y i) := by
      calc
        _ = D*(y (i+1)+1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = _ := by rw [yStep]; ac_rfl
    rw [← split, ← split i, Nat.mul_add, zStep] at ident
    omega

/-- A normalized prime ray cannot converge to a nonnegative rational.
The high-jump condition only needs to give multipliers strictly above two. -/
theorem noRationalRayLimit (x t T : ℕ → ℕ) (A B : ℕ) (posB : 0 < B)
    (prime : ∀ i, (x i).Prime) (large : 2 < x 0) (inc : StrictMono x)
    (clock : StrictMono T) (tick : ∀ i, T (i+1) = T i + t i)
    (jump : ∀ i, 2 < 2^(t i))
    (ray : ∀ i, x (i+1)+1 = 2^(t i)*x i)
    (lim : Filter.Tendsto (fun i => (x i : ℝ)/2^(T i)) Filter.atTop (nhds ((A:ℝ)/B))) :
    False := by
  let hi (i : ℕ) := (x i : ℝ)/2^(T i)
  let lo (i : ℕ) := ((x i : ℝ)-1)/2^(T i)
  have step (i : ℕ) : hi (i+1) < hi i ∧ lo i < lo (i+1) := by
    have e : (x (i+1):ℝ)+1 = (2:ℝ)^(t i)*(x i:ℝ) := by exact_mod_cast ray i
    have j : (2:ℝ) < 2^(t i) := by exact_mod_cast jump i
    have hmul : (0:ℝ) < 2^(t i) := by positivity
    have hd : (0:ℝ) < 2^(T i) := by positivity
    dsimp only [hi,lo]
    rw [tick, pow_add, mul_comm ((2:ℝ)^(T i)), ← div_div, ← div_div]
    constructor
    · apply (div_lt_div_iff_of_pos_right hd).mpr
      apply (div_lt_iff₀ hmul).mpr
      linarith [mul_comm ((2:ℝ)^(t i)) (x i:ℝ)]
    · apply (div_lt_div_iff_of_pos_right hd).mpr
      apply (lt_div_iff₀ hmul).mpr
      nlinarith [mul_comm ((2:ℝ)^(t i)) (x i:ℝ)]
  have hm : StrictAnti hi := strictAnti_nat_of_succ_lt (fun i => (step i).1)
  have lm : StrictMono lo := strictMono_nat_of_lt_succ (fun i => (step i).2)
  have van : Filter.Tendsto (fun i => (1:ℝ)/2^(T i)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<2)).comp clock.tendsto_atTop
  have ll : Filter.Tendsto lo Filter.atTop (nhds ((A:ℝ)/B)) := by
    simpa [lo,sub_div] using lim.sub van
  apply noRationalInIntervals x t T A B posB prime large inc clock tick ray
  intro i
  have upper : (A:ℝ)/B < hi i :=
    lt_of_le_of_lt (le_of_tendsto lim (Filter.eventually_atTop.mpr
      ⟨i+1,fun _ hk => hm.antitone hk⟩)) (step i).1
  have lower : lo i < (A:ℝ)/B :=
    lt_of_lt_of_le (step i).2 (ge_of_tendsto ll (Filter.eventually_atTop.mpr
      ⟨i+1,fun _ hk => lm.monotone hk⟩))
  have bp : (0:ℝ) < B := by exact_mod_cast posB
  have dp : (0:ℝ) < 2^(T i) := by positivity
  have hu := (div_lt_div_iff₀ bp dp).mp upper
  have hl := (div_lt_div_iff₀ dp bp).mp lower
  constructor
  · exact_mod_cast (by simpa only [mul_comm (x i : ℝ)] using hu :
      (A:ℝ)*2^(T i) < B*(x i:ℝ))
  · exact_mod_cast (by linarith [sub_mul (x i:ℝ) 1 (B:ℝ), mul_comm (B:ℝ) (x i:ℝ)] :
      (B:ℝ)*(x i:ℝ) < A*2^(T i)+B)

end Erdos1052.H1

namespace Erdos1052.H1
open Filter Finset
open scoped Topology

noncomputable def abundance (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1+1/(p:ℝ))

private theorem abundance_pos (S : Finset ℕ) : 0 < abundance S := by
  apply prod_pos
  intro p _
  positivity

private theorem log_abundance (S : Finset ℕ) :
    Real.log (abundance S) = ∑ p ∈ S, Real.log (1+1/(p:ℝ)) := by
  apply Real.log_prod
  intro p _
  positivity

/-- Approximation by a finite window changes the logarithm by at most the
dyadic reciprocal-tail bound. -/
theorem logApprox {c a u k : ℕ} {S G : Finset ℕ} (h : Configuration c a u S)
    (sub : G ⊆ S) (high : ∀ p ∈ S \ G, 2^k < p) :
    0 ≤ Real.log (abundance S) - Real.log (abundance G) ∧
    Real.log (abundance S) - Real.log (abundance G) ≤ tailBound c k := by
  rw [log_abundance,log_abundance, ← sum_sdiff sub]
  simp only [add_sub_cancel_right]
  constructor
  · apply sum_nonneg
    intro p _
    exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  · apply le_trans _ (reciprocalTail h k _ sdiff_subset high)
    apply sum_le_sum
    intro p _
    simpa using Real.log_le_sub_one_of_pos (show 0 < 1+1/(p:ℝ) by positivity)

/-- A pointwise stabilized, exhaustive sequence of finite windows inherits
the exact limiting abundance, even when the configurations have unbounded size. -/
theorem transferLimit {c : ℕ} {a u : ℕ → ℕ} {S G : ℕ → Finset ℕ} {z : ℝ}
    (h : ∀ n, Configuration c (a n) (u n) (S n)) (hz : 0 < z)
    (lim : Tendsto (fun n => abundance (S n)) atTop (𝓝 z))
    (window : ∀ k, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      G j ⊆ S n ∧ ∀ p ∈ S n \ G j, 2^k < p) :
    Tendsto (fun j => abundance (G j)) atTop (𝓝 z) := by
  have loglim := (Real.continuousAt_log hz.ne').tendsto.comp lim
  have gl : Tendsto (fun j => Real.log (abundance (G j))) atTop (𝓝 (Real.log z)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε he
    obtain ⟨k,hk⟩ := ((tendsto_order.mp (tailBound_tendsto c)).2 ε he).exists
    obtain ⟨J,hJ⟩ := eventually_atTop.mp (window k)
    refine ⟨J,fun j hj => ?_⟩
    have ev := (hJ j hj).mono (fun n hn => logApprox (h n) hn.1 hn.2)
    have diff : Tendsto (fun n => Real.log (abundance (S n)) - Real.log (abundance (G j)))
        atTop (𝓝 (Real.log z - Real.log (abundance (G j)))) :=
      loglim.sub tendsto_const_nhds
    have lower := ge_of_tendsto diff (ev.mono fun _ e => e.1)
    have upper := le_of_tendsto diff (ev.mono fun _ e => e.2)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg lower]
    exact upper.trans_lt hk
  simpa only [Function.comp_def,Real.exp_log (abundance_pos _),Real.exp_log hz]
    using Real.continuous_exp.continuousAt.tendsto.comp gl

end Erdos1052.H1

namespace Erdos1052.H1
open Finset Filter
open scoped Topology

def sigmaStar (n : ℕ) := ∏ p ∈ n.primeFactors, (1+p^n.factorization p)

theorem sigma_pos (n : ℕ) : 0 < sigmaStar n := by
  apply prod_pos
  intro p _
  omega

theorem sigma_evenSplit {c a : ℕ} (hc : Odd c) (ha : a ≠ 0) :
    sigmaStar (2^a*c) = (1+2^a)*sigmaStar c := by
  have cn : c ≠ 0 := by obtain ⟨i,hi⟩ := hc; omega
  have tw : ¬2 ∣ c := fun hd => Nat.not_even_iff_odd.mpr hc (even_iff_two_dvd.mpr hd)
  have nt : 2 ∉ c.primeFactors := fun hh => tw (Nat.dvd_of_mem_primeFactors hh)
  have fs : (2^a*c).primeFactors = insert 2 c.primeFactors := by
    simp [Nat.primeFactors_mul (pow_ne_zero a (by decide : (2:ℕ) ≠ 0)) cn, Nat.primeFactors_pow _ ha, Nat.prime_two.primeFactors]
  have split (p : ℕ) : (2^a*c).factorization p = (2^a).factorization p + c.factorization p := by
    simp [Nat.factorization_mul (pow_ne_zero a (by decide : (2:ℕ) ≠ 0)) cn]
  unfold sigmaStar
  rw [fs,prod_insert nt,split, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd tw, Nat.add_zero]
  congr 1
  apply prod_congr rfl
  intro p hp
  have ne : p ≠ 2 := fun hh => nt (hh ▸ hp)
  rw [split,Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne ne, Nat.zero_add]

theorem abundance_fraction (S : Finset ℕ) (positive : ∀ p ∈ S, 0 < p) :
    abundance S = ((∏ p ∈ S, (1+p) : ℕ):ℝ) / ((∏ p ∈ S, p : ℕ):ℝ) := by
  push_cast
  rw [← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have nz : (p:ℝ) ≠ 0 := by exact_mod_cast (positive p hp).ne'
  field_simp
  ring

theorem balanceLimit {c : ℕ} (hc : Odd c) (a : ℕ → ℕ) (S : ℕ → Finset ℕ)
    (conf : ∀ j, Configuration c (a j) (sigmaStar (2^(a j)*c)) (S j))
    (apos : ∀ j, 0 < a j) (growth : Tendsto a atTop atTop) :
    Tendsto (fun j => abundance (S j)) atTop (𝓝 ((2*c:ℝ)/sigmaStar c)) := by
  have vanish : Tendsto (fun j => (1:ℝ)/2^(a j)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<2)).comp growth
  have L := tendsto_const_nhds (x:=(2*c:ℝ)/sigmaStar c) |>.div
    (tendsto_const_nhds (x:=(1:ℝ)) |>.add vanish) (by norm_num)
  simp only [add_zero,div_one] at L
  apply L.congr'
  filter_upwards with j
  have h := conf j
  have positive (p) (hp : p ∈ S j) := (h.primes p hp).1.pos
  have hp : 0 < ∏ p ∈ S j, p := prod_pos positive
  have hh := h.balance
  rw [sigma_evenSplit hc (apos j).ne'] at hh
  rw [abundance_fraction _ positive]
  have hh' : ((1+2^(a j))*(sigmaStar c : ℝ))*((∏ p ∈ S j, (1+p) : ℕ):ℝ) =
      (2*(2^(a j)*(c:ℝ)))*((∏ p ∈ S j, p : ℕ):ℝ) := by exact_mod_cast hh
  have ss : (sigmaStar c : ℝ) ≠ 0 := by exact_mod_cast (sigma_pos c).ne'
  have pp : ((∏ p ∈ S j, p : ℕ):ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  change ((2*c:ℝ)/sigmaStar c)/(1+1/2^(a j)) = _
  field_simp
  linarith

private theorem oddProduct (l : List ℕ) (h : ∀ q ∈ l, Odd q) : Odd l.prod := by
  induction l with
  | nil => exact odd_one
  | cons x xs ih => exact (h x (by simp)).mul (ih fun q hq => h q (by simp [hq]))

private theorem oddList (l : List ℕ) (good : ∀ q ∈ l, Odd q ∧ 1 < q) :
    (l.map (1+·)).prod ≠ 2*l.prod := by
  intro eqn
  cases l with
  | nil => simp at eqn
  | cons x xs =>
    cases xs with
    | nil => have := (good x (by simp)).2; simp at eqn; omega
    | cons y ys =>
      have ex : 2 ∣ 1+x := by obtain ⟨k,hk⟩ := (good x (by simp)).1; exact ⟨k+1,by omega⟩
      have ey : 2 ∣ 1+y := by obtain ⟨k,hk⟩ := (good y (by simp)).1; exact ⟨k+1,by omega⟩
      have dv : 2*2 ∣ ((x::y::ys).map (1+·)).prod := by
        simp only [List.map_cons,List.prod_cons,← mul_assoc]
        exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul ex ey) _
      rw [eqn] at dv
      have two := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) dv
      exact Nat.not_even_iff_odd.mpr (oddProduct _ fun q hq => (good q hq).1)
        (even_iff_two_dvd.mpr two)

theorem finiteImpossible {c : ℕ} (hc : Odd c) (P : Finset ℕ)
    (good : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) :
    abundance P ≠ (2*c:ℝ)/sigmaStar c := by
  intro eqn
  have cn : c ≠ 0 := by obtain ⟨i,hi⟩ := hc; omega
  have positive (p) (hp : p ∈ P) := (good p hp).1.pos
  rw [abundance_fraction P positive] at eqn
  have hN := (div_eq_div_iff (by exact_mod_cast (prod_pos positive).ne')
    (by exact_mod_cast (sigma_pos c).ne')).mp eqn
  have hn : (∏ p ∈ P, (1+p)) * sigmaStar c = (2*c)*(∏ p ∈ P, p) := by exact_mod_cast hN
  let l := (c.primeFactors.toList.map (fun p => p^c.factorization p)) ++ P.toList
  apply oddList l
  · intro q hq
    rcases List.mem_append.mp hq with h|h
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      have hm := Finset.mem_toList.mp hp
      obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hm
      have oddp := hc.of_dvd_nat dvd
      exact ⟨oddp.pow, Nat.one_lt_pow (prime.factorization_pos_of_dvd cn dvd).ne' prime.one_lt⟩
    · obtain ⟨pprime, hlarge⟩ := good q (Finset.mem_toList.mp h)
      exact ⟨pprime.odd_of_ne_two (by omega),by omega⟩
  · simp only [l,List.map_append,List.prod_append,List.map_map,Finset.prod_map_toList,Finset.prod_toList]
    change sigmaStar c * _ = 2*((∏ p ∈ c.primeFactors, p^c.factorization p)*_)
    rw [← Nat.prod_primeFactors_pow_factorization cn]
    simpa [mul_comm,mul_assoc,mul_left_comm] using hn

end Erdos1052.H1

namespace Erdos1052.H1
open Finset Filter
open scoped Topology

def chainSet (f : ℕ → ℕ) (L : ℕ) := (range (L+1)).image f

theorem adjacent {f : ℕ → ℕ} {L p q : ℕ}
    (desc : ∀ i < L, f (i+1) < f i)
    (edge : ∀ i < L, 32 ∣ 1+f i ∧ ordCompl[2] (1+f i) = f (i+1))
    (hp : p ∈ chainSet f L) (hq : q ∈ chainSet f L) (lt : p < q)
    (gap : ∀ z ∈ chainSet f L, p < z → z < q → False) :
    ∃ t : ℕ, 5 ≤ t ∧ q+1 = 2^t*p := by
  have anti : StrictAntiOn f (Set.Iic L) := strictAntiOn_Iic_of_succ_lt (by simpa using desc)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have ij : i < j := by
    by_contra! hjj
    exact lt.not_ge (anti.antitoneOn (show j ≤ L by omega) (show i ≤ L by omega) hjj)
  have next : i+1 = j := by
    by_contra hn
    apply gap (f (i+1)) (mem_image.mpr ⟨_,mem_range.mpr (by omega),rfl⟩)
    · exact anti (show i+1 ≤ L by omega) (show j ≤ L by omega) (by omega)
    · exact desc _ (by omega)
  obtain ⟨h32,hodd⟩ := edge i (by omega)
  rw [next] at hodd
  refine ⟨(1+f i).factorization 2,(Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h32,?_⟩
  rw [← hodd, add_comm (f i) 1]
  exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm

theorem limitRay {f : ℕ → ℕ → ℕ} {L : ℕ → ℕ} {C : Set ℕ} (inf : C.Infinite)
    (stable : ∀ p, ∀ᶠ n in atTop, p ∈ chainSet (f n) (L n) ↔ p ∈ C)
    (desc : ∀ n i, i < L n → f n (i+1) < f n i)
    (edge : ∀ n i, i < L n → 32 ∣ 1+f n i ∧ ordCompl[2] (1+f n i) = f n (i+1)) :
    ∃ (x t : ℕ → ℕ), StrictMono x ∧ Set.range x = C ∧
      ∀ i, 5 ≤ t i ∧ x (i+1)+1 = 2^(t i)*x i := by
  classical
  let : Infinite C := inf.to_subtype
  let x := Nat.orderEmbeddingOfSet C
  have rangeX : Set.range x = C := Nat.orderEmbeddingOfSet_range C
  have mem (i) : x i ∈ C := rangeX ▸ Set.mem_range_self i
  have edges (i : ℕ) : ∃ t : ℕ, 5 ≤ t ∧ x (i+1)+1 = 2^t*x i := by
    have ev := (eventually_all_finset (range (x (i+1)+1))).mpr (fun p _ => stable p)
    obtain ⟨n,hn⟩ := ev.exists
    have LT : x i < x (i+1) := x.strictMono (Nat.lt_succ_self i)
    apply adjacent (desc n) (edge n)
      ((hn _ (mem_range.mpr (by omega))).mpr (mem i))
      ((hn _ (mem_range.mpr (by omega))).mpr (mem (i+1))) LT
    intro z hz lo hi
    have mz := (hn z (mem_range.mpr (by omega))).mp hz
    rw [← rangeX] at mz
    obtain ⟨j,rfl⟩ := mz
    have := x.lt_iff_lt.mp lo
    have := x.lt_iff_lt.mp hi
    omega
  choose t ht using edges
  exact ⟨x,t,x.strictMono,rangeX,ht⟩

def ticks (t : ℕ → ℕ) (i : ℕ) := ∑ j ∈ range i, t j

theorem rayAbundance (x t : ℕ → ℕ) (inc : StrictMono x) (pos : ∀ i, 0 < x i)
    (edge : ∀ i, x (i+1)+1 = 2^(t i)*x i) (i : ℕ) :
    abundance (chainSet x i) = ((x 0:ℝ)+1)*2^(ticks t i)/(x i:ℝ) := by
  induction i with
  | zero =>
    simp [chainSet,abundance,ticks]
    field_simp [show (x 0:ℝ) ≠ 0 by exact_mod_cast (pos 0).ne']
  | succ i ih =>
    have fresh : x (i+1) ∉ chainSet x i := by
      intro hm
      obtain ⟨j,hj,eq⟩ := mem_image.mp hm
      have := inc.injective eq
      have := mem_range.mp hj
      omega
    have update : chainSet x (i+1) = insert (x (i+1)) (chainSet x i) := by
      simp only [chainSet, Finset.range_add_one, image_insert]
    have step : (x (i+1):ℝ)+1 = 2^(t i)*(x i:ℝ) := by exact_mod_cast edge i
    have hn : (x (i+1):ℝ) ≠ 0 := by exact_mod_cast (pos _).ne'
    have ho : (x i:ℝ) ≠ 0 := by exact_mod_cast (pos _).ne'
    rw [update,abundance,prod_insert fresh]
    change (1+1/(x (i+1):ℝ))*abundance (chainSet x i) = _
    rw [ih,show ticks t (i+1) = ticks t i + t i from sum_range_succ _ _,pow_add]
    field_simp [show (x 0:ℝ) ≠ 0 by exact_mod_cast (pos 0).ne']
    simpa only [mul_comm] using step

end Erdos1052.H1

namespace Erdos1052.H1
open Filter Finset
open scoped Topology

private theorem exhaustive {S G : ℕ → Finset ℕ} {D : Set ℕ}
    (st : ∀ p, ∀ᶠ n in atTop, p ∈ S n ↔ p ∈ D)
    (sub : ∀ j, (G j : Set ℕ) ⊆ D)
    (exh : ∀ p ∈ D, ∀ᶠ j in atTop, p ∈ G j) :
    ∀ k, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      G j ⊆ S n ∧ ∀ p ∈ S n \ G j, 2^k < p := by
  classical
  intro k
  let w := range (2^k+1)
  have cover := (eventually_all_finset w).mpr (fun p _ => by
    by_cases h : p ∈ D
    · exact (exh p h).mono (fun j hj (_ : p ∈ D) => hj)
    · exact Eventually.of_forall (fun _j h' => (h h').elim : ∀ j : ℕ, p ∈ D → p ∈ G j))
  filter_upwards [cover] with j hj
  filter_upwards [(eventually_all_finset (G j)).mpr (fun p _ => st p),
    (eventually_all_finset w).mpr (fun p _ => st p)] with n hg hw
  refine ⟨fun p hp => (hg p hp).mpr (sub j hp),?_⟩
  intro p hp
  obtain ⟨hs,hm⟩ := mem_sdiff.mp hp
  by_contra! hl
  have hwin : p ∈ w := mem_range.mpr (by omega)
  exact hm (hj p hwin ((hw p hwin).mp hs))

/-- The original abundance limit and stabilized chain membership cannot
coexist with a finite persistent off-chain set. -/
theorem limitContradiction {c : ℕ} (hc : Odd c) (a u : ℕ → ℕ) (S : ℕ → Finset ℕ)
    (conf : ∀ n, Configuration c (a n) (u n) (S n))
    (lim : Tendsto (fun n => abundance (S n)) atTop (𝓝 ((2*c:ℝ)/sigmaStar c)))
    (f : ℕ → ℕ → ℕ) (L : ℕ → ℕ) (C : Set ℕ) (F : Finset ℕ)
    (st : ∀ p, ∀ᶠ n in atTop, p ∈ S n ↔ p ∈ C ∪ (F : Set ℕ))
    (stable : ∀ p, ∀ᶠ n in atTop, p ∈ chainSet (f n) (L n) ↔ p ∈ C)
    (dis : Disjoint C (F : Set ℕ))
    (desc : ∀ n i, i < L n → f n (i+1) < f n i)
    (edge : ∀ n i, i < L n → 32 ∣ 1+f n i ∧ ordCompl[2] (1+f n i) = f n (i+1)) :
    False := by
  classical
  let D := C ∪ (F : Set ℕ)
  let z := (2*c:ℝ)/sigmaStar c
  have pc : 0 < c := (conf 0).positive
  have zs : 0 < z := div_pos (by positivity) (by exact_mod_cast sigma_pos c)
  have good {p} (hp : p ∈ D) : p.Prime ∧ 3 ≤ p := by
    obtain ⟨n,hn⟩ := (st p).exists
    obtain ⟨pr,ge,_⟩ := (conf n).primes p (hn.mpr hp)
    exact ⟨pr,ge⟩
  by_cases fin : C.Finite
  · let g := fin.toFinset ∪ F
    have mem (p) : p ∈ g ↔ p ∈ D := by simp [g,D]
    have H := transferLimit conf zs lim (G:=fun _ => g) (exhaustive st
      (fun _ _ hp => (mem _).mp hp) (fun p hp => Eventually.of_forall fun _ => (mem p).mpr hp))
    exact finiteImpossible hc g (fun p hp => good ((mem p).mp hp))
      (tendsto_nhds_unique tendsto_const_nhds H)
  · obtain ⟨x,t,inc,rx,edges⟩ := limitRay (show C.Infinite from fin) stable desc edge
    have xc (i) : x i ∈ C := rx ▸ Set.mem_range_self i
    have xgood i := good (p:=x i) (Or.inl (xc i))
    let G (j : ℕ) := chainSet x j ∪ F
    have chainIn (j : ℕ) : (chainSet x j : Set ℕ) ⊆ C := by
      intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact xc i
    have gl := transferLimit conf zs lim (G:=G) (exhaustive st (fun j p hp => by
      rcases mem_union.mp hp with h|h
      · exact Or.inl (chainIn j h)
      · exact Or.inr h) (fun p hp => by
        rcases hp with h|h
        · rw [← rx] at h
          obtain ⟨i,rfl⟩ := h
          filter_upwards [eventually_ge_atTop i] with j hj
          exact mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
        · exact Eventually.of_forall fun _ => mem_union_right _ h))
    have ab (j : ℕ) : abundance (G j) =
        (((x 0:ℝ)+1)*2^(ticks t j)/(x j:ℝ))*abundance F := by
      have dj : Disjoint (chainSet x j) F := Finset.disjoint_left.mpr fun p hp hf =>
        Set.disjoint_left.mp dis (chainIn j hp) hf
      rw [← rayAbundance x t inc (fun i => (xgood i).1.pos) (fun i => (edges i).2)]
      exact prod_union dj
    let A := (x 0+1)*(∏ p ∈ F, (1+p))*sigmaStar c
    let B := (∏ p ∈ F, p)*(2*c)
    have fg (p) (hp : p ∈ F) := (good (Or.inr hp)).1.pos
    have fp := Finset.prod_pos fg
    have bp : 0 < B := Nat.mul_pos fp (Nat.mul_pos (by decide) pc)
    have rat : (((x 0:ℝ)+1)*abundance F)/z = (A:ℝ)/B := by
      rw [abundance_fraction F fg]
      dsimp [A,B,z]
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    have hl := (tendsto_const_nhds (x:=((x 0:ℝ)+1)*abundance F)).div gl zs.ne'
    rw [rat] at hl
    apply noRationalRayLimit x t (ticks t) A B bp (fun i => (xgood i).1) (by have := (xgood 0).2; omega)
      inc (strictMono_nat_of_lt_succ fun i => by
        change ticks t i < ∑ j ∈ range (i+1), t j
        rw [sum_range_succ]; have := (edges i).1; dsimp [ticks]; omega)
      (fun i => sum_range_succ _ _) (fun i =>
        lt_of_lt_of_le (by decide : 2 < (2:ℕ)^5) (Nat.pow_le_pow_right (by decide) (edges i).1))
      (fun i => (edges i).2)
    apply hl.congr'
    filter_upwards with j
    change (((x 0:ℝ)+1)*abundance F)/abundance (G j) = _
    rw [ab]
    have xp : (x j : ℝ) ≠ 0 := by exact_mod_cast (xgood j).1.ne_zero
    have xz : (x 0:ℝ)+1 ≠ 0 := by positivity
    have fz : abundance F ≠ 0 := (prod_pos (fun p (_ : p ∈ F) => show 0 < 1+1/(p:ℝ) by positivity)).ne'
    field_simp

end Erdos1052.H1

namespace Erdos1052.H1
open Finset Filter
open scoped Topology

structure Bad (c K j : ℕ) where
  L : ℕ
  a : ℕ
  S : Finset ℕ
  f : ℕ → ℕ
  length : j ≤ L
  expLarge : 5 ≤ a
  conf : Configuration c a (sigmaStar (2^a*c)) S
  members : ∀ i ≤ L, f i ∈ S
  upper : f 0 ≤ sigmaStar (2^a*c)
  decay : 31^L*f L ≤ f 0
  desc : ∀ i < L, f (i+1) < f i
  edge : ∀ i < L, 32 ∣ 1+f i ∧ ordCompl[2] (1+f i) = f (i+1)
  few : ((S \ chainSet f L).filter (· ≤ j)).card < K

theorem noBadFamily {c K : ℕ} (hc : Odd c) (b : ∀ j, Bad c K j) : False := by
  classical
  let Cn j := chainSet (b j).f (b j).L
  let Fn j := (b j).S \ Cn j
  obtain ⟨φ,C,F,mono,st⟩ := stabilize Cn Fn
  obtain ⟨fF,hF,_⟩ := finiteOutside Fn φ mono K F
    (fun p => (st p).mono fun _ h => h.2) (fun j => (b j).few)
  have incl (j) : Cn j ⊆ (b j).S := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (b j).members i (by have := mem_range.mp hi; omega)
  have supSt (p) : ∀ᶠ n in atTop, p ∈ (b (φ n)).S ↔ p ∈ C ∪ (fF : Set ℕ) := by
    rw [hF]
    filter_upwards [st p] with n hn
    obtain ⟨h₁,h₂⟩ := hn
    change p ∈ (b (φ n)).S ↔ p ∈ C ∨ p ∈ F
    rw [← h₁,← h₂]
    change _ ↔ _ ∨ p ∈ (b (φ n)).S \ Cn (φ n)
    simp only [Finset.mem_sdiff] at *
    have := @incl (φ n) p
    tauto
  have dis : Disjoint C (fF : Set ℕ) := by
    rw [hF]
    apply Set.disjoint_left.mpr
    intro p hc' hf
    obtain ⟨n,h⟩ := (st p).exists
    exact (mem_sdiff.mp (h.2.mpr hf)).2 (h.1.mpr hc')
  have grows : Tendsto (fun j => (b j).a) atTop atTop := by
    apply tendsto_atTop.mpr
    intro A
    filter_upwards [eventually_gt_atTop ((1+2^A)*sigmaStar c)] with j hj
    by_contra! h
    let w := b j
    have hp := (w.conf.primes _ (w.members w.L le_rfl)).1.pos
    have pow : w.L ≤ 31^w.L := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 31) _)
    have sz : j ≤ sigmaStar (2^w.a*c) := w.length.trans (pow.trans
      ((Nat.le_mul_of_pos_right _ hp).trans (w.decay.trans w.upper)))
    rw [sigma_evenSplit hc (by have := w.expLarge; omega)] at sz
    have cmp : 2^w.a ≤ 2^A := Nat.pow_le_pow_right (by decide) h.le
    have fin := sz.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left cmp 1))
    omega
  apply limitContradiction hc (fun n => (b (φ n)).a) _ _ (fun n => (b (φ n)).conf)
    (balanceLimit hc _ _ (fun n => (b (φ n)).conf) (fun n => by have := (b (φ n)).expLarge; omega)
      (grows.comp mono.tendsto_atTop)) (fun n => (b (φ n)).f) (fun n => (b (φ n)).L) C fF supSt
    (fun p => (st p).mono fun _ h => h.1) dis (fun n => (b (φ n)).desc) (fun n => (b (φ n)).edge)

end Erdos1052.H1

open Erdos1052.H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R2.H1 := by
  classical
  intro c hc _ K _
  by_contra fail
  have counter (j : ℕ) : Nonempty (Bad c K j) := by
    by_contra none
    apply fail
    refine ⟨j,j,?_⟩
    intro L len a S b u ha _ sub primes bal f mem edge decay desc
    by_contra! few
    apply none
    have config : Configuration c a (sigmaStar (2^a*c)) S := by
      refine ⟨?_,?_,bal⟩
      · obtain ⟨k,hk⟩ := hc; omega
      · intro p hp
        exact ⟨(primes p hp).1,(Finset.mem_Icc.mp (sub hp)).1,(primes p hp).2⟩
    have sets : (S \ chainSet f L).filter (· ≤ j) =
        S.filter (· ≤ j) \ (Finset.range (L+1)).image f := by
      ext p
      simp only [Finset.mem_filter,Finset.mem_sdiff,chainSet]
      tauto
    exact ⟨⟨L,a,S,f,len,ha,config,mem,(Finset.mem_Icc.mp (sub (mem 0 (Nat.zero_le _)))).2,
      decay,desc,edge,sets.symm ▸ few⟩⟩
  exact noBadFamily hc (fun j => (counter j).some)
