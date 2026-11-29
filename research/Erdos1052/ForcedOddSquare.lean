import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.GeomSum

/-!
Small odd prime squares forced by the exponent of 3 in a unitary perfect number.
The balance is the prime-power product formula for the unitary divisor sum.
Every prime in the conclusion is distinct from 3. No bound on n or on the
exponent of 2 is assumed.
-/
namespace Erdos1052

def block (n p : ℕ) := p ^ n.factorization p + 1

def Balanced (n : ℕ) : Prop := (∏ p ∈ n.primeFactors, block n p) = 2 * n

abbrev Small (p : ℕ) : Prop := p.Prime ∧ 5 ≤ p ∧ p ≤ 337

private def Pays (n s d : ℕ) : Prop := s ∈ n.primeFactors ∧ d ∣ block n s

private theorem dividesBalance {n s d : ℕ} (hn : Balanced n) (h : Pays n s d) :
    d ∣ 2*n := by
  rw [← hn]
  exact h.2.trans (Finset.dvd_prod_of_mem (block n) h.1)

private theorem oddToTwo {p : ℕ} (h : Small p) : p.Coprime 2 :=
  h.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by have := h.2.1; omega))

private theorem doublePayment {n s t p : ℕ} (hn : Balanced n)
    (hs : Pays n s p) (ht : Pays n t p) (hst : s ≠ t) (hp : Small p) : p^2 ∣ n := by
  have sub : ({s,t} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hs.1 (Finset.singleton_subset_iff.mpr ht.1)
  have both := Finset.prod_dvd_prod_of_subset _ _ (block n) sub
  rw [Finset.prod_pair hst, hn] at both
  apply ((oddToTwo hp).pow_left 2).dvd_of_dvd_mul_left
  simpa [pow_two] using (Nat.mul_dvd_mul hs.2 ht.2).trans both

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- Every odd multiple of one of these twelve exponents forces a second
odd prime with exponent at least two. -/
theorem forcedOddSquare (n b k : ℕ) (hn : n ≠ 0) (hbal : Balanced n)
    (hb : b ∈ [6,8,9,10,14,15,17,21,39,60,84,116])
    (he : n.factorization 3 = b * (2*k+1)) :
    ∃ p : ℕ, Small p ∧ p^2 ∣ n := by
  by_contra hno
  have noSq {p : ℕ} (hp : Small p) (h : p^2 ∣ n) : False := hno ⟨p,hp,h⟩
  have bpos : 0 < b := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    omega
  have hpos : 0 < n.factorization 3 := by rw [he]; exact Nat.mul_pos bpos (by omega)
  have h3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, Nat.dvd_of_factorization_pos (by omega), hn⟩
  have start {d : ℕ} (hd : d ∣ 3^b+1) : Pays n 3 d := by
    refine ⟨h3, hd.trans ?_⟩
    have hodd : Odd (2*k+1) := ⟨k, by omega⟩
    simpa only [block, he, pow_mul, one_pow] using hodd.nat_add_dvd_pow_add_pow (3^b) 1
  have step {s p d : ℕ} (h : Pays n s p) (hp : Small p) (hd : d ∣ p+1) : Pays n p d := by
    have hpn := (oddToTwo hp).dvd_of_dvd_mul_left (dividesBalance hbal h)
    have lo := hp.1.factorization_pos_of_dvd hn hpn
    have hi : ¬ 2 ≤ n.factorization p := fun h2 =>
      noSq hp ((hp.1.pow_dvd_iff_le_factorization hn).mpr h2)
    have h1 : n.factorization p = 1 := by omega
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp.1,hpn,hn⟩, by simpa only [block,h1,pow_one] using hd⟩
  have twice {s t p : ℕ} (hs : Pays n s p) (ht : Pays n t p) (hne : s ≠ t)
      (hp : Small p) : False := noSq hp (doublePayment hbal hs ht hne hp)
  have square {s p : ℕ} (h : Pays n s (p^2)) (hp : Small p) : False :=
    noSq hp (((oddToTwo hp).pow_left 2).dvd_of_dvd_mul_left (dividesBalance hbal h))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with h|h|h|h|h|h|h|h|h|h|h|h <;> subst b
  · have h3to5 : Pays n 3 5 := start (by decide)
    have h3to73 : Pays n 3 73 := start (by decide)
    have h73to37 : Pays n 73 37 := step h3to73 (by decide) (by decide)
    have h37to19 : Pays n 37 19 := step h73to37 (by decide) (by decide)
    have h19to5 : Pays n 19 5 := step h37to19 (by decide) (by decide)
    exact twice h3to5 h19to5 (by decide) (by decide)
  · have h3to193 : Pays n 3 193 := start (by decide)
    have h193to97 : Pays n 193 97 := step h3to193 (by decide) (by decide)
    have h97to7 : Pays n 97 (7^2) := step h193to97 (by decide) (by decide)
    exact square h97to7 (by decide)
  · have h3to19 : Pays n 3 19 := start (by decide)
    have h3to37 : Pays n 3 37 := start (by decide)
    have h37to19 : Pays n 37 19 := step h3to37 (by decide) (by decide)
    exact twice h3to19 h37to19 (by decide) (by decide)
  · have h3to5 : Pays n 3 (5^2) := start (by decide)
    exact square h3to5 (by decide)
  · have h3to5 : Pays n 3 5 := start (by decide)
    have h3to29 : Pays n 3 29 := start (by decide)
    have h29to5 : Pays n 29 5 := step h3to29 (by decide) (by decide)
    exact twice h3to5 h29to5 (by decide) (by decide)
  · have h3to31 : Pays n 3 31 := start (by decide)
    have h3to61 : Pays n 3 61 := start (by decide)
    have h61to31 : Pays n 61 31 := step h3to61 (by decide) (by decide)
    exact twice h3to31 h61to31 (by decide) (by decide)
  · have h3to307 : Pays n 3 307 := start (by decide)
    have h307to7 : Pays n 307 7 := step h3to307 (by decide) (by decide)
    have h3to103 : Pays n 3 103 := start (by decide)
    have h103to13 : Pays n 103 13 := step h3to103 (by decide) (by decide)
    have h13to7 : Pays n 13 7 := step h103to13 (by decide) (by decide)
    exact twice h307to7 h13to7 (by decide) (by decide)
  · have h3to7 : Pays n 3 (7^2) := start (by decide)
    exact square h3to7 (by decide)
  · have h3to79 : Pays n 3 79 := start (by decide)
    have h3to157 : Pays n 3 157 := start (by decide)
    have h157to79 : Pays n 157 79 := step h3to157 (by decide) (by decide)
    exact twice h3to79 h157to79 (by decide) (by decide)
  · have h3to241 : Pays n 3 241 := start (by decide)
    have h241to11 : Pays n 241 (11^2) := step h3to241 (by decide) (by decide)
    exact square h241to11 (by decide)
  · have h3to337 : Pays n 3 337 := start (by decide)
    have h337to13 : Pays n 337 (13^2) := step h3to337 (by decide) (by decide)
    exact square h337to13 (by decide)
  · have h3to41 : Pays n 3 41 := start (by decide)
    have h41to7 : Pays n 41 7 := step h3to41 (by decide) (by decide)
    have h3to233 : Pays n 3 233 := start (by decide)
    have h233to13 : Pays n 233 13 := step h3to233 (by decide) (by decide)
    have h13to7 : Pays n 13 7 := step h233to13 (by decide) (by decide)
    exact twice h41to7 h13to7 (by decide) (by decide)

end Erdos1052
