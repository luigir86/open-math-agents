import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.GeomSum

namespace Seed17
set_option maxRecDepth 32000
set_option exponentiation.threshold 8000
set_option maxHeartbeats 2000000

theorem exclude (n b k q : ℕ) (hn : n ≠ 0)
    (bal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2*n)
    (single : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (hb : 0 < b) (he : n.factorization 5 = b*(2*k+1))
    (hq : q.Prime) (ho : q.Coprime 2) (h5 : q ≠ 5)
    (hs : q ∣ 5^b+1) (ht : 17 ∣ q+1) : False := by
  have pay {p d : ℕ} (hp : p ∈ n.primeFactors) (hd : d ∣ p^n.factorization p+1)
      (hod : d.Coprime 2) : d ∣ n := by
    apply hod.dvd_of_dvd_mul_left
    rw [← bal]
    exact (by simpa only [Nat.add_comm] using hd : d ∣ 1+p^n.factorization p).trans
      (Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) hp)
  have simple {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hd : p ∣ n) :
      n.factorization p = 1 := by
    have lo := hp.factorization_pos_of_dvd hn hd
    have hi : ¬ 2 ≤ n.factorization p := fun h =>
      hp5 ((single p).mp ⟨hp,hp2,(hp.pow_dvd_iff_le_factorization hn).mpr h⟩)
    omega
  have pos : 0 < n.factorization 5 := by rw [he]; exact Nat.mul_pos hb (by omega)
  have oddK : Odd (2*k+1) := ⟨k,by omega⟩
  have dq := pay (p := 5) (Nat.mem_primeFactors.mpr ⟨by decide,Nat.dvd_of_factorization_pos pos.ne',hn⟩)
    (hs.trans (by simpa only [he,pow_mul,one_pow] using oddK.nat_add_dvd_pow_add_pow (5^b) 1)) ho
  have h2 : q ≠ 2 := by rintro rfl; exact (by decide : ¬ Nat.Coprime 2 2) ho
  have eq1 := simple hq h2 h5 dq
  have d17 := pay (Nat.mem_primeFactors.mpr ⟨hq,dq,hn⟩)
    (by simpa only [eq1,pow_one] using ht) (by decide : Nat.Coprime 17 2)
  have e17 := simple (p := 17) (by decide) (by decide) (by decide) d17
  have d9 := pay (Nat.mem_primeFactors.mpr ⟨by decide,d17,hn⟩)
    (by rw [e17,pow_one]; decide : 9 ∣ 17^n.factorization 17+1) (by decide)
  exact (by decide : (3:ℕ) ≠ 5) ((single 3).mp ⟨by decide,by decide,d9⟩)

theorem exclude5422 (n k : ℕ) (hn : n ≠ 0)
    (bal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2*n)
    (single : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 5422*(2*k+1)) : False :=
  exclude n 5422 k 2960413 hn bal single (by decide) he (by exact (Nat.prime_def_minFac).mpr ⟨by decide, by decide +kernel⟩) (by decide)
    (by decide) (by decide) (by decide)

#print axioms exclude5422
end Seed17
