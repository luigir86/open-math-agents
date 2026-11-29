import Std

namespace Erdos1052.Supplier127

private theorem reduceExponent (a n period e : Nat) (unit : a^period % n = 1) :
    a^e % n = a^(e%period) % n := by
  calc
    _ = (a^(e%period) * (a^period)^(e/period)) % n := by rw [← Nat.pow_mul, ← Nat.pow_add,Nat.mod_add_div]
    _ = _ := by
      rw [Nat.mul_mod, Nat.pow_mod (a^period), unit, Nat.one_pow]
      simp

/-- Residues of an odd repeated supplier incompatible with a simple target 127.
The two modular-power tests distinguish the factors 7 and 3 in the
half-order of the supplier modulo 127. -/
def obstructed (a b : Nat) : Prop :=
  a^9 % 127 ≠ 126 ∧
    (b % 7 = 6 ∨ (a^7 % 127 ≠ 126 ∧ (b % 7 = 3 ∨ b % 7 = 5)))

private theorem targetTable : ∀ a : Fin 127, ∀ r : Fin 126,
    a.val^r.val % 127 = 126 → a.val^9 % 127 ≠ 126 →
      r.val % 14 = 7 ∧ (a.val^7 % 127 ≠ 126 → r.val % 42 = 21) := by decide +kernel

private theorem sourceTable : ∀ b : Fin 49, ∀ r : Fin 126,
    (b.val % 7 = 6 ∧ r.val % 14 = 7 ∨
       (b.val % 7 = 3 ∨ b.val % 7 = 5) ∧ r.val % 42 = 21) →
        b.val^r.val % 49 = 48 := by decide +kernel

theorem square_of_supply (q e : Nat) (bad : obstructed (q%127) (q%7))
    (supply : 127 ∣ q^e+1) : 49 ∣ q^e+1 := by
  let a : Fin 127 := ⟨q%127,Nat.mod_lt _ (by decide)⟩
  let b : Fin 49 := ⟨q%49,Nat.mod_lt _ (by decide)⟩
  let r : Fin 126 := ⟨e%126,Nat.mod_lt _ (by decide)⟩
  have ha : q^e % 127 = 126 := by
    have h := Nat.mod_eq_zero_of_dvd supply
    omega
  have an : a.val ≠ 0 := by
    intro eq
    rw [Nat.pow_mod] at ha
    change q%127 = 0 at eq
    cases e <;> simp_all
  have aa : ∀ x : Fin 127, x.val ≠ 0 → x.val^126 % 127 = 1 := by decide +kernel
  have bb : ∀ x : Fin 49, x.val % 7 ≠ 0 → x.val^126 % 49 = 1 := by decide +kernel
  have same : b.val % 7 = q%7 := Nat.mod_mod_of_dvd q (by decide : 7 ∣ 49)
  rcases bad with ⟨nine,cases'⟩
  have hcases : b.val % 7 = 6 ∨ (a.val^7 % 127 ≠ 126 ∧ (b.val % 7 = 3 ∨ b.val % 7 = 5)) := by
    simpa [same] using cases'
  have bn : b.val % 7 ≠ 0 := by rcases hcases with h|⟨_,h|h⟩ <;> omega
  have hr : a.val^r.val % 127 = 126 := by
    rw [Nat.pow_mod q e 127] at ha
    exact (reduceExponent a.val 127 126 e (aa a an)).symm.trans ha
  obtain ⟨h14,h42⟩ := targetTable a r hr nine
  have h49 := sourceTable b r (by
    rcases hcases with h|⟨hn,h⟩
    · exact Or.inl ⟨h,h14⟩
    · exact Or.inr ⟨h,h42 hn⟩)
  have result : q^e % 49 = 48 :=
    (Nat.pow_mod q e 49).trans ((reduceExponent b.val 49 126 e (bb b bn)).trans h49)
  apply Nat.dvd_of_mod_eq_zero
  omega

#print axioms square_of_supply
end Erdos1052.Supplier127
