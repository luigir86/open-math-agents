import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Erdos1052.JointRay

/-- u and v are the limiting ray values scaled by the current dyadic
denominators d and e. The multipliers h and k belong to the next edges. -/
theorem gap (x y d e A B h k : ℕ) (u v : ℝ)
    (hB : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (ux : u < x) (vy : v < y)
    (ratio : B*u*v = (A:ℝ)*d*e)
    (nextX : (h:ℝ)*((x:ℝ)-u) ≤ 2)
    (nextY : (k:ℝ)*((y:ℝ)-v) ≤ 2) :
    h*k ≤ 2*B*(k*y+h*x) := by
  have lt : A*d*e < B*x*y := by
    exact_mod_cast (calc
      (A:ℝ)*d*e = B*u*v := ratio.symm
      _ < (B:ℝ)*x*y := mul_lt_mul (mul_lt_mul_of_pos_left ux (by exact_mod_cast hB)) vy.le hv (by positivity))
  have unit : (A:ℝ)*d*e + 1 ≤ (B:ℝ)*x*y := by exact_mod_cast (Nat.succ_le_of_lt lt)
  have delta : 1 ≤ (B:ℝ)*((x-u)*y + u*(y-v)) := by linarith [ratio]
  have du : (h:ℝ)*k*((x-u)*y) ≤ 2*(k:ℝ)*y := by
    calc
      _ = (h*(x-u))*(k*y) := by ring
      _ ≤ 2*(k*y) := mul_le_mul_of_nonneg_right nextX (by positivity)
      _ = _ := by ring
  have dv : (h:ℝ)*k*(u*(y-v)) ≤ 2*(h:ℝ)*x := by
    calc
      _ = (k*(y-v))*(h*u) := by ring
      _ ≤ 2*(h*u) := mul_le_mul_of_nonneg_right nextY (by positivity)
      _ ≤ 2*(h:ℝ)*x := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left ux.le (by positivity)
  have scaled := mul_le_mul_of_nonneg_left delta (show 0 ≤ (h:ℝ)*k by positivity)
  have est := mul_le_mul_of_nonneg_left (add_le_add du dv) (show 0 ≤ (B:ℝ) by positivity)
  exact_mod_cast (show (h:ℝ)*k ≤ 2*(B:ℝ)*((k:ℝ)*y+(h:ℝ)*x) by linarith only [scaled,est])

/-- The next multiplier controls the truncation error even when a ray doubles
at some steps. The two endpoint sequences squeeze the same real limit. -/
theorem rayError (x t T : ℕ → ℕ) (z : ℝ) (clock : StrictMono T)
    (tick : ∀ i, T (i+1) = T i + t i) (jump : ∀ i, 2 ≤ 2^(t i))
    (ray : ∀ i, x (i+1)+1 = 2^(t i)*x i)
    (lim : Filter.Tendsto (fun i => (x i : ℝ)/2^(T i)) Filter.atTop (nhds z))
    (i : ℕ) : z*2^(T i) < x i ∧ (2:ℝ)^(t i)*(x i-z*2^(T i)) ≤ 2 := by
  let hi (i : ℕ) := (x i : ℝ)/2^(T i)
  let lo (i : ℕ) := ((x i : ℝ)-1)/2^(T i)
  have step (i : ℕ) : hi (i+1) < hi i ∧ lo i ≤ lo (i+1) := by
    have e : (x (i+1):ℝ)+1 = (2:ℝ)^(t i)*(x i:ℝ) := by exact_mod_cast ray i
    have j : (2:ℝ) ≤ 2^(t i) := by exact_mod_cast jump i
    have hmul : (0:ℝ) < 2^(t i) := by positivity
    have hd : (0:ℝ) < 2^(T i) := by positivity
    dsimp only [hi,lo]
    rw [tick, pow_add, mul_comm ((2:ℝ)^(T i)), ← div_div, ← div_div]
    constructor
    · apply (div_lt_div_iff_of_pos_right hd).mpr
      apply (div_lt_iff₀ hmul).mpr
      linarith [mul_comm ((2:ℝ)^(t i)) (x i:ℝ)]
    · apply (div_le_div_iff_of_pos_right hd).mpr
      apply (le_div_iff₀ hmul).mpr
      nlinarith [mul_comm ((2:ℝ)^(t i)) (x i:ℝ)]
  have hm : StrictAnti hi := strictAnti_nat_of_succ_lt (fun i => (step i).1)
  have lm : Monotone lo := monotone_nat_of_le_succ (fun i => (step i).2)
  have van : Filter.Tendsto (fun i => (1:ℝ)/2^(T i)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<2)).comp clock.tendsto_atTop
  have ll : Filter.Tendsto lo Filter.atTop (nhds z) := by
    simpa [lo,sub_div] using lim.sub van

  have upper : z < hi i :=
    lt_of_le_of_lt (le_of_tendsto lim (Filter.eventually_atTop.mpr
      ⟨i+1,fun _ hk => hm.antitone hk⟩)) (step i).1
  have lower : lo (i+1) ≤ z := ge_of_tendsto ll (Filter.eventually_atTop.mpr
      ⟨i+1,fun _ hk => lm hk⟩)
  constructor
  · exact (lt_div_iff₀ (by positivity : (0:ℝ)<2^(T i))).mp upper
  · have l := (div_le_iff₀ (by positivity : (0:ℝ)<2^(T (i+1)))).mp lower
    have r : (x (i+1):ℝ)+1 = (2:ℝ)^(t i)*x i := by exact_mod_cast ray i
    rw [tick,pow_add] at l
    linarith only [l,r]

structure Ray where
  x : ℕ → ℕ
  t : ℕ → ℕ
  T : ℕ → ℕ
  z : ℝ
  pos : 0 < z
  clock : StrictMono T
  tick : ∀ i, T (i+1) = T i + t i
  jump : ∀ i, 2 ≤ 2^(t i)
  edge : ∀ i, x (i+1)+1 = 2^(t i)*x i
  lim : Filter.Tendsto (fun i => (x i : ℝ)/2^(T i)) Filter.atTop (nhds z)

theorem simultaneous (r s : Ray) (A B : ℕ) (hB : 0 < B)
    (ratio : (B:ℝ)*r.z*s.z = A) (i j : ℕ) :
    2^(r.t i)*2^(s.t j) ≤ 2*B*(2^(s.t j)*s.x j+2^(r.t i)*r.x i) := by
  obtain ⟨ru,re⟩ := rayError _ _ _ _ r.clock r.tick r.jump r.edge r.lim i
  obtain ⟨su,se⟩ := rayError _ _ _ _ s.clock s.tick s.jump s.edge s.lim j
  apply gap _ _ (2^(r.T i)) (2^(s.T j)) A B _ _
    (r.z*2^(r.T i)) (s.z*2^(s.T j)) hB
  · exact mul_pos r.pos (by positivity)
  · exact mul_pos s.pos (by positivity)
  · exact ru
  · exact su
  · push_cast
    rw [← ratio]
    ring
  · simpa using re
  · simpa using se

/-- At any independently chosen pair of vertices, one next multiplier
is bounded by four times the denominator times the opposite vertex. -/
theorem crossBound (r s : Ray) (A B : ℕ) (hB : 0 < B)
    (ratio : (B:ℝ)*r.z*s.z = A) (i j : ℕ) :
    2^(r.t i) ≤ 4*B*s.x j ∨ 2^(s.t j) ≤ 4*B*r.x i := by
  by_contra! bad
  have h := simultaneous r s A B hB ratio i j
  have u := Nat.mul_lt_mul_of_pos_right bad.1 (Nat.two_pow_pos (s.t j))
  have v := Nat.mul_lt_mul_of_pos_left bad.2 (Nat.two_pow_pos (r.t i))
  nlinarith only [h,u,v]

#print axioms crossBound
end Erdos1052.JointRay
