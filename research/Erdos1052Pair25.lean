import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Erdos1052.Pair25

/-- The numerator at the next binary position either doubles (no new
vertex), or doubles minus one and is then a new prime vertex. -/
def Step (v w : ℕ) : Prop := w = 2*v ∨ (w = 2*v-1 ∧ w.Prime)

def smallFactors : List ℕ := [3,5,7,11,13,29,37,83,149]

def pass (w : ℕ) : Bool :=
  smallFactors.all fun p => decide (w = p ∨ w % p ≠ 0)

theorem pass_of_prime {w : ℕ} (hw : w.Prime) : pass w = true := by
  apply List.all_eq_true.mpr
  intro p hp
  apply decide_eq_true
  by_contra! bad
  have h := (Nat.dvd_prime hw).mp (Nat.dvd_of_mod_eq_zero bad.2)
  simp [smallFactors] at hp
  omega

def children (v : ℕ) : List ℕ :=
  2*v :: (if pass (2*v-1) then [2*v-1] else [])

theorem step_mem {v w : ℕ} (hw : Step v w) : w ∈ children v := by
  rcases hw with rfl | ⟨rfl,hw⟩
  · simp [children]
  · simp [children, pass_of_prime hw]

/-- D is the product of the two equal binary scale factors. -/
def viable (target D a b : ℕ) : Bool :=
  decide (25*(a-1)*(b-1) ≤ target*D ∧ target*D ≤ 25*a*b)

def live (target D a b : ℕ) : ℕ → Bool
  | 0 => viable target D a b
  | n+1 => viable target D a b &&
      (children a).any (fun u => (children b).any (fun v => live target (4*D) u v n))

theorem path_live {a b : ℕ → ℕ} {target : ℕ}
    (ha : ∀ i, Step (a i) (a (i+1))) (hb : ∀ i, Step (b i) (b (i+1)))
    (box : ∀ i, viable target (4^i) (a i) (b i) = true) (i n : ℕ) :
    live target (4^i) (a i) (b i) n = true := by
  induction n generalizing i with
  | zero => exact box i
  | succ n ih =>
    simp only [live, box i, Bool.true_and]
    apply List.any_eq_true.mpr
    refine ⟨_,step_mem (ha i),List.any_eq_true.mpr ⟨_,step_mem (hb i),?_⟩⟩
    simpa [pow_succ', Nat.mul_comm] using ih (i+1)

def roots : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]

theorem kills : roots.all (fun y => !(live (64*(y+1)) 1 3 y 15)) = true := by decide +kernel

theorem all_small_roots {y : ℕ} (lo : 11 ≤ y) (hi : y < 80) (hp : y.Prime) : y ∈ roots := by
  have finite : ∀ i : Fin 80, 11 ≤ i.val → i.val.Prime → i.val ∈ roots := by decide +kernel
  exact finite ⟨y,hi⟩ lo hp

theorem no_small_pair {y : ℕ} (lo : 11 ≤ y) (hi : y < 80) (hp : y.Prime)
    (a b : ℕ → ℕ) (a0 : a 0 = 3) (b0 : b 0 = y)
    (ha : ∀ i, Step (a i) (a (i+1))) (hb : ∀ i, Step (b i) (b (i+1)))
    (box : ∀ i, viable (64*(y+1)) (4^i) (a i) (b i) = true) : False := by
  have hit := path_live ha hb box 0 15
  simp only [pow_zero, a0, b0] at hit
  have miss := List.all_eq_true.mp kills y (all_small_roots lo hi hp)
  simp [hit] at miss

theorem root_three_prefix {a : ℕ → ℕ} (ha : ∀ i, Step (a i) (a (i+1))) :
    a 3 ≠ 21 := by
  rcases ha 2 with he|⟨_,hp⟩
  · change a 3 = 2*a 2 at he; omega
  · rintro h; rw [h] at hp; exact (by decide : ¬Nat.Prime 21) hp

theorem large_root_gap (y z w : ℝ) (hy : 80 ≤ y) (hw : y-1 ≤ w) (hw' : w ≤ y)
    (hz : 0 < z) (ratio : 25*z*w = 64*(y+1)) : 20 < 8*z ∧ 8*z < 21 := by
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr hw') hz.le, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y by linarith)]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr hw) hz.le, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y-1 by linarith)]

/-- Each binary position brackets the limit after scaling by the dyadic clock. -/
structure Trace where
  a : ℕ → ℕ
  z : ℝ
  pos : 0 < z
  nonzero : ∀ m, 0 < a m
  step : ∀ m, Step (a m) (a (m+1))
  box : ∀ m, (a m : ℝ)-1 ≤ 2^m*z ∧ 2^m*z ≤ a m

/-- Expand the gaps of a prime ray into individual binary positions. -/
theorem trace_of_ray (x T : ℕ → ℕ) (z : ℝ) (pos : 0 < z)
    (prime : ∀ i, (x i).Prime) (zero : T 0 = 0) (inc : StrictMono T)
    (edge : ∀ i, x (i+1)+1 = 2^(T (i+1)-T i)*x i)
    (lim : Filter.Tendsto (fun i => (x i : ℝ)/2^(T i)) Filter.atTop (nhds z)) :
    ∃ r : Trace, r.a 0 = x 0 ∧ r.z = z := by
  let idx (m : ℕ) := Nat.findGreatest (fun i => T i ≤ m) m
  have low (m : ℕ) : T (idx m) ≤ m :=
    Nat.findGreatest_spec (P := fun i => T i ≤ m) (Nat.zero_le m) (by simp [zero])
  have top (m : ℕ) : m < T (idx m+1) := by
    by_contra! le
    have one := Nat.le_findGreatest (P := fun j => T j ≤ m) ((inc.id_le _).trans le) le
    change idx m+1 ≤ idx m at one
    omega
  have unique {i m : ℕ} (l : T i ≤ m) (h : m < T (i+1)) : idx m = i := by
    apply Nat.le_antisymm
    · by_contra! bad
      have hh : T (i+1) ≤ m := (inc.monotone bad).trans (low m)
      omega
    · exact Nat.le_findGreatest (P := fun j => T j ≤ m) ((inc.id_le _).trans l) l
  let a (m : ℕ) := 2^(m-T (idx m))*x (idx m)
  have event (i : ℕ) : a (T i) = x i := by
    simp [a,unique (le_refl (T i)) (inc (Nat.lt_succ_self i))]
  have step (m : ℕ) : Step (a m) (a (m+1)) := by
    by_cases eq : m+1 = T (idx m+1)
    · right
      rw [eq,event]
      refine ⟨?_,prime _⟩
      have exp : T (idx m+1)-T (idx m) = (m-T (idx m))+1 := by have := low m; omega
      have hh := edge (idx m)
      rw [exp,pow_succ'] at hh
      dsimp only [a]
      rw [mul_assoc] at hh
      omega
    · left
      have n := unique (m:=m+1) ((low m).trans (Nat.le_succ m))
        (by have := top m; omega)
      dsimp only [a]
      rw [n,show m+1-T (idx m) = (m-T (idx m))+1 by have := low m; omega,pow_succ',mul_assoc]
  let hi (m : ℕ) := (a m:ℝ)/2^m
  let lo (m : ℕ) := ((a m:ℝ)-1)/2^m
  have apos (m : ℕ) : 0 < a m := Nat.mul_pos (Nat.two_pow_pos _) (prime _).pos
  have nested (m : ℕ) : hi (m+1) ≤ hi m ∧ lo m ≤ lo (m+1) := by
    have st := step m
    have l : 2*a m ≤ a (m+1)+1 := by rcases st with e|⟨e,_⟩ <;> omega
    have h : a (m+1) ≤ 2*a m := by rcases st with e|⟨e,_⟩ <;> omega
    have l' : 2*(a m:ℝ) ≤ (a (m+1):ℝ)+1 := by exact_mod_cast l
    have h' : (a (m+1):ℝ) ≤ 2*(a m:ℝ) := by exact_mod_cast h
    dsimp only [hi,lo]
    rw [pow_succ',← div_div,← div_div]
    constructor
    · apply (div_le_div_iff_of_pos_right (by positivity)).mpr
      linarith
    · apply (div_le_div_iff_of_pos_right (by positivity)).mpr
      linarith
  have hm : Antitone hi := antitone_nat_of_succ_le fun m => (nested m).1
  have lm : Monotone lo := monotone_nat_of_le_succ fun m => (nested m).2
  have van : Filter.Tendsto (fun i => (1:ℝ)/2^(T i)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<2)).comp inc.tendsto_atTop
  have lh : Filter.Tendsto (fun i => hi (T i)) Filter.atTop (nhds z) := by
    simpa [hi,event] using lim
  have ll : Filter.Tendsto (fun i => lo (T i)) Filter.atTop (nhds z) := by
    simpa [lo,event,sub_div] using lim.sub van
  refine ⟨⟨a,z,pos,apos,step,?_⟩,zero ▸ event 0,rfl⟩
  intro m
  have up : z ≤ hi m := le_of_tendsto lh (Filter.eventually_atTop.mpr
    ⟨m,fun i hi' => hm (hi'.trans (inc.id_le i))⟩)
  have down : lo m ≤ z := ge_of_tendsto ll (Filter.eventually_atTop.mpr
    ⟨m,fun i hi' => lm (hi'.trans (inc.id_le i))⟩)
  constructor
  · simpa [mul_comm] using (div_le_iff₀ (by positivity : (0:ℝ)<2^m)).mp down
  · simpa [mul_comm] using (le_div_iff₀ (by positivity : (0:ℝ)<2^m)).mp up

theorem no_root_three (r s : Trace) (y : ℕ)
    (rx : r.a 0 = 3) (sy : s.a 0 = y) (py : y.Prime) (hy : 11 ≤ y)
    (ratio : 25*r.z*s.z = 64*((y:ℝ)+1)) : False := by
  by_cases small : y < 80
  · apply no_small_pair hy small py r.a s.a rx sy r.step s.step
    intro i
    apply decide_eq_true
    obtain ⟨al,ah⟩ := r.box i
    obtain ⟨bl,bh⟩ := s.box i
    have eq : 25*((2:ℝ)^i*r.z)*(2^i*s.z) = (64*((y:ℝ)+1))*4^i := by
      rw [show (4:ℝ)^i = 2^i*2^i by rw [← mul_pow]; norm_num, ← ratio]
      ring
    have rp := r.pos
    have sp := s.pos
    have hs : (1:ℝ) ≤ s.a i := by exact_mod_cast s.nonzero i
    have lo := mul_le_mul al bl (sub_nonneg.mpr hs) (by positivity : 0 ≤ (2:ℝ)^i*r.z)
    have hi := mul_le_mul ah bh (by positivity : 0 ≤ (2:ℝ)^i*s.z) (by positivity)
    have castr : ((r.a i-1:ℕ):ℝ) = (r.a i:ℝ)-1 := by rw [Nat.cast_sub (r.nonzero i), Nat.cast_one]
    have casts : ((s.a i-1:ℕ):ℝ) = (s.a i:ℝ)-1 := by rw [Nat.cast_sub (s.nonzero i), Nat.cast_one]
    constructor
    · exact_mod_cast (show 25*((r.a i-1:ℕ):ℝ)*((s.a i-1:ℕ):ℝ) ≤ (64*((y:ℝ)+1))*4^i by rw [castr,casts]; linarith only [eq,lo])
    · exact_mod_cast (show (64*((y:ℝ)+1))*4^i ≤ 25*(r.a i:ℝ)*(s.a i:ℝ) by linarith only [eq,hi])
  · have b := s.box 0
    simp only [sy,pow_zero,one_mul] at b
    obtain ⟨lo,hi⟩ := large_root_gap y r.z s.z (by exact_mod_cast (show 80 ≤ y by omega)) b.1 b.2 r.pos ratio
    obtain ⟨l,u⟩ := r.box 3
    norm_num at l u
    have lt : (20:ℝ) < r.a 3 := by linarith
    have gt : (r.a 3:ℝ) < 22 := by linarith
    have i1 : 20 < r.a 3 := by exact_mod_cast lt
    have i2 : r.a 3 < 22 := by exact_mod_cast gt
    exact root_three_prefix r.step (by omega)

theorem no_two_large (r s : Trace) (hx : 11 ≤ r.a 0) (hy : 11 ≤ s.a 0)
    (ratio : 25*r.z*s.z = 16*((r.a 0:ℝ)+1)*((s.a 0:ℝ)+1)) : False := by
  have a := (r.box 0).1
  have b := (s.box 0).1
  simp only [pow_zero,one_mul] at a b
  have px : (11:ℝ) ≤ r.a 0 := by exact_mod_cast hx
  have py : (11:ℝ) ≤ s.a 0 := by exact_mod_cast hy
  have h := mul_le_mul a b (by linarith) r.pos.le
  nlinarith only [ratio,h,px,py,mul_nonneg (sub_nonneg.mpr px) (sub_nonneg.mpr py)]

/-- Exclusion for two disjoint ordered prime rays when the only finite
remainder of the limiting prime set at c=25 is {7,13}. The balance gives
25*z*w = 16*(x(0)+1)*(y(0)+1). Both roots avoid 5 and 7. -/
structure PrimeRay where
  x : ℕ → ℕ
  T : ℕ → ℕ
  z : ℝ
  pos : 0 < z
  prime : ∀ i, (x i).Prime
  zero : T 0 = 0
  inc : StrictMono T
  edge : ∀ i, x (i+1)+1 = 2^(T (i+1)-T i)*x i
  lim : Filter.Tendsto (fun i => (x i : ℝ)/2^(T i)) Filter.atTop (nhds z)

theorem no_minimal_two_ray_case (r s : PrimeRay) (order : r.x 0 < s.x 0)
    (oddRoot : 3 ≤ r.x 0) (r5 : r.x 0 ≠ 5) (r7 : r.x 0 ≠ 7)
    (s5 : s.x 0 ≠ 5) (s7 : s.x 0 ≠ 7)
    (ratio : 25*r.z*s.z = 16*((r.x 0:ℝ)+1)*((s.x 0:ℝ)+1)) : False := by
  obtain ⟨u,ux,uz⟩ := trace_of_ray _ _ _ r.pos r.prime r.zero r.inc r.edge r.lim
  obtain ⟨v,vy,vz⟩ := trace_of_ray _ _ _ s.pos s.prime s.zero s.inc s.edge s.lim
  have roots {p : ℕ} (hp : p.Prime) (h : 3 ≤ p) (h5 : p ≠ 5) (h7 : p ≠ 7) :
      p = 3 ∨ 11 ≤ p := by
    by_contra! bad
    have finite : ∀ i : Fin 11, i.val.Prime → 3 ≤ i.val → i.val ≠ 5 → i.val ≠ 7 → i.val = 3 := by decide
    exact bad.1 (finite ⟨p,bad.2⟩ hp h h5 h7)
  have sy : 11 ≤ s.x 0 := (roots (s.prime 0) (by omega) s5 s7).resolve_left (by omega)
  rcases roots (r.prime 0) oddRoot r5 r7 with eq | large
  · apply no_root_three u v (s.x 0) (ux.trans eq) vy (s.prime 0) sy
    rw [uz,vz]
    rw [eq] at ratio
    push_cast at ratio
    linarith only [ratio]
  · apply no_two_large u v (ux.symm ▸ large) (vy.symm ▸ sy)
    simpa only [ux,vy,uz,vz] using ratio

theorem explicit_pair :
    Nat.Prime 6143 ∧ Nat.Prime 39845887 ∧
    6143+1 = 2048*3 ∧ 39845887+1 = 2097152*19 ∧
    4*5*19 < 2048 ∧ 4*5*3 < 2097152 := by
  refine ⟨Nat.prime_def_minFac.mpr ⟨by decide,by decide +kernel⟩,
    Nat.prime_def_minFac.mpr ⟨by decide,by decide +kernel⟩,by decide⟩

#print axioms no_minimal_two_ray_case
#print axioms trace_of_ray
#print axioms explicit_pair
#print axioms no_small_pair
#print axioms no_root_three
#print axioms no_two_large
end Erdos1052.Pair25
