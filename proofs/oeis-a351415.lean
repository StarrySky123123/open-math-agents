import OMAStatements.S_oeis_a351415
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

-- Credit: @eliayousf (first project proof)
-- Credit: @MasonEAX1337, @wchen-ai and @kernl (earlier shortenings)
-- Credit: @StarrySky123123 (common phase and recurrence in every arithmetic progression)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/61fbbe4c219aa2709954c1f24ffa6231d2a696a6/proofs/oeis-a351415.lean (via LTS Wiki)

/-!
# Beatty intersections in every arithmetic progression

Clark Kimberling's OEIS A351415, https://oeis.org/A351415.
The unrestricted gap theorem also appears in the earlier draft of clink-bw,
https://github.com/clink-bw/math-proofs/blob/fdbe92ce5704859bb5b733de2cb888e08320d08c/beatty-intersections/paper/beatty-gaps.tex

Both reciprocal slopes are integer-affine functions of θ = (√5+5)/10.
A single phase for the starting integer thus controls every offset. We
certify a six-step cover of the unit interval and five open intervals
giving the exact gaps.

The identity alpha² + alpha = 1 yields a contracting integer recurrence.
It supplies arbitrarily small positive phase increments with arbitrarily
large indices. Scaling and translating the target interval then gives
infinitely many starting points in every prescribed residue class.
-/
namespace Intersection351415
open OMA.S_oeis_a351415

private noncomputable def β : ℝ := Real.sqrt 5 / 5
private noncomputable def θ : ℝ := (Real.sqrt 5 + 5) / 10

private theorem lo : (2236:ℝ)/1000 < Real.sqrt 5 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)
private theorem hi : Real.sqrt 5 < (2237:ℝ)/1000 :=
  (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
private theorem poly : alpha^2 + alpha = 1 := by
  unfold alpha
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

/-- Multiplication by 1-alpha shrinks the error by more than half,
and preserves its form as an integer combination of alpha and one. -/
private theorem tiny (n : ℕ) :
    ∃ u v : ℕ, n < u ∧ 0 < u*alpha - v ∧ ((n:ℝ)+1) * (u*alpha-v) < 1 := by
  have la : 1/2 < alpha := by unfold alpha; linarith [lo]
  have ua : alpha < 1 := by unfold alpha; linarith [hi]
  induction n with
  | zero => exact ⟨1,0, by decide, by simp; linarith, by simpa⟩
  | succ n ih =>
    obtain ⟨u,v,h,he,hs⟩ := ih
    refine ⟨2*u+v,u+v, by omega, ?_⟩
    push_cast
    have e : (2*(u:ℝ)+v)*alpha-(u+v) = (u*alpha-v)*(1-alpha) := by
      linear_combination (u:ℝ)*poly
    rw [e]
    constructor
    · exact mul_pos he (by linarith)
    · have t := (mul_lt_mul_of_pos_left (show 1-alpha < 1/2 by linarith) he)
      have h' := mul_lt_mul_of_pos_left t (show 0 < (n:ℝ)+1+1 by positivity)
      linarith only [h', hs, mul_nonneg (Nat.cast_nonneg n) he.le]

private theorem visit (N : ℤ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ x q : ℤ, N < x ∧ 0 < x ∧ a < x*θ-q ∧ x*θ-q < b := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hab)
  let t := max n N.toNat
  obtain ⟨u,v,hu,hp,hs⟩ := tiny t
  let e := u*alpha-v
  change 0 < e at hp
  have bound : e < b-a := by
    have lt : e < 1/((t:ℝ)+1) := (lt_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
    have le : (n:ℝ)+1 ≤ t+1 := by exact_mod_cast Nat.succ_le_succ (le_max_left n N.toNat)
    exact lt.trans ((one_div_le_one_div_of_le (by positivity) le).trans_lt hn)
  let z : ℤ := ⌊a/e⌋+1
  have zpos : 1 ≤ z := by
    have := Int.floor_nonneg.mpr (div_nonneg ha hp.le)
    dsimp [z]; omega
  have nz : N < (u:ℤ) := by dsimp [t] at hu; omega
  have ux : (u:ℤ) ≤ (u:ℤ)*z := le_mul_of_one_le_right (by positivity) zpos
  refine ⟨5*(u*z),(v+3*(u:ℤ))*z, by omega, by omega, ?_⟩
  have scale : ((5*((u:ℤ)*z):ℤ):ℝ)*θ-(((v+3*(u:ℤ))*z:ℤ):ℝ) = (z:ℝ)*e := by
    push_cast
    dsimp [θ,e,alpha]
    ring
  rw [scale]
  have lower := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (a/e))
  have upper := (le_div_iff₀ hp).mp (Int.floor_le (a/e))
  dsimp [z]
  push_cast
  constructor <;> linarith only [lower, upper, bound]

private def Gate (r t : ℝ) := ∃ j : ℤ, t ≤ j ∧ (j:ℝ) < t+r
private def Pair (t : ℝ) (d : ℤ) :=
  Gate alpha (5*t + d*alpha) ∧ Gate β (2*t + d*β)

private theorem beatty {s r : ℝ} {m : ℤ} (hm : 0 < m) (hr : 0 < r) (hs : s*r = 1) :
    InBeatty s m ↔ Gate r (m*r) := by
  have scale (k : ℝ) : ⌊k*s⌋ = m ↔ (m:ℝ)*r ≤ k ∧ k < m*r+r := by
    rw [Int.floor_eq_iff, ← mul_le_mul_iff_left₀ hr, ← mul_lt_mul_iff_left₀ hr,
      mul_assoc, hs, mul_one, add_mul, one_mul]
  constructor
  · rintro ⟨k, _, h⟩
    exact ⟨k, by push_cast; exact (scale _).mp h⟩
  · rintro ⟨j, hj, h⟩
    have jp : 0 < j := by exact_mod_cast (show (0:ℝ) < j from (by positivity : (0:ℝ)<m*r).trans_le hj)
    refine ⟨j.toNat, by omega, (scale _).mpr ?_⟩
    rw [show (j.toNat:ℝ) = j by exact_mod_cast Int.toNat_of_nonneg jp.le]
    exact ⟨hj,h⟩

private theorem translate (p : ℤ) {r u v : ℝ} (h : u=v+p) : Gate r u ↔ Gate r v := by
  constructor
  · rintro ⟨i, l, b⟩
    refine ⟨i-p, ?_⟩
    push_cast
    constructor <;> linarith
  · rintro ⟨i, l, b⟩
    refine ⟨i+p, ?_⟩
    push_cast
    constructor <;> linarith

/-- The two reciprocal slopes are 5*θ-3 and 2*θ-1. All offsets
therefore use the same phase, up to integral translations. -/
private theorem encode (x d q : ℤ) (hx : 0 < x+d) :
    Mem (x+d) ↔ Pair (x*θ-q) d := by
  have ha : 0 < alpha := by unfold alpha; linarith [lo]
  have hb : 0 < β := by unfold β; positivity
  have hs : (alpha+1)*alpha = 1 := by nlinarith [poly]
  have ht : Real.sqrt 5*β = 1 := by
    unfold β
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  rw [Mem, Pair, beatty hx ha hs, beatty hx hb ht]
  apply and_congr
  · apply translate (5*q-3*x)
    push_cast
    dsimp [alpha, θ]
    ring
  · apply translate (2*q-x)
    push_cast
    dsimp [β, θ]
    ring

private theorem blocked (j : ℤ) {t r : ℝ} (a : (j:ℝ) < t) (b : t+r ≤ j+1) :
    ¬ Gate r t := by
  rintro ⟨i, l, u⟩
  have h : j < i := by exact_mod_cast a.trans_le l
  have h' : i < j+1 := by exact_mod_cast u.trans_le b
  omega

-- These three entries are the offset and the two witnessing integers.
set_option maxHeartbeats 3000000 in
private theorem cover (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) :
    ∃ d : ℤ, 1 ≤ d ∧ d ≤ 6 ∧ Pair t d := by
  let w : ℤ × ℤ × ℤ :=
    if 5*t+4*alpha ≤ 3 then (4,3,2) else
    if 5*t+3*alpha ≤ 3 then (3,3,2) else
    if 5*t+alpha ≤ 2 then (1,2,1) else
    if 5*t+5*alpha ≤ 5 then (5,5,3) else
    if 5*t+4*alpha ≤ 5 then (4,5,3) else
    if 5*t+2*alpha ≤ 4 then (2,4,2) else
    if 5*t+alpha ≤ 4 then (1,4,2) else
    if 5*t+5*alpha ≤ 7 then (5,7,4) else
    if 5*t+3*alpha ≤ 6 then (3,6,3) else
    if 5*t+2*alpha ≤ 6 then (2,6,3) else (6,9,5)
  suffices h : (1 ≤ w.1 ∧ w.1 ≤ 6) ∧
      (5*t+w.1*alpha ≤ (w.2.1:ℝ) ∧ (w.2.1:ℝ) < 5*t+w.1*alpha+alpha) ∧
      (2*t+w.1*β ≤ (w.2.2:ℝ) ∧ (w.2.2:ℝ) < 2*t+w.1*β+β) from
    ⟨w.1, h.1.1, h.1.2, ⟨w.2.1, h.2.1⟩, ⟨w.2.2, h.2.2⟩⟩
  have hl := lo
  have hu := hi
  dsimp only [w]
  split_ifs <;> norm_num [alpha, β] at * <;> grind only

private theorem positive {x : ℤ} (hx : Mem x) : 0 < x := by
  obtain ⟨k, hk, rfl⟩ := hx.2
  apply Int.floor_pos.mpr
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact one_le_mul_of_one_le_of_one_le hp (by linarith [lo])

private theorem gaps (x y : ℤ) (h : Consecutive x y) : 2 ≤ y-x ∧ y-x ≤ 6 := by
  obtain ⟨lt, a, b, none⟩ := h
  have xp := positive a
  let q := ⌊(x:ℝ)*θ⌋
  let t := (x:ℝ)*θ-q
  have test (d : ℤ) (hd : 0 ≤ d) : Mem (x+d) ↔ Pair t d :=
    encode x d q (by omega)
  constructor
  · have left := (test 0 le_rfl).mp (by simpa using a)
    have right := (test (y-x) (by omega)).mp (by simpa using b)
    obtain ⟨u, l, r⟩ := left.2
    obtain ⟨v, l', r'⟩ := right.2
    by_contra! bad
    rw [show y-x=1 by omega] at l' r'
    norm_num [β] at l r l' r'
    have less : u < v := by exact_mod_cast (show (u:ℝ) < v by linarith)
    have upper : v < u+1 := by exact_mod_cast (show (v:ℝ)<u+1 by linarith [hi])
    omega
  · obtain ⟨d, hd, hd', hit⟩ := cover t (Int.fract_nonneg _) (Int.fract_lt_one _)
    by_contra! bad
    exact none (x+d) (by omega) (by omega) ((test d (by omega)).mpr hit)

-- In each interval the first and last offsets hit both sequences.
-- Every intervening offset misses at least one of them.
set_option maxHeartbeats 3000000 in
private theorem patches (g : ℤ) (hg : 2 ≤ g) (hg' : g ≤ 6) :
    ∃ l u : ℝ, 0 ≤ l ∧ l < u ∧
      ∀ t : ℝ, l < t → t < u →
        Pair t 0 ∧ Pair t g ∧ ∀ d : ℤ, 0 < d → d < g → ¬ Pair t d := by
  have hl := lo
  have hu := hi
  interval_cases g
  · refine ⟨91/100, 92/100, by norm_num, by norm_num, ?_⟩
    intro t h₁ h₂
    refine ⟨⟨⟨5,?_⟩, ⟨2,?_⟩⟩, ⟨⟨6,?_⟩, ⟨3,?_⟩⟩, ?_⟩
    rotate_left 4
    · intro d hd hd' p
      interval_cases d
      · apply blocked 2 _ _ p.2 <;> norm_num [alpha, β] <;> grind only
    all_goals
      norm_num [alpha, β]
      grind only
  · refine ⟨78/100, 79/100, by norm_num, by norm_num, ?_⟩
    intro t h₁ h₂
    refine ⟨⟨⟨4,?_⟩, ⟨2,?_⟩⟩, ⟨⟨6,?_⟩, ⟨3,?_⟩⟩, ?_⟩
    rotate_left 4
    · intro d hd hd' p
      interval_cases d
      · apply blocked 2 _ _ p.2 <;> norm_num [alpha, β] <;> grind only
      · apply blocked 2 _ _ p.2 <;> norm_num [alpha, β] <;> grind only
    all_goals
      norm_num [alpha, β]
      grind only
  · refine ⟨99/100, 100/100, by norm_num, by norm_num, ?_⟩
    intro t h₁ h₂
    refine ⟨⟨⟨5,?_⟩, ⟨2,?_⟩⟩, ⟨⟨8,?_⟩, ⟨4,?_⟩⟩, ?_⟩
    rotate_left 4
    · intro d hd hd' p
      interval_cases d
      · apply blocked 2 _ _ p.2 <;> norm_num [alpha, β] <;> grind only
      · apply blocked 6 _ _ p.1 <;> norm_num [alpha, β] <;> grind only
      · apply blocked 3 _ _ p.2 <;> norm_num [alpha, β] <;> grind only
    all_goals
      norm_num [alpha, β]
      grind only
  · refine ⟨28/100, 30/100, by norm_num, by norm_num, ?_⟩
    intro t h₁ h₂
    refine ⟨⟨⟨2,?_⟩, ⟨1,?_⟩⟩, ⟨⟨5,?_⟩, ⟨3,?_⟩⟩, ?_⟩
    rotate_left 4
    · intro d hd hd' p
      interval_cases d
      · apply blocked 1 _ _ p.2 <;> norm_num [alpha, β] <;> grind only
      · apply blocked 1 _ _ p.2 <;> norm_num [alpha, β] <;> grind only
      · apply blocked 3 _ _ p.1 <;> norm_num [alpha, β] <;> grind only
      · apply blocked 2 _ _ p.2 <;> norm_num [alpha, β] <;> grind only
    all_goals
      norm_num [alpha, β]
      grind only
  · refine ⟨96/100, 97/100, by norm_num, by norm_num, ?_⟩
    intro t h₁ h₂
    refine ⟨⟨⟨5,?_⟩, ⟨2,?_⟩⟩, ⟨⟨9,?_⟩, ⟨5,?_⟩⟩, ?_⟩
    rotate_left 4
    · intro d hd hd' p
      interval_cases d
      · apply blocked 2 _ _ p.2 <;> norm_num [alpha, β] <;> grind only
      · apply blocked 6 _ _ p.1 <;> norm_num [alpha, β] <;> grind only
      · apply blocked 3 _ _ p.2 <;> norm_num [alpha, β] <;> grind only
      · apply blocked 7 _ _ p.1 <;> norm_num [alpha, β] <;> grind only
      · apply blocked 4 _ _ p.2 <;> norm_num [alpha, β] <;> grind only
    all_goals
      norm_num [alpha, β]
      grind only

private theorem occurrences (x q g : ℤ) (hx : 0 < x) (hg : 2 ≤ g)
    (p : Pair (x*θ-q) 0 ∧ Pair (x*θ-q) g ∧
      ∀ d : ℤ, 0 < d → d < g → ¬ Pair (x*θ-q) d) : Consecutive x (x+g) := by
  refine ⟨by omega, ?_, (encode x g q (by omega)).mpr p.2.1, ?_⟩
  · simpa using (encode x 0 q (by omega)).mpr p.1
  · intro z l u hz
    apply p.2.2 (z-x) (by omega) (by omega)
    exact (encode x (z-x) q (by omega)).mp (by simpa using hz)

/-- The starting value of a given gap may be restricted to any residue
class modulo any positive integer. -/
theorem every_progression (g M r : ℤ) (hM : 0 < M) (hg : 2 ≤ g) (hg' : g ≤ 6) :
    {x : ℤ | M ∣ x-r ∧ Consecutive x (x+g)}.Infinite := by
  obtain ⟨l,u,_,hlu,patch⟩ := patches g hg hg'
  apply Set.infinite_of_forall_exists_gt
  intro N
  let k : ℤ := ⌊r*θ-l⌋+1
  have h : (0:ℝ) < M := by exact_mod_cast hM
  have left : 0 ≤ (l-r*θ+k)/M := by
    apply div_nonneg _ h.le
    dsimp [k]
    push_cast
    linarith only [Int.lt_floor_add_one ((r:ℝ)*θ-l)]
  have strict : (l-r*θ+k)/M < (u-r*θ+k)/M :=
    (div_lt_div_iff_of_pos_right h).mpr (by linarith)
  obtain ⟨x,q,hx,hp,a,b⟩ := visit (max N 0-r) left strict
  have mx : x ≤ M*x := le_mul_of_one_le_left hp.le (by omega)
  refine ⟨M*x+r, ⟨by simp, occurrences _ (M*q+k) _ (by omega) hg ?_⟩, by omega⟩
  rw [div_lt_iff₀ h] at a
  rw [lt_div_iff₀ h] at b
  push_cast
  apply patch <;> linarith only [a,b]

theorem main :
    (∀ x y : ℤ, Consecutive x y → 2 ≤ y - x ∧ y - x ≤ 6) ∧
    (∀ g : ℤ, 2 ≤ g → g ≤ 6 → {x : ℤ | Consecutive x (x+g)}.Infinite) :=
  ⟨gaps, fun g l u => (every_progression g 1 0 (by decide) l u).mono fun _ a => a.2⟩

end Intersection351415

theorem OMA.solution : type_of% @OMA.S_oeis_a351415.main :=
  Intersection351415.main
