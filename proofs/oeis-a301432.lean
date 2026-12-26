import OMAStatements.S_oeis_a301432
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Problem: oeis-a301432
-- Source: https://oeis.org/A301432
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a4c364847d58efba1950832941f54f5e7e4960b/proofs/oeis-a301432.lean (via LTS Wiki)
-- Credit: @Volkopat (original project proof), @matteson and @williamcao9854-cell (earlier shortenings)
-- Credit: @StarrySky123123 (centered differences and direct quotient recurrence)
-- Source: https://www.trureturing.org/research/h301310-divisibility/

/- The integer factor T(2T+1) for even integer-valued polynomials is
also in the source above. Here we use a centered second difference in
place of numerator factorization or an expansion in basis polynomials.

For even P with P(0)=0 set Q(x)=P(x+1)+P(x-1)-2P(x)-2P(1).
Write F(P) for its normalized geometric average with ratio T/(T+1).
Then F(P) = T(2T+1) P(1) + T(T+1) F(Q). Since deg Q < deg P
for nonconstant P, this also gives a finite recursion for the quotient. -/
namespace GeoSeries
open Polynomial Finset

private noncomputable def nextRow (P : ℝ[X]) :=
  (taylor 1 P - P) + (taylor (-1) P - P) - C (2*P.eval 1)

private lemma step (P : ℝ[X]) (x : ℝ) :
    (nextRow P).eval x = P.eval (x+1) + P.eval (x-1) - 2*P.eval x - 2*P.eval 1 := by
  simp only [nextRow,eval_sub,eval_add,taylor_eval,eval_C]
  rw [sub_eq_add_neg x 1]
  ring

private lemma drop (P : ℝ[X]) (x : ℝ) (d : ℕ) (hp : P.natDegree ≤ d+1) :
    (taylor x P - P).natDegree ≤ d := by
  by_cases h : P=0
  · simp [h]
  by_cases g : taylor x P - P=0
  · simp [g]
  have := natDegree_lt_natDegree g
    (degree_sub_lt_right (degree_taylor P x) h (leadingCoeff_taylor x P))
  omega

private lemma lower (P : ℝ[X]) (d : ℕ) (hp : P.natDegree ≤ 2*(d+1)) :
    (nextRow P).natDegree ≤ 2*d := by
  let A := taylor 1 P - P
  have first : A.natDegree ≤ 2*d+1 := drop P 1 _ (by omega)
  have h : nextRow P = -(taylor (-1) A - A) - C (2*P.eval 1) := by
    unfold A nextRow
    rw [map_sub,taylor_taylor,neg_add_cancel,taylor_zero]
    ring
  rw [h]
  exact (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_neg]; exact drop A _ _ first)
    (by rw [natDegree_C];omega))

private lemma converges (P : ℝ[X]) {r : ℝ} (h : ‖r‖ < 1) :
    Summable (fun n : ℕ => P.eval (n:ℝ)*r^n) := by
  simp only [eval_eq_sum_range,sum_mul,mul_assoc]
  exact summable_sum fun i _ =>
    (summable_pow_mul_geometric_of_norm_lt_one i h).mul_left (P.coeff i)

private theorem formula (P : ℝ[X]) (t : ℝ) (ht : 0 ≤ t) (v : ℝ)
    (hz : P.eval 0=0) (hq : (nextRow P).eval 0=0)
    (h : HasSum (fun n : ℕ => (nextRow P).eval (n:ℝ)*(t/(t+1))^n) v) :
    HasSum (fun n : ℕ => P.eval (n:ℝ)*(t/(t+1))^n)
      (t*(t+1)*(v + (2*t+1)*P.eval 1)) := by
  let r := t/(t+1)
  have rp : 0 ≤ r := by unfold r;positivity
  have ru : r < 1 := by unfold r;exact (div_lt_one (by positivity)).mpr (by linarith)
  have gp : HasSum (fun n : ℕ => r^n) (t+1) := by
    have e : (1-r)⁻¹=t+1 := by
      rw [inv_eq_iff_eq_inv]
      unfold r
      field_simp
      ring
    have a := hasSum_geometric_of_lt_one rp ru
    rwa [e] at a
  let f := fun n : ℕ => P.eval (n:ℝ)*r^n
  let S := ∑' n : ℕ, f n
  have hF : HasSum f S := (converges P (by rwa [Real.norm_of_nonneg rp])).hasSum
  have s1 : HasSum (fun n => f (n+1)) S := by
    simpa only [sum_range_one,f,Nat.cast_zero,hz,zero_mul,sub_zero] using (hasSum_nat_add_iff' 1).mpr hF
  have s2 : HasSum (fun n => f (n+2)) (S-P.eval 1*r) := by
    simpa only [sum_range_one,show f (0+1)=P.eval 1*r by simp [f]] using (hasSum_nat_add_iff' 1).mpr s1
  have q1 : HasSum (fun n : ℕ => (nextRow P).eval ((n:ℝ)+1)*r^(n+1)) v := by
    simpa [r,hq] using (hasSum_nat_add_iff' 1).mpr h
  have h' := ((s2.add (hF.mul_left (r^2))).sub (s1.mul_left (2*r))).sub
    (gp.mul_left (2*r^2*P.eval 1))
  have e : r*v = S-P.eval 1*r + r^2*S - 2*r*S - 2*r^2*P.eval 1*(t+1) := by
    apply (q1.mul_left r).unique
    refine h'.congr_fun fun n => ?_
    simp only [f, step, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_sub_cancel_right]
    rw [show (n:ℝ)+1+1=n+2 by ring, pow_succ, pow_add r n 2]
    ring
  have val : S=t*(t+1)*(v + (2*t+1)*P.eval 1) := by
    unfold r at e
    field_simp at e
    linear_combination -e
  rw [←val]
  exact hF


def difference (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => f (n+2) + f n - 2*f (n+1) - 2*f 1

def quotient (T : ℕ) : ℕ → (ℕ → ℤ) → ℤ
  | 0,_ => 0
  | d+1,f => f 1 + (T:ℤ)*(T+1)*quotient T d (difference f)

/-- Taking d steps is sufficient when the degree is at most 2d. -/
theorem finite (T d : ℕ) (P : ℝ[X]) (f : ℕ → ℤ) (deg : P.natDegree ≤ 2*d)
    (hz : P.eval 0 = 0) (sym : ∀ x, P.eval (-x) = P.eval x)
    (val : ∀ n : ℕ, P.eval (n:ℝ) = f n) :
    HasSum (fun n : ℕ => P.eval (n:ℝ)*((T:ℝ)/(T+1))^n)
      (T*((T:ℝ)+1)*(2*T+1)*quotient T d f) := by
  induction d generalizing P f with
  | zero =>
    have h := eq_C_of_natDegree_eq_zero (show P.natDegree=0 by omega)
    rw [h,eval_C] at hz
    rw [h,hz]
    simp [quotient]
  | succ d ih =>
    have ha : P.eval 1 = f 1 := by simpa using val 1
    have zero : (nextRow P).eval 0=0 := by
      rw [step,zero_add,zero_sub,sym,hz];ring
    have ev (x : ℝ) : (nextRow P).eval (-x) = (nextRow P).eval x := by
      rw [step,step,show -x+1=-(x-1) by ring,show -x-1=-(x+1) by ring,sym,sym,sym]
      ring
    have vals (n : ℕ) : (nextRow P).eval (n:ℝ) = difference f n := by
      cases n with
      | zero => simpa [difference] using zero
      | succ n =>
        rw [step,difference,Nat.cast_succ,add_sub_cancel_right,val,ha]
        have b := val (n+1)
        have c := val (n+1+1)
        push_cast at b c ⊢
        rw [b,c]
    have h := formula P T (by positivity) _ hz zero
      (ih (nextRow P) (difference f) (lower P d deg) zero ev vals)
    rw [ha] at h
    convert h using 1
    rw [quotient]
    push_cast
    ring

theorem first_term (T : ℕ) {r d : ℕ} (hd : r < d) {f : ℕ → ℤ}
    (h : ∀ i ≤ r, f i=0) :
    ∃ z : ℤ, quotient T d f = ((T:ℤ)*(T+1))^r * (f (r+1)+T*(T+1)*z) := by
  induction r generalizing f d with
  | zero =>
    cases d with
    | zero => omega
    | succ d =>
      exact ⟨quotient T d (difference f), by simp [quotient]⟩
  | succ r ih =>
    cases d with
    | zero => omega
    | succ d =>
      have small (n : ℕ) (hn : n ≤ r) : difference f n = 0 := by
        cases n with
        | zero => rfl
        | succ x => rw [difference,h (x+2) (by omega),h x (by omega),
              h (x+1) (by omega),h 1 (by omega)];ring
      obtain ⟨z,hz⟩ := ih (by omega : r < d) small
      have eq : difference f (r+1) = f (r+1+1) := by
        rw [difference,h r (by omega),h (r+1) (by omega),h 1 (by omega)]
        ring
      exact ⟨z,by rw [quotient,h 1 (by omega),hz,eq,pow_succ];ring⟩

/-- A finite computation for the normalized geometric sum.
The equality is exact for either family of binomial coefficients. -/
private theorem normalized (T m : ℕ) (P : ℝ[X]) (f : ℕ → ℤ)
    (hp : P.natDegree ≤ m) (z : f 0 = 0) (h : ∀ n : ℕ, P.eval ((n:ℝ)^2) = f n) :
    HasSum (fun n : ℕ => (T:ℝ)^n * (f n:ℝ) / (T+1)^(n+1))
      (T*(2*(T:ℝ)+1)*quotient T m f) := by
  let R := P.comp (X^2)
  have ev (x : ℝ) : R.eval (-x) = R.eval x := by simp [R,eval_comp]
  have v (n : ℕ) : R.eval (n:ℝ) = f n := by simpa [R,eval_comp] using h n
  have d : R.natDegree ≤ 2*m := by
    unfold R
    rw [natDegree_comp,natDegree_pow,natDegree_X]
    omega
  have hs := (finite T m R f d (by simpa [z] using v 0) ev v).mul_left (1 / ((T:ℝ)+1))
  rw [show (1:ℝ)/(T+1) * (T*((T:ℝ)+1)*(2*T+1)*quotient T m f) =
    T*(2*(T:ℝ)+1)*quotient T m f by field_simp] at hs
  refine hs.congr_fun fun n => ?_
  rw [v,div_pow,pow_succ]
  field_simp

def down (m n : ℕ) : ℤ := (n^2).choose m
theorem finite_down (T m : ℕ) (hm : 0 < m) :
    HasSum (fun n : ℕ => (T:ℝ)^n*((n^2).choose m:ℝ)/(T+1)^(n+1))
      (T*(2*(T:ℝ)+1)*quotient T m (down m)) := by
  let P : ℝ[X] := C ((m.factorial:ℝ)⁻¹) * descPochhammer ℝ m
  have deg : P.natDegree ≤ m := (natDegree_C_mul_le _ _).trans (by rw [descPochhammer_natDegree])
  have val (n : ℕ) : P.eval ((n:ℝ)^2) = (down m n:ℝ) := by
    unfold down P
    rw [Int.cast_natCast,Nat.cast_choose_eq_descPochhammer_div]
    simp [div_eq_inv_mul]
  have z : down m 0=0 := by simp [down,Nat.choose_eq_zero_of_lt hm]
  simpa only [down,Int.cast_natCast] using normalized T m P _ deg z val

/-- This congruence specifies the next residue after the guaranteed power. -/
theorem extra_factors (T m r : ℕ) (hr : r^2 < m) :
    ∃ z : ℤ, quotient T m (down m) =
      ((T:ℤ)*(T+1))^r * (((r+1)^2).choose m + T*(T+1)*z) := by
  refine first_term T (lt_of_le_of_lt (Nat.le_self_pow (by decide : 2≠0) r) hr) ?_
  intro i hi
  unfold down
  rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_left hi _) hr),Nat.cast_zero]

/-- Each initial vanishing square forces a further factor T(T+1). -/
theorem stronger_down (T m r : ℕ) (ht : 0 < T) (hr : r^2 < m) :
    ∃ k : ℕ, HasSum (fun n : ℕ => (T:ℝ)^n * ((n^2).choose m:ℝ) / (T+1)^(n+1))
      (↑(T*(2*T+1)*(T*(T+1))^r*k)) := by
  obtain ⟨z,hz⟩ := extra_factors T m r hr
  let w : ℤ := ((r+1)^2).choose m + T*(T+1)*z
  let v := T*(2*T+1)*(T*(T+1))^r
  have h := finite_down T m (by omega)
  have key : T*(2*(T:ℝ)+1)*quotient T m (down m) = (v:ℝ)*w := by
    rw [hz]
    unfold v w
    push_cast
    ring
  rw [key] at h
  have hv : 0 < (v:ℝ) := by unfold v;positivity
  have hw := nonneg_of_mul_nonneg_right (h.nonneg fun _ => by positivity) hv
  refine ⟨w.toNat,?_⟩
  rwa [Nat.cast_mul,show (w.toNat:ℝ) = w by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ w by exact_mod_cast hw)]

end GeoSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a301432.main := by
  intro m hm
  simpa only [Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num,
    show (3:ℕ)*(2*3+1)=21 by decide,pow_zero,mul_one] using
    GeoSeries.stronger_down 3 m 0 (by decide) (by omega)
