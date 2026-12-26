import OMAStatements.S_oeis_a375449
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

-- Credit: @Volkopat (first project proof)
-- Credit: @AbelCz (previous shortening)
-- Credit: @StarrySky123123 (shorter proof via the Euler operator)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b8874927eda292dcb6dfefe1f74c44821ac5c4b3/proofs/oeis-a375449.lean (via LTS Wiki)

/-!
# Parity of Paul D. Hanna's diagonal derivative sequence

Source: https://oeis.org/A375449
The more general existence and parity results at trureturing are related work.
https://www.trureturing.org/research/oeis-a375449-hanna-diagonal-parity/

In characteristic two, the Euler operator D is a derivation with D² = D.
For the reduced series B put R = DB/(1-B). The logarithmic derivative
identity DR = R + R² forces the coefficient of R at 2m to equal that at m.
The given diagonal equations already specify the odd coefficients. Hence
every positive coefficient of R is one. Multiplication by 1-X now gives
the adjacent-coefficient rule. At even indices first cancel n over the
integers, then use the same Euler operator to read off the halving rule.
-/

namespace Hanna375449
open OMA.S_oeis_a375449 PowerSeries Finset

private abbrev F := ZMod 2
private abbrev S := PowerSeries F
private noncomputable def D (A : S) : S := mk fun n => (n : F) * coeff n A
private noncomputable def reduce := PowerSeries.map (Int.castRingHom F)

private theorem twice (A : S) : D (D A) = D A := by
  ext n
  simp only [D, coeff_mk, ← mul_assoc]
  rw [show (n:F) * n = n from (by decide : ∀ z : F, z*z = z) n]

private theorem product (A B : S) : D (A*B) = D A * B + A * D B := by
  ext n
  simp only [D, coeff_mk, map_add, coeff_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp]
  push_cast
  ring

private theorem one_sub (A : S) : D (1-A) = -D A := by
  ext n
  simp only [D, coeff_mk, map_sub, map_neg, coeff_one]
  split
  · subst n
    simp
  · ring

private theorem square (A : S) (m : ℕ) : coeff (2*m) (A*A) = coeff m A := by
  let s := antidiagonal (2*m)
  let f := fun p : ℕ × ℕ => coeff p.1 A * coeff p.2 A
  have main : (m,m) ∈ s := mem_antidiagonal.mpr (by simp [two_mul])
  have rest : ∑ p ∈ s.erase (m,m), f p = 0 := by
    refine sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p _
      dsimp [f]
      rw [mul_comm]
      exact (by decide : ∀ z : F, z+z=0) _
    · rintro ⟨u,v⟩ hp _ he
      simp only [s, mem_erase, mem_antidiagonal, Prod.mk.injEq, Ne, Prod.swap_prod_mk] at hp he
      omega
    · rintro ⟨u,v⟩ hp
      simp only [s, mem_erase, mem_antidiagonal, Prod.mk.injEq, Ne, Prod.swap_prod_mk] at hp ⊢
      omega
    · intros; rfl
  rw [coeff_mul, ← add_sum_erase s f main, rest, add_zero]
  exact (by decide : ∀ z : F, z*z=z) _

private theorem even_derivative (A : S) (m : ℕ) :
    coeff (2*m) (A*D A) = (m:F) * coeff m A := by
  have h := congrArg (coeff (2*m)) (product A (D A))
  rw [twice, map_add, square] at h
  simp only [D, coeff_mk, Nat.cast_mul, Nat.cast_ofNat, show (2:F) = 0 by decide, zero_mul] at h
  exact (by decide : ∀ x y : F, 0=x+y → y=x) _ _ h

/-- Cancel n over the integers before reducing the diagonal relation.
This preserves information at the even indices. -/
private theorem diagonal {A : PowerSeries ℤ} (h : IsA375449 A) (n : ℕ) (hn : 0 < n) :
    let B := reduce A
    ∃ Q : S, Q * (1 - C (n:F)*B) = D B ∧ coeff n Q = (n:F)^(n+1) ∧
      coeff n B + coeff n (B*Q) = (n:F)^n := by
  obtain ⟨Q, eq, diag⟩ := h.2 n hn
  have d : Q - C (n:ℤ) * (A*Q) = xDeriv A := by rw [← eq]; ring
  have e := congrArg (coeff n) d
  rw [map_sub, coeff_C_mul, xDeriv, coeff_mk, diag, pow_succ] at e
  have z : coeff n A + coeff n (A*Q) = (n:ℤ)^n := by
    apply mul_left_cancel₀ (show (n:ℤ) ≠ 0 by omega)
    linear_combination -e
  have derivative : reduce (xDeriv A) = D (reduce A) := by
    ext i
    simp [reduce, D, xDeriv]
  refine ⟨reduce Q, ?_, ?_, ?_⟩
  · rw [← derivative, ← eq]
    simp [reduce]
  · simp [reduce, diag]
  · rw [← map_mul]
    simpa only [reduce, coeff_map, map_add, map_pow, map_natCast] using congrArg (Int.castRingHom F) z

private theorem even {A : PowerSeries ℤ} (h : IsA375449 A) (m : ℕ) (hm : 0 < m) :
    coeff (2*m) (reduce A) = (m:F) * coeff m (reduce A) := by
  obtain ⟨Q, rel, _, sum⟩ := diagonal h (2*m) (by omega)
  have two : (2:F) = 0 := by decide
  simp only [Nat.cast_mul, Nat.cast_ofNat, two, zero_mul, map_zero, sub_zero, mul_one] at rel sum
  rw [rel, even_derivative, zero_pow (by omega : 2*m ≠ 0)] at sum
  exact (by decide : ∀ x y : F, x+y=0 → x=y) _ _ sum

private theorem quotient {A : PowerSeries ℤ} (h : IsA375449 A) :
    let B := reduce A
    ∃ R : S, R * (1-B) = D B ∧ coeff 0 R = 0 ∧ ∀ n : ℕ, 0 < n → coeff n R = 1 := by
  let B := reduce A
  have h₀ : coeff 0 B = 0 := by simp [B, reduce, h.1]
  have unit : (1:S)-B ≠ 0 := by
    intro e
    have hh := congrArg (coeff 0) e
    rw [map_sub, coeff_one, if_pos rfl, h₀, sub_zero, map_zero] at hh
    exact one_ne_zero hh
  obtain ⟨R, eq, _, _⟩ := diagonal h 1 (by decide)
  change R * (1 - C ((1:ℕ):F)*B) = D B at eq
  simp only [Nat.cast_one, map_one, one_mul] at eq
  have logderiv : D R = R + R*R := by
    apply mul_right_cancel₀ unit
    have d := congrArg D eq
    rw [product, twice, one_sub, ← eq] at d
    linear_combination d
  refine ⟨R, eq, ?_, ?_⟩
  · have hh := congrArg (coeff 0) eq
    simpa [coeff_mul, coeff_one, h₀, D] using hh
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have two : (2:F) = 0 := by decide
    obtain ⟨j, rfl | rfl⟩ : ∃ j : ℕ, n = 2*j ∨ n = 2*j+1 := ⟨n/2, by omega⟩
    · have t := congrArg (coeff (2*j)) logderiv
      rw [map_add, square, ih j (by omega) (by omega)] at t
      simp only [D, coeff_mk, Nat.cast_mul, Nat.cast_ofNat, two, zero_mul] at t
      exact (by decide : ∀ z : F, 0=z+1 → z=1) _ t
    · obtain ⟨Q, q, val, _⟩ := diagonal h (2*j+1) (by omega)
      have odd : ((2*j+1:ℕ):F) = 1 := by simp [two]
      rw [odd, map_one, one_mul] at q
      rw [odd, one_pow] at val
      rwa [show R = Q from mul_right_cancel₀ unit (eq.trans q.symm)]

private theorem adjacent {A : PowerSeries ℤ} (h : IsA375449 A) :
    let B := reduce A
    coeff 1 B = 1 ∧ ∀ m : ℕ, 0 < m → coeff (2*m+1) B = coeff (2*m) B := by
  let B := reduce A
  have h₀ : coeff 0 B = 0 := by simp [B, reduce, h.1]
  obtain ⟨R, eq, r₀, r⟩ := quotient h
  have step (P : S) (i : ℕ) : coeff (i+1) (P*X) = coeff i P := by
    simpa only [pow_one] using coeff_mul_X_pow P 1 i
  have geom : R*(1-X) = X := by
    rw [mul_sub, mul_one]
    ext n
    cases n with
    | zero =>
      rw [map_sub, r₀, coeff_X]
      simp
    | succ n =>
      rw [map_sub, step, r (n+1) (by omega), coeff_X]
      cases n with
      | zero => simp only [r₀]; simp
      | succ n => rw [r (n+1) (by omega), sub_self, if_neg (by omega)]
  have series : D B - D B * X = (1-B)*X := by
    calc
      _ = R*(1-B)*(1-X) := by rw [eq]; ring
      _ = _ := by rw [mul_right_comm, geom, mul_comm]
  have recur (m : ℕ) : coeff (2*m+1) B =
      (if 2*m = 0 then 1 else 0) - coeff (2*m) B := by
    have c := congrArg (coeff (2*m+1)) series
    rw [map_sub, step, step, map_sub, coeff_one] at c
    simpa only [D, coeff_mk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, show (2:F)=0 by decide, zero_mul, zero_add, one_mul, sub_zero] using c
  constructor
  · simpa only [Nat.mul_zero, Nat.zero_add, if_true, h₀, sub_zero] using recur 0
  · intro m hm
    change coeff (2*m+1) B = coeff (2*m) B
    rw [recur, if_neg (by omega), zero_sub, CharTwo.neg_eq]

private theorem support {A : PowerSeries ℤ} (h : IsA375449 A) (n : ℕ) (hn : 0 < n) :
    coeff n (reduce A) ≠ 0 ↔ ∃ k : ℕ, n+1=2^k ∨ n+2=2^k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n = 1
    · subst n
      rw [(adjacent h).1]
      exact iff_of_true one_ne_zero ⟨1, Or.inl rfl⟩
    have step : coeff n (reduce A) = ((n/2:ℕ):F)*coeff (n/2) (reduce A) := by
      rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with r | r
      · exact (congrArg (fun i => coeff i (reduce A)) r).trans (even h _ (by omega))
      · exact (congrArg (fun i => coeff i (reduce A)) r).trans
          (((adjacent h).2 _ (by omega)).trans (even h _ (by omega)))
    rw [step, mul_ne_zero_iff, ih (n/2) (by omega) (by omega), Ne, ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨ho, k, hk⟩
      refine ⟨k+1, ?_⟩
      rw [pow_succ]
      cases k with
      | zero => simp only [pow_zero] at hk; omega
      | succ k => rw [pow_succ] at hk; omega
    · rintro ⟨k, hk⟩
      cases k with
      | zero => simp only [pow_zero] at hk; omega
      | succ k =>
        rw [pow_succ] at hk
        refine ⟨?_, k, by omega⟩
        cases k with
        | zero => simp only [pow_zero] at hk; omega
        | succ k => rw [pow_succ] at hk; omega

private theorem solve {A : PowerSeries ℤ} (h : IsA375449 A) (n : ℕ) (hn : 1 < n) :
    Odd (coeff n A) ↔ ∃ k : ℕ, 1 < k ∧ (n = 2^k-2 ∨ n = 2^k-1) := by
  have odd : coeff n (reduce A) ≠ 0 ↔ ¬(2:ℤ) ∣ coeff n A := by
    rw [reduce, coeff_map]
    exact not_congr (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2)
  rw [← Int.not_even_iff_odd, even_iff_two_dvd, ← odd, support h n (by omega)]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_, by omega⟩
    by_contra! le
    have : 2^k ≤ 2 := Nat.pow_le_pow_right (by decide) le
    omega
  · rintro ⟨k, _, hk⟩
    exact ⟨k, by omega⟩

end Hanna375449

theorem OMA.solution : type_of% @OMA.S_oeis_a375449.main := by
  intro A h n hn
  exact Hanna375449.solve h n hn
