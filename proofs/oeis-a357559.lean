import OMAStatements.S_oeis_a357559

-- Problem: A357559: a(n) = Sum_{k = 0..n} (-1)^(n+k)*k^3*binomial(n,k)*binomial(n+k,k)^2.
-- Upstream: formal-conjectures statements/oeis-a357559.lean:0 (declaration OMA.S_oeis_a357559.main)
-- Credit: @mjsechrest2
-- Credit: @StarrySky123123 (shorter proof by a discrete product rule and one polynomial identity)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/421a3282ae64f81b2167fd2b0d65e258b3d20043/proofs/oeis-a357559.lean (via LTS Wiki)

/-!
# Divisibility of Peter Bala's cubic moment

Source: https://oeis.org/A357559, FORMULA.
The all-index bound and positive sum are also proved by Wentao Li at
https://github.com/VictorLiwentao/fc-palomar-proofs/blob/91184b57cd62e2c45671e19c855e112127da2991/FCPalomar/OeisA357559/Solution.lean
See also Quinn Savitt, https://zenodo.org/records/25311094.

Removing the cubic weight leaves a forward difference of the square
of a binomial coefficient. Apply the discrete Leibniz rule to obtain
a nonnegative sum. For N = m+1, the following identity handles the
two consecutive factors in each summand together.

  (2*N+7)*N*(N+1) + (1-2*N)*(N+2)*(N+3) = 6.

Thus N^2*(N+1)^3 divides 6*a(N) for every N, and the even-index
specialization gains a factor of two over the stated divisibility.
-/

open OMA.S_oeis_a357559 Finset
open scoped fwdDiff

namespace Bala357559

/-- The forward product rule, iterated via Pascal's identity. -/
private theorem leibniz (f g : ℕ → ℤ) (m x : ℕ) :
    Δ_[1] ^[m] (fun k => f k * g k) x =
      ∑ i ∈ range (m+1), (m.choose i : ℤ) *
        (Δ_[1] ^[i] f x * Δ_[1] ^[m-i] g (x+i)) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih, ← sum_sub_distrib,
      sum_choose_succ_mul (fun i j => Δ_[1] ^[i] f x * Δ_[1] ^[j] g (x+i)) m,
      ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have le := mem_range_succ_iff.mp hi
    rw [show m+1-i=m-i+1 by omega, Function.iterate_succ_apply', Function.iterate_succ_apply',
      show x+1+i=x+i+1 by omega, ← Nat.add_assoc x i 1]
    simp only [fwdDiff]
    ring

private theorem diff_square (m : ℕ) :
    Δ_[1] ^[m] (fun x : ℕ => (x.choose (m+2) : ℤ) * (x.choose (m+2) : ℤ)) (m+2) =
      ∑ i ∈ range (m+1), (m.choose i : ℤ) *
        ((m+2).choose i * ((m+2+i).choose (i+2) : ℤ)) := by
  have lower (i : ℕ) (hi : i ≤ m+2) :
      Δ_[1] ^[i] (fun x : ℕ => (x.choose (m+2) : ℤ)) =
        fun x => (x.choose (m+2-i) : ℤ) := by
    have h := fwdDiff_iter_choose (m+2-i) i
    rwa [Nat.add_sub_of_le hi] at h
  rw [leibniz (fun x : ℕ => (x.choose (m+2) : ℤ)) (fun x => (x.choose (m+2) : ℤ))]
  refine sum_congr rfl fun i hi => ?_
  have le := mem_range_succ_iff.mp hi
  rw [lower i (by omega), lower (m-i) (by omega)]
  dsimp only
  rw [Nat.choose_symm (show i ≤ m+2 by omega), show m+2-(m-i)=i+2 by omega]

/-- The shifted cubic weight leaves a forward difference of a square. -/
theorem positive_form (m : ℕ) :
    a (m+1) = ((m:ℤ)+1) * (m+2)^2 *
      ∑ i ∈ range (m+1), (m.choose i : ℤ) *
        ((m+2).choose i * ((m+2+i).choose (i+2) : ℤ)) := by
  rw [← diff_square, fwdDiff_iter_eq_sum_shift, a, sum_range_succ' _ (m+1)]
  simp only [Nat.zero_pow (by decide : 0 < 3), zero_mul, Nat.cast_zero, mul_zero, add_zero]
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have le := mem_range_succ_iff.mp hi
  have shift : (m+1+(i+1)).choose (i+1) * (i+1) = (m+2) * (m+2+i).choose (m+2) := by
    rw [Nat.choose_succ_right_eq, show m+1+(i+1) = m+2+i by omega, Nat.add_sub_cancel,
      ← Nat.choose_symm_add, Nat.mul_comm]
  have product : (i+1)^3 * (m+1).choose (i+1) * (m+1+(i+1)).choose (i+1)^2 =
      (m+1) * (m+2)^2 * (m.choose i * (m+2+i).choose (m+2)^2) := by
    calc
      _ = ((m+1).choose (i+1) * (i+1)) * ((m+1+(i+1)).choose (i+1) * (i+1))^2 := by ring
      _ = _ := by rw [← Nat.add_one_mul_choose_eq, shift]; ring
  have sign : (-1:ℤ)^(m+1+(i+1)) = (-1:ℤ)^(m-i) := by
    rw [show m+1+(i+1)=m-i+2*(i+1) by omega, pow_add, pow_mul]
    simp
  rw [product, sign]
  simp only [nsmul_eq_mul, Nat.cast_id, mul_one, zsmul_eq_mul]
  push_cast
  ring

private theorem upTwo (m i : ℕ) :
    ((i:ℤ)+1)*(i+2)*((m+2).choose (i+2) : ℤ) =
      ((m:ℤ)+1)*(m+2)*(m.choose i : ℤ) := by
  norm_cast
  rw [mul_comm _ ((m+2).choose (i+2)), mul_comm (i+1), ← mul_assoc,
    ← Nat.add_one_mul_choose_eq (m+1) (i+1), mul_assoc, ← Nat.add_one_mul_choose_eq]
  ring

private theorem downTwo (m i : ℕ) :
    ((i:ℤ)+1)*(i+2)*((m+2+i).choose (i+2) : ℤ) =
      ((m:ℤ)+1)*(m+2)*((m+2+i).choose i : ℤ) := by
  norm_cast
  rw [mul_comm _ ((m+2+i).choose (i+2)), mul_comm (i+1), ← mul_assoc,
    Nat.choose_succ_right_eq _ (i+1), mul_right_comm, Nat.choose_succ_right_eq,
    show m+2+i-(i+1)=m+1 by omega, Nat.add_sub_cancel]
  ring

private theorem term_dvd (m i : ℕ) :
    ((m:ℤ)+1)*(m+2) ∣
      6 * ((m.choose i : ℤ) * ((m+2).choose i * ((m+2+i).choose (i+2) : ℤ))) := by
  have h : ((i:ℤ)+1)*(i+2) ∣ 6 * (m.choose i : ℤ) * (m+2).choose i := by
    refine ⟨(2*(m:ℤ)+9) * (m+2).choose i * (m+2).choose (i+2) -
      (2*m+1) * m.choose i * (m+4).choose (i+2), ?_⟩
    have h' := upTwo (m+2) i
    push_cast at h'
    linear_combination
      -(2*(m:ℤ)+9) * ((m+2).choose i : ℤ) * upTwo m i +
      (2*(m:ℤ)+1) * (m.choose i : ℤ) * h'
  obtain ⟨w, hw⟩ := h
  refine ⟨w * (m+2+i).choose i, ?_⟩
  linear_combination ((m+2+i).choose (i+2) : ℤ) * hw + w * downTwo m i

theorem cubic_dvd (n : ℕ) : (n:ℤ)^2 * (n+1)^3 ∣ 6 * a n := by
  cases n with
  | zero => simp [a]
  | succ m =>
    have h : ((m:ℤ)+1)*(m+2) ∣
        6 * ∑ i ∈ range (m+1), (m.choose i : ℤ) *
          ((m+2).choose i * ((m+2+i).choose (i+2) : ℤ)) := by
      rw [mul_sum]
      exact dvd_sum fun i _ => term_dvd m i
    obtain ⟨z, hz⟩ := h
    rw [positive_form]
    refine ⟨z, ?_⟩
    push_cast
    linear_combination ((m:ℤ)+1)*(m+2)^2 * hz

theorem even_dvd (n : ℕ) :
    2 * (n:ℤ)^2 * (2*n+1)^3 ∣ 3 * a (2*n) := by
  obtain ⟨z, hz⟩ := cubic_dvd (2*n)
  push_cast at hz
  refine ⟨z, ?_⟩
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination hz

end Bala357559

theorem OMA.solution : type_of% @OMA.S_oeis_a357559.main := by
  intro n _
  obtain ⟨z, hz⟩ := Bala357559.even_dvd n
  exact ⟨2*z, by rw [hz]; ring⟩
