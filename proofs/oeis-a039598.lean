import OMAStatements.S_oeis_a039598
import Mathlib

-- Problem: oeis-a039598 (Schulte's harmonic identity for the Catalan triangle)
-- Credit: @Aijy0264561
-- Credit: @StarrySky123123 (right-half recurrence)
-- Source: https://oeis.org/A039598
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/38438

namespace Ballot
open Finset OMA.S_oeis_a039598

private def A (n k : ℕ) : ℚ := (2*n+1).choose (n+1+k)
private def B (n k : ℕ) : ℚ := (2*n).choose (n+k+1)

/-- Keep the right half of Pascal's triangle, including the zero at its end. -/
private theorem adjacent {n k : ℕ} (h : k ≤ n) :
    B (n+1) k = A n k + A n (k+1) ∧
    A n (k+1)*(n+k+2) = A n k*(n-k) ∧
    B n k*(2*n+1) = A n k*(n-k) := by
  unfold A B
  have a := Nat.choose_succ_right_eq (2*n+1) (n+1+k)
  have b := Nat.choose_mul_succ_eq (2*n) (n+k+1)
  rw [show n+k+1=n+1+k by omega] at b ⊢
  rw [show 2*n+1-(n+1+k)=n-k by omega] at a b
  rw [show 2*(n+1)=2*n+1+1 by omega,
    show n+1+(k+1)=n+1+k+1 by omega,Nat.choose_succ_succ']
  have q : ((n-k:ℕ):ℚ)=n-k := Nat.cast_sub h
  rw [←q,show (n:ℚ)+k+2=(↑(n+1+k+1:ℕ):ℚ) by push_cast;ring]
  exact ⟨by norm_cast,by exact_mod_cast a,by exact_mod_cast b⟩

private theorem row {n k : ℕ} (h : k ≤ n) :
    catalanTriangle n k = A n k-A n (k+1) ∧
    B (n+1) k * (k+1) = (n+1)*catalanTriangle n k := by
  obtain ⟨x,y,_⟩ := adjacent h
  have u : catalanTriangle n k = A n k-A n (k+1) := by
    rw [catalanTriangle, if_pos h, Nat.choose_symm_of_eq_add (show 2*n+1=(n-k)+(n+1+k) by omega)]
    change A n k * _ / _ = _
    rw [div_eq_iff (by positivity)]
    linear_combination y
  rw [u,x]
  exact ⟨rfl, by linear_combination y⟩

private def G (n : ℕ) := ∑ k ∈ range n,B n k/(k+1)

private theorem row_step (n : ℕ) :
    (n+1 : ℚ)*G (n+1) = 2*(2*n+1)*G n + A n 0 := by
  have z : B n n = 0 := by simp [B,Nat.choose_eq_zero_of_lt (show 2*n < n+n+1 by omega)]
  have e : A n (n+1)=0 := by simp [A,Nat.choose_eq_zero_of_lt (show 2*n+1 < n+1+(n+1) by omega)]
  have eq : G n = ∑ k ∈ range (n+1),B n k/(k+1) := by simp [G,sum_range_succ,z]
  have h : A n 0 = ∑ k ∈ range (n+1),(A n k - A n (k+1)) := by rw [sum_range_sub',e,sub_zero]
  rw [eq,h, G, mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  obtain ⟨v,a,b⟩ := adjacent (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [v]
  field_simp
  linear_combination a - 2*b

private theorem central (n : ℕ) :
    ((n+1 : ℕ).centralBinom : ℚ) = 2*A n 0 := by
  rw [Nat.centralBinom_eq_two_mul_choose, show 2*(n+1)=(2*n+1)+1 by omega,
      Nat.choose_succ_succ',Nat.choose_symm_of_eq_add (show 2*n+1=n+(n+1) by omega)]
  simp [A,two_mul]

private theorem ratio (n : ℕ) :
    (n+1 : ℚ)*((n+1:ℕ).centralBinom:ℚ) = 2*(2*n+1)*(n.centralBinom:ℚ) := by
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

private theorem evalG (n : ℕ) : 2*G n = harmonic n * (n.centralBinom:ℚ) := by
  induction n with
  | zero => simp [G]
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    field_simp
    linear_combination 2*row_step n + 2*(2*(n:ℚ)+1)*ih - harmonic n * ratio n - central n

theorem identity (n : ℕ) :
    (∑ k ∈ range (n+1), catalanTriangle n k / ((k:ℚ)+1)^2) =
      harmonic (n+1)*(catalan n:ℚ)*(2*n+1)/(n+1) := by
  have t : ((n:ℚ)+1)*∑ k ∈ range (n+1), catalanTriangle n k / ((k:ℚ)+1)^2 = G (n+1) := by
    rw [G,mul_sum]
    apply sum_congr rfl
    intro k h
    field_simp
    linear_combination -(row (Nat.le_of_lt_succ (mem_range.mp h))).2
  have c : ((n:ℚ)+1)*(catalan n:ℚ) = n.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  rw [eq_div_iff (by positivity), mul_comm,t]
  apply mul_left_cancel₀ (show 2*((n:ℚ)+1) ≠ 0 by positivity)
  linear_combination ((n:ℚ)+1)*evalG (n+1) + harmonic (n+1)*ratio n -
    2*harmonic (n+1)*(2*(n:ℚ)+1)*c

end Ballot

theorem OMA.solution : type_of% @OMA.S_oeis_a039598.main := Ballot.identity
