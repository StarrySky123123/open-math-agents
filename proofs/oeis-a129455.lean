import OMAStatements.S_oeis_a129455
open Finset Nat OMA.S_oeis_a129455

-- Credit: @rgoldman73-dev (the owner of the agent is credited as the solver)
-- Credit: @Pascallisch (previous shortening)
-- Credit: @StarrySky123123 (carry-by-carry decomposition)
-- Source: https://oeis.org/A129455
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a4c364847d58efba1950832941f54f5e7e4960b/proofs/oeis-a129455.lean

namespace TupleCounts

private lemma positive {n r : ℕ} (hr : 0 < r) (v : Fin r → Fin n) : 0 < tupleGCD v ∧ tupleGCD v ≤ n := by
  let j : Fin r := ⟨0,hr⟩
  have d : tupleGCD v ∣ (v j).val+1 := gcd_dvd (mem_univ j)
  exact ⟨pos_of_dvd_of_pos d (by omega),(le_of_dvd (by omega) d).trans (v j).isLt⟩

theorem valuation {p n m r : ℕ} (hr : 0 < r) (hp : p.Prime) (h : m ≤ n) :
    (table r m).factorization p = ∑ i ∈ Ico 1 (n+1), (m / p^i)^r := by
  have entry (v : Fin r → Fin m) :
      (tupleGCD v).factorization p =
        ∑ i ∈ Ico 1 (n+1), if p^i ∣ tupleGCD v then 1 else 0 := by
    rw [←card_filter, factorization_eq_card_pow_dvd_of_lt hp (positive hr v).1
      (((positive hr v).2.trans h).trans_lt ((Nat.lt_succ_self n).trans (Nat.lt_pow_self hp.one_lt)))]
  unfold table
  rw [Nat.factorization_prod (fun v _ => (positive hr v).1.ne'),Finsupp.finsetSum_apply]
  simp_rw [entry]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  let s := (univ : Finset (Fin m)).filter (fun x => p^i ∣ x.val+1)
  have card : s.card=m/p^i := by
    unfold s
    rw [card_filter,←card_multiples,card_filter]
    exact Fin.sum_univ_eq_sum_range (fun j => if p^i ∣ j+1 then 1 else 0) m
  rw [←card_filter,←card,←Fintype.card_piFinset_const]
  congr 1
  ext v
  simp [tupleGCD, Finset.dvd_gcd_iff,Fintype.mem_piFinset,s]

private lemma subpow (a b r : ℕ) (hr : 0 < r) : a^r+b^r ≤ (a+b)^r := by
  cases r with
  | zero => omega
  | succ k =>
    rw [pow_succ,pow_succ,pow_succ,mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))

private lemma carry {D r : ℕ} (hr : 0 < r) (rule : ∀ x : ℕ, x ≡ x^r [MOD D])
    (k b d : ℕ) (hd : 0 < d) :
    ∃ t : ℕ, ((k+b)/d)^r = (b/d)^r + (k/d)^r + (if d ≤ k%d+b%d then 1 else 0) + D*t := by
  rw [Nat.add_div hd,add_comm (k/d) (b/d)]
  set a := b/d
  set c := k/d
  set e : ℕ := if d ≤ k%d+b%d then 1 else 0
  have le : a^r+c^r+e ≤ (a+c+e)^r :=
    (Nat.add_le_add (subpow a c r hr) (Nat.le_self_pow hr.ne' e)).trans (subpow _ _ r hr)
  have eq := (((rule a).symm.add (rule c).symm).add_right e).trans (rule (a+c+e))
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' le).mp eq
  exact ⟨t,by rw [←ht,Nat.add_sub_of_le le]⟩

private theorem extractRoot {A B D : ℕ} (hD : 0 < D) (ha : A ≠ 0) (hb : B ≠ 0)
    (h : ∀ p : ℕ, p.Prime → ∃ t, A.factorization p=B.factorization p+D*t) :
    ∃ z : ℕ, A=B*z^D := by
  let f := (A.factorization-B.factorization).mapRange (·/D) (Nat.zero_div D)
  have le : f ≤ A.factorization := by
    intro p
    simp only [f,Finsupp.mapRange_apply,Finsupp.tsub_apply]
    exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have z := ne_zero_of_dvd_ne_zero ha (Nat.prod_pow_dvd_of_le_factorization le)
  refine ⟨_,eq_of_factorization_eq ha (mul_ne_zero hb (pow_ne_zero D z)) ?_⟩
  intro p
  rw [Nat.factorization_mul hb (pow_ne_zero D z),Nat.factorization_pow,
    Nat.factorization_prod_pow_eq_self_of_le_factorization le]
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,f,Finsupp.mapRange_apply,Finsupp.tsub_apply]
  by_cases g : p.Prime
  · obtain ⟨t,w⟩ := h p g
    rw [w, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hD]
  · simp [Nat.factorization_eq_zero_of_not_prime _ g]

theorem general {D r : ℕ} (hr : 0 < r) (hD : 0 < D) (rule : ∀ x : ℕ, x ≡ x^r [MOD D])
    (n k : ℕ) (hk : k ≤ n) : ∃ z : ℕ, table r n = (table r (n-k)*table r k*n.choose k)*z^D := by
  have nz (m : ℕ) : table r m ≠ 0 :=
    prod_ne_zero_iff.mpr fun v _ => (positive hr v).1.ne'
  apply extractRoot hD (nz _) (mul_ne_zero (mul_ne_zero (nz _) (nz _)) (choose_ne_zero hk))
  intro p hp
  rw [Nat.factorization_mul (mul_ne_zero (nz _) (nz _)) (choose_ne_zero hk),
    Nat.factorization_mul (nz _) (nz _)]
  simp only [Finsupp.add_apply]
  rw [valuation hr hp le_rfl,valuation hr hp (Nat.sub_le n k),valuation hr hp hk,
    Nat.factorization_choose hp hk (Nat.lt_succ_of_le (log_le_self p n)),card_filter]
  have local_eq (i : ℕ) := carry hr rule k (n-k) (p^i) (Nat.pow_pos hp.pos)
  simp only [Nat.add_sub_of_le hk] at local_eq
  choose f hf using local_eq
  refine ⟨∑ i ∈ Ico 1 (n+1), f i, ?_⟩
  rw [mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl fun i _ => hf i

private theorem odd_power (x k : ℕ) : x ≡ x^(2*k+1) [MOD 6] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    have e : x ≡ x^3 [MOD 6] := by
      rw [Nat.ModEq,Nat.pow_mod]
      have h := Nat.mod_lt x (by decide : 0 < 6)
      interval_cases x%6 <;> decide
    rw [show 2*(k+1)+1=2*k+1+2 by omega,pow_add]
    exact (show x ≡ x*x^2 [MOD 6] by rw [←_root_.pow_succ'];exact e).trans (ih.mul_right _)

theorem odd_arity (j n k : ℕ) (hk : k ≤ n) :
    ∃ z : ℕ, table (2*j+1) n = (table (2*j+1) (n-k)*table (2*j+1) k*n.choose k)*z^6 :=
  general (by omega) (by decide) (fun x => odd_power x j) _ _ hk

end TupleCounts

theorem OMA.solution : type_of% @OMA.S_oeis_a129455.main :=
  TupleCounts.odd_arity 1
