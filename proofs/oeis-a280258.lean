import OMAStatements.S_oeis_a280258
import Mathlib

-- Credit: @caa1982 (original proof, #23334)
-- Credit: @marbin2050 (earlier shortening, #155707)
-- Credit: @StarrySky123123 (one parity lemma for both products)
-- Source: https://oeis.org/A280258
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a4c364847d58efba1950832941f54f5e7e4960b/proofs/oeis-a280258.lean

/- The same odd-product criterion handles both the product of totatives
and the prime-exponent formula for the number of divisors. -/
open OMA.S_oeis_a280258 Finset

namespace Totative

private lemma allOdd (s : Finset ℕ) (f : ℕ → ℕ) :
    Odd (∏ d ∈ s, f d) ↔ ∀ d ∈ s, Odd (f d) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [prod_insert ha,Nat.odd_mul,ih]

private lemma parity (d : ℕ) (hd : 0 < d) : Odd (pxi d) ↔ d=1 ∨ 2 ∣ d := by
  rw [pxi,allOdd]
  simp only [mem_filter,mem_Icc]
  constructor
  · intro h
    by_contra bad
    have q : Odd d := by rw [Nat.odd_iff];omega
    exact (by decide : ¬ Odd 2) (h 2 ⟨⟨by decide,by omega⟩,Nat.coprime_two_left.mpr q⟩)
  · rintro (rfl|e) k ⟨⟨lo,hi⟩,cop⟩
    · rw [Nat.odd_iff];omega
    · rw [Nat.odd_iff]
      by_contra bad
      have : 2 ∣ k.gcd d := Nat.dvd_gcd (by omega) e
      rw [cop] at this
      contradiction

private theorem tau (n : ℕ) (hn : 0 < n) :
    Odd n.divisors.card ↔ ∃ k : ℕ, n=k^2 := by
  rw [Nat.card_divisors hn.ne',allOdd]
  constructor
  · intro h
    refine ⟨∏ p ∈ n.primeFactors,p^(n.factorization p/2),?_⟩
    rw [←Finset.prod_pow]
    refine (Nat.prod_primeFactors_pow_factorization hn.ne').trans (prod_congr rfl ?_)
    intro p hp
    rw [←pow_mul]
    have := Nat.odd_iff.mp (h p hp)
    congr 1
    omega
  · rintro ⟨k,rfl⟩ p _
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact ⟨_,rfl⟩

private theorem count (n : ℕ) (hn : 0 < n) :
    a n % 2 = ((n.divisors.filter (2 ∣ ·)).card + 1) % 2 := by
  let q := fun d : ℕ => d=1 ∨ 2 ∣ d
  have add : n.divisors.filter q = insert 1 (n.divisors.filter (2 ∣ ·)) := by
    ext d
    by_cases h : d=1 <;> simp [q,h,Nat.mem_divisors,hn.ne']
  have size := congrArg Finset.card add
  rw [card_insert_of_notMem (by simp)] at size
  rw [a,sum_nat_mod,←size,card_filter]
  congr 1
  refine sum_congr rfl ?_
  intro d hd
  have u : pxi d % 2 = 1 ↔ q d := Nat.odd_iff.symm.trans (parity d (Nat.pos_of_mem_divisors hd))
  split <;> omega

theorem even_iff (n : ℕ) (hn : 0 < n) : Even (a n) ↔ ∃ k, n=2*k^2 := by
  rw [Nat.even_iff,count n hn]
  by_cases e : 2 ∣ n
  · obtain ⟨m,rfl⟩ := e
    have hm : 0 < m := by omega
    have eq : (2*m).divisors.filter (2 ∣ ·) = m.divisors.image (2 * ·) := by
      ext d
      simp only [mem_image,mem_filter,Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd,_⟩,a,rfl⟩
        exact ⟨a,⟨(Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd,hm.ne'⟩,rfl⟩
      · rintro ⟨a,⟨hd,_⟩,rfl⟩
        exact ⟨⟨Nat.mul_dvd_mul_left 2 hd,hn.ne'⟩,dvd_mul_right _ _⟩
    rw [eq,card_image_of_injective _ (fun x y h => by omega)]
    simp only [Nat.mul_right_inj (by decide : 2 ≠ 0), ←tau m hm, Nat.odd_iff]
    omega
  · have eq : n.divisors.filter (2 ∣ ·) = ∅ :=
      eq_empty_of_forall_notMem fun d hd =>
        e (dvd_trans (mem_filter.mp hd).2 (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1))
    rw [eq,card_empty]
    exact iff_of_false (by decide) (fun ⟨x,h⟩ => e ⟨_,h⟩)
end Totative

theorem OMA.solution : type_of% @OMA.S_oeis_a280258.main := by
  intro n hn
  rw [← Totative.even_iff n hn]
  exact ⟨Nat.not_even_iff_odd.mp,id⟩
