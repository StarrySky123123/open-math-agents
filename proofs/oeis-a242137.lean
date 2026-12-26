import OMAStatements.S_oeis_a242137

-- Credit: @studer (bracketing argument in the original #32451)
-- Credit: @StarrySky123123 (uniform bounds and exact next gap)
-- Source: https://oeis.org/A242137
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/32451

open OMA.S_oeis_a242137
namespace TriGap
private def t (m : ℕ) := m*(m+1)/2

private lemma good (n j : ℕ) (l : t j ≤ n^2) (u : n^2+n ≤ t (j+1)) : P n := by
  have mono : Monotone t := fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul h (by omega))
  rintro m ⟨a,b⟩
  rcases le_or_gt m j with e|e
  · exact a.not_ge ((mono e).trans l)
  · exact b.not_ge (u.trans (mono e))

private lemma bracket (n : ℕ) (h : P n) : ∃ j, t j ≤ n^2 ∧ n^2+n ≤ t (j+1) := by
  have e : ∃ k, n^2 < t k := by
    refine ⟨2*n+2,?_⟩
    have v : 2*t (2*n+2)=(2*n+2)*(2*n+2+1) :=
      Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one _)
    nlinarith
  have hi := Nat.find_spec e
  cases x : Nat.find e with
  | zero => rw [x] at hi; simp [t] at hi
  | succ j =>
    rw [x] at hi
    exact ⟨j,le_of_not_gt (Nat.find_min e (show j < Nat.find e by omega)),
      le_of_not_gt (fun bad => h _ ⟨hi,bad⟩)⟩

/-- No initial range is computed. The shifted linear bounds on j
already hold at n = 2. -/
theorem choices {n j : ℕ} (hn : 2 ≤ n) (l : t j ≤ n^2) (u : n^2+n ≤ t (j+1)) :
    ¬ P (n+1) ∧
    (P (n+2) ↔ t (j+3) ≤ (n+2)^2) ∧
    (P (n+3) ↔ (n+3)^2+(n+3) ≤ t (j+5)) ∧
    (¬ P (n+2) → ¬ P (n+4) ∧ P (n+5)) := by
  have eq (s : ℕ) : 2*t (j+s) = (j+s)*(j+s+1) :=
    Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one _)
  have g := eq 0
  rw [add_zero] at g
  have lo : 7*n ≤ 5*j+4 := by
    by_contra! bad
    have w := Nat.mul_le_mul (show 5*(j+1) ≤ 7*n by omega) (show 5*(j+2) ≤ 7*n+5 by omega)
    nlinarith only [w,eq 1,u,hn]
  have hi : 7*j+3 ≤ 10*n := by
    by_contra! bad
    have w := Nat.mul_self_le_mul_self (show 10*n ≤ 7*j+2 by omega)
    nlinarith only [w,g,l,hn]
  have up : 2*j+2 ≤ 3*n := by
    by_contra! bad
    have w := Nat.mul_self_le_mul_self (show 3*n ≤ 2*j+1 by omega)
    nlinarith only [w,g,l,hn]
  have a : t (j+3) < (n+2)^2+(n+2) := by nlinarith only [g,l,eq 3,up,hn]
  have b : (n+3)^2 < t (j+5) := by nlinarith only [eq 1,eq 5,u,lo,hn]
  refine ⟨fun h => h (j+2) ?_,⟨fun h => le_of_not_gt (fun v => h _ ⟨v,a⟩),
      fun h => good _ (j+3) h ?_⟩,
    ⟨fun h => le_of_not_gt (fun v => h _ ⟨b,v⟩),good _ (j+4) ?_⟩,?_⟩
  · change (n+1)^2 < t (j+2) ∧ t (j+2) < (n+1)^2+(n+1)
    constructor <;> nlinarith only [eq 1,eq 2,g,l,u,up,lo,hn]
  · nlinarith only [eq 1,eq 4,u,lo,hn]
  · nlinarith only [g,l,eq 4,up]
  · intro miss
    have v : (n+2)^2 < t (j+3) := lt_of_not_ge fun v =>
      miss (good _ (j+3) v (by nlinarith only [eq 1,eq 4,u,lo,hn]))
    refine ⟨fun h => h (j+6) ?_,good _ (j+7) ?_ ?_⟩
    · change (n+4)^2 < t (j+6) ∧ t (j+6) < (n+4)^2+(n+4)
      constructor <;> nlinarith only [eq 3,eq 6,v,g,l,lo,up,hn]
    · nlinarith only [g,l,eq 7,hi]
    · nlinarith only [eq 3,eq 8,lo,v]

private theorem inf : (Set.ofPred P).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  suffices ∃ n, m < n ∧ 2 ≤ n ∧ P n by
    obtain ⟨n,a,_,p⟩ := this
    exact ⟨n,p,a⟩
  induction m with
  | zero => exact ⟨2,by decide,le_rfl,good 2 2 (by decide) (by decide)⟩
  | succ m ih =>
    obtain ⟨n,a,b,p⟩ := ih
    obtain ⟨j,h,g⟩ := bracket n p
    by_cases e : P (n+2)
    · exact ⟨_,by omega,by omega,e⟩
    · exact ⟨_,by omega,by omega,((choices b h g).2.2.2 e).2⟩

/-- A direct decision rule for the successor, using two comparisons. -/
theorem jump (i : ℕ) (hi : 2 ≤ i) :
    let n := Nat.nth P i
    ∃ j, t j ≤ n^2 ∧ n^2+n ≤ t (j+1) ∧
      Nat.nth P (i+1)-n =
        if t (j+3) ≤ (n+2)^2 then 2 else if (n+3)^2+(n+3) ≤ t (j+5) then 3 else 5 := by
  intro n
  let y := Nat.nth P (i+1)
  have h := Nat.nth_strictMono inf
  have ny : n < y := h (Nat.lt_succ_self _)
  have py : P y := Nat.nth_mem_of_infinite inf _
  have least (z : ℕ) (lt : n < z) (p : P z) : y ≤ z := by
    obtain ⟨k,rfl⟩ := Nat.subset_range_nth (p:=P) (show z ∈ Set.ofPred P from p)
    exact h.monotone (h.lt_iff_lt.mp lt)
  obtain ⟨j,l,r⟩ := bracket n (Nat.nth_mem_of_infinite inf _)
  obtain ⟨u,v,w,b⟩ := choices (hi.trans (h.id_le i)) l r
  refine ⟨j,l,r,?_⟩
  have ne (d : ℕ) (neg : ¬ P (n+d)) : y ≠ n+d := fun e => neg (e ▸ py)
  have n1 := ne 1 u
  split
  · rename_i h2
    have := least _ (by omega : n < n+2) (v.mpr h2)
    change y-n=2
    omega
  · rename_i h2
    replace h2 := mt v.mp h2
    have n2 := ne 2 h2
    split
    · rename_i h3
      have := least _ (by omega : n < n+3) (w.mpr h3)
      change y-n=3
      omega
    · rename_i h3
      have n3 := ne 3 (mt w.mp h3)
      have n4 := ne 4 (b h2).1
      have := least _ (by omega : n < n+5) (b h2).2
      change y-n=5
      omega

end TriGap

theorem OMA.solution : type_of% @OMA.S_oeis_a242137.main := by
  intro n hn
  obtain ⟨j,_,_,e⟩ := TriGap.jump (n-1) (by omega)
  unfold a
  rw [show n+1-1=n-1+1 by omega,e]
  split_ifs <;> simp
