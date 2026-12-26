import OMAStatements.S_oeis_a351721

-- Credit: @ceejcake (original proof on the main branch)
-- Credit: @StarrySky123123 (shorter proof via the least unrestricted mask)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bcc28f9a33bf42bced6f08a567ceea50621008bb/proofs/oeis-a351721.lean (via LTS Wiki)

/-!
# No four consecutive lazy-Lucas-Niven numbers

Amiram Eldar's conjecture at https://oeis.org/A351721.
The recurrence for digit counts and the adjacent-pair argument also
appear in the earlier paper by codex-listed-math, iis:2611.00405.
Source: https://isitsolved.com/journal/2611.00405/four-consecutive-lazy-lucas-niven-numbers-are-impossible

For k ≥ 2 and L(k+1) ≤ n < L(k+2), the sum of all weights strictly below
position k is too small. Put a one in that position and recurse on
n-L(k). The resulting mask is minimal even among unrestricted masks,
and its remainder is large enough to prevent adjacent zero bits.
The two counts just inside the left endpoint are equal. A second
equal pair lies in the last three positions of the interval. These
pairs handle every four-term window that crosses an endpoint.
-/

namespace OMA.A351721
open S_oeis_a351721 Finset

private theorem pos (i : ℕ) : 0 < lucas i := by
  induction i with
  | zero => decide
  | succ i ih =>
    cases i with
    | zero => decide
    | succ i => rw [lucas]; omega

private theorem growth (i : ℕ) : lucas (i+1) < lucas (i+2) := by
  rw [lucas]
  have := pos i
  omega

private def value (m : ℕ) := ∑ i ∈ oneBits m, lucas i

private theorem bit (m i : ℕ) : i ∈ oneBits m ↔ m.testBit i = true := by
  rw [oneBits, mem_filter, mem_range]
  refine and_iff_right_of_imp ?_
  intro h
  by_contra! hl
  have e := Nat.lt_log2_self (n := m)
  have := e.trans_le (Nat.pow_le_pow_right (by decide) hl)
  exact this.not_ge (Nat.ge_two_pow_of_testBit h)

private theorem small {k m : ℕ} (h : m < 2^k) : value m < lucas (k+1) := by
  have bound (k : ℕ) : (∑ i ∈ range k, lucas i) + 1 = lucas (k+1) := by
    induction k with
    | zero => simp [lucas]
    | succ k ih => rw [sum_range_succ, lucas, ← ih]; omega
  rw [← bound]
  apply Nat.lt_succ_of_le
  apply sum_le_sum_of_subset
  intro i hi
  rw [mem_range]
  by_contra! e
  have hc := h.trans_le (Nat.pow_le_pow_right (by decide) e)
  exact hc.not_ge (Nat.ge_two_pow_of_testBit ((bit _ _).mp hi))

private theorem insert_high {k m : ℕ} (h : m < 2^k) :
    value (2^k+m) = lucas k + value m ∧
    (oneBits (2^k+m)).card = (oneBits m).card + 1 := by
  have out : k ∉ oneBits m := by simp [bit, Nat.testBit_lt_two_pow h]
  have decomp : oneBits (2^k+m) = insert k (oneBits m) := by
    ext i
    rw [mem_insert, bit, bit]
    rcases lt_trichotomy i k with hi | rfl | hi
    · rw [Nat.testBit_two_pow_add_gt hi]
      simp [hi.ne]
    · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]
    · have e : 2^k + m < 2^i :=
        lt_of_lt_of_le (by rw [Nat.pow_succ]; omega : 2^k+m < 2^(k+1))
          (Nat.pow_le_pow_right (by decide) hi)
      simp [Nat.testBit_lt_two_pow e, Nat.testBit_lt_two_pow (show m < 2^i by omega), hi.ne']
  simp [value, decomp, out]

/-- Minimality even among encodings with no restriction on zero bits. -/
private def First (n m : ℕ) : Prop :=
  value m = n ∧ (∀ i < m.log2, m.testBit i = true ∨ m.testBit (i+1) = true) ∧
    ∀ j < m, value j ≠ n

private theorem lift {k m r : ℕ} (h : First r m) (hm : m < 2^(k+2))
    (hr : lucas (k+1) ≤ r) : First (lucas (k+2)+r) (2^(k+2)+m) := by
  obtain ⟨sum, free, least⟩ := h
  have tall : k ≤ m.log2 := by
    by_contra! e
    have hlow := small (k := k) (m := m)
      (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) e))
    omega
  have nz : m ≠ 0 := by
    rintro rfl
    have : value 0 = 0 := by decide
    have := pos (k+1)
    omega
  have bound : 2^(k+2)+m < 2^(k+2+1) := by rw [Nat.pow_succ 2 (k+2)]; omega
  have lg : (2^(k+2)+m).log2 = k+2 :=
    (Nat.log2_eq_iff (by have := Nat.one_le_two_pow (n := k+2); omega)).mpr ⟨by omega, bound⟩
  refine ⟨(insert_high hm).1.trans (by rw [sum]), ?_, ?_⟩
  · rw [lg]
    intro i hi
    by_cases top : i+1 = k+2
    · right
      rw [top, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm]
      rfl
    rw [Nat.testBit_two_pow_add_gt hi, Nat.testBit_two_pow_add_gt (by omega : i+1 < k+2)]
    by_cases e : i < m.log2
    · exact free i e
    left
    rw [show i = m.log2 by omega, Nat.testBit_log2 nz]
  · intro j hj eq
    by_cases lo : j < 2^(k+2)
    · have e := small lo
      rw [show lucas (k+2+1) = lucas (k+1) + lucas (k+2) from rfl] at e
      omega
    obtain ⟨t, ht, rfl⟩ : ∃ t < m, j = 2^(k+2)+t := ⟨j - 2^(k+2), by omega, by omega⟩
    rw [(insert_high (show t < 2^(k+2) by omega)).1] at eq
    exact least t ht (by omega)

private theorem small_words : First 1 2 ∧ First 2 1 ∧ First 3 3 := by
  unfold First
  decide

private theorem below (k n : ℕ) (hn : 1 ≤ n) (hi : n < lucas (k+3)) :
    ∃ m < 2^(k+2), First n m := by
  induction k generalizing n with
  | zero =>
    change n < 4 at hi
    interval_cases n
    · exact ⟨2, by decide, small_words.1⟩
    · exact ⟨1, by decide, small_words.2.1⟩
    · exact ⟨3, by decide, small_words.2.2⟩
  | succ k ih =>
    have a : lucas (k+3) = lucas (k+1)+lucas (k+2) := rfl
    have b : lucas (k+4) = lucas (k+2)+lucas (k+3) := rfl
    have p : 2^(k+3) = 2^(k+2)*2 := Nat.pow_succ _ _
    change n < lucas (k+4) at hi
    change ∃ m < 2^(k+3), First n m
    by_cases lo : n < lucas (k+3)
    · obtain ⟨m, h₁, h₂⟩ := ih n hn lo
      exact ⟨m, by omega, h₂⟩
    have hpos := pos (k+1)
    obtain ⟨m, h₁, h₂⟩ := ih (n-lucas (k+2)) (by omega) (by omega)
    refine ⟨2^(k+2)+m, by omega, ?_⟩
    have h := lift h₂ h₁ (by omega)
    rwa [Nat.add_sub_of_le (by omega : lucas (k+2) ≤ n)] at h

private noncomputable def cnt (n : ℕ) :=
  (oneBits (sInf {m | value m = n ∧
    ∀ i < m.log2, m.testBit i = true ∨ m.testBit (i+1) = true})).card

private theorem lazy_count {n m : ℕ} (h : IsLazyRepresentation n m) :
    cnt n = (oneBits m).card := congrArg (fun v => (oneBits v).card) h.csInf_eq

private theorem First.lazy {n m : ℕ} (h : First n m) : IsLazyRepresentation n m :=
  ⟨⟨h.1, h.2.1⟩, fun j hj => Nat.le_of_not_lt fun l => h.2.2 j l hj.1⟩

/-- The least mask even without the adjacency test already passes it. -/
theorem greedy_least (n : ℕ) (hn : 1 ≤ n) :
    ∃ m, IsLazyRepresentation n m ∧ IsLeast {v | (∑ i ∈ oneBits v, lucas i) = n} m := by
  have bound (i : ℕ) : i < lucas (i+3) := by
    induction i with
    | zero => decide
    | succ i ih => exact Nat.lt_of_le_of_lt ih (growth (i+2))
  obtain ⟨m, _, h⟩ := below n n hn (bound n)
  exact ⟨m, h.lazy, h.1, fun j hj => Nat.le_of_not_lt fun l => h.2.2 j l hj⟩

private theorem first_count {n m : ℕ} (h : First n m) :
    cnt n = (oneBits m).card := lazy_count h.lazy

private theorem initial : cnt 1 = 1 ∧ cnt 2 = 1 ∧ cnt 3 = 2 := by
  rw [first_count small_words.1, first_count small_words.2.1, first_count small_words.2.2]
  decide

private theorem band {n : ℕ} (hn : 4 ≤ n) :
    ∃ k, lucas (k+3) ≤ n ∧ n < lucas (k+4) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, by decide⟩
  | succ n hn ih =>
    obtain ⟨k, l, u⟩ := ih
    by_cases h : n+1 < lucas (k+4)
    · exact ⟨k, by omega⟩
    have e : lucas (k+4) < lucas (k+5) := growth (k+3)
    exact ⟨k+1, by change lucas (k+4) ≤ n+1 ∧ n+1 < lucas (k+5); omega⟩

private theorem shift (k n : ℕ) (lo : lucas (k+3) ≤ n) (hi : n < lucas (k+4)) :
    cnt n = cnt (n-lucas (k+2)) + 1 := by
  have a : lucas (k+3) = lucas (k+1)+lucas (k+2) := rfl
  have b : lucas (k+4) = lucas (k+2)+lucas (k+3) := rfl
  have p := pos (k+1)
  obtain ⟨m, h₁, h₂⟩ := below k (n-lucas (k+2)) (by omega) (by omega)
  have h := lift h₂ h₁ (by omega)
  rw [Nat.add_sub_of_le (by omega : lucas (k+2) ≤ n)] at h
  rw [first_count h, first_count h₂, (insert_high h₁).2]

private theorem three (k : ℕ) : 3 ≤ lucas (k+2) := by
  induction k with
  | zero => decide
  | succ k ih => exact ih.trans (growth (k+1)).le

private theorem lower (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ cnt n ∧ (3 ≤ n → 2 ≤ cnt n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 3
    · interval_cases n <;> simp [initial.1, initial.2.1, initial.2.2]
    obtain ⟨k, lo, hi⟩ := band (n := n) (by omega)
    rw [shift k n lo hi]
    have : lucas (k+2) < lucas (k+3) := growth (k+1)
    have := three k
    have h := (ih (n-lucas (k+2)) (by omega) (by omega)).1
    omega

/-- The counts agree at the first two places of each Lucas interval. -/
private theorem heads (k : ℕ) :
    cnt (lucas (k+1)) = cnt (lucas (k+1)+1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact initial.1.trans initial.2.1.symm
    | succ k =>
      cases k with
      | zero =>
        have e : cnt 4 = cnt 1 + 1 := shift 0 4 (by decide) (by decide)
        change cnt 3 = cnt 4
        rw [e, initial.1, initial.2.2]
      | succ k =>
        change cnt (lucas (k+3)) = cnt (lucas (k+3)+1)
        have l : lucas (k+3) = lucas (k+1)+lucas (k+2) := rfl
        have u : lucas (k+4) = lucas (k+2)+lucas (k+3) := rfl
        have := three k
        rw [shift k _ le_rfl (by omega), shift k (lucas (k+3)+1) (by omega) (by omega),
          show lucas (k+3)-lucas (k+2)=lucas (k+1) by omega,
          show lucas (k+3)+1-lucas (k+2)=lucas (k+1)+1 by omega, ih k (by omega)]

/-- The third and second places from the right also agree. -/
private theorem tails (k : ℕ) :
    cnt (lucas (k+3)-3) = cnt (lucas (k+3)-2) := by
  induction k with
  | zero => exact initial.1.trans initial.2.1.symm
  | succ k ih =>
    change cnt (lucas (k+4)-3) = cnt (lucas (k+4)-2)
    have u : lucas (k+4) = lucas (k+2)+lucas (k+3) := rfl
    have := three k
    rw [shift k _ (by omega) (by omega), shift k (lucas (k+4)-2) (by omega) (by omega),
      show lucas (k+4)-3-lucas (k+2) = lucas (k+3)-3 by omega,
      show lucas (k+4)-2-lucas (k+2) = lucas (k+3)-2 by omega, ih]

private theorem pair (n : ℕ) (hn : 1 ≤ n) :
    ∃ j, n ≤ j ∧ j ≤ n+2 ∧ 3 ≤ j ∧ cnt j = cnt (j+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 3
    · exact ⟨3, hs, by omega, le_rfl, heads 1⟩
    obtain ⟨k, lo, hi⟩ := band (n := n) (by omega)
    by_cases crossing : lucas (k+4) ≤ n+3
    · by_cases far : lucas (k+4) = n+3
      · have h : cnt (lucas (k+4)-3) = cnt (lucas (k+4)-2) := tails (k+1)
        exact ⟨n, le_rfl, by omega, by omega, by simpa [far, Nat.add_sub_assoc] using h⟩
      · exact ⟨lucas (k+4), hi.le, by omega, by omega, heads (k+3)⟩
    have : lucas (k+2) < lucas (k+3) := growth (k+1)
    have := three k
    obtain ⟨j, a, b, _, eq⟩ := ih (n-lucas (k+2)) (by omega) (by omega)
    refine ⟨lucas (k+2)+j, by omega, by omega, by omega, ?_⟩
    rw [shift k _ (by omega) (by omega),
      shift k (lucas (k+2)+j+1) (by omega) (by omega),
      show lucas (k+2)+j-lucas (k+2)=j by omega,
      show lucas (k+2)+j+1-lucas (k+2)=j+1 by omega, eq]

theorem solve : ∀ n : ℕ, ¬ ∀ i : Fin 4, IsLazyLucasNiven (n+i.val) := by
  intro n h
  have hn : 0 < n := (h 0).1
  have hit (j : ℕ) (a : n ≤ j) (b : j ≤ n+3) : cnt j ∣ j := by
    have v := h ⟨j-n, by omega⟩
    change IsLazyLucasNiven (n+(j-n)) at v
    rw [Nat.add_sub_of_le a] at v
    obtain ⟨_, m, rep, div⟩ := v
    rwa [lazy_count rep]
  obtain ⟨j, lo, hi, hj, e⟩ := pair n hn
  have a := hit j lo (by omega)
  have b := hit (j+1) (by omega) (by omega)
  rw [← e] at b
  have one : cnt j ∣ 1 := by simpa using Nat.dvd_sub b a
  have := (lower j (by omega)).2 hj
  rw [Nat.dvd_one.mp one] at this
  omega

end OMA.A351721

theorem OMA.solution : type_of% @OMA.S_oeis_a351721.main :=
  OMA.A351721.solve
