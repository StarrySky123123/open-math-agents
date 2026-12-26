import OMAStatements.S_oeis_a385590
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
-- Credit: @CubeJerry (original project proof)
-- Credit: @Jakeybakeypants (previous shortening)
-- Credit: @StarrySky123123 (direct block shift and Pascal cancellation)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b8992b4e6641549b2c84ff4d9818dd2e25be2d7/proofs/oeis-a385590.lean (via LTS Wiki)
-- Werner Schulte's Fibonacci triangle, https://oeis.org/A385590


namespace OMA.S_oeis_a385590
open Finset

/-- The block origins telescope by the Fibonacci recurrence. -/
lemma start_step (t : ℕ) : start (t+1) = start t + Nat.fib (t+1)*Nat.fib (t+2) := by
  unfold start
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.fib_add_two (n := t+1), show (t+2)%2 = t%2 by omega]
    nlinarith only [ih]

lemma step (t r j : ℕ) : entry t r (width t r+j) = entry (t+1) j r := by
  unfold entry width
  rw [start_step]
  change _ = _ + Nat.fib (t+2)*r
  rw [Nat.fib_add_two (n := t)]
  ring

lemma canonical (a b u v : ℕ) (hb : 0 < b) : ∃ r j, r < b ∧ a * u + b * v = a * r + b * j :=
  ⟨u % b, v + a * (u / b), Nat.mod_lt _ hb, by nlinarith only [congrArg (a * ·) (Nat.mod_add_div u b)]⟩

lemma canonical_unique {a b r s j k : ℕ} (hc : a.Coprime b) (hr : r < b) (hs : s < b)
    (h : a * r + b * j = a * s + b * k) : r = s ∧ j = k := by
  have hm : a * r ≡ a * s [MOD b] := by simpa [Nat.ModEq, Nat.add_mod] using congrArg (· % b) h
  have hrs : r = s := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] using hm.cancel_left_of_coprime hc.symm
  subst s; exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < b) (Nat.add_left_cancel h)⟩

def Tail (t v : ℕ) : Prop := ∃ u w, v = start t + Nat.fib t * u + Nat.fib (t + 1) * w

lemma tail_next (t v : ℕ) :
    Tail (t+1) v ↔ ∃ r j, r < Nat.fib (t+1) ∧ v = entry t r (width t r + j) := by
  simp_rw [step]
  constructor
  · rintro ⟨u,w,e⟩
    obtain ⟨r,j,hr,h⟩ := canonical (Nat.fib (t+2)) (Nat.fib (t+1)) w u
      (Nat.fib_pos.mpr (by omega))
    refine ⟨r,j,hr,?_⟩
    unfold entry
    rw [show t+1+1=t+2 from rfl] at e ⊢
    omega
  · rintro ⟨r,j,_,e⟩
    exact ⟨j,r,e⟩

lemma tail_anti {i j v : ℕ} (h : i ≤ j) (hj : Tail j v) : Tail i v := by
  induction h with
  | refl => exact hj
  | step _ ih => obtain ⟨r, k, _, he⟩ := (tail_next _ _).1 hj; exact ih ⟨r, width _ r + k, he⟩

lemma cell_not_next (x : Cell) : ¬ Tail (x.block + 1) (value x) := by
  intro h; obtain ⟨r, j, hr, he⟩ := (tail_next _ _).1 h; unfold value entry at he
  obtain ⟨hh, hj⟩ := canonical_unique (Nat.fib_coprime_fib_succ x.block) x.row.isLt hr
    (Nat.add_left_cancel (n := start x.block) (by simpa [Nat.add_assoc] using he))
  have := x.column.isLt; rw [← hh] at hj; omega

lemma covers (v : ℕ) (hv : 0 < v) : ∃ x : Cell, value x = v := by
  have h0 : Tail 0 v := ⟨0, v - 1, by simp [start]; omega⟩
  have hend : ¬ Tail (v + 5) v := by
    rintro ⟨u, w, he⟩
    have b := Nat.le_fib_self (n := v + 5 + 1) (by omega)
    have b' : Nat.fib (v + 5 + 1) ≤ (Nat.fib (v + 5 + 1)) ^ 2 := Nat.le_self_pow (by decide) _
    unfold start at he; omega
  suffices ∀ t, ¬ Tail t v → ∃ x : Cell, value x = v from this _ hend
  intro t; induction t with
  | zero => exact fun h => (h h0).elim
  | succ t ih =>
    intro hn; by_cases ha : Tail t v
    · obtain ⟨u, w, he⟩ := ha
      obtain ⟨r, j, hr, hj⟩ := canonical (Nat.fib t) (Nat.fib (t + 1)) u w (Nat.fib_pos.mpr (by omega))
      have hentry : v = entry t r j := by unfold entry; rw [he]; omega
      have hb : j < width t r := by
        by_contra! hg; exact hn ((tail_next t v).2 ⟨r, j - width t r, hr, by simpa [Nat.add_sub_of_le hg] using hentry⟩)
      exact ⟨⟨t, ⟨r, hr⟩, ⟨j, hb⟩⟩, hentry.symm⟩
    · exact ih ha

lemma value_injective : Function.Injective value := by
  intro x y he
  have hxy : x.block = y.block := le_antisymm
    (by by_contra! h; exact cell_not_next y (tail_anti h (he ▸ ⟨x.row, x.column, rfl⟩)))
    (by by_contra! h; exact cell_not_next x (tail_anti h (he.symm ▸ ⟨y.row, y.column, rfl⟩)))
  obtain ⟨t, r, j⟩ := x; obtain ⟨u, s, k⟩ := y; change t = u at hxy; subst u
  unfold value entry at he; simp only at he; rw [Nat.add_assoc, Nat.add_assoc] at he
  obtain ⟨hrs, hjk⟩ := canonical_unique (Nat.fib_coprime_fib_succ t) r.isLt s.isLt (Nat.add_left_cancel he)
  cases Fin.ext hrs; cases Fin.ext hjk; rfl

/-- Pascal expansion combines two adjacent entries into their constant
difference, leaving an alternating binomial sum of lower degree. -/
lemma row_identity (t r : ℕ) (hr : r < Nat.fib (t+1)) :
    rowSum t r = if width t r < 3 then (-1:ℤ)^(width t r) else 0 := by
  by_cases h : t < 2
  · obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · have : r = 0 := by simpa using hr
      subst r; decide
    · have : r = 0 := by simpa using hr
      subst r; decide
  have h : 3 ≤ width t r := by
    have h' : 3 ≤ Nat.fib (t+2) := Nat.fib_mono (by omega : 4 ≤ t+2)
    exact h'.trans (Nat.le_add_right _ _)
  obtain ⟨m,hm,e⟩ : ∃ m, m ≠ 0 ∧ width t r = m+2 := ⟨width t r-2, by omega⟩
  unfold rowSum
  rw [if_neg (by omega), e, show m+2-1=m+1 by omega]
  let f := fun j : ℕ => (-1:ℤ)^(j+1) * entry t r j
  calc
    _ = ∑ j ∈ range (m+2), ((m+1).choose j : ℤ)*f j :=
      sum_congr rfl fun j _ => by dsimp [f]; ring
    _ = ∑ j ∈ range (m+1), (-1:ℤ)^j * (m.choose j : ℤ) * Nat.fib (t+1) := by
      rw [sum_choose_succ_mul (fun j _ => f j), ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      dsimp [f,entry]
      rw [pow_succ _ (j+1), pow_succ]
      ring
    _ = 0 := by rw [← sum_mul, Int.alternating_sum_range_choose_of_ne hm, zero_mul]

end OMA.S_oeis_a385590

open OMA.S_oeis_a385590 in
theorem OMA.solution : type_of% @OMA.S_oeis_a385590.main :=
  ⟨⟨fun x => by have := Nat.fib_pos.mpr (by omega : 0 < x.block + 1); unfold value entry start; positivity,
    fun v hv => let ⟨x, hx⟩ := covers v hv; ⟨x, hx, fun _ hy => value_injective (hy.trans hx.symm)⟩⟩,
   row_identity⟩
