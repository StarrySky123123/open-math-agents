import OMAStatements.S_oeis_a209554
import Mathlib

-- Credit: @DanielZagaynov (binary block splitting, PR #76908)
-- Credit: @StarrySky123123 (constructive lifting and general residue criterion)
-- Source: https://oeis.org/A209554
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/76908

open OMA.S_oeis_a209554
namespace GapBits

private def w (x : ℕ) := (Nat.digits 2 x).sum

private lemma digit (x y : ℕ) (h : y < 2) : w (2*x+y) = w x+y := by
  by_cases u : 0 < 2*x+y
  · unfold w
    rw [Nat.digits_def' (by decide) u,show (2*x+y)%2=y by omega,show (2*x+y)/2=x by omega,
      List.sum_cons,add_comm]
  · rw [show x=0 by omega,show y=0 by omega]
    rfl

private lemma info {r x : ℕ} (h : x < 2^r) : w x ≤ r ∧ (w x=0 → x=0) := by
  induction r generalizing x with
  | zero => rw [show x=0 by simpa using h];decide
  | succ r ih =>
    rw [pow_succ] at h
    have := ih (show x/2 < 2^r by omega)
    have e := digit (x/2) (x%2) (by omega)
    rw [show 2*(x/2)+x%2=x by omega] at e
    omega

private theorem block (r a c : ℕ) {b d : ℕ} (hb : b < 2^r) (hd : d < 2^r) :
    hamming (2^r*a+b) (2^r*c+d) = hamming a c + hamming b d := by
  unfold hamming
  have u : 0 < 2^r := by positivity
  have eq := Nat.div_add_mod ((2^r*a+b) ^^^ (2^r*c+d)) (2^r)
  rw [Nat.xor_div_two_pow, Nat.mul_add_div u,Nat.mul_add_div u,Nat.div_eq_of_lt hb,
    Nat.div_eq_of_lt hd,add_zero,add_zero,Nat.xor_mod_two_pow,Nat.mul_add_mod,Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hd] at eq
  rw [←eq,add_comm (2^r*_)]
  have hw := Nat.xor_lt_two_pow hb hd
  rcases Nat.eq_zero_or_pos (a ^^^ c) with e|e
  · simp [e]
  have len : (Nat.digits 2 (b ^^^ d)).length ≤ r := (Nat.digits_length_le_iff (by decide : 1<2) _).mpr hw
  have z := Nat.digits_append_zeroes_append_digits (k:=r-(Nat.digits 2 (b ^^^ d)).length) (n:=b ^^^ d) (by decide : 1<2) e
  rw [Nat.add_sub_of_le len] at z
  rw [←z]
  simp [add_comm]

private lemma same (n) : hamming n n=0 := by simp [hamming]

private lemma bit (x y : ℕ) {b d : ℕ} (hb : b < 2) (hd : d < 2) :
    hamming (2*x+b) (2*y+d) = hamming x y + hamming b d := block 1 _ _ hb hd

private theorem flip (r x d : ℕ) (hx : x < 2^r) (hd : w x + d ≤ r) :
    ∃ y, x ≤ y ∧ y < 2^r ∧ hamming x y=d := by
  induction r generalizing x d with
  | zero =>
    exact ⟨x,le_rfl,hx,by rw [same];omega⟩
  | succ r ih =>
    by_cases hz : d=0
    · exact ⟨x,le_rfl,hx,by rw [same,hz]⟩
    rw [pow_succ] at hx ⊢
    obtain ⟨u,b,hb,rfl⟩ : ∃ u b, b < 2 ∧ x=2*u+b := ⟨x/2,x%2,by omega,by omega⟩
    rw [digit _ _ hb] at hd
    obtain ⟨y,hy,lt,g⟩ := ih u (d+b-1) (by omega) (by omega)
    refine ⟨2*y+1,by omega,by omega,?_⟩
    rw [bit u y hb (show 1 < 2 by decide),g]
    have small : hamming b 1 + b=1 := by interval_cases b <;> decide
    omega

private lemma border (r t : ℕ) :
    hamming (2^r*(2*t+1)-1) (2^r*(2*t+1))=r+1 := by
  induction r with
  | zero =>
    simpa only [pow_zero,one_mul,Nat.add_sub_cancel,add_zero,same,zero_add,
      show hamming 0 1=1 by decide] using bit t t (show 0 < 2 by decide) (show 1 < 2 by decide)
  | succ r ih =>
    have u : 0 < 2^r*(2*t+1) := by positivity
    have h := bit (2^r*(2*t+1)-1) (2^r*(2*t+1)) (show 1 < 2 by decide) (show 0 < 2 by decide)
    rw [ih,show hamming 1 0 = 1 by decide,add_zero] at h
    rw [pow_succ',mul_assoc,show 2*(2^r*(2*t+1))-1 = 2*(2^r*(2*t+1)-1)+1 by omega]
    exact h

/-- A multiple of 2^r and its successor both work when r ≥ 2*k-1.
The construction sets extra zero digits and flips the bottom bit. -/
private theorem works (k r t c : ℕ) (hc : c < 2) (hr : 2*k ≤ r+1)
    (h0 : 1 ≤ r) : S k (2^r*t+c) := by
  intro m lt lo hi
  have large : 1 < 2^r := Nat.one_lt_two_pow (by omega)
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < 2^r ∧ m=2^r*a+b :=
    ⟨_,_,Nat.mod_lt _ (by omega : 0 < 2^r),(Nat.div_add_mod m _).symm⟩
  rw [block r a t hb (by omega : c < 2^r)] at lo hi ⊢
  have ha : a < t := by
    by_contra! g
    have u := Nat.mul_le_mul_left (2^r) g
    have h := Nat.le_of_mul_le_mul_left (show 2^r*a ≤ 2^r*t by omega) (by omega)
    rw [show a=t by omega,same,show b=0 by omega,show c=1 by omega,
      show hamming 0 1=1 by decide] at lo
    omega
  have pos : 0 < hamming a t := by
    by_contra! z
    exact ha.ne (Nat.eq_of_xor_eq_zero ((info (show a ^^^ t < 2^(a ^^^ t) from Nat.lt_two_pow_self)).2
      (Nat.eq_zero_of_le_zero z)))
  obtain ⟨x,j,hj,rfl⟩ : ∃ x j, j < 2 ∧ b=2*x+j := ⟨b/2,b%2,by omega,by omega⟩
  have disc : hamming (2*x+j) c = w x + hamming j c := by
    simpa [hamming,w] using bit x 0 hj hc
  have size : 2^r = 2^(r-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel h0]
  let d := hamming a t + hamming (2*x+j) c - 1
  obtain ⟨y,ge,hy,hd⟩ := flip (r-1) x d (by omega) (by unfold d;omega)
  have ne : x ≠ y := by
    intro e
    rw [←e,same] at hd
    unfold d at hd
    omega
  have edge := Nat.mul_le_mul_left (2^r) ha
  rw [Nat.mul_succ] at edge
  refine ⟨2^r*a+(2*y+(1-j)),by omega,by omega,?_⟩
  rw [block r a a hb (by omega : 2*y+(1-j) < 2^r),same,bit x y hj (by omega : 1-j < 2),hd,
    show hamming j (1-j) = 1 by interval_cases j <;> decide]
  unfold d
  omega

private theorem stops {e s k u c : ℕ} (hc : c < 2) (he : 1 ≤ e)
    (hs : e ≤ s) (sk : s < k) : ¬ S k (2^e*(2^s*(2*u+1))+c) := by
  let x := 2^s*(2*u+1)-1
  have q : x+1=2^s*(2*u+1) := Nat.sub_add_cancel (show 0 < 2^s*(2*u+1) by positivity)
  have jump : hamming x (x+1)=s+1 := by rw [q];exact border s u
  have p : 1 < 2^e := Nat.one_lt_two_pow (by omega)
  have b : c < 2^e := by omega
  rw [←q]
  intro h
  have big := show 2^e*(x+1)=2^e*x+2^e by ring
  have D := block e x (x+1) b b
  rw [jump,same] at D
  obtain ⟨y,l,r,g⟩ := h (2^e*x+c) (by omega) (by omega) (by omega)
  rw [D] at g
  by_cases v : y < 2^e*(x+1)
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (show 2^e*x ≤ y by omega)
    have sm : z < 2^e := by omega
    rw [block e x x b sm,same] at g
    have less : hamming c z ≤ e := (info (Nat.xor_lt_two_pow b sm)).1
    omega
  · rw [show c=1 by omega,show y=2^e*(x+1)+0 by omega] at g
    rw [block e x (x+1) p (show 0 < 2^e by omega),jump,show hamming 1 0=1 by decide] at g
    omega

private theorem tail2 {k c : ℕ} (hk : 2 ≤ k) (hc : c < 2) (t : ℕ) :
    ¬ S k (2*(2*t+1)+c) := by
  intro h
  rw [show 2*(2*t+1)+c=2^2*t+(2+c) by omega] at h
  have sm : 1-c < 2^2 := by omega
  have eq := block 2 t t sm (show 2+c < 2^2 by omega)
  rw [same,zero_add,show hamming (1-c) (2+c)=2 by interval_cases c <;> decide] at eq
  obtain ⟨y,l,r,g⟩ := h (2^2*t+(1-c)) (by omega) (by omega) (by omega)
  have cy : c=1 := by omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2^2*t ≤ y by omega)
  have b : 1 ≤ j ∧ j ≤ 2 := by omega
  rw [eq,block 2 t t sm (show j < 2^2 by omega),same,cy] at g
  obtain ⟨b₁,b₂⟩ := b
  interval_cases j <;> revert g <;> decide

/-- Even and odd endpoints work in adjacent pairs. -/
theorem paired (k m c : ℕ) (hk : 2 ≤ k) (hc : c < 2) :
    S k (2*m+c) ↔ 2^(2*k-1) ∣ 2*m := by
  constructor
  · intro h
    by_cases z : m=0
    · simp [z]
    obtain ⟨a,o,⟨u,rfl⟩,rfl⟩ := Nat.exists_eq_two_pow_mul_odd z
    cases a with
    | zero =>
      simp only [pow_zero,one_mul] at h
      exact (tail2 hk hc u h).elim
    | succ a =>
      rw [←mul_assoc,←pow_succ'] at h ⊢
      by_cases good : 2*k-1 ≤ a+1+1
      · exact dvd_mul_of_dvd_left (pow_dvd_pow 2 good) _
      let e := (a+2)/2
      let s := a+2-e
      have add : a+1+1=e+s := by unfold s e;omega
      rw [add,pow_add,mul_assoc] at h
      exact (stops hc (by unfold e;omega) (by unfold s e;omega) (by unfold s e;omega) h).elim
  · rintro ⟨t,h⟩
    rw [h]
    exact works k _ t c hc (by omega) (by omega)

end GapBits

theorem OMA.solution : type_of% @OMA.S_oeis_a209554.main := by
  rintro k hk _ ⟨m,rfl⟩ _
  rw [GapBits.paired k m 1 hk (by decide)]
  simp only [dvd_def,Nat.add_left_inj]
