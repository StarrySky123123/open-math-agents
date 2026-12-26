import OMAStatements.S_oeis_a395833
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Credit: @Volkopat (original proof)
-- Credit: @BoBoat1 (previous shortening)
-- Credit: @StarrySky123123 (direct weight transfer and negative binomial series)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/61fbbe4c219aa2709954c1f24ffa6231d2a696a6/proofs/oeis-a395833.lean (via LTS Wiki)

/-!
# Two divisibilities for Paul D. Hanna's A395833

Source: https://oeis.org/A395833.
The derivative supplies a multiple of the coefficient index n-k.
Use 2*k-1 = (2*n-1) - 2*(n-k) to pass to the desired modulus.
Modulo three the truncated series is 1+X. Rescaling the negative
binomial formula in Mathlib leaves the single coefficient
(-1)^(n-1) times the binomial coefficient C(3*n-3,n-1).
-/

open OMA.S_oeis_a395833 PowerSeries

private lemma dvd_mul_coeff_pow (B : PowerSeries ℤ) {e m : ℕ} (hm : 1 ≤ m) :
    (e : ℤ) ∣ (m : ℤ) * coeff m (B ^ e) := by
  have hd := congrArg (coeff (m - 1)) ((derivative ℤ).leibniz_pow B e)
  rw [coeff_derivative, show m - 1 + 1 = m by omega, map_nsmul, nsmul_eq_mul] at hd
  rw [show ((m - 1 : ℕ) : ℤ) + 1 = m by omega, mul_comm] at hd
  exact ⟨coeff (m - 1) (B ^ (e - 1) • derivative ℤ B), hd⟩

/-- The weights differ by twice the coefficient index. -/
private lemma transfer {n k : ℕ} {a c : ℤ} (hk : 1 ≤ k) (hkn : k < n)
    (ha : ((2*k-1 : ℕ) : ℤ) ∣ a)
    (hc : ((2*n-1 : ℕ) : ℤ) ∣ ((n-k : ℕ) : ℤ)*c) :
    ((2*n-1 : ℕ) : ℤ) ∣ a*c := by
  obtain ⟨u, rfl⟩ := ha
  rw [mul_right_comm, show ((2*k-1:ℕ):ℤ) = ((2*n-1:ℕ):ℤ)-2*((n-k:ℕ):ℤ) by omega,
    sub_mul, mul_assoc 2]
  exact dvd_mul_of_dvd_left (dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hc _)) _

/-- Substitute -X into the standard negative binomial series. -/
private lemma coefficient {B : PowerSeries (ZMod 3)} (h : (1 + X)*B = 1) (d n : ℕ) :
    coeff n (B^(d+1)) = (-1)^n * ((d+n).choose n : ZMod 3) := by
  have hx := congrArg (rescale (-1 : ZMod 3)) (mk_add_choose_mul_one_sub_pow_eq_one (ZMod 3) d)
  rw [map_mul, map_pow, map_sub, map_one, rescale_X, map_neg, map_one, neg_one_mul,
    sub_neg_eq_add] at hx
  have hy : (1 + X)^(d+1) * B^(d+1) = 1 := by rw [← mul_pow, h, one_pow]
  rw [← left_inv_eq_right_inv hx hy, coeff_rescale, coeff_mk, Nat.choose_symm_add]

private lemma part1 : ∀ n : ℕ, 1 ≤ n → ((2 * n - 1 : ℕ) : ℤ) ∣ A395833 n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [A395833]
    | r + 2 =>
      conv_rhs => unfold A395833
      rw [dvd_neg]
      refine Finset.dvd_sum fun k _ => transfer (by omega) (by omega)
        (ih (k.1 + 1) (by omega) (by omega)) ?_
      have hC := dvd_mul_coeff_pow (Ring.inverse (mk fun j => if _ : j < r + 2 then A395833 j else 0))
        (e := (2 * (r + 2) - 1) * (k.1 + 1)) (m := r + 1 - k.1) (by omega)
      rw [show r + 2 - (k.1 + 1) = r + 1 - k.1 by omega]
      exact dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) hC

private lemma part2 : ∀ n : ℕ, 2 ≤ n → (3 : ℤ) ∣ A395833 n := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => omega
    | r + 2 =>
      conv_rhs => unfold A395833
      rw [dvd_neg]
      set Atrunc : PowerSeries ℤ := mk fun j => if _ : j < r + 2 then A395833 j else 0
      set B : PowerSeries ℤ := Ring.inverse Atrunc
      change ((3 : ℕ) : ℤ) ∣ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (r + 1))]
      · simp only [Nat.zero_add, Nat.sub_zero, mul_one, A395833, Int.cast_one, one_mul]
        let φ := PowerSeries.map (Int.castRingHom (ZMod 3))
        have hA3 : φ Atrunc = 1 + (X : PowerSeries (ZMod 3)) := by
          ext j; rw [coeff_map, map_add, coeff_one, coeff_X]; simp only [Atrunc, coeff_mk]
          match j with
          | 0 => simp [A395833]
          | 1 => simp [A395833]
          | j + 2 =>
            simp only [show j + 2 ≠ 0 by omega, show j + 2 ≠ 1 by omega, ↓reduceIte, add_zero]
            split_ifs with hlt
            · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (ih (j + 2) hlt (by omega))
            · simp
        have hAB : (1 + (X : PowerSeries (ZMod 3))) * φ B = 1 := by
          have hu : IsUnit Atrunc := isUnit_iff_constantCoeff.mpr (by rw [← coeff_zero_eq_constantCoeff]; simp [Atrunc, A395833])
          simpa [map_mul, map_one, hA3] using congrArg φ (Ring.mul_inverse_cancel Atrunc hu)
        change (Int.castRingHom (ZMod 3)) (coeff (r+1) (B^(2*(r+2)-1))) = 0
        rw [← coeff_map, map_pow, show 2*(r+2)-1=2*(r+1)+1 by omega,
          coefficient hAB, show 2*(r+1)+(r+1)=3*(r+1) by omega]
        have h3 : 3 ∣ Nat.choose (3 * (r + 1)) (r + 1) := by
          have h := Nat.add_one_mul_choose_eq (3 * (r + 1) - 1) r
          rw [show 3 * (r + 1) - 1 + 1 = 3 * (r + 1) by omega] at h
          exact ⟨Nat.choose (3 * (r + 1) - 1) r, Nat.eq_of_mul_eq_mul_left (by omega : 0 < r + 1) (by linarith)⟩
        rw [(ZMod.natCast_eq_zero_iff _ 3).mpr h3, mul_zero]
      · intro k _ hk0
        have hne : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
        rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (ih (k.1 + 1) (by omega) (by omega)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h

theorem OMA.solution : type_of% @OMA.S_oeis_a395833.main := ⟨part1, part2⟩
