module

public import LocalModel.Constants

@[expose] public section

/-! # The bounded-index subgroup constants, and `C₄` -/

open Real Finset

noncomputable section

namespace LocalModel
open FixedOrderFactor

/-- The rational value of `epsSub`. -/
def epsQ (m q : ℕ) : ℚ :=
  if q = 2 then (if 8 ∣ m then 1 else -1) else (if 4 ∣ m then 1 else (-1) ^ (q / 2))

lemma epsSub_eq (m q : ℕ) : epsSub m q = (epsQ m q : ℝ) := by
  unfold epsSub epsQ; split_ifs <;> push_cast <;> rfl

/-- `ζ(e)²/ζ(2e)` as a rational number, for even `e`. -/
def cfQ (e : ℕ) : ℚ := -((Nat.choose (2 * e) e : ℚ) * bernoulli e ^ 2 / (2 * bernoulli (2 * e)))

lemma correctionFactor_eq_cfQ {e : ℕ} (he : Even e) (he0 : 0 < e) :
    correctionFactor ∅ e = (cfQ e : ℝ) := by
  obtain ⟨k, rfl⟩ := he
  have h := correctionFactor_even' (k := k) (by omega)
  rw [show 2 * k = k + k by ring, show 4 * k = 2 * (k + k) by ring] at h
  rw [h, cfQ]; push_cast; ring

/-- **The subgroup constants are rational multiples of `π²`.** -/
theorem Csub_rat' {m : ℕ} (hm : Even m) (hm0 : 0 < m) : ∃ c : ℚ, Csub m = c * π ^ 2 := by
  refine ⟨∑ e ∈ m.divisors.filter (fun e => padicValNat 2 e = padicValNat 2 m),
    (2 * (e.totient : ℚ) / m) * (1 / 6 * cfQ e *
      ∏ q ∈ Tsub m, (((q : ℚ) ^ (e / 2) + epsQ m q) ^ 2 / ((q : ℚ) ^ e + 1))), ?_⟩
  unfold Csub
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun e he => ?_)
  obtain ⟨hdiv, hv⟩ := Finset.mem_filter.mp he
  have hem : e ∣ m := Nat.dvd_of_mem_divisors hdiv
  have he0 : 0 < e := Nat.pos_of_mem_divisors hdiv
  have hv1 : 1 ≤ padicValNat 2 m := one_le_padicValNat_of_dvd hm0.ne' (even_iff_two_dvd.mp hm)
  have heven : Even e := by
    rcases Nat.even_or_odd e with h | h
    · exact h
    · exfalso
      have : padicValNat 2 e = 0 := padicValNat.eq_zero_of_not_dvd (by
        rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr h)
      omega
  rw [correctionFactor_eq_cfQ heven he0, zetaN_empty_two]
  simp only [fiberFactor, epsSub_eq]
  push_cast
  ring

/-- `C_sub(4) = 7π²/68`: the subgroup of index `4` is the quartic case. -/
theorem Csub_four' : Csub 4 = 7 * π ^ 2 / 68 := by
  have h4 : padicValNat 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  have h2 : padicValNat 2 2 = 1 := padicValNat.self (by norm_num)
  have hd : (Nat.divisors 4).filter (fun e => padicValNat 2 e = padicValNat 2 4) = {4} := by
    rw [show Nat.divisors 4 = {1, 2, 4} by decide]
    simp [Finset.filter_insert, h4, h2]
  have hT : Tsub 4 = {2} := by
    unfold Tsub
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two]
    rw [if_pos (by norm_num)]
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]; tauto
  have htot : Nat.totient 4 = 2 := by decide
  unfold Csub
  rw [hd, Finset.sum_singleton, hT, Finset.prod_singleton, correctionFactor_empty_four,
    zetaN_empty_two, htot]
  simp [fiberFactor, epsSub]
  norm_num
  ring

/-- `C₄`, the mean square constant at level `16`. -/
theorem towerConst_four' : towerConst 4 = 339472339126043743 / 2020983092312954116 := by
  have hm8 := muAvg_eight_half
  have hm16 : muAvg 16 (1 / 2) = 262148 / 196605 := by
    rw [muAvg_eq' (by norm_num) half_abs]; norm_num
  rw [towerConst_eq' (by norm_num)]
  norm_num [correctionFactor_empty_sixteen, hm8, hm16]

end LocalModel
