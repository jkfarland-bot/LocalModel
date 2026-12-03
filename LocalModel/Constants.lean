module

public import LocalModel.ConstDefs

@[expose] public section

/-! # The constants of fixed-order families -/

open Real Filter Topology Finset

noncomputable section

namespace LocalModel
open FixedOrderFactor

/-! ## Values of `ζ^{(N)}` and of the local averages -/

lemma zetaN_empty_four : zetaN ∅ 4 = π ^ 4 / 90 := by
  have h := zetaN_empty_two_mul (k := 2) (by norm_num)
  rw [show 2 * 2 = 4 from rfl] at h
  rw [h, bern 4 (by norm_num), bernoulli'_four]
  norm_num [Nat.factorial]; ring

lemma zetaN_two_four : zetaN {two} 4 = π ^ 4 / 96 := by
  rw [zetaN_eq _ (by norm_num : 2 ≤ 4), zetaN_empty_four, prod_singleton]
  simp [two]; ring

lemma two_ne_three : two ≠ three := by
  intro h; have := congrArg Subtype.val h; simp [two, three] at this

lemma zetaN_twothree_two : zetaN {two, three} 2 = π ^ 2 / 9 := by
  rw [zetaN_eq _ (le_refl 2), zetaN_empty_two, prod_insert (by simp [two_ne_three]),
    prod_singleton]
  simp [two, three]; ring

lemma muAvg_four_half : muAvg 4 (1 / 2) = 68 / 45 := by
  rw [muAvg_eq' (by norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num)]; norm_num

lemma muAvg_eight_half : muAvg 8 (1 / 2) = 1028 / 765 := by
  rw [muAvg_eq' (by norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num)]; norm_num

lemma one_sub_inv_q_pow_ne (q : Nat.Primes) {s : ℕ} (hs : s ≠ 0) : 1 - (1 / (q : ℝ)) ^ s ≠ 0 :=
  sub_ne_zero.mpr (pow_inv_q_lt_one q hs).ne'

/-! ## E2.1: the quadratic shadow of the quartic family -/

/-- `∏_{q ≥ 3} (1 + q⁻⁴)/(1 - q⁻⁴)² = 35π⁴/3264`, so that with the factor `16/25` at `2` the model
mean of `L(2, χ_p)²` over `p ≡ 5 (mod 8)` is `7π⁴/1020`. -/
theorem hasProd_shadow' :
    HasProd (fun q : {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)} =>
        (1 + (1 / (q : ℝ)) ^ 4) / (1 - (1 / (q : ℝ)) ^ 4) ^ 2) (35 * π ^ 4 / 3264) := by
  have h := (hasProd_correctionFactor' {two} (by norm_num : 2 ≤ 4)).mul
    (hasProd_zetaN {two} (by norm_num : 2 ≤ 4))
  rw [correctionFactor_four_two', zetaN_two_four] at h
  convert h using 1
  · funext q
    have h1 := one_sub_inv_q_pow_ne q.1 (by norm_num : (4 : ℕ) ≠ 0)
    field_simp
  · ring

lemma aux_one_add_sq {t : ℝ} (ht : 1 - t ^ 2 ≠ 0) :
    (1 - t ^ 2)⁻¹ * (1 - t ^ 4)⁻¹⁻¹ = 1 + t ^ 2 := by
  rw [inv_inv, show 1 - t ^ 4 = (1 - t ^ 2) * (1 + t ^ 2) by ring, ← mul_assoc, inv_mul_cancel₀ ht,
    one_mul]

/-- `∏_{q ≥ 3} (1 + q⁻²) = 12/π²`. -/
theorem hasProd_one_add_sq' :
    HasProd (fun q : {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)} =>
        1 + (1 / (q : ℝ)) ^ 2) (12 / π ^ 2) := by
  have h := (hasProd_zetaN {two} (le_refl 2)).mul
    ((hasProd_zetaN {two} (by norm_num : 2 ≤ 4)).inv₀ (zetaN_pos _ (by norm_num)).ne')
  rw [zetaN_two_two, zetaN_two_four] at h
  convert h using 1
  · funext q
    exact (aux_one_add_sq (one_sub_inv_q_pow_ne q.1 (by norm_num : (2 : ℕ) ≠ 0))).symm
  · have : π ≠ 0 := pi_ne_zero
    field_simp; ring

/-- The constants of the quadratic shadow (Paper VI, Corollary 3.6): the model mean `7π⁴/1020` of
`L(2, χ_p)²`, the shadow mean `7/136`, the normalization of the shadow, the conditioning factors
`50/41` and `32/41` at `q = 3`, and the conditional means `175/2788` and `28/697`. -/
theorem shadow_constants' :
    (16 / 25 : ℝ) * (35 * π ^ 4 / 3264) = 7 * π ^ 4 / 1020 ∧
    15 / (2 * π ^ 4) * (7 * π ^ 4 / 1020) = 7 / 136 ∧
    15 / (2 * π ^ 4) * (16 / 25) * (π ^ 2 / 12) = 1 / (2 * π ^ 2) * (4 / 5) ∧
    fiberFactor 4 3 1 = 50 / 41 ∧ fiberFactor 4 3 (-1) = 32 / 41 ∧
    (7 : ℝ) / 136 * (50 / 41) = 175 / 2788 ∧ (7 : ℝ) / 136 * (32 / 41) = 28 / 697 := by
  have : π ≠ 0 := pi_ne_zero
  refine ⟨by ring, by field_simp; ring, by field_simp; ring, ?_, ?_, by norm_num, by norm_num⟩ <;>
    · simp [fiberFactor]; norm_num

/-! ## E2.2: the family constant -/

/-- For even `r`, `fiberFactor r q ε = 1 + ε κ_q` when `ε = ±1`; the two values average to `1`. -/
theorem fiberFactor_eq' {r : ℕ} (hr : Even r) {q ε : ℝ} (hq : 0 < q) (hε : ε ^ 2 = 1) :
    fiberFactor r q ε = 1 + ε * kappa r q := by
  obtain ⟨k, rfl⟩ := hr
  have hk : (k + k) / 2 = k := by omega
  unfold fiberFactor kappa
  rw [hk]
  have hpos : 0 < q ^ (k + k) + 1 := by positivity
  rw [show q ^ (k + k) = (q ^ k) ^ 2 by ring] at hpos ⊢
  field_simp
  linear_combination hε

theorem fiberFactor_avg' {r : ℕ} (hr : Even r) {q : ℝ} (hq : 0 < q) :
    (fiberFactor r q 1 + fiberFactor r q (-1)) / 2 = 1 := by
  rw [fiberFactor_eq' hr hq (by norm_num), fiberFactor_eq' hr hq (by norm_num)]; ring

/-- **The family model.** The product over the primes outside `N` of the local means of the family
model is the family constant. -/
theorem hasProd_familyModel' (N T : Finset Nat.Primes) {r : ℕ} (hr : 2 ≤ r)
    (ε : Nat.Primes → ℝ) :
    HasProd (fun q : {q : Nat.Primes // q ∉ N} => familyModel T r ε q)
      (familyConst N T r ε) := by
  classical
  have h1 := hasProd_muAvg' N hr
  set g : {q : Nat.Primes // q ∉ N} → ℝ :=
    fun q => if (q : Nat.Primes) ∈ T then fiberFactor r q (ε q) else 1
  have h2 : HasProd g (∏ q ∈ T \ N, fiberFactor r q (ε q)) := by
    have h : HasProd g (∏ b ∈ (T \ N).subtype (· ∉ N), g b) :=
      hasProd_prod_of_ne_finset_one (by
      intro q hq
      simp only [g]
      rw [if_neg]
      intro hT
      exact hq (by simp [Finset.mem_subtype, hT, q.2]))
    convert h using 1
    rw [Finset.prod_subtype_of_mem (f := fun q : Nat.Primes => if q ∈ T then
      fiberFactor r q (ε q) else 1) (fun x hx => (Finset.mem_sdiff.mp hx).2)]
    exact Finset.prod_congr rfl (fun q hq => by rw [if_pos (Finset.mem_sdiff.mp hq).1])
  exact h1.mul h2

/-- For even `r` and `ε = ±1` the family constant is a rational multiple of `ζ^{(N)}(2)`. -/
theorem familyConst_rat' (N T : Finset Nat.Primes) {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r)
    (ε : Nat.Primes → ℤ) :
    ∃ c : ℚ, familyConst N T r (fun q => (ε q : ℝ)) = c * zetaN N 2 := by
  obtain ⟨k, rfl⟩ := hr
  have hk : 0 < k := by omega
  have hcf := correctionFactor_even' hk
  rw [show 2 * k = k + k by ring] at hcf
  refine ⟨(-((Nat.choose (4 * k) (2 * k) : ℚ) * (bernoulli (2 * k)) ^ 2 /
      (2 * bernoulli (4 * k)))) *
      (∏ q ∈ N, (1 - (1 / ((q : ℕ) : ℚ)) ^ (k + k)) / (1 + (1 / ((q : ℕ) : ℚ)) ^ (k + k))) *
      ∏ q ∈ T \ N, (((q : ℕ) : ℚ) ^ ((k + k) / 2) + ε q) ^ 2 / (((q : ℕ) : ℚ) ^ (k + k) + 1), ?_⟩
  unfold familyConst fiberFactor
  rw [correctionFactor_eq_mul' N hr2, hcf]
  push_cast
  ring

/-! ## E2.3: Louboutin's normalization -/

theorem correctionFactor_list' :
    correctionFactor {two, three} 4 = 700 / 697 ∧
    correctionFactor {two, three} 6 = 252252 / 252215 ∧
    correctionFactor {two} 8 = 1859715 / 1859138 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [correctionFactor_eq_mul' _ (by norm_num), correctionFactor_empty_four,
      prod_insert (by simp [two_ne_three]), prod_singleton]
    simp [two, three]; norm_num
  · rw [correctionFactor_eq_mul' _ (by norm_num), correctionFactor_empty_six,
      prod_insert (by simp [two_ne_three]), prod_singleton]
    simp [two, three]; norm_num
  · rw [correctionFactor_eq_mul' _ (by norm_num), correctionFactor_empty_eight, prod_singleton]
    simp [two]; norm_num

/-- The quartic and sextic odd-character means in Louboutin's normalization. -/
theorem louboutin_normalized' :
    zetaN {two} 2 * correctionFactor {two} 4 = 35 * π ^ 2 / 272 ∧
    zetaN {two, three} 2 * correctionFactor {two, three} 4 = 700 * π ^ 2 / 6273 ∧
    zetaN {two, three} 2 * correctionFactor {two, three} 6 = 28028 * π ^ 2 / 252215 := by
  obtain ⟨h4, h6, -⟩ := correctionFactor_list'
  refine ⟨?_, ?_, ?_⟩
  · rw [zetaN_two_two, correctionFactor_four_two']; ring
  · rw [zetaN_twothree_two, h4]; ring
  · rw [zetaN_twothree_two, h6]; ring

theorem fiber_values' :
    fiberFactor 4 2 (-1) = 9 / 17 ∧ fiberFactor 4 2 1 = 25 / 17 ∧
    fiberFactor 6 2 1 = 81 / 65 ∧ fiberFactor 6 2 (-1) = 49 / 65 ∧
    fiberFactor 8 2 1 = 289 / 257 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> · simp [fiberFactor]; norm_num

/-! ## E2.7: the even family `p ≡ 1 (mod 8)` -/

theorem even_family_constants' :
    localTerm 1 (1 / 2) = 4 ∧ localTerm (-1) (1 / 2) = 4 / 9 ∧
    (localTerm 1 (1 / 2) + localTerm (-1) (1 / 2)) / 2 = 20 / 9 ∧
    20 / 9 * (zetaN {two} 2 * correctionFactor {two} 4) / π ^ 2 = 175 / 612 ∧
    4 * (zetaN {two} 2 * correctionFactor {two} 4) / π ^ 2 = 35 / 68 ∧
    4 / 9 * (zetaN {two} 2 * correctionFactor {two} 4) / π ^ 2 = 35 / 612 ∧
    ((175 : ℝ) / 612 + 7 / 68) / 2 = zetaN ∅ 2 * correctionFactor ∅ 4 / π ^ 2 ∧
    2 * (zetaN {two} 2 * correctionFactor {two} 4) / π ^ 2 = 35 / 136 ∧
    (4 : ℝ) * (5 / 4) * (7 / 136) = 35 / 136 := by
  have hpi : π ≠ 0 := pi_ne_zero
  have hL1 : localTerm 1 (1 / 2) = 4 := by simp [localTerm, Complex.normSq_apply]; norm_num
  have hL2 : localTerm (-1) (1 / 2) = 4 / 9 := by simp [localTerm, Complex.normSq_apply]; norm_num
  have hq := (louboutin_normalized').1
  refine ⟨hL1, hL2, by rw [hL1, hL2]; norm_num, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · rw [hq]; field_simp; ring
  · rw [hq]; field_simp; ring
  · rw [hq]; field_simp; ring
  · rw [zetaN_empty_two, correctionFactor_empty_four]; field_simp; ring
  · rw [hq]; field_simp; ring

/-! ## E2.8: the two quadratic partners -/

theorem hasProd_odd_zeta_two' :
    HasProd (fun q : {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)} =>
        (1 - (1 / (q : ℝ)) ^ 2)⁻¹) (π ^ 2 / 8) := by
  rw [← zetaN_two_two]; exact hasProd_zetaN _ (le_refl 2)

theorem hasProd_odd_mean_square' :
    HasProd (fun q : {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)} =>
        (1 + (1 / (q : ℝ)) ^ 2) / (1 - (1 / (q : ℝ)) ^ 2) ^ 2) (3 * π ^ 2 / 16) := by
  have h := (hasProd_correctionFactor' {two} (le_refl 2)).mul (hasProd_zetaN {two} (le_refl 2))
  have hcf : correctionFactor {two} 2 = 3 / 5 * (5 / 2) := by
    rw [correctionFactor_eq_mul' _ (le_refl 2), correctionFactor_empty_two, prod_singleton]
    simp [two]; norm_num
  rw [hcf, zetaN_two_two] at h
  convert h using 1
  · funext q
    have h1 := one_sub_inv_q_pow_ne q.1 (by norm_num : (2 : ℕ) ≠ 0)
    field_simp
  · ring

theorem hasProd_twoclass_denominator' :
    HasProd (fun q : {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)} =>
        (1 - (1 / (q : ℝ)) ^ 2) * (1 - (1 / (q : ℝ)) ^ 4)) (768 / π ^ 6) := by
  have h := ((hasProd_zetaN {two} (le_refl 2)).mul (hasProd_zetaN {two} (by norm_num : 2 ≤ 4))).inv₀
    (mul_pos (zetaN_pos _ (le_refl 2)) (zetaN_pos _ (by norm_num))).ne'
  rw [zetaN_two_two, zetaN_two_four] at h
  convert h using 1
  · funext q; simp only [mul_inv, inv_inv]
  · have : π ≠ 0 := pi_ne_zero
    field_simp; ring

/-- The local mean of `|1 - z/q|⁻² (1 - c z²/q)⁻¹` over the fourth roots of unity, with `x = c/q`. -/
theorem twoclass_local_mean' {y c : ℝ} (hy : |y| < 1) (hc : c = 1 ∨ c = -1) :
    (localTerm 1 y / (1 - c * y) + localTerm (-1) y / (1 - c * y) +
      localTerm Complex.I y / (1 + c * y) + localTerm (-Complex.I) y / (1 + c * y)) / 4 =
    (1 + (c * y) ^ 2 * (1 + c * y) / (1 - c * y)) /
      ((1 - (c * y) ^ 2) ^ 2 * (1 + (c * y) ^ 2)) := by
  have h1 : 1 - y ≠ 0 := by intro h; rw [show y = 1 by linarith] at hy; norm_num at hy
  have h2 : 1 + y ≠ 0 := by intro h; rw [show y = -1 by linarith] at hy; norm_num at hy
  have h3 : 1 + y ^ 2 ≠ 0 := by positivity
  have h4 : 1 - y ^ 2 ≠ 0 := by
    rw [show 1 - y ^ 2 = (1 - y) * (1 + y) by ring]; exact mul_ne_zero h1 h2
  have hL1 : localTerm 1 y = 1 / (1 - y) ^ 2 := by
    simp only [localTerm, Complex.normSq_apply]; congr 1; simp; ring
  have hL2 : localTerm (-1) y = 1 / (1 + y) ^ 2 := by
    simp only [localTerm, Complex.normSq_apply]; congr 1; simp; ring
  have hL3 : localTerm Complex.I y = 1 / (1 + y ^ 2) := by
    simp [localTerm, Complex.normSq_apply]; ring
  have hL4 : localTerm (-Complex.I) y = 1 / (1 + y ^ 2) := by
    simp [localTerm, Complex.normSq_apply]; ring
  rw [hL1, hL2, hL3, hL4]
  rcases hc with rfl | rfl
  · simp only [one_mul]; field_simp; ring
  · simp only [neg_one_mul, neg_sq, sub_neg_eq_add]
    rw [show (1 : ℝ) + -y = 1 - y by ring]
    field_simp; ring

theorem twoclass_means' :
    2 / π * (π ^ 2 / 8) = π / 4 ∧ (2 / π) ^ 2 * (3 * π ^ 2 / 16) = 3 / 4 ∧
    1 / 2 * (2 / 3) * (π ^ 2 / 8) = π ^ 2 / 24 ∧
    1 / 4 * (2 / 3) ^ 2 * (3 * π ^ 2 / 16) = π ^ 2 / 48 := by
  have : π ≠ 0 := pi_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · field_simp; ring

/-! ## E2.9: the level `2^a` -/

theorem hasProd_tower' {a : ℕ} (ha : 1 ≤ a) :
    HasProd (fun q : {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)} =>
        muAvg (2 ^ a) (1 / (q : ℝ))) (zetaN {two} 2 * correctionFactor {two} (2 ^ a)) :=
  hasProd_muAvg' _ (by calc 2 = 2 ^ 1 := by norm_num
                         _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha)

lemma half_abs : |(1 : ℝ) / 2| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num

theorem towerConst_eq' {a : ℕ} (ha : 1 ≤ a) :
    towerConst a = 1 / 6 * correctionFactor ∅ (2 ^ a) * muAvg (2 ^ (a - 1)) (1 / 2) /
      muAvg (2 ^ a) (1 / 2) := by
  have hr : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  unfold towerConst
  rw [zetaN_two_two, correctionFactor_eq_mul' _ hr, prod_singleton,
    muAvg_eq' (by positivity) half_abs (r := 2 ^ a)]
  simp only [two, Nat.cast_ofNat]
  have hy : (1 : ℝ) - (1 / 2) ^ 2 ^ a ≠ 0 := by
    have : ((1 : ℝ) / 2) ^ 2 ^ a < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
    linarith
  have hy' : (1 : ℝ) + (1 / 2) ^ 2 ^ a ≠ 0 := by positivity
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp
  ring

theorem towerConst_three' : towerConst 3 = 702559 / 3718276 := by
  rw [towerConst_eq' (by norm_num)]
  norm_num [correctionFactor_empty_eight, muAvg_four_half, muAvg_eight_half]

theorem tendsto_towerConst' : Tendsto towerConst atTop (𝓝 (1 / 6)) := by
  have hpow : Tendsto (fun a : ℕ => 2 ^ a) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)
  have hpow' : Tendsto (fun a : ℕ => 2 ^ (a - 1)) atTop atTop :=
    hpow.comp (tendsto_sub_atTop_nat 1)
  have hcf := (tendsto_correctionFactor' ∅).comp hpow
  have hm1 := (tendsto_muAvg' half_abs).comp hpow'
  have hm2 := (tendsto_muAvg' half_abs).comp hpow
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ) / 6)).mul hcf).mul hm1 |>.div hm2
    (by norm_num)
  have h43 : (1 : ℝ) / 6 * 1 * (1 / (1 - (1 / 2) ^ 2)) / (1 / (1 - (1 / 2) ^ 2)) = 1 / 6 := by
    norm_num
  rw [h43] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with a ha
  rw [towerConst_eq' ha]
  rfl

/-! ## E2.10: a congruence that fixes a product of Legendre symbols -/

theorem kappa_values' : kappa 2 3 = 3 / 5 ∧ kappa 2 7 = 7 / 25 := by
  constructor <;> · simp [kappa]; norm_num

/-- For `r = 2` and `M = 42` the congruence fixes `(21/p)` but neither `(3/p)` nor `(7/p)`; the two
model means are `ζ(2) ζ(2)²/ζ(4) (1 ± κ₃κ₇)`, namely `73π²/150` and `26π²/75`, with ratio `73/52`. -/
theorem fortytwo_constants' :
    zetaN ∅ 2 * correctionFactor ∅ 2 * (1 + kappa 2 3 * kappa 2 7) = 73 * π ^ 2 / 150 ∧
    zetaN ∅ 2 * correctionFactor ∅ 2 * (1 - kappa 2 3 * kappa 2 7) = 26 * π ^ 2 / 75 ∧
    (1 + kappa 2 3 * kappa 2 7) / (1 - kappa 2 3 * kappa 2 7) = 73 / 52 := by
  obtain ⟨h3, h7⟩ := kappa_values'
  rw [zetaN_empty_two, correctionFactor_empty_two, h3, h7]
  refine ⟨by ring, by ring, by norm_num⟩

end LocalModel
