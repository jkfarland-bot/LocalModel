module

public import LocalModel.Defs

@[expose] public section

/-! # Coset averages and the shadow tower -/

open Real Complex Finset

noncomputable section

namespace LocalModel
open FixedOrderFactor

lemma rootOfUnity_add_mul {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (k i : ℕ) :
    rootOfUnity (s * n) (k + n * i) = rootOfUnity s i * rootOfUnity (s * n) k := by
  unfold rootOfUnity
  rw [← Complex.exp_add]; congr 1
  have h1 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h2 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast; field_simp; ring

lemma rootOfUnity_mul_pow {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (k : ℕ) :
    rootOfUnity (s * n) k ^ s = rootOfUnity n k := by
  unfold rootOfUnity
  rw [← Complex.exp_nat_mul]; congr 1
  have h1 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h2 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast; field_simp

lemma sq_lt_one_of_abs {x : ℝ} (hx : |x| < 1) : x ^ 2 < 1 := by
  have := (sq_lt_one_iff_abs_lt_one x).mpr hx; exact this

lemma one_sub_mul_ne {z : ℂ} (hz : starRingEnd ℂ z * z = 1) {x : ℝ} (hx : |x| < 1) :
    1 - z * x ≠ 0 := by
  intro h
  have h1 : z * x = 1 := by linear_combination -h
  have h2 : starRingEnd ℂ z * x = 1 := by
    have := congrArg (starRingEnd ℂ) h1
    simpa [Complex.conj_ofReal] using this
  have h3 : ((x : ℂ)) ^ 2 = 1 := by
    calc (x : ℂ) ^ 2 = (starRingEnd ℂ z * z) * x ^ 2 := by rw [hz, one_mul]
      _ = (starRingEnd ℂ z * x) * (z * x) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  have h4 : x ^ 2 = 1 := by exact_mod_cast h3
  linarith [sq_lt_one_of_abs hx]

lemma one_sub_sq_ne {x : ℝ} (hx : |x| < 1) : (1 : ℂ) - (x : ℂ) ^ 2 ≠ 0 := by
  have : (1 : ℝ) - x ^ 2 ≠ 0 := by linarith [sq_lt_one_of_abs hx]
  exact_mod_cast this

/-- `|1 - z x|⁻² = (1 - x²)⁻¹ (1/(1 - z x) + 1/(1 - z̄ x) - 1)` for `|z| = 1`. -/
lemma localTerm_split {z : ℂ} (hz : starRingEnd ℂ z * z = 1) {x : ℝ} (hx : |x| < 1) :
    (localTerm z x : ℂ) = 1 / (1 - (x : ℂ) ^ 2) *
      (1 / (1 - z * x) + 1 / (1 - starRingEnd ℂ z * x) - 1) := by
  have hz' : starRingEnd ℂ (starRingEnd ℂ z) * starRingEnd ℂ z = 1 := by
    rw [Complex.conj_conj, mul_comm, hz]
  rw [localTerm_complex _ hz]
  exact partial_fraction (one_sub_mul_ne hz hx) (one_sub_mul_ne hz' hx)
    (by linear_combination (x : ℂ) ^ 2 * hz) (one_sub_sq_ne hx)

lemma abs_pow_lt_one {x : ℝ} (hx : |x| < 1) {s : ℕ} (hs : 0 < s) : |x ^ s| < 1 := by
  rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx hs.ne'

/-- **The coset average.** For `w = e^{2πik/n}`, the average of `|1 - z x|⁻²` over the `s` elements
`z ∈ μ_{sn}` with `z^s = w` is `(1 - x^{2s})/(1 - x²) · |1 - w x^s|⁻²`. -/
theorem cosetAvg_eq' {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    cosetAvg s n k x = (1 - x ^ (2 * s)) / (1 - x ^ 2) * localTerm (rootOfUnity n k) (x ^ s) := by
  set c := rootOfUnity (s * n) k with hcdef
  have hc : starRingEnd ℂ c * c = 1 := conj_rootOfUnity _ _
  have hw : rootOfUnity n k = c ^ s := (rootOfUnity_mul_pow hs hn k).symm
  have hwz : starRingEnd ℂ (rootOfUnity n k) * rootOfUnity n k = 1 := conj_rootOfUnity _ _
  have hz : ∀ i, starRingEnd ℂ (rootOfUnity s i * c) * (rootOfUnity s i * c) = 1 := by
    intro i
    rw [map_mul]
    calc _ = (starRingEnd ℂ (rootOfUnity s i) * rootOfUnity s i) * (starRingEnd ℂ c * c) := by ring
      _ = 1 := by rw [conj_rootOfUnity, hc, one_mul]
  have hxs := abs_pow_lt_one hx hs
  -- the two geometric sums
  have hcx : (c * x) ^ s ≠ 1 := by
    intro h
    have := one_sub_mul_ne hwz hxs
    apply this
    rw [hw]; push_cast; rw [← mul_pow, h, sub_self]
  have hsum1 : ∑ i ∈ range s, 1 / (1 - rootOfUnity s i * (c * x)) = s / (1 - (c * x) ^ s) :=
    sum_inv_one_sub hs hcx
  have hsum2 : ∑ i ∈ range s, 1 / (1 - starRingEnd ℂ (rootOfUnity s i * c) * x) =
      s / (1 - (starRingEnd ℂ c * x) ^ s) := by
    have := congrArg (starRingEnd ℂ) hsum1
    simpa [map_sum, map_div₀, map_sub, map_mul, Complex.conj_ofReal, map_pow, mul_assoc]
      using this
  -- the right side
  have ha : 1 - (c * x) ^ s ≠ 0 := sub_ne_zero.mpr (Ne.symm hcx)
  have hb : 1 - (starRingEnd ℂ c * x) ^ s ≠ 0 := by
    intro h
    apply ha
    have := congrArg (starRingEnd ℂ) h
    simpa [map_sub, map_pow, map_mul, Complex.conj_ofReal] using this
  have hab : (c * x) ^ s * (starRingEnd ℂ c * x) ^ s = (x : ℂ) ^ (2 * s) := by
    rw [← mul_pow, show c * x * (starRingEnd ℂ c * x) = (starRingEnd ℂ c * c) * x ^ 2 by ring, hc,
      one_mul, ← pow_mul]
  have hR : (localTerm (rootOfUnity n k) (x ^ s) : ℂ) =
      1 / ((1 - (c * x) ^ s) * (1 - (starRingEnd ℂ c * x) ^ s)) := by
    rw [localTerm_complex _ hwz, hw]; push_cast; rw [map_pow, mul_pow, mul_pow]
  have hx2 := one_sub_sq_ne hx
  have h2s : (1 : ℂ) - (x : ℂ) ^ (2 * s) ≠ 0 := by
    have : (1 : ℝ) - x ^ (2 * s) ≠ 0 := by
      have h := abs_pow_lt_one hx (by omega : 0 < 2 * s)
      intro h0
      rw [show x ^ (2 * s) = 1 by linarith] at h
      norm_num at h
    exact_mod_cast this
  apply Complex.ofReal_injective
  have hterm : ∀ i ∈ range s, (localTerm (rootOfUnity (s * n) (k + n * i)) x : ℂ) =
      1 / (1 - (x : ℂ) ^ 2) * (1 / (1 - rootOfUnity s i * (c * x)) +
        1 / (1 - starRingEnd ℂ (rootOfUnity s i * c) * x) - 1) := by
    intro i _
    rw [rootOfUnity_add_mul hs hn, localTerm_split (hz i) hx, mul_assoc]
  unfold cosetAvg
  push_cast
  rw [sum_congr rfl hterm, ← mul_sum, sum_sub_distrib, sum_add_distrib, hsum1, hsum2, hR]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [← hab]
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hab' : 1 - (c * x) ^ s * (starRingEnd ℂ c * x) ^ s ≠ 0 := by rw [hab]; exact h2s
  generalize (c * (x : ℂ)) ^ s = a at ha hab' ⊢
  generalize (starRingEnd ℂ c * (x : ℂ)) ^ s = b at hb hab' ⊢
  field_simp
  ring

/-- **The tower identity.** `E_{μ_{sn}}|1 - z x|⁻² = (1 - x^{2s})/(1 - x²) · E_{μ_n}|1 - w x^s|⁻²`. -/
theorem muAvg_tower' {s n : ℕ} (hs : 0 < s) (hn : 0 < n) {x : ℝ} (hx : |x| < 1) :
    muAvg (s * n) x = (1 - x ^ (2 * s)) / (1 - x ^ 2) * muAvg n (x ^ s) := by
  rw [muAvg_eq' (by positivity) hx, muAvg_eq' hn (abs_pow_lt_one hx hs)]
  have h1 : 1 - x ^ 2 ≠ 0 := by linarith [sq_lt_one_of_abs hx]
  have hne : ∀ m, 0 < m → 1 - x ^ m ≠ 0 := by
    intro m hm h
    have := abs_pow_lt_one hx hm
    rw [show x ^ m = 1 by linarith] at this; norm_num at this
  have h2 := hne (2 * s) (by omega)
  have h3 := hne (s * n) (by positivity)
  rw [← pow_mul, ← pow_mul, mul_comm s 2]
  rw [mul_comm 2 s] at h2
  rw [show s * 2 = 2 * s by ring] at *
  field_simp

lemma sum_range_mul_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∀ s : ℕ, ∑ j ∈ range (s * n), f j = ∑ k ∈ range n, ∑ i ∈ range s, f (k + n * i) := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show (s + 1) * n = s * n + n by ring, sum_range_add, ih, ← sum_add_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    rw [sum_range_succ, add_comm (s * n) k, mul_comm s n]

/-- **The shadow tower in the model, with partner weights.** For every function `V` of `z^s`, the
average over `μ_{sn}` of `|1 - z x|⁻² V(z^s)` is the average over `w ∈ μ_n` of
`(1 - x^{2s})/(1 - x²) |1 - w x^s|⁻² V(w)`. -/
theorem weighted_tower' {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (V : ℂ → ℝ) {x : ℝ} (hx : |x| < 1) :
    (1 / ((s * n : ℕ) : ℝ)) * ∑ j ∈ range (s * n),
        localTerm (rootOfUnity (s * n) j) x * V (rootOfUnity (s * n) j ^ s) =
      (1 / (n : ℝ)) * ∑ k ∈ range n,
        (1 - x ^ (2 * s)) / (1 - x ^ 2) * localTerm (rootOfUnity n k) (x ^ s) *
          V (rootOfUnity n k) := by
  rw [sum_range_mul_split _ n s]
  have hpow : ∀ k i, rootOfUnity (s * n) (k + n * i) ^ s = rootOfUnity n k := by
    intro k i
    rw [rootOfUnity_add_mul hs hn, mul_pow, rootOfUnity_pow_r hs, one_mul,
      rootOfUnity_mul_pow hs hn]
  have hk : ∀ k ∈ range n, ∑ i ∈ range s,
      localTerm (rootOfUnity (s * n) (k + n * i)) x * V (rootOfUnity (s * n) (k + n * i) ^ s) =
      s * ((1 - x ^ (2 * s)) / (1 - x ^ 2) * localTerm (rootOfUnity n k) (x ^ s) *
        V (rootOfUnity n k)) := by
    intro k _
    simp_rw [hpow, ← sum_mul]
    have := cosetAvg_eq' hs hn k hx
    unfold cosetAvg at this
    have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [← this]; field_simp
  rw [sum_congr rfl hk, ← mul_sum]
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp

/-- **Fibers of the quadratic character.** For `r = 2h` the two cosets `z^h = ±1` have averages
`muAvg (2h) x · (1 ± x^h)²/(1 + x^{2h})`; at `x = 1/q` the ratio is `(q^h ± 1)²/(q^{2h} + 1)`. -/
theorem cosetAvg_fiber' {h : ℕ} (hh : 0 < h) {x : ℝ} (hx : |x| < 1) :
    cosetAvg h 2 0 x = muAvg (h * 2) x * ((1 + x ^ h) ^ 2 / (1 + x ^ (2 * h))) ∧
    cosetAvg h 2 1 x = muAvg (h * 2) x * ((1 - x ^ h) ^ 2 / (1 + x ^ (2 * h))) := by
  have hy := abs_pow_lt_one hx hh
  set y := x ^ h with hydef
  have hy1 : 1 - y ≠ 0 := by intro h0; rw [show y = 1 by linarith] at hy; norm_num at hy
  have hy2 : 1 + y ≠ 0 := by intro h0; rw [show y = -1 by linarith] at hy; norm_num at hy
  have hx2 : 1 - x ^ 2 ≠ 0 := by linarith [sq_lt_one_of_abs hx]
  have h2h : x ^ (2 * h) = y ^ 2 := by rw [hydef, ← pow_mul, mul_comm]
  have hyy : 1 + y ^ 2 ≠ 0 := by positivity
  have hmu : muAvg (h * 2) x = (1 + y ^ 2) / ((1 - x ^ 2) * (1 - y ^ 2)) := by
    rw [muAvg_eq' (by omega) hx, hydef, ← pow_mul]
  have hr0 : rootOfUnity 2 0 = 1 := by simp [rootOfUnity]
  have hr1 : rootOfUnity 2 1 = -1 := by
    simp only [rootOfUnity, Nat.cast_one, mul_one]
    rw [show 2 * (π : ℂ) * I / ((2 : ℕ) : ℂ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]
  have hL0 : localTerm 1 y = 1 / (1 - y) ^ 2 := by
    simp only [localTerm, Complex.normSq_apply]; congr 1; simp; ring
  have hL1 : localTerm (-1) y = 1 / (1 + y) ^ 2 := by
    simp only [localTerm, Complex.normSq_apply]; congr 1; simp; ring
  have hy21 : 1 - y ^ 2 ≠ 0 := by
    rw [show 1 - y ^ 2 = (1 - y) * (1 + y) by ring]; exact mul_ne_zero hy1 hy2
  constructor
  · rw [cosetAvg_eq' hh (by norm_num) 0 hx, hr0, hL0, h2h, hmu]
    field_simp; ring
  · rw [cosetAvg_eq' hh (by norm_num) 1 hx, hr1, hL1, h2h, hmu]
    field_simp; ring

lemma localTerm_one' (y : ℝ) : localTerm 1 y = 1 / (1 - y) ^ 2 := by
  simp only [localTerm, Complex.normSq_apply]; congr 1; simp; ring

lemma localTerm_neg_one' (y : ℝ) : localTerm (-1) y = 1 / (1 + y) ^ 2 := by
  simp only [localTerm, Complex.normSq_apply]; congr 1; simp; ring

/-- **The joint sextic factor** `F₆(x) = (1 + 2x⁴ + x⁶)/((1 - x²)²(1 - x⁶))`. -/
theorem jointSix_eq' {x : ℝ} (hx : |x| < 1) :
    jointSix x = (1 + 2 * x ^ 4 + x ^ 6) / ((1 - x ^ 2) ^ 2 * (1 - x ^ 6)) := by
  have h := weighted_tower' (s := 3) (n := 2) (by norm_num) (by norm_num)
    (fun w => 1 / (1 - w.re * x)) hx
  have hr0 : rootOfUnity 2 0 = 1 := by simp [rootOfUnity]
  have hr1 : rootOfUnity 2 1 = -1 := by
    simp only [rootOfUnity, Nat.cast_one, mul_one]
    rw [show 2 * (π : ℂ) * I / ((2 : ℕ) : ℂ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]
  unfold jointSix
  rw [show ((6 : ℕ) : ℝ) = ((3 * 2 : ℕ) : ℝ) by norm_num, show (6 : ℕ) = 3 * 2 by norm_num]
  simp only [div_eq_mul_one_div (localTerm _ x)] at *
  rw [h]
  simp only [sum_range_succ, sum_range_zero, zero_add, hr0, hr1]
  have hy := abs_pow_lt_one hx (by norm_num : 0 < 3)
  rw [localTerm_one', localTerm_neg_one']
  have hx1 : 1 - x ≠ 0 := by
    intro h0; rw [show x = 1 by linarith] at hx; norm_num at hx
  have hx1' : 1 + x ≠ 0 := by
    intro h0; rw [show x = -1 by linarith] at hx; norm_num at hx
  have hx3 : 1 - x ^ 3 ≠ 0 := by
    intro h0; rw [show x ^ 3 = 1 by linarith] at hy; norm_num at hy
  have hx3' : 1 + x ^ 3 ≠ 0 := by
    intro h0; rw [show x ^ 3 = -1 by linarith] at hy; norm_num at hy
  have hx2 : 1 - x ^ 2 ≠ 0 := by linarith [sq_lt_one_of_abs hx]
  have hx6 : 1 - x ^ 6 ≠ 0 := by
    rw [show 1 - x ^ 6 = (1 - x ^ 3) * (1 + x ^ 3) by ring]; exact mul_ne_zero hx3 hx3'
  simp
  field_simp
  ring

end LocalModel
