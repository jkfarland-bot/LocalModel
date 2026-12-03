module

public import LocalModel.Coset

@[expose] public section

/-! # Rigidity at inert primes, conditioning factors, the conditioned model, local covariance -/

open Real Complex Finset

noncomputable section

namespace LocalModel
open FixedOrderFactor

lemma localTerm_I' (y : ℝ) : localTerm Complex.I y = 1 / (1 + y ^ 2) := by
  simp only [localTerm, Complex.normSq_apply]; congr 1; simp; ring

lemma localTerm_neg_I' (y : ℝ) : localTerm (-Complex.I) y = 1 / (1 + y ^ 2) := by
  simp only [localTerm, Complex.normSq_apply]; congr 1; simp; ring

lemma muAvg_four {x : ℝ} (hx : |x| < 1) :
    muAvg 4 x = (1 + x ^ 4) / ((1 - x ^ 2) * (1 - x ^ 4)) := muAvg_eq' (by norm_num) hx

/-- **Quartic rigidity and the split factors** (Paper VI, Lemma 3.4). At `χ(q) = ±i` the local factor
is `(1 + x²)⁻¹` for both values; at `χ(q) = ±1` it is `(1 + x²)/(1 - x²)² · u(±1)` with
`u(±1) = (1 ± x)²/(1 + x²)`, and `u(1) + u(-1) = 2`. -/
theorem quartic_rigidity' (x : ℝ) (hx : |x| < 1) :
    localTerm Complex.I x = 1 / (1 + x ^ 2) ∧ localTerm (-Complex.I) x = 1 / (1 + x ^ 2) ∧
    localTerm 1 x = (1 + x ^ 2) / (1 - x ^ 2) ^ 2 * ((1 + x) ^ 2 / (1 + x ^ 2)) ∧
    localTerm (-1) x = (1 + x ^ 2) / (1 - x ^ 2) ^ 2 * ((1 - x) ^ 2 / (1 + x ^ 2)) ∧
    (1 + x) ^ 2 / (1 + x ^ 2) + (1 - x) ^ 2 / (1 + x ^ 2) = 2 := by
  have h1 : 1 - x ≠ 0 := by intro h0; rw [show x = 1 by linarith] at hx; norm_num at hx
  have h2 : 1 + x ≠ 0 := by intro h0; rw [show x = -1 by linarith] at hx; norm_num at hx
  have h3 : 1 + x ^ 2 ≠ 0 := by positivity
  have h4 : 1 - x ^ 2 ≠ 0 := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]; exact mul_ne_zero h1 h2
  refine ⟨localTerm_I' x, localTerm_neg_I' x, ?_, ?_, ?_⟩
  · rw [localTerm_one']; field_simp; ring
  · rw [localTerm_neg_one']; field_simp; ring
  · field_simp; ring

/-- **Conditioning factors** (Paper VI, Corollary 3.6(iii)). Divided by the order-four mean, the local
factor at `χ(q) = z` is `r(z²) u(z)`, with `r(ε) = (1 + εx²)²/(1 + x⁴)` (at `x = 1/q`:
`(q² + ε)²/(q⁴ + 1)`) and `u(±i) = 1`. -/
theorem conditioning_factors' {x : ℝ} (hx : |x| < 1) :
    localTerm 1 x / muAvg 4 x = (1 + x ^ 2) ^ 2 / (1 + x ^ 4) * ((1 + x) ^ 2 / (1 + x ^ 2)) ∧
    localTerm (-1) x / muAvg 4 x = (1 + x ^ 2) ^ 2 / (1 + x ^ 4) * ((1 - x) ^ 2 / (1 + x ^ 2)) ∧
    localTerm Complex.I x / muAvg 4 x = (1 - x ^ 2) ^ 2 / (1 + x ^ 4) ∧
    localTerm (-Complex.I) x / muAvg 4 x = (1 - x ^ 2) ^ 2 / (1 + x ^ 4) := by
  have h1 : 1 - x ≠ 0 := by intro h0; rw [show x = 1 by linarith] at hx; norm_num at hx
  have h2 : 1 + x ≠ 0 := by intro h0; rw [show x = -1 by linarith] at hx; norm_num at hx
  have h3 : 1 + x ^ 2 ≠ 0 := by positivity
  have h5 : 1 + x ^ 4 ≠ 0 := by positivity
  have h4 : 1 - x ^ 2 ≠ 0 := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]; exact mul_ne_zero h1 h2
  have h6 : 1 - x ^ 4 ≠ 0 := by
    rw [show 1 - x ^ 4 = (1 - x ^ 2) * (1 + x ^ 2) by ring]; exact mul_ne_zero h4 h3
  rw [muAvg_four hx, localTerm_one', localTerm_neg_one', localTerm_I', localTerm_neg_I']
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · field_simp; ring

lemma rootOfUnity_re (r j : ℕ) : (rootOfUnity r j).re = Real.cos (2 * π * j / r) := by
  rw [rootOfUnity, show 2 * (π : ℂ) * I * j / r = ((2 * π * j / r : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

lemma normSq_rootOfUnity (r j : ℕ) : Complex.normSq (rootOfUnity r j) = 1 := by
  rw [rootOfUnity, show 2 * (π : ℂ) * I * j / r = ((2 * π * j / r : ℝ) : ℂ) * I by push_cast; ring,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

lemma localTerm_unit {z : ℂ} (hz : Complex.normSq z = 1) (x : ℝ) :
    localTerm z x = 1 / (1 - 2 * x * z.re + x ^ 2) := by
  have h := hz; rw [Complex.normSq_apply] at h
  unfold localTerm; congr 1
  rw [Complex.normSq_apply]; simp
  linear_combination x ^ 2 * h

/-- **Rigidity fails at order eight.** `e^{2πi/8}` and `e^{6πi/8}` lie in the same fiber `z⁴ = -1`, yet
their local factors at `x = 1/3` differ. -/
theorem order_eight_not_rigid' :
    rootOfUnity 8 1 ^ 4 = -1 ∧ rootOfUnity 8 3 ^ 4 = -1 ∧
    localTerm (rootOfUnity 8 1) (1 / 3) ≠ localTerm (rootOfUnity 8 3) (1 / 3) := by
  have hpow : ∀ j, rootOfUnity 8 j ^ 4 = rootOfUnity 2 j := fun j =>
    rootOfUnity_mul_pow (s := 4) (n := 2) (by norm_num) (by norm_num) j
  have hr1 : rootOfUnity 2 1 = -1 := by
    simp only [rootOfUnity, Nat.cast_one, mul_one]
    rw [show 2 * (π : ℂ) * I / ((2 : ℕ) : ℂ) = π * I by push_cast; ring, Complex.exp_pi_mul_I]
  have hr3 : rootOfUnity 2 3 = -1 := by
    have h := rootOfUnity_add_mul (s := 1) (n := 2) (by norm_num) (by norm_num) 1 1
    rw [show 1 * 2 = 2 from rfl, show 1 + 2 * 1 = 3 from rfl] at h
    rw [h, hr1]
    have h1 : rootOfUnity 1 1 = 1 := by
      simp only [rootOfUnity, Nat.cast_one, mul_one, div_one]; exact Complex.exp_two_pi_mul_I
    rw [h1, one_mul]
  refine ⟨by rw [hpow, hr1], by rw [hpow, hr3], ?_⟩
  rw [localTerm_unit (normSq_rootOfUnity 8 1), localTerm_unit (normSq_rootOfUnity 8 3),
    rootOfUnity_re, rootOfUnity_re]
  have hc1 : 0 < Real.cos (2 * π * ((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo; push_cast; constructor <;> nlinarith [Real.pi_pos]
  have hc3 : Real.cos (2 * π * ((3 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> push_cast <;> nlinarith [Real.pi_pos]
  intro h
  have hd1 : 0 < 1 - 2 * (1 / 3) * Real.cos (2 * π * ((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) + (1 / 3) ^ 2 := by
    nlinarith [Real.cos_le_one (2 * π * ((1 : ℕ) : ℝ) / ((8 : ℕ) : ℝ))]
  have hd3 : 0 < 1 - 2 * (1 / 3) * Real.cos (2 * π * ((3 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) + (1 / 3) ^ 2 := by
    nlinarith
  rw [div_eq_div_iff hd1.ne' hd3.ne'] at h
  nlinarith

/-- **The conditioned model** (the averaging paper, Lemma 2.2(i)). Let `D` be a finite family of finite
sets closed under symmetric difference and containing `∅`, and `f` a `±1`-valued function on `D` that
is multiplicative for symmetric difference (for example `δ ↦ χ_δ(a) ψ_δ(z)`). Then
`∑_{δ ∈ D} f(δ)` is `|D|` if `f ≡ 1` on `D` and `0` otherwise. -/
theorem model_indicator' {ι : Type*} [DecidableEq ι] (D : Finset (Finset ι))
    (hD : ∀ a ∈ D, ∀ b ∈ D, symmDiff a b ∈ D) (f : Finset ι → ℝ)
    (hf1 : ∀ a ∈ D, f a = 1 ∨ f a = -1)
    (hfmul : ∀ a ∈ D, ∀ b ∈ D, f (symmDiff a b) = f a * f b) :
    ∑ a ∈ D, f a = if ∀ a ∈ D, f a = 1 then (D.card : ℝ) else 0 := by
  split_ifs with h
  · rw [Finset.sum_congr rfl h]; simp
  · push Not at h
    obtain ⟨a0, ha0, hne⟩ := h
    have ha0' : f a0 = -1 := (hf1 a0 ha0).resolve_left hne
    have hS : ∑ a ∈ D, f a = ∑ a ∈ D, f (symmDiff a a0) := by
      refine Finset.sum_nbij' (fun a => symmDiff a a0) (fun a => symmDiff a a0) ?_ ?_ ?_ ?_ ?_
      · intro a ha; exact hD a ha a0 ha0
      · intro a ha; exact hD a ha a0 ha0
      · intro a _; simp [symmDiff_symmDiff_cancel_right]
      · intro a _; simp [symmDiff_symmDiff_cancel_right]
      · intro a _; simp [symmDiff_symmDiff_cancel_right]
    have hS2 : ∑ a ∈ D, f (symmDiff a a0) = -∑ a ∈ D, f a := by
      rw [Finset.sum_congr rfl (fun a ha => hfmul a ha a0 ha0), ← Finset.sum_mul, ha0']; ring
    linarith

/-- **Local covariance** (Paper VII, Lemma 4.6). For `z` uniform on `μ₄`, `a` any function and `b` a
function of `z²`, `Cov(a, b) = (b₊ - b₋)(a(1) + a(-1) - 2a(i))/8` (with `a(i) = a(-i)`). -/
theorem local_covariance' (a1 am ai bp bm : ℝ) :
    ((a1 + am) * bp + 2 * ai * bm) / 4 - (a1 + am + 2 * ai) / 4 * ((bp + bm) / 2) =
      (bp - bm) * (a1 + am - 2 * ai) / 8 := by ring

/-- For `a = |1 - z x|⁻²`, `a(1) + a(-1) > 2 a(i)` when `0 < |x| < 1`. -/
theorem local_convexity' {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    2 * localTerm Complex.I x < localTerm 1 x + localTerm (-1) x := by
  rw [localTerm_I', localTerm_one', localTerm_neg_one']
  have h1 : 0 < 1 - x := by have := neg_abs_le x; have := le_abs_self x; linarith
  have h2 : 0 < 1 + x := by have := neg_abs_le x; linarith
  have hx2 : 0 < x ^ 2 := by positivity
  have h3 : 0 < 1 + x ^ 2 := by positivity
  rw [div_add_div _ _ (by positivity) (by positivity), mul_one_div, div_lt_div_iff₀ h3 (by positivity)]
  nlinarith [mul_pos h1 h2, sq_nonneg (1 - x), sq_nonneg (1 + x), mul_pos hx2 (mul_pos h1 h2)]

/-- **Positive correlation passes to products of independent factors.** If at every prime the
local means satisfy `E[a] E[b] < E[ab]` with `E[a], E[b] > 0`, the same holds for the products over a
nonempty finite set of independent primes. -/
theorem prod_correlation' {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (ea eb eab : ι → ℝ)
    (hpos : ∀ i ∈ S, 0 < ea i ∧ 0 < eb i) (hlt : ∀ i ∈ S, ea i * eb i < eab i) :
    (∏ i ∈ S, ea i) * (∏ i ∈ S, eb i) < ∏ i ∈ S, eab i := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_lt_prod_of_nonempty₀ (fun i hi => mul_pos (hpos i hi).1 (hpos i hi).2) hlt hS

end LocalModel
