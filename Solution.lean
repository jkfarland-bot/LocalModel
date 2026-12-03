module

public import LocalModel

public section

/-! Each theorem below has exactly the statement of its counterpart in `Challenge.lean` and is
proved from the development. -/

open Real Filter Topology Finset

noncomputable section

namespace LocalModel
open FixedOrderFactor


/-- **The coset average.** For `w = e^{2πik/n}`, the average of `|1 - z x|⁻²` over the `s` elements
`z ∈ μ_{sn}` with `z^s = w` is `(1 - x^{2s})/(1 - x²) · |1 - w x^s|⁻²`. -/
theorem cosetAvg_eq {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    cosetAvg s n k x = (1 - x ^ (2 * s)) / (1 - x ^ 2) * localTerm (rootOfUnity n k) (x ^ s) :=
  cosetAvg_eq' hs hn k hx

/-- **The tower identity.** `E_{μ_{sn}}|1 - z x|⁻² = (1 - x^{2s})/(1 - x²) · E_{μ_n}|1 - w x^s|⁻²`. -/
theorem muAvg_tower {s n : ℕ} (hs : 0 < s) (hn : 0 < n) {x : ℝ} (hx : |x| < 1) :
    muAvg (s * n) x = (1 - x ^ (2 * s)) / (1 - x ^ 2) * muAvg n (x ^ s) :=
  muAvg_tower' hs hn hx

/-- **The shadow tower in the model, with partner weights.** For every function `V` of `z^s`, the
average over `μ_{sn}` of `|1 - z x|⁻² V(z^s)` is the average over `w ∈ μ_n` of
`(1 - x^{2s})/(1 - x²) |1 - w x^s|⁻² V(w)`. -/
theorem weighted_tower {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (V : ℂ → ℝ) {x : ℝ} (hx : |x| < 1) :
    (1 / ((s * n : ℕ) : ℝ)) * ∑ j ∈ range (s * n),
        localTerm (rootOfUnity (s * n) j) x * V (rootOfUnity (s * n) j ^ s) =
      (1 / (n : ℝ)) * ∑ k ∈ range n,
        (1 - x ^ (2 * s)) / (1 - x ^ 2) * localTerm (rootOfUnity n k) (x ^ s) *
          V (rootOfUnity n k) :=
  weighted_tower' hs hn V hx

/-- **Fibers of the quadratic character.** For `r = 2h` the two cosets `z^h = ±1` have averages
`muAvg (2h) x · (1 ± x^h)²/(1 + x^{2h})`; at `x = 1/q` the ratio is `(q^h ± 1)²/(q^{2h} + 1)`. -/
theorem cosetAvg_fiber {h : ℕ} (hh : 0 < h) {x : ℝ} (hx : |x| < 1) :
    cosetAvg h 2 0 x = muAvg (h * 2) x * ((1 + x ^ h) ^ 2 / (1 + x ^ (2 * h))) ∧
    cosetAvg h 2 1 x = muAvg (h * 2) x * ((1 - x ^ h) ^ 2 / (1 + x ^ (2 * h))) :=
  cosetAvg_fiber' hh hx

/-- **The joint sextic factor** `F₆(x) = (1 + 2x⁴ + x⁶)/((1 - x²)²(1 - x⁶))`. -/
theorem jointSix_eq {x : ℝ} (hx : |x| < 1) :
    jointSix x = (1 + 2 * x ^ 4 + x ^ 6) / ((1 - x ^ 2) ^ 2 * (1 - x ^ 6)) :=
  jointSix_eq' hx

/-- **Quartic rigidity and the split factors** (Paper VI, Lemma 3.4). At `χ(q) = ±i` the local factor
is `(1 + x²)⁻¹` for both values; at `χ(q) = ±1` it is `(1 + x²)/(1 - x²)² · u(±1)` with
`u(±1) = (1 ± x)²/(1 + x²)`, and `u(1) + u(-1) = 2`. -/
theorem quartic_rigidity (x : ℝ) (hx : |x| < 1) :
    localTerm Complex.I x = 1 / (1 + x ^ 2) ∧ localTerm (-Complex.I) x = 1 / (1 + x ^ 2) ∧
    localTerm 1 x = (1 + x ^ 2) / (1 - x ^ 2) ^ 2 * ((1 + x) ^ 2 / (1 + x ^ 2)) ∧
    localTerm (-1) x = (1 + x ^ 2) / (1 - x ^ 2) ^ 2 * ((1 - x) ^ 2 / (1 + x ^ 2)) ∧
    (1 + x) ^ 2 / (1 + x ^ 2) + (1 - x) ^ 2 / (1 + x ^ 2) = 2 :=
  quartic_rigidity' x hx

/-- **Conditioning factors** (Paper VI, Corollary 3.6(iii)). Divided by the order-four mean, the local
factor at `χ(q) = z` is `r(z²) u(z)`, with `r(ε) = (1 + εx²)²/(1 + x⁴)` (at `x = 1/q`:
`(q² + ε)²/(q⁴ + 1)`) and `u(±i) = 1`. -/
theorem conditioning_factors {x : ℝ} (hx : |x| < 1) :
    localTerm 1 x / muAvg 4 x = (1 + x ^ 2) ^ 2 / (1 + x ^ 4) * ((1 + x) ^ 2 / (1 + x ^ 2)) ∧
    localTerm (-1) x / muAvg 4 x = (1 + x ^ 2) ^ 2 / (1 + x ^ 4) * ((1 - x) ^ 2 / (1 + x ^ 2)) ∧
    localTerm Complex.I x / muAvg 4 x = (1 - x ^ 2) ^ 2 / (1 + x ^ 4) ∧
    localTerm (-Complex.I) x / muAvg 4 x = (1 - x ^ 2) ^ 2 / (1 + x ^ 4) :=
  conditioning_factors' hx

/-- **Rigidity fails at order eight.** `e^{2πi/8}` and `e^{6πi/8}` lie in the same fiber `z⁴ = -1`, yet
their local factors at `x = 1/3` differ. -/
theorem order_eight_not_rigid :
    rootOfUnity 8 1 ^ 4 = -1 ∧ rootOfUnity 8 3 ^ 4 = -1 ∧
    localTerm (rootOfUnity 8 1) (1 / 3) ≠ localTerm (rootOfUnity 8 3) (1 / 3) :=
  order_eight_not_rigid' 

/-- **The conditioned model** (the averaging paper, Lemma 2.2(i)). Let `D` be a finite family of finite
sets closed under symmetric difference and containing `∅`, and `f` a `±1`-valued function on `D` that
is multiplicative for symmetric difference (for example `δ ↦ χ_δ(a) ψ_δ(z)`). Then
`∑_{δ ∈ D} f(δ)` is `|D|` if `f ≡ 1` on `D` and `0` otherwise. -/
theorem model_indicator {ι : Type*} [DecidableEq ι] (D : Finset (Finset ι))
    (hD : ∀ a ∈ D, ∀ b ∈ D, symmDiff a b ∈ D) (f : Finset ι → ℝ)
    (hf1 : ∀ a ∈ D, f a = 1 ∨ f a = -1)
    (hfmul : ∀ a ∈ D, ∀ b ∈ D, f (symmDiff a b) = f a * f b) :
    ∑ a ∈ D, f a = if ∀ a ∈ D, f a = 1 then (D.card : ℝ) else 0 :=
  model_indicator' D hD f hf1 hfmul

/-- **Local covariance** (Paper VII, Lemma 4.6). For `z` uniform on `μ₄`, `a` any function and `b` a
function of `z²`, `Cov(a, b) = (b₊ - b₋)(a(1) + a(-1) - 2a(i))/8` (with `a(i) = a(-i)`). -/
theorem local_covariance (a1 am ai bp bm : ℝ) :
    ((a1 + am) * bp + 2 * ai * bm) / 4 - (a1 + am + 2 * ai) / 4 * ((bp + bm) / 2) =
      (bp - bm) * (a1 + am - 2 * ai) / 8 :=
  local_covariance' a1 am ai bp bm

/-- For `a = |1 - z x|⁻²`, `a(1) + a(-1) > 2 a(i)` when `0 < |x| < 1`. -/
theorem local_convexity {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    2 * localTerm Complex.I x < localTerm 1 x + localTerm (-1) x :=
  local_convexity' hx0 hx

/-- **Positive correlation passes to products of independent factors.** If at every prime the
local means satisfy `E[a] E[b] < E[ab]` with `E[a], E[b] > 0`, the same holds for the products over a
nonempty finite set of independent primes. -/
theorem prod_correlation {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (ea eb eab : ι → ℝ)
    (hpos : ∀ i ∈ S, 0 < ea i ∧ 0 < eb i) (hlt : ∀ i ∈ S, ea i * eb i < eab i) :
    (∏ i ∈ S, ea i) * (∏ i ∈ S, eb i) < ∏ i ∈ S, eab i :=
  prod_correlation' S hS ea eb eab hpos hlt

end LocalModel
