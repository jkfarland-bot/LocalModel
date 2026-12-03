module

public import Mathlib

@[expose] public section

/-!
# The local model of fixed-order families (record E1)

Statement surface for the Palomar registry. The definitions are copied verbatim from the
development: `FixedOrderFactor/Defs.lean` (copied unchanged from the posted FixedOrderFactor
release v1.2.2) and `LocalModel/Defs.lean`. Each theorem is stated with `sorry`;
`Solution.lean` proves it with the same name and type.

* E1.1 the coset average and the tower: `cosetAvg_eq`, `muAvg_tower`, `weighted_tower`.
* E1.2 the two fibers over `±1`: `cosetAvg_fiber`.
* E1.3 the joint sextic factor: `jointSix_eq`.
* E1.4 rigidity at order four and its failure at order eight: `quartic_rigidity`,
  `conditioning_factors`, `order_eight_not_rigid`.
* E1.5 the conditioned model: `model_indicator`.
* E1.6 local covariance: `local_covariance`, `local_convexity`, `prod_correlation`.
-/

open Real Filter Topology Finset

noncomputable section

namespace FixedOrderFactor


/-- `n` is divisible by no prime of `N`. -/
def PrimeTo (N : Finset Nat.Primes) (n : ℕ) : Prop := ∀ q ∈ N, ¬ (q : ℕ) ∣ n

instance instDecidablePrimeTo (N : Finset Nat.Primes) : DecidablePred (PrimeTo N) :=
  fun n => inferInstanceAs (Decidable (∀ q ∈ N, ¬ (q : ℕ) ∣ n))

/-- `ζ(s)` with the Euler factors at the primes of `N` removed, as a series over `n ≥ 1`. -/
def zetaN (N : Finset Nat.Primes) (s : ℕ) : ℝ :=
  ∑' n : ℕ, if 0 < n ∧ PrimeTo N n then 1 / (n : ℝ) ^ s else 0

/-- The correction factor `ζ^{(N)}(r)² / ζ^{(N)}(2r)`. -/
def correctionFactor (N : Finset Nat.Primes) (r : ℕ) : ℝ :=
  zetaN N r ^ 2 / zetaN N (2 * r)

/-- The `j`-th power of the standard primitive `r`-th root of unity. -/
def rootOfUnity (r j : ℕ) : ℂ := Complex.exp (2 * π * Complex.I * j / r)

/-- The local factor `|1 - z x|⁻²`. -/
def localTerm (z : ℂ) (x : ℝ) : ℝ := 1 / Complex.normSq (1 - z * x)

/-- The average of `|1 - z x|⁻²` over the `r`-th roots of unity `z`. -/
def muAvg (r : ℕ) (x : ℝ) : ℝ := (1 / r) * ∑ j ∈ Finset.range r, localTerm (rootOfUnity r j) x

/-- The truncated random model: the average, over independent choices of an `r`-th root of unity
`z_q` at each prime `q ∈ S`, of `∏_{q ∈ S} |1 - z_q/q|⁻²`. -/
def modelMean (r : ℕ) (S : Finset Nat.Primes) : ℝ :=
  (1 / (r : ℝ) ^ S.card) * ∑ z : S → Fin r,
    ∏ q : S, localTerm (rootOfUnity r (z q)) (1 / ((q : Nat.Primes) : ℝ))

/-- The primes `q ≤ Y` outside `N`. -/
def primesUpTo (N : Finset Nat.Primes) (Y : ℕ) : Finset Nat.Primes :=
  ((Finset.range (Y + 1)).preimage (fun q : Nat.Primes => (q : ℕ))
    Nat.Primes.coe_nat_injective.injOn).filter (· ∉ N)

/-- The prime `2` as an element of `Nat.Primes`. -/
def two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The square-root count `β(M, a, s)`: the number of `0 ≤ x < M` prime to `M` with
`x² ≡ a (mod M)` and `x ≡ -1 (mod s)`. It is defined for all `M` and `s` as a count over these
representatives; it is `0` at `M = 0`. For `M > 0` and `s ∣ M` it counts the residue classes
`y ∈ (ℤ/M)ˣ` with `y² = a` and `y ≡ -1 (mod s)` (`sqrtCount_eq_card_zmod`), and only then does it
carry the reading as the prime-square term of the Chebyshev bias (`sum_orbitAvg_square`). -/
def sqrtCount (M a s : ℕ) : ℕ :=
  ((Finset.range M).filter fun x => Nat.Coprime x M ∧ x ^ 2 % M = a % M ∧ s ∣ x + 1).card

/-- The orbit average `ϱ_s(t) = φ(s)⁻¹ ∑_{u ∈ (ℤ/s)ˣ} e^{2πi ut/s}` of a character of order `s`
evaluated at an element whose `s`-th power residue symbol is `e^{2πit/s}`. -/
def orbitAvg (s t : ℕ) : ℂ :=
  (1 / (s.totient : ℂ)) * ∑ u ∈ (Finset.range s).filter s.Coprime, rootOfUnity s (u * t)

end FixedOrderFactor

namespace LocalModel

open FixedOrderFactor

/-- The average of `|1 - z x|⁻²` over the `s` elements `z` of `μ_{sn}` with `z^s = e^{2πik/n}`. -/
def cosetAvg (s n k : ℕ) (x : ℝ) : ℝ :=
  (1 / (s : ℝ)) * ∑ i ∈ Finset.range s, localTerm (rootOfUnity (s * n) (k + n * i)) x

/-- The joint sextic factor `(1/6) ∑_{z ∈ μ₆} |1 - z x|⁻² (1 - z³ x)⁻¹`; here `z³ = ±1` is real. -/
def jointSix (x : ℝ) : ℝ :=
  (1 / ((6 : ℕ) : ℝ)) * ∑ j ∈ Finset.range 6,
    localTerm (rootOfUnity 6 j) x / (1 - (rootOfUnity 6 j ^ 3).re * x)

end LocalModel

namespace LocalModel
open FixedOrderFactor


/-- **The coset average.** For `w = e^{2πik/n}`, the average of `|1 - z x|⁻²` over the `s` elements
`z ∈ μ_{sn}` with `z^s = w` is `(1 - x^{2s})/(1 - x²) · |1 - w x^s|⁻²`. -/
theorem cosetAvg_eq {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    cosetAvg s n k x = (1 - x ^ (2 * s)) / (1 - x ^ 2) * localTerm (rootOfUnity n k) (x ^ s) := sorry

/-- **The tower identity.** `E_{μ_{sn}}|1 - z x|⁻² = (1 - x^{2s})/(1 - x²) · E_{μ_n}|1 - w x^s|⁻²`. -/
theorem muAvg_tower {s n : ℕ} (hs : 0 < s) (hn : 0 < n) {x : ℝ} (hx : |x| < 1) :
    muAvg (s * n) x = (1 - x ^ (2 * s)) / (1 - x ^ 2) * muAvg n (x ^ s) := sorry

/-- **The shadow tower in the model, with partner weights.** For every function `V` of `z^s`, the
average over `μ_{sn}` of `|1 - z x|⁻² V(z^s)` is the average over `w ∈ μ_n` of
`(1 - x^{2s})/(1 - x²) |1 - w x^s|⁻² V(w)`. -/
theorem weighted_tower {s n : ℕ} (hs : 0 < s) (hn : 0 < n) (V : ℂ → ℝ) {x : ℝ} (hx : |x| < 1) :
    (1 / ((s * n : ℕ) : ℝ)) * ∑ j ∈ range (s * n),
        localTerm (rootOfUnity (s * n) j) x * V (rootOfUnity (s * n) j ^ s) =
      (1 / (n : ℝ)) * ∑ k ∈ range n,
        (1 - x ^ (2 * s)) / (1 - x ^ 2) * localTerm (rootOfUnity n k) (x ^ s) *
          V (rootOfUnity n k) := sorry

/-- **Fibers of the quadratic character.** For `r = 2h` the two cosets `z^h = ±1` have averages
`muAvg (2h) x · (1 ± x^h)²/(1 + x^{2h})`; at `x = 1/q` the ratio is `(q^h ± 1)²/(q^{2h} + 1)`. -/
theorem cosetAvg_fiber {h : ℕ} (hh : 0 < h) {x : ℝ} (hx : |x| < 1) :
    cosetAvg h 2 0 x = muAvg (h * 2) x * ((1 + x ^ h) ^ 2 / (1 + x ^ (2 * h))) ∧
    cosetAvg h 2 1 x = muAvg (h * 2) x * ((1 - x ^ h) ^ 2 / (1 + x ^ (2 * h))) := sorry

/-- **The joint sextic factor** `F₆(x) = (1 + 2x⁴ + x⁶)/((1 - x²)²(1 - x⁶))`. -/
theorem jointSix_eq {x : ℝ} (hx : |x| < 1) :
    jointSix x = (1 + 2 * x ^ 4 + x ^ 6) / ((1 - x ^ 2) ^ 2 * (1 - x ^ 6)) := sorry

/-- **Quartic rigidity and the split factors** (Paper VI, Lemma 3.4). At `χ(q) = ±i` the local factor
is `(1 + x²)⁻¹` for both values; at `χ(q) = ±1` it is `(1 + x²)/(1 - x²)² · u(±1)` with
`u(±1) = (1 ± x)²/(1 + x²)`, and `u(1) + u(-1) = 2`. -/
theorem quartic_rigidity (x : ℝ) (hx : |x| < 1) :
    localTerm Complex.I x = 1 / (1 + x ^ 2) ∧ localTerm (-Complex.I) x = 1 / (1 + x ^ 2) ∧
    localTerm 1 x = (1 + x ^ 2) / (1 - x ^ 2) ^ 2 * ((1 + x) ^ 2 / (1 + x ^ 2)) ∧
    localTerm (-1) x = (1 + x ^ 2) / (1 - x ^ 2) ^ 2 * ((1 - x) ^ 2 / (1 + x ^ 2)) ∧
    (1 + x) ^ 2 / (1 + x ^ 2) + (1 - x) ^ 2 / (1 + x ^ 2) = 2 := sorry

/-- **Conditioning factors** (Paper VI, Corollary 3.6(iii)). Divided by the order-four mean, the local
factor at `χ(q) = z` is `r(z²) u(z)`, with `r(ε) = (1 + εx²)²/(1 + x⁴)` (at `x = 1/q`:
`(q² + ε)²/(q⁴ + 1)`) and `u(±i) = 1`. -/
theorem conditioning_factors {x : ℝ} (hx : |x| < 1) :
    localTerm 1 x / muAvg 4 x = (1 + x ^ 2) ^ 2 / (1 + x ^ 4) * ((1 + x) ^ 2 / (1 + x ^ 2)) ∧
    localTerm (-1) x / muAvg 4 x = (1 + x ^ 2) ^ 2 / (1 + x ^ 4) * ((1 - x) ^ 2 / (1 + x ^ 2)) ∧
    localTerm Complex.I x / muAvg 4 x = (1 - x ^ 2) ^ 2 / (1 + x ^ 4) ∧
    localTerm (-Complex.I) x / muAvg 4 x = (1 - x ^ 2) ^ 2 / (1 + x ^ 4) := sorry

/-- **Rigidity fails at order eight.** `e^{2πi/8}` and `e^{6πi/8}` lie in the same fiber `z⁴ = -1`, yet
their local factors at `x = 1/3` differ. -/
theorem order_eight_not_rigid :
    rootOfUnity 8 1 ^ 4 = -1 ∧ rootOfUnity 8 3 ^ 4 = -1 ∧
    localTerm (rootOfUnity 8 1) (1 / 3) ≠ localTerm (rootOfUnity 8 3) (1 / 3) := sorry

/-- **The conditioned model** (the averaging paper, Lemma 2.2(i)). Let `D` be a finite family of finite
sets closed under symmetric difference and containing `∅`, and `f` a `±1`-valued function on `D` that
is multiplicative for symmetric difference (for example `δ ↦ χ_δ(a) ψ_δ(z)`). Then
`∑_{δ ∈ D} f(δ)` is `|D|` if `f ≡ 1` on `D` and `0` otherwise. -/
theorem model_indicator {ι : Type*} [DecidableEq ι] (D : Finset (Finset ι))
    (hD : ∀ a ∈ D, ∀ b ∈ D, symmDiff a b ∈ D) (f : Finset ι → ℝ)
    (hf1 : ∀ a ∈ D, f a = 1 ∨ f a = -1)
    (hfmul : ∀ a ∈ D, ∀ b ∈ D, f (symmDiff a b) = f a * f b) :
    ∑ a ∈ D, f a = if ∀ a ∈ D, f a = 1 then (D.card : ℝ) else 0 := sorry

/-- **Local covariance** (Paper VII, Lemma 4.6). For `z` uniform on `μ₄`, `a` any function and `b` a
function of `z²`, `Cov(a, b) = (b₊ - b₋)(a(1) + a(-1) - 2a(i))/8` (with `a(i) = a(-i)`). -/
theorem local_covariance (a1 am ai bp bm : ℝ) :
    ((a1 + am) * bp + 2 * ai * bm) / 4 - (a1 + am + 2 * ai) / 4 * ((bp + bm) / 2) =
      (bp - bm) * (a1 + am - 2 * ai) / 8 := sorry

/-- For `a = |1 - z x|⁻²`, `a(1) + a(-1) > 2 a(i)` when `0 < |x| < 1`. -/
theorem local_convexity {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    2 * localTerm Complex.I x < localTerm 1 x + localTerm (-1) x := sorry

/-- **Positive correlation passes to products of independent factors.** If at every prime the
local means satisfy `E[a] E[b] < E[ab]` with `E[a], E[b] > 0`, the same holds for the products over a
nonempty finite set of independent primes. -/
theorem prod_correlation {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (ea eb eab : ι → ℝ)
    (hpos : ∀ i ∈ S, 0 < ea i ∧ 0 < eb i) (hlt : ∀ i ∈ S, ea i * eb i < eab i) :
    (∏ i ∈ S, ea i) * (∏ i ∈ S, eb i) < ∏ i ∈ S, eab i := sorry

end LocalModel
