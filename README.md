# LocalModel

Lean 4 / Mathlib formalization of the local model behind the author's mean values of `L(1, χ)` over characters of fixed order (Papers VI, VII and XI of the series, and the averaging paper). Everything here is a statement about finite averages over roots of unity: no L-function appears. The definitions of [FixedOrderFactor-lean](https://github.com/jkfarland-bot/FixedOrderFactor-lean) (`rootOfUnity`, `localTerm z x = |1 - z x|⁻²`, `muAvg r x`, the mean of `localTerm` over `μ_r`) are copied unchanged into `FixedOrderFactor/`.

`cosetAvg s n k x` is the mean of `|1 - z x|⁻²` over the coset `ρ_{sn}^k μ_s`, that is over the `z` with `z^s = ρ_n^k`; `jointSix x` is the joint sextic factor `(1/6) ∑_j |1 - ζ₆^j x|⁻² / (1 - Re(ζ₆^{3j}) x)`.

## Statements

- `cosetAvg_eq`: for `|x| < 1`, `cosetAvg s n k x = (1 - x^{2s})/(1 - x²) · |1 - ρ_n^k x^s|⁻²` (the coset average).
- `muAvg_tower`: `muAvg (s n) x = (1 - x^{2s})/(1 - x²) · muAvg n (x^s)` (the tower of shadows).
- `weighted_tower`: the same identity with arbitrary partner weights `V(z^s)` (the shadow theorem in the model, factor by factor).
- `cosetAvg_fiber`: for `h ≥ 1`, the means over the two fibers `z^h = ±1` of `μ_{2h}` are `muAvg (2h) x · (1 ± x^h)²/(1 + x^{2h})`.
- `jointSix_eq`: `jointSix x = (1 + 2x⁴ + x⁶)/((1 - x²)²(1 - x⁶))`.
- `quartic_rigidity`: at `χ(q) = ±i` the local factor is `(1 + x²)⁻¹`; at `±1` it is `(1 + x²)/(1 - x²)² · u(±1)` with `u(±1) = (1 ± x)²/(1 + x²)` and `u(1) + u(-1) = 2`.
- `conditioning_factors`: divided by the `μ₄` mean, the local factor at `z` is `r(z²) u(z)` with `r(ε) = (1 + εx²)²/(1 + x⁴)` and `u(±i) = 1`.
- `order_eight_not_rigid`: `ζ₈` and `ζ₈³` lie in the same fiber `z⁴ = -1` but their local factors differ at `x = 1/3`.
- `model_indicator`: for a family `D` of finite sets closed under symmetric difference and a `±1`-valued `f` multiplicative for symmetric difference, `∑_{δ ∈ D} f(δ)` is `|D|` if `f ≡ 1` and `0` otherwise.
- `local_covariance`: for `z` uniform on `μ₄`, `Cov(a, b) = (b₊ - b₋)(a(1) + a(-1) - 2a(i))/8` when `b` depends on `z²`.
- `local_convexity`: `2 localTerm i x < localTerm 1 x + localTerm (-1) x` for `0 < |x| < 1`.
- `prod_correlation`: strict positive correlation of independent local factors passes to finite products.

Toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
python3 check/statements.py
```

No `sorry`, no `native_decide`. Every result depends only on `propext`, `Classical.choice` and `Quot.sound`. The export of `Solution` is accepted by the Lean kernel, nanoda and con-ron.

## Scope and limitations

- The model means are finite averages over roots of unity; the limits over primes that the papers prove (the averaging proposition, Chebotarev, the prime ideal theorem) are not formalized.
- `model_indicator` is stated for an abstract family of finite sets with a multiplicative sign; the identification with `χ_δ(a) ψ_δ(z)` for the conditioned families is documented, not formalized.
- Not formalized: the higher local moments `E|1 - z/q|^{-2k}` (checked in high precision), the joint factors `F_r` for `r ≥ 8` (checked as exact power series to degree 120), and Lemma quad (iii) of the averaging paper (checked for `M = 8, ..., 120`).

## Sources and novelty

The statements come from *A mean value for the relative class numbers of imaginary cyclic quartic fields of prime conductor* (Paper VI of the author's series), *Moments and joint laws of quartic L-values and of characters of order 2^a* (Paper VII of the author's series), *Fixed-order families: local laws, family conditions, and mean values of L(1, chi)* (Paper XI of the author's series), *Mean squares of Dirichlet L-functions at s = 1 over characters of fixed order and over subgroups* (the author's averaging paper). The table of sources, by Lean name, is in `formalization.yaml`. These are elementary identities about averages over roots of unity. The coset average is the partial-fraction argument of FixedOrderFactor applied on a coset; no novelty is claimed for the identities as such. What is offered is the machine-checked form in which the author's papers cite them. A companion paper is in preparation.

## Authorship

The mathematics and the statements are the author's, who chose the scope. The Lean code was drafted and repaired with the help of an AI system (Claude, Anthropic) and is checked by the kernels named above. No external referee has reviewed the formalization. Apache License 2.0.

## Citation

`CITATION.cff` has the entry. The Zenodo DOI is added at the first release.
