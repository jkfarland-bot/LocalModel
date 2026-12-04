# LocalModel

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24808629.svg)](https://doi.org/10.5281/zenodo.24808629)

Lean 4 / Mathlib formalization of the finite part of the author's mean values of `L(1, χ)` over characters of fixed order: the local model, a statement about finite averages over roots of unity, and every closed-form constant that the model produces, as identities of Euler products (`HasProd` over the primes) or of rationals, with the elementary character lemmas that decide which constant applies to a family. No L-function appears. The definitions of [FixedOrderFactor-lean](https://github.com/jkfarland-bot/FixedOrderFactor-lean) (`rootOfUnity`, `localTerm z x = |1 - z x|⁻²`, `muAvg r x`, `zetaN`, `correctionFactor`) are copied unchanged into `FixedOrderFactor/`; `LocalModel/Bernoulli.lean` adds the Bernoulli numbers `B₉` to `B₃₂`.

`cosetAvg s n k x` is the mean of `|1 - z x|⁻²` over the coset `ρ_{sn}^k μ_s`, that is over the `z` with `z^s = ρ_n^k`; `jointSix x` is the joint sextic factor `(1/6) ∑_j |1 - ζ₆^j x|⁻² / (1 - Re(ζ₆^{3j}) x)`. `fiberFactor r q ε = (q^{r/2} + ε)²/(q^r + 1)`, `kappa r q = 2q^{r/2}/(q^r + 1)`, `familyConst N T r` the family constant over the primes outside `N` with the fixed signs on `T`, `towerConst a` the constant `C_a` of the level `2^a`, and `Csub m` the subgroup constant.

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
- `local_convexity`: `2 localTerm i x < localTerm 1 x + localTerm (-1) x` for `0 < |x| < 1`.
- `hasProd_shadow`: `∏_{q ≥ 3} (1 + q⁻⁴)/(1 - q⁻⁴)² = 35π⁴/3264`.
- `hasProd_one_add_sq`: `∏_{q ≥ 3} (1 + q⁻²) = 12/π²`.
- `shadow_constants`: `7π⁴/1020`, `7/136`, the shadow normalization, `50/41`, `32/41`, `175/2788` and `28/697`.
- `fiberFactor_eq`: `fiberFactor r q ε = 1 + ε κ_q` for `ε = ±1` and even `r`.
- `fiberFactor_avg`: the two fiber factors average to `1`.
- `hasProd_familyModel`: the Euler product of the family model with the fixed signs.
- `familyConst_rat`: for even `r` the family constant is a rational multiple of `ζ(2)`.
- `correctionFactor_list`: `700/697`, `252252/252215`, `1859715/1859138`.
- `louboutin_normalized`: `35π²/272`, `700π²/6273`, `28028π²/252215`.
- `fiber_values`: the fiber factors `9/17`, `25/17`, `81/65`, `49/65`, `289/257`.
- `even_family_constants`: `4`, `4/9`, `20/9`, `175/612`, `35/68`, `35/612` (the `9 : 1` split), `7/36`, `35/136` and the factor `5`.
- `hasProd_odd_zeta_two`: `∏_{q ≥ 3} (1 - q⁻²)⁻¹ = π²/8`.
- `hasProd_odd_mean_square`: the odd-prime mean square `3π²/16`.
- `hasProd_twoclass_denominator`: the product of the two-class denominators `768/π⁶`.
- `twoclass_local_mean`: the two-class local mean as a rational function.
- `twoclass_means`: `π/4`, `3/4`, `π²/24`, `π²/48`.
- `hasProd_tower`: the Euler product of the level `2^a`.
- `towerConst_eq`: `C_a = (1/6) ζ(2^a)²/ζ(2^{a+1}) · f_{2^{a-1}}(2)/f_{2^a}(2)`.
- `towerConst_three`: `C₃ = 702559/3718276`.
- `tendsto_towerConst`: `C_a → 1/6`.
- `kappa_values`: `κ₃ = 3/5`, `κ₇ = 7/25` at `r = 2`.
- `fortytwo_constants`: `73π²/150`, `26π²/75` and the ratio `73/52` for `M = 42`.
- `mulChar_apply_neg_one`: `χ(-1) = (-1)^{(p-1)/ord χ}` modulo an odd prime.
- `oddFamily_legendre_odd`: the fixed odd primes of the odd family, by quadratic reciprocity.
- `oddFamily_legendre_two`: the value of `(2/p)` on the odd family.
- `mulChar_neg_one_iff`: a character trivial on the subgroup of index `m` is odd iff `v₂(ord χ) = v₂(m)`.
- `card_odd_chars`: there are `m/2` odd characters trivial on the subgroup of index `m`.
- `sum_totient_two_adic`: `∑_{e ∣ m, v₂(e) = v₂(m)} φ(e) = m/2`.
- `Csub_rat`: `C_sub(m) ∈ π² ℚ` for every even `m`.
- `Csub_four`: `C_sub(4) = 7π²/68`.
- `towerConst_four`: `C₄ = 339472339126043743/2020983092312954116`.

Toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
python3 check/statements.py
```

No `sorry`, no `native_decide`. Every result depends only on `propext`, `Classical.choice` and `Quot.sound`. The export of `Solution` is accepted by the Lean kernel, nanoda and con-ron.

## Scope and limitations

- The model means are finite averages over roots of unity; the limits over primes (the averaging proposition, Chebotarev, the prime ideal theorem) are not formalized.
- `model_indicator` is stated for an abstract family of finite sets with a multiplicative sign; the identification with `χ_δ(a) ψ_δ(z)` for the conditioned families is documented, not formalized.
- Not formalized: the higher local moments `E|1 - z/q|^{-2k}` (checked in high precision), the joint factors `F_r` for `r ≥ 8` (checked as exact power series to degree 120), and the structure of the square classes of the conditioned model (checked for `M = 8, ..., 120`).
- Every constant is an identity of Euler products or of rationals; that these products are the limits of the mean values over primes is not proved here.
- The character lemmas are stated for characters modulo a prime (`MulChar (ZMod p) ℂ`); the decomposition by order is stated through orders and counts.
- The local covariance identity and the passage of positive correlation to products are proved in the development (`local_covariance'`, `prod_correlation'`) but are not among the compared statements; only `local_convexity`, which decides the sign, is.

## Sources and novelty

The statements, with proofs that follow the formal ones, are in the companion paper *The local model and the constants of fixed-order mean values of L(1, chi), formalized in Lean* ([10.5281/zenodo.24808883](https://doi.org/10.5281/zenodo.24808883)), which also gives the correspondence with the Lean names. These are elementary identities about averages over roots of unity. The coset average is the partial-fraction argument of FixedOrderFactor applied on a coset; no novelty is claimed for the identities as such. What is offered is the machine-checked form. The constants are the author's; each is a finite computation from `ζ(2k) ∈ π^{2k} ℚ` and FixedOrderFactor's Euler products. The character lemmas are classical. What is offered is the checked list.

## Authorship

The mathematics and the statements are the author's, who chose the scope. The Lean code was drafted and repaired with the help of an AI system (Claude, Anthropic) and is checked by the kernels named above. No external referee has reviewed the formalization. Apache License 2.0.

## Citation

Cite all versions with [10.5281/zenodo.24808629](https://doi.org/10.5281/zenodo.24808629), or v1.0.0 with
[10.5281/zenodo.24808630](https://doi.org/10.5281/zenodo.24808630). `CITATION.cff` has the full entry.

The companion paper, *The local model and the constants of fixed-order mean values of L(1, χ), formalized in Lean*, is [10.5281/zenodo.24808883](https://doi.org/10.5281/zenodo.24808883) (v1.0:
[10.5281/zenodo.24808884](https://doi.org/10.5281/zenodo.24808884)).
