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

/-- **Quartic rigidity and the split factors** (companion paper, Theorem 4.1). At `χ(q) = ±i` the local factor
is `(1 + x²)⁻¹` for both values; at `χ(q) = ±1` it is `(1 + x²)/(1 - x²)² · u(±1)` with
`u(±1) = (1 ± x)²/(1 + x²)`, and `u(1) + u(-1) = 2`. -/
theorem quartic_rigidity (x : ℝ) (hx : |x| < 1) :
    localTerm Complex.I x = 1 / (1 + x ^ 2) ∧ localTerm (-Complex.I) x = 1 / (1 + x ^ 2) ∧
    localTerm 1 x = (1 + x ^ 2) / (1 - x ^ 2) ^ 2 * ((1 + x) ^ 2 / (1 + x ^ 2)) ∧
    localTerm (-1) x = (1 + x ^ 2) / (1 - x ^ 2) ^ 2 * ((1 - x) ^ 2 / (1 + x ^ 2)) ∧
    (1 + x) ^ 2 / (1 + x ^ 2) + (1 - x) ^ 2 / (1 + x ^ 2) = 2 :=
  quartic_rigidity' x hx

/-- **Conditioning factors** (companion paper, Corollary 4.2). Divided by the order-four mean, the local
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

/-- **The conditioned model** (companion paper, Theorem 5.1). Let `D` be a finite family of finite
sets closed under symmetric difference and containing `∅`, and `f` a `±1`-valued function on `D` that
is multiplicative for symmetric difference (for example `δ ↦ χ_δ(a) ψ_δ(z)`). Then
`∑_{δ ∈ D} f(δ)` is `|D|` if `f ≡ 1` on `D` and `0` otherwise. -/
theorem model_indicator {ι : Type*} [DecidableEq ι] (D : Finset (Finset ι))
    (hD : ∀ a ∈ D, ∀ b ∈ D, symmDiff a b ∈ D) (f : Finset ι → ℝ)
    (hf1 : ∀ a ∈ D, f a = 1 ∨ f a = -1)
    (hfmul : ∀ a ∈ D, ∀ b ∈ D, f (symmDiff a b) = f a * f b) :
    ∑ a ∈ D, f a = if ∀ a ∈ D, f a = 1 then (D.card : ℝ) else 0 :=
  model_indicator' D hD f hf1 hfmul

/-- For `a = |1 - z x|⁻²`, `a(1) + a(-1) > 2 a(i)` when `0 < |x| < 1`. -/
theorem local_convexity {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    2 * localTerm Complex.I x < localTerm 1 x + localTerm (-1) x :=
  local_convexity' hx0 hx

/-- `∏_{q ≥ 3} (1 + q⁻⁴)/(1 - q⁻⁴)² = 35π⁴/3264`, so that with the factor `16/25` at `2` the model
mean of `L(2, χ_p)²` over `p ≡ 5 (mod 8)` is `7π⁴/1020`. -/
theorem hasProd_shadow :
    HasProd (fun q : {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)} =>
        (1 + (1 / (q : ℝ)) ^ 4) / (1 - (1 / (q : ℝ)) ^ 4) ^ 2) (35 * π ^ 4 / 3264) :=
  hasProd_shadow' 

/-- `∏_{q ≥ 3} (1 + q⁻²) = 12/π²`. -/
theorem hasProd_one_add_sq :
    HasProd (fun q : {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)} =>
        1 + (1 / (q : ℝ)) ^ 2) (12 / π ^ 2) :=
  hasProd_one_add_sq' 

/-- The constants of the quadratic shadow (companion paper, Proposition 6.1): the model mean `7π⁴/1020` of
`L(2, χ_p)²`, the shadow mean `7/136`, the normalization of the shadow, the conditioning factors
`50/41` and `32/41` at `q = 3`, and the conditional means `175/2788` and `28/697`. -/
theorem shadow_constants :
    (16 / 25 : ℝ) * (35 * π ^ 4 / 3264) = 7 * π ^ 4 / 1020 ∧
    15 / (2 * π ^ 4) * (7 * π ^ 4 / 1020) = 7 / 136 ∧
    15 / (2 * π ^ 4) * (16 / 25) * (π ^ 2 / 12) = 1 / (2 * π ^ 2) * (4 / 5) ∧
    fiberFactor 4 3 1 = 50 / 41 ∧ fiberFactor 4 3 (-1) = 32 / 41 ∧
    (7 : ℝ) / 136 * (50 / 41) = 175 / 2788 ∧ (7 : ℝ) / 136 * (32 / 41) = 28 / 697 :=
  shadow_constants' 

/-- For even `r`, `fiberFactor r q ε = 1 + ε κ_q` when `ε = ±1`; the two values average to `1`. -/
theorem fiberFactor_eq {r : ℕ} (hr : Even r) {q ε : ℝ} (hq : 0 < q) (hε : ε ^ 2 = 1) :
    fiberFactor r q ε = 1 + ε * kappa r q :=
  fiberFactor_eq' hr hq hε

theorem fiberFactor_avg {r : ℕ} (hr : Even r) {q : ℝ} (hq : 0 < q) :
    (fiberFactor r q 1 + fiberFactor r q (-1)) / 2 = 1 :=
  fiberFactor_avg' hr hq

/-- **The family model.** The product over the primes outside `N` of the local means of the family
model is the family constant. -/
theorem hasProd_familyModel (N T : Finset Nat.Primes) {r : ℕ} (hr : 2 ≤ r)
    (ε : Nat.Primes → ℝ) :
    HasProd (fun q : {q : Nat.Primes // q ∉ N} => familyModel T r ε q)
      (familyConst N T r ε) :=
  hasProd_familyModel' N T hr ε

/-- For even `r` and `ε = ±1` the family constant is a rational multiple of `ζ^{(N)}(2)`. -/
theorem familyConst_rat (N T : Finset Nat.Primes) {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r)
    (ε : Nat.Primes → ℤ) :
    ∃ c : ℚ, familyConst N T r (fun q => (ε q : ℝ)) = c * zetaN N 2 :=
  familyConst_rat' N T hr hr2 ε

theorem correctionFactor_list :
    correctionFactor {two, three} 4 = 700 / 697 ∧
    correctionFactor {two, three} 6 = 252252 / 252215 ∧
    correctionFactor {two} 8 = 1859715 / 1859138 :=
  correctionFactor_list' 

/-- The quartic and sextic odd-character means in Louboutin's normalization. -/
theorem louboutin_normalized :
    zetaN {two} 2 * correctionFactor {two} 4 = 35 * π ^ 2 / 272 ∧
    zetaN {two, three} 2 * correctionFactor {two, three} 4 = 700 * π ^ 2 / 6273 ∧
    zetaN {two, three} 2 * correctionFactor {two, three} 6 = 28028 * π ^ 2 / 252215 :=
  louboutin_normalized' 

theorem fiber_values :
    fiberFactor 4 2 (-1) = 9 / 17 ∧ fiberFactor 4 2 1 = 25 / 17 ∧
    fiberFactor 6 2 1 = 81 / 65 ∧ fiberFactor 6 2 (-1) = 49 / 65 ∧
    fiberFactor 8 2 1 = 289 / 257 :=
  fiber_values' 

theorem even_family_constants :
    localTerm 1 (1 / 2) = 4 ∧ localTerm (-1) (1 / 2) = 4 / 9 ∧
    (localTerm 1 (1 / 2) + localTerm (-1) (1 / 2)) / 2 = 20 / 9 ∧
    20 / 9 * (zetaN {two} 2 * correctionFactor {two} 4) / π ^ 2 = 175 / 612 ∧
    4 * (zetaN {two} 2 * correctionFactor {two} 4) / π ^ 2 = 35 / 68 ∧
    4 / 9 * (zetaN {two} 2 * correctionFactor {two} 4) / π ^ 2 = 35 / 612 ∧
    ((175 : ℝ) / 612 + 7 / 68) / 2 = zetaN ∅ 2 * correctionFactor ∅ 4 / π ^ 2 ∧
    2 * (zetaN {two} 2 * correctionFactor {two} 4) / π ^ 2 = 35 / 136 ∧
    (4 : ℝ) * (5 / 4) * (7 / 136) = 35 / 136 :=
  even_family_constants' 

theorem hasProd_odd_zeta_two :
    HasProd (fun q : {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)} =>
        (1 - (1 / (q : ℝ)) ^ 2)⁻¹) (π ^ 2 / 8) :=
  hasProd_odd_zeta_two' 

theorem hasProd_odd_mean_square :
    HasProd (fun q : {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)} =>
        (1 + (1 / (q : ℝ)) ^ 2) / (1 - (1 / (q : ℝ)) ^ 2) ^ 2) (3 * π ^ 2 / 16) :=
  hasProd_odd_mean_square' 

theorem hasProd_twoclass_denominator :
    HasProd (fun q : {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)} =>
        (1 - (1 / (q : ℝ)) ^ 2) * (1 - (1 / (q : ℝ)) ^ 4)) (768 / π ^ 6) :=
  hasProd_twoclass_denominator' 

/-- The local mean of `|1 - z/q|⁻² (1 - c z²/q)⁻¹` over the fourth roots of unity, with `x = c/q`. -/
theorem twoclass_local_mean {y c : ℝ} (hy : |y| < 1) (hc : c = 1 ∨ c = -1) :
    (localTerm 1 y / (1 - c * y) + localTerm (-1) y / (1 - c * y) +
      localTerm Complex.I y / (1 + c * y) + localTerm (-Complex.I) y / (1 + c * y)) / 4 =
    (1 + (c * y) ^ 2 * (1 + c * y) / (1 - c * y)) /
      ((1 - (c * y) ^ 2) ^ 2 * (1 + (c * y) ^ 2)) :=
  twoclass_local_mean' hy hc

theorem twoclass_means :
    2 / π * (π ^ 2 / 8) = π / 4 ∧ (2 / π) ^ 2 * (3 * π ^ 2 / 16) = 3 / 4 ∧
    1 / 2 * (2 / 3) * (π ^ 2 / 8) = π ^ 2 / 24 ∧
    1 / 4 * (2 / 3) ^ 2 * (3 * π ^ 2 / 16) = π ^ 2 / 48 :=
  twoclass_means' 

theorem hasProd_tower {a : ℕ} (ha : 1 ≤ a) :
    HasProd (fun q : {q : Nat.Primes // q ∉ ({two} : Finset Nat.Primes)} =>
        muAvg (2 ^ a) (1 / (q : ℝ))) (zetaN {two} 2 * correctionFactor {two} (2 ^ a)) :=
  hasProd_tower' ha

theorem towerConst_eq {a : ℕ} (ha : 1 ≤ a) :
    towerConst a = 1 / 6 * correctionFactor ∅ (2 ^ a) * muAvg (2 ^ (a - 1)) (1 / 2) /
      muAvg (2 ^ a) (1 / 2) :=
  towerConst_eq' ha

theorem towerConst_three : towerConst 3 = 702559 / 3718276 :=
  towerConst_three' 

theorem tendsto_towerConst : Tendsto towerConst atTop (𝓝 (1 / 6)) :=
  tendsto_towerConst' 

theorem kappa_values : kappa 2 3 = 3 / 5 ∧ kappa 2 7 = 7 / 25 :=
  kappa_values' 

/-- For `r = 2` and `M = 42` the congruence fixes `(21/p)` but neither `(3/p)` nor `(7/p)`; the two
model means are `ζ(2) ζ(2)²/ζ(4) (1 ± κ₃κ₇)`, namely `73π²/150` and `26π²/75`, with ratio `73/52`. -/
theorem fortytwo_constants :
    zetaN ∅ 2 * correctionFactor ∅ 2 * (1 + kappa 2 3 * kappa 2 7) = 73 * π ^ 2 / 150 ∧
    zetaN ∅ 2 * correctionFactor ∅ 2 * (1 - kappa 2 3 * kappa 2 7) = 26 * π ^ 2 / 75 ∧
    (1 + kappa 2 3 * kappa 2 7) / (1 - kappa 2 3 * kappa 2 7) = 73 / 52 :=
  fortytwo_constants' 

/-- **Parity.** `χ(-1) = (-1)^{(p-1)/ord χ}` for every character modulo an odd prime. -/
theorem mulChar_apply_neg_one {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (χ : MulChar (ZMod p) ℂ) : χ (-1) = (-1) ^ ((p - 1) / orderOf χ) :=
  mulChar_apply_neg_one' hp2 χ

/-- **The odd fixed primes.** On `p ≡ 1 + r (mod 2r)`, for an odd prime `q ∣ r`,
`(q/p) = 1` if `4 ∣ r` and `(-1)^{(q-1)/2}` if `r ≡ 2 (mod 4)`. -/
theorem oddFamily_legendre_odd {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hq2 : q ≠ 2)
    (hqr : q ∣ r) (hr : Even r) (hr0 : 0 < r) (hpr : p % (2 * r) = (1 + r) % (2 * r)) :
    legendreSym p q = if 4 ∣ r then 1 else (-1) ^ (q / 2) :=
  oddFamily_legendre_odd' hq2 hqr hr hr0 hpr

/-- **The prime `2`.** On `p ≡ 1 + r (mod 2r)` with `4 ∣ r`, `(2/p) = 1` if `8 ∣ r` and `-1`
otherwise. -/
theorem oddFamily_legendre_two {p r : ℕ} [hp : Fact p.Prime] (h4 : 4 ∣ r)
    (hpr : p % (2 * r) = (1 + r) % (2 * r)) :
    legendreSym p 2 = if 8 ∣ r then 1 else -1 :=
  oddFamily_legendre_two' h4 hpr

/-- When `(p-1)/m` is odd, a character with `χ^m = 1` is odd iff `v₂(ord χ) = v₂(m)`. -/
theorem mulChar_neg_one_iff {p m : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hm : m ∣ p - 1)
    (hodd : Odd ((p - 1) / m)) (χ : MulChar (ZMod p) ℂ) (hχ : χ ^ m = 1) :
    χ (-1) = -1 ↔ padicValNat 2 (orderOf χ) = padicValNat 2 m :=
  mulChar_neg_one_iff' hp2 hm hodd χ hχ

open Classical in
/-- When `(p-1)/m` is odd, exactly `m/2` of the `m` characters with `χ^m = 1` are odd. -/
theorem card_odd_chars {p m : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hm : m ∣ p - 1)
    (hodd : Odd ((p - 1) / m)) :
    ((univ : Finset (DirichletCharacter ℂ p)).filter
      (fun χ => χ ^ m = 1 ∧ χ (-1) = -1)).card = m / 2 :=
  card_odd_chars' hp2 hm hodd

/-- `∑_{e ∣ m, v₂(e) = v₂(m)} φ(e) = m/2` for even `m > 0`. -/
theorem sum_totient_two_adic {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    ∑ e ∈ m.divisors.filter (fun e => padicValNat 2 e = padicValNat 2 m), e.totient = m / 2 :=
  sum_totient_two_adic' hm hm0

/-- **The subgroup constants are rational multiples of `π²`.** -/
theorem Csub_rat {m : ℕ} (hm : Even m) (hm0 : 0 < m) : ∃ c : ℚ, Csub m = c * π ^ 2 :=
  Csub_rat' hm hm0

/-- `C_sub(4) = 7π²/68`: the subgroup of index `4` is the quartic case. -/
theorem Csub_four : Csub 4 = 7 * π ^ 2 / 68 :=
  Csub_four' 

/-- `C₄`, the mean square constant at level `16`. -/
theorem towerConst_four : towerConst 4 = 339472339126043743 / 2020983092312954116 :=
  towerConst_four' 

end LocalModel
