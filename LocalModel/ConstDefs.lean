module

public import LocalModel.Bernoulli

@[expose] public section

/-!
# Definitions for the constants of fixed-order families

* `fiberFactor r q ε = (q^{r/2} + ε)² / (q^r + 1)`: the factor by which a family that fixes
  `χ(q)^{r/2} = ε` multiplies the local mean `muAvg r (1/q)`.
* `kappa r q = 2 q^{r/2} / (q^r + 1)`, so that `fiberFactor r q (±1) = 1 ± kappa r q`.
* `familyModel N T r ε q`: the local mean at `q` of the family model, the order-`r` factor
  `muAvg r (1/q)` times `fiberFactor r q (ε q)` at the fixed primes `q ∈ T`.
* `familyConst N T r ε = ζ^{(N)}(2) · ζ^{(N)}(r)²/ζ^{(N)}(2r) · ∏_{q ∈ T \ N} fiberFactor r q (ε q)`.
* `towerConst a`: the mean square constant `C_a` at level `2^a`, with `χ(2)` uniform on the
  `2^{a-1}`-th roots of unity and `χ(q)` on the `2^a`-th roots of unity for odd `q`.
* `epsSub m q`, `Tsub m`, `Csub m`: the bounded-index subgroup constant `C_sub(m)`.
-/

open Real

noncomputable section

namespace LocalModel
open FixedOrderFactor

/-- The prime `3`. -/
def three : Nat.Primes := ⟨3, Nat.prime_three⟩

/-- The fiber factor `(q^{r/2} + ε)² / (q^r + 1)`. -/
def fiberFactor (r : ℕ) (q ε : ℝ) : ℝ := (q ^ (r / 2) + ε) ^ 2 / (q ^ r + 1)

/-- `κ_q = 2 q^{r/2} / (q^r + 1)`. (The real numeral `2` in definition bodies is written as the cast
of a natural number, so that the definitions elaborate identically in `Challenge.lean`.) -/
def kappa (r : ℕ) (q : ℝ) : ℝ := ((2 : ℕ) : ℝ) * q ^ (r / 2) / (q ^ r + 1)

/-- The local mean of the family model at the prime `q`. -/
def familyModel (T : Finset Nat.Primes) (r : ℕ) (ε : Nat.Primes → ℝ) (q : Nat.Primes) : ℝ :=
  muAvg r (1 / (q : ℝ)) * (if q ∈ T then fiberFactor r q (ε q) else 1)

/-- The family constant `ζ^{(N)}(2) ζ^{(N)}(r)²/ζ^{(N)}(2r) ∏_{q ∈ T \ N} fiberFactor`. -/
def familyConst (N T : Finset Nat.Primes) (r : ℕ) (ε : Nat.Primes → ℝ) : ℝ :=
  zetaN N 2 * correctionFactor N r * ∏ q ∈ T \ N, fiberFactor r q (ε q)

/-- The level-`2^a` mean square constant `C_a`: the factor at `2` is the average over the
`2^{a-1}`-th roots of unity, the odd primes give `ζ^{(2)}(2) ζ^{(2)}(2^a)²/ζ^{(2)}(2^{a+1})`. -/
def towerConst (a : ℕ) : ℝ :=
  muAvg (2 ^ (a - 1)) (1 / ((2 : ℕ) : ℝ)) * (zetaN {two} 2 * correctionFactor {two} (2 ^ a)) / π ^ 2

/-- The value of `(q/p)` on the primes `p ≡ 1 + m (mod 2m)`, at the fixed primes `q` of that family. -/
def epsSub (m q : ℕ) : ℝ :=
  if q = 2 then (if 8 ∣ m then 1 else -1) else (if 4 ∣ m then 1 else (-1) ^ (q / 2))

/-- The fixed primes of the family `p ≡ 1 + m (mod 2m)`: the odd primes dividing `m`, and `2` when `4 ∣ m`. -/
def Tsub (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (· ≠ 2) ∪ (if 4 ∣ m then {2} else ∅)

/-- The bounded-index subgroup constant
`C_sub(m) = ∑_{e ∣ m, v₂(e) = v₂(m)} (2φ(e)/m) ζ(2) ζ(e)²/ζ(2e) ∏_{q ∈ T_m} fiberFactor e q ε_q`. -/
def Csub (m : ℕ) : ℝ :=
  ∑ e ∈ m.divisors.filter (fun e => padicValNat 2 e = padicValNat 2 m),
    (((2 * e.totient : ℕ) : ℝ) / m) *
      (zetaN ∅ 2 * correctionFactor ∅ e * ∏ q ∈ Tsub m, fiberFactor e q (epsSub m q))

end LocalModel
