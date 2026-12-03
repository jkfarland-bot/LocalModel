module

public import FixedOrderFactor

@[expose] public section

/-!
# Definitions for the local model of fixed-order families

* `cosetAvg s n k x`: the average of `|1 - z x|⁻²` over the coset
  `{z ∈ μ_{sn} : z^s = e^{2πik/n}}`, parametrized as `z = e^{2πi(k + n i)/(sn)}`, `i < s`.
* `jointSix x`: the average over `z ∈ μ₆` of `|1 - z x|⁻² (1 - z³ x)⁻¹`, the joint local factor of the
  relative class number of an imaginary cyclic sextic field.

The real numerals in definition bodies are written as casts of natural numbers, so that the
definitions elaborate identically in `Challenge.lean`.
-/

open Real

noncomputable section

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
