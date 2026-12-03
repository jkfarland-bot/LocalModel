module

public import LocalModel.ConstDefs

@[expose] public section

/-!
# Parity, fixed primes, and the decomposition by order

* `mulChar_apply_neg_one'`: for a character `χ` modulo an odd prime `p`,
  `χ(-1) = (-1)^{(p-1)/ord χ}`. So a character of exact order `r` is odd iff `(p-1)/r` is odd,
  and every character of odd order is even.
* `oddFamily_legendre_odd'`, `oddFamily_legendre_two'`: the Legendre symbols `(q/p)` fixed by the
  congruence `p ≡ 1 + r (mod 2r)`.
* `mulChar_neg_one_iff'`, `card_odd_chars'`, `sum_totient_two_adic'`: when `(p-1)/m` is odd, a
  character with `χ^m = 1` is odd iff `v₂(ord χ) = v₂(m)`, there are `m/2` odd ones, and
  `∑_{e ∣ m, v₂(e) = v₂(m)} φ(e) = m/2`.
-/

open Finset

namespace LocalModel
open FixedOrderFactor

/-! ## Parity -/

/-- **Parity.** `χ(-1) = (-1)^{(p-1)/ord χ}` for every character modulo an odd prime. -/
theorem mulChar_apply_neg_one' {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (χ : MulChar (ZMod p) ℂ) : χ (-1) = (-1) ^ ((p - 1) / orderOf χ) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  set n := p - 1 with hn
  have hn2 : 2 ≤ n := by omega
  have hneven : Even n := by
    have : Odd p := hp.out.odd_of_ne_two hp2
    obtain ⟨k, hk⟩ := this; exact ⟨k, by omega⟩
  have hn2' : n % 2 = 0 := Nat.even_iff.mp hneven
  have hcard : Fintype.card (ZMod p)ˣ = n := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hog : orderOf g = n := by
    rw [← hcard, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hg]
  -- `-1 = g^{n/2}`
  have hgn : (g : ZMod p) ^ (n / 2) = -1 := by
    have h1 : ((g : ZMod p) ^ (n / 2)) * ((g : ZMod p) ^ (n / 2)) = 1 := by
      rw [← pow_add, show n / 2 + n / 2 = n by omega, ← Units.val_pow_eq_pow_val, ← hog,
        pow_orderOf_eq_one, Units.val_one]
    rcases mul_self_eq_one_iff.mp h1 with h | h
    · exfalso
      have hu : g ^ (n / 2) = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h)
      have := orderOf_le_of_pow_eq_one (by omega : 0 < n / 2) hu
      rw [hog] at this
      omega
    · exact h
  set ζ : ℂ := χ (g : ZMod p) with hζ
  have hord : orderOf χ = orderOf ζ := by
    rw [orderOf_eq_orderOf_iff]
    intro k
    constructor
    · intro h
      have := congrArg (fun ψ : MulChar (ZMod p) ℂ => ψ (g : ZMod p)) h
      simpa [MulChar.pow_apply_coe, hζ] using this
    · intro h
      ext u
      obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr (hg u)
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← hj, Units.val_pow_eq_pow_val, map_pow,
        ← pow_mul, mul_comm, pow_mul, ← hζ, h, one_pow]
  have hζn : ζ ^ n = 1 := by
    rw [hζ, ← map_pow, ← Units.val_pow_eq_pow_val, ← hog, pow_orderOf_eq_one, Units.val_one,
      MulChar.map_one]
  have hval : χ (-1) = ζ ^ (n / 2) := by rw [← hgn, map_pow]
  rw [hval, hord]
  have hrpos : 0 < orderOf ζ := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, hζn⟩)
  obtain ⟨m, hm⟩ := orderOf_dvd_of_pow_eq_one hζn
  set r := orderOf ζ with hr
  have hnr : n / r = m := by rw [hm, Nat.mul_div_cancel_left _ hrpos]
  rw [hnr]
  rcases Nat.even_or_odd r with ⟨s, hs⟩ | hodd
  · -- `r = 2s`: `ζ^s = -1`
    have hs0 : 0 < s := by omega
    have hζs : ζ ^ s = -1 := by
      have h1 : ζ ^ s * ζ ^ s = 1 := by rw [← pow_add, ← hs, hr, pow_orderOf_eq_one]
      rcases mul_self_eq_one_iff.mp h1 with h | h
      · exact absurd h (pow_ne_one_of_lt_orderOf (by omega) (by omega))
      · exact h
    rw [show n / 2 = s * m by
      rw [hm, hs, show (s + s) * m = 2 * (s * m) by ring, Nat.mul_div_cancel_left _ (by norm_num)],
      pow_mul, hζs]
  · -- `r` odd: `m` is even
    have hmeven : Even m := by
      rw [hm] at hneven
      exact (Nat.even_mul.mp hneven).resolve_left (Nat.not_even_iff_odd.mpr hodd)
    obtain ⟨t, ht⟩ := hmeven
    rw [show n / 2 = r * t by
      rw [hm, ht, show r * (t + t) = 2 * (r * t) by ring, Nat.mul_div_cancel_left _ (by norm_num)],
      pow_mul, hr, pow_orderOf_eq_one, one_pow,
      ht, ← two_mul, pow_mul]
    norm_num

/-! ## The fixed primes of the odd family -/

lemma family_shape {p r : ℕ} (hr : Even r) (hr0 : 0 < r)
    (hpr : p % (2 * r) = (1 + r) % (2 * r)) : ∃ u, p = 1 + r + 2 * u ∧ Even u ∧ r ∣ u := by
  obtain ⟨s, rfl⟩ := hr
  have hlt : 1 + (s + s) < 2 * (s + s) := by omega
  rw [Nat.mod_eq_of_lt hlt] at hpr
  refine ⟨(s + s) * (p / (2 * (s + s))), ?_, ?_, dvd_mul_right _ _⟩
  · have := Nat.div_add_mod p (2 * (s + s)); rw [hpr] at this; linarith
  · exact Even.mul_right ⟨s, rfl⟩ _

/-- **The odd fixed primes.** On `p ≡ 1 + r (mod 2r)`, for an odd prime `q ∣ r`,
`(q/p) = 1` if `4 ∣ r` and `(-1)^{(q-1)/2}` if `r ≡ 2 (mod 4)`. -/
theorem oddFamily_legendre_odd' {p q r : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hq2 : q ≠ 2)
    (hqr : q ∣ r) (hr : Even r) (hr0 : 0 < r) (hpr : p % (2 * r) = (1 + r) % (2 * r)) :
    legendreSym p q = if 4 ∣ r then 1 else (-1) ^ (q / 2) := by
  obtain ⟨u, hpu, hu, hru⟩ := family_shape hr hr0 hpr
  have hp2 : p ≠ 2 := by intro h; obtain ⟨s, rfl⟩ := hr; omega
  have hq3 : 3 ≤ q := by have := hq.out.two_le; omega
  -- `p ≡ 1 (mod q)`
  have hqp : legendreSym q p = 1 := by
    obtain ⟨w, hw⟩ := hqr
    obtain ⟨v, hv⟩ := hru
    have hpz : (p : ℤ) = 1 + q * (w + 2 * w * v) := by rw [hpu, hv, hw]; push_cast; ring
    rw [legendreSym.mod q (p : ℤ), hpz, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (by omega : 1 < q)), legendreSym.at_one]
  have hrec := legendreSym.quadratic_reciprocity' hp2 hq2
  rw [hqp] at hrec
  have hL : legendreSym p q = (-1) ^ (p / 2 * (q / 2)) := by
    have hsq : ((-1 : ℤ) ^ (p / 2 * (q / 2))) * (-1) ^ (p / 2 * (q / 2)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc legendreSym p q = ((-1) ^ (p / 2 * (q / 2)) * (-1) ^ (p / 2 * (q / 2))) *
          legendreSym p q := by rw [hsq, one_mul]
      _ = (-1) ^ (p / 2 * (q / 2)) * ((-1) ^ (p / 2 * (q / 2)) * legendreSym p q) := by ring
      _ = (-1) ^ (p / 2 * (q / 2)) := by rw [← hrec, mul_one]
  rw [hL]
  obtain ⟨s, rfl⟩ := hr
  have hp2' : p / 2 = s + u := by omega
  rw [hp2', pow_mul]
  split_ifs with h4
  · have : Even (s + u) := by
      have hs : Even s := by obtain ⟨c, hc⟩ := h4; exact ⟨c, by omega⟩
      exact hs.add hu
    rw [this.neg_one_pow, one_pow]
  · have : Odd (s + u) := by
      have hs : Odd s := by
        rcases Nat.even_or_odd s with ⟨c, hc⟩ | h
        · exact absurd ⟨c, by omega⟩ h4
        · exact h
      exact hs.add_even hu
    rw [this.neg_one_pow]

/-- **The prime `2`.** On `p ≡ 1 + r (mod 2r)` with `4 ∣ r`, `(2/p) = 1` if `8 ∣ r` and `-1`
otherwise. -/
theorem oddFamily_legendre_two' {p r : ℕ} [hp : Fact p.Prime] (h4 : 4 ∣ r)
    (hpr : p % (2 * r) = (1 + r) % (2 * r)) :
    legendreSym p 2 = if 8 ∣ r then 1 else -1 := by
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp at hpr; have := hp.out.two_le; omega
    · exact h
  obtain ⟨u, hpu, -, hru⟩ := family_shape (even_iff_two_dvd.mpr (dvd_trans (by norm_num) h4)) hr0 hpr
  have hp2 : p ≠ 2 := by omega
  rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
  obtain ⟨w, rfl⟩ := h4
  obtain ⟨v, hv⟩ := hru
  have hp8 : p % 8 = (1 + 4 * w) % 8 := by
    rw [hpu, hv, show 1 + 4 * w + 2 * (4 * w * v) = 1 + 4 * w + 8 * (w * v) by ring]; omega
  split_ifs with h1 h2 h8 h8 <;> omega

/-! ## The decomposition by order -/

lemma not_neg_one_pow {p m : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hm : m ∣ p - 1)
    (hodd : Odd ((p - 1) / m)) : ¬ ∃ c : ZMod p, c ≠ 0 ∧ (-1 : ZMod p) = c ^ m * 1 := by
  rintro ⟨c, hc, h⟩
  have h2p : Fact (2 < p) := ⟨by have := hp.out.two_le; omega⟩
  have h1 : (-1 : ZMod p) ^ ((p - 1) / m) = 1 := by
    rw [h, mul_one, ← pow_mul, Nat.mul_div_cancel' hm, ZMod.pow_card_sub_one_eq_one hc]
  rw [hodd.neg_one_pow] at h1
  exact ZMod.neg_one_ne_one h1

lemma mulChar_neg_one_sq {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) :
    χ (-1) = 1 ∨ χ (-1) = -1 :=
  mul_self_eq_one_iff.mp (by rw [← map_mul]; simp)

/-- When `(p-1)/m` is odd, a character with `χ^m = 1` is odd iff `v₂(ord χ) = v₂(m)`. -/
theorem mulChar_neg_one_iff' {p m : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hm : m ∣ p - 1)
    (hodd : Odd ((p - 1) / m)) (χ : MulChar (ZMod p) ℂ) (hχ : χ ^ m = 1) :
    χ (-1) = -1 ↔ padicValNat 2 (orderOf χ) = padicValNat 2 m := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have he : orderOf χ ∣ m := orderOf_dvd_of_pow_eq_one hχ
  obtain ⟨k, hk⟩ := he
  have he0 : orderOf χ ≠ 0 := by rintro h; rw [h] at hk; simp at hk; exact hm0 hk
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hm0 hk
  have hquot : (p - 1) / orderOf χ = (p - 1) / m * k := by
    obtain ⟨j, hj⟩ := hm
    rw [hj, hk, Nat.mul_div_cancel_left _ (by positivity), mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero he0), mul_comm k j]
  have hv : padicValNat 2 m = padicValNat 2 (orderOf χ) + padicValNat 2 k := by
    rw [hk, padicValNat.mul he0 hk0]
  rw [mulChar_apply_neg_one' hp2, hquot, neg_one_pow_eq_neg_one_iff_odd (by norm_num),
    Nat.odd_mul, hv]
  constructor
  · rintro ⟨-, hko⟩
    have : padicValNat 2 k = 0 := padicValNat.eq_zero_of_not_dvd (by
      rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hko)
    omega
  · intro h
    refine ⟨hodd, ?_⟩
    have h0 : padicValNat 2 k = 0 := by omega
    rcases Nat.even_or_odd k with hke | hko
    · exfalso
      have : 2 ∣ k := even_iff_two_dvd.mp hke
      have := one_le_padicValNat_of_dvd hk0 this
      omega
    · exact hko

open Classical in
/-- When `(p-1)/m` is odd, exactly `m/2` of the `m` characters with `χ^m = 1` are odd. -/
theorem card_odd_chars' {p m : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hm : m ∣ p - 1)
    (hodd : Odd ((p - 1) / m)) :
    ((univ : Finset (DirichletCharacter ℂ p)).filter
      (fun χ => χ ^ m = 1 ∧ χ (-1) = -1)).card = m / 2 := by
  set A := (univ : Finset (DirichletCharacter ℂ p)).filter (fun χ => χ ^ m = 1)
  have hA : A.card = m := card_char_pow_eq_one' p hm
  have hsum := sum_char_pow_eq_one' p hm (-1) 1 one_ne_zero
  rw [if_neg (not_neg_one_pow hp2 hm hodd)] at hsum
  simp only [MulChar.map_one, map_one, mul_one] at hsum
  have hsplit := Finset.sum_filter_add_sum_filter_not A (fun χ : DirichletCharacter ℂ p =>
    χ (-1) = -1) (fun χ => χ (-1))
  have h1 : ∑ χ ∈ A.filter (fun χ : DirichletCharacter ℂ p => χ (-1) = -1), χ (-1) =
      -((A.filter fun χ : DirichletCharacter ℂ p => χ (-1) = -1).card : ℂ) := by
    rw [Finset.sum_congr rfl (fun χ hχ => (Finset.mem_filter.mp hχ).2)]; simp
  have h2 : ∑ χ ∈ A.filter (fun χ : DirichletCharacter ℂ p => ¬ χ (-1) = -1), χ (-1) =
      ((A.filter fun χ : DirichletCharacter ℂ p => ¬ χ (-1) = -1).card : ℂ) := by
    rw [Finset.sum_congr rfl (fun χ hχ => ((mulChar_neg_one_sq χ).resolve_right
      (Finset.mem_filter.mp hχ).2))]; simp
  have hc := Finset.card_filter_add_card_filter_not (s := A)
    (fun χ : DirichletCharacter ℂ p => χ (-1) = -1)
  have heq : (univ : Finset (DirichletCharacter ℂ p)).filter (fun χ => χ ^ m = 1 ∧ χ (-1) = -1) =
      A.filter (fun χ => χ (-1) = -1) := by
    ext χ; simp [A]
  rw [heq]
  rw [h1, h2, hsum] at hsplit
  have hC : ((A.filter fun χ : DirichletCharacter ℂ p => χ (-1) = -1).card : ℂ) =
      (A.filter fun χ : DirichletCharacter ℂ p => ¬ χ (-1) = -1).card := by
    linear_combination -1 * hsplit
  have hN := Nat.cast_injective (R := ℂ) hC
  omega

/-- `∑_{e ∣ m, v₂(e) = v₂(m)} φ(e) = m/2` for even `m > 0`. -/
theorem sum_totient_two_adic' {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    ∑ e ∈ m.divisors.filter (fun e => padicValNat 2 e = padicValNat 2 m), e.totient = m / 2 := by
  obtain ⟨k, m', hm', rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm0.ne'
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hm; exact absurd hm (Nat.not_even_iff_odd.mpr hm')
    · exact h
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hm'
  have hv : ∀ d, d ∣ m' → padicValNat 2 (2 ^ k * d) = k := by
    intro d hd
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd; exact hm'0 hd
    have hdo : Odd d := Odd.of_dvd_nat hm' hd
    rw [padicValNat.mul (by positivity) hd0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hdo),
      add_zero]
  have hset : (2 ^ k * m').divisors.filter (fun e => padicValNat 2 e = padicValNat 2 (2 ^ k * m')) =
      m'.divisors.image (fun d => 2 ^ k * d) := by
    rw [hv m' dvd_rfl]
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨he, -⟩, hve⟩
      have he0 : e ≠ 0 := by rintro rfl; simp at he; exact hm'0 he
      obtain ⟨j, e', he', rfl⟩ := Nat.exists_eq_two_pow_mul_odd he0
      have hj : j = k := by
        rw [padicValNat.mul (by positivity) (by rintro rfl; simp at he'), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr he')] at hve
        simpa using hve
      subst hj
      refine ⟨e', ⟨?_, hm'0⟩, rfl⟩
      exact Nat.dvd_of_mul_dvd_mul_left (by positivity) he
    · rintro ⟨d, ⟨hd, -⟩, rfl⟩
      exact ⟨⟨mul_dvd_mul_left _ hd, by positivity⟩, hv d hd⟩
  rw [hset, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h)]
  have hcop : ∀ d ∈ m'.divisors, Nat.Coprime (2 ^ k) d := fun d hd =>
    (Nat.coprime_pow_left_iff hk _ _).mpr (Nat.coprime_two_left.mpr
      (Odd.of_dvd_nat hm' (Nat.dvd_of_mem_divisors hd)))
  rw [Finset.sum_congr rfl (fun d hd => Nat.totient_mul (hcop d hd)), ← Finset.mul_sum,
    Nat.sum_totient, Nat.totient_prime_pow Nat.prime_two hk]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ]; simp; ring_nf; omega

end LocalModel
