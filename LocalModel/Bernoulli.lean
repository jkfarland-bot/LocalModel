module

public import FixedOrderFactor

@[expose] public section

/-! Bernoulli numbers up to `B₁₆`, and `ζ(2k)²/ζ(4k)` for `k = 1, 3, 4`. -/

open Real

namespace LocalModel
open FixedOrderFactor

lemma b9 : bernoulli' 9 = 0 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, b5, b6, b7, b8, Nat.choose]
  norm_num
lemma b10 : bernoulli' 10 = 5 / 66 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, b5, b6, b7, b8, b9, Nat.choose]
  norm_num
lemma b11 : bernoulli' 11 = 0 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, b5, b6, b7, b8, b9, b10, Nat.choose]
  norm_num
lemma b12 : bernoulli' 12 = -691 / 2730 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, Nat.choose]
  norm_num
lemma b13 : bernoulli' 13 = 0 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, Nat.choose]
  norm_num
lemma b14 : bernoulli' 14 = 7 / 6 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, Nat.choose]
  norm_num
lemma b15 : bernoulli' 15 = 0 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, Nat.choose]
  norm_num
lemma b16 : bernoulli' 16 = -3617 / 510 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, Nat.choose]
  norm_num

lemma b17 : bernoulli' 17 = 0 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, Nat.choose]
  norm_num
lemma b18 : bernoulli' 18 = 43867 / 798 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, Nat.choose]
  norm_num
lemma b19 : bernoulli' 19 = 0 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, Nat.choose]
  norm_num
lemma b20 : bernoulli' 20 = -174611 / 330 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, Nat.choose]
  norm_num
lemma b21 : bernoulli' 21 = 0 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, Nat.choose]
  norm_num
lemma b22 : bernoulli' 22 = 854513 / 138 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, Nat.choose]
  norm_num
lemma b23 : bernoulli' 23 = 0 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, Nat.choose]
  norm_num
lemma b24 : bernoulli' 24 = -236364091 / 2730 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, Nat.choose]
  norm_num
lemma b25 : bernoulli' 25 = 0 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, Nat.choose]
  norm_num
lemma b26 : bernoulli' 26 = 8553103 / 6 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, Nat.choose]
  norm_num
lemma b27 : bernoulli' 27 = 0 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, Nat.choose]
  norm_num
lemma b28 : bernoulli' 28 = -23749461029 / 870 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, Nat.choose]
  norm_num
lemma b29 : bernoulli' 29 = 0 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, Nat.choose]
  norm_num
lemma b30 : bernoulli' 30 = 8615841276005 / 14322 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, Nat.choose]
  norm_num
lemma b31 : bernoulli' 31 = 0 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, Nat.choose]
  norm_num
lemma b32 : bernoulli' 32 = -7709321041217 / 510 := by
  rw [bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, Nat.choose]
  norm_num

lemma bern (n : ℕ) (h : n ≠ 1) : bernoulli n = bernoulli' n :=
  bernoulli_eq_bernoulli'_of_ne_one h

lemma correctionFactor_empty_two : correctionFactor ∅ 2 = 5 / 2 := by
  have := correctionFactor_even' (k := 1) (by norm_num)
  norm_num [bern 2 (by norm_num), bern 4 (by norm_num), bernoulli'_two, bernoulli'_four,
    Nat.choose] at this
  rw [this]

lemma correctionFactor_empty_six : correctionFactor ∅ 6 = 715 / 691 := by
  have := correctionFactor_even' (k := 3) (by norm_num)
  norm_num [bern 6 (by norm_num), bern 12 (by norm_num), b6, b12, Nat.choose] at this
  rw [this]

lemma correctionFactor_empty_eight : correctionFactor ∅ 8 = 7293 / 7234 := by
  have := correctionFactor_even' (k := 4) (by norm_num)
  norm_num [bern 8 (by norm_num), bern 16 (by norm_num), b8, b16, Nat.choose] at this
  rw [this]

lemma correctionFactor_empty_sixteen :
    correctionFactor ∅ 16 = 15419113345821 / 15418642082434 := by
  have := correctionFactor_even' (k := 8) (by norm_num)
  rw [show 2 * 8 = 16 from rfl, show 4 * 8 = 32 from rfl, bern 16 (by norm_num),
    bern 32 (by norm_num), b16, b32] at this
  rw [this]; norm_num [Nat.choose]

end LocalModel
