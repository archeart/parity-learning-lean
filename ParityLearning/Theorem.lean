import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import ParityLearning.Main

/-!
# The main theorem (Theorem 3.1 of the paper)

`main_bound'` (in `Main.lean`) is the explicit bound, the last line of (9) in the paper.
This file carries out the paragraph "Choice of parameters": with `k = ⌊n/4⌋` and
`ε = 2^{-3cn}` the explicit bound gives the theorem as it is stated in the paper.

* `main_bound_explicit` : `main_bound'` for an arbitrary memory type (no `Nonempty` assumption);
* `parity_learning_bound` : for `0 ≤ κ` and every `0 < c < (4/7)(1/8 - κ)`, for all sufficiently
  large `n`, every learner with memory of dimension at most `2^{κ n²}` that receives at most
  `2^{cn}` samples succeeds with probability at most `2^{-cn}`;
* `parity_learning_lower_bound` : **Theorem 3.1**, for every `0 ≤ κ < 1/8` there is such a `c > 0`;
* `parity_learning_example` : the example `κ = 1/10`, `c = 1/100` stated after the theorem.

In these statements `2 ^ (κ * n ^ 2)`, `2 ^ (c * n)` and `2 ^ (-(c * n))` are real powers.
-/

namespace ParityLearning

noncomputable section
open Classical Finset Matrix

variable {n : ℕ} {m : Type} [Fintype m] [DecidableEq m] {ι : Type} [Fintype ι]

/-- The explicit bound, the last line of (9) in the paper:
`P_succ ≤ 2^k/2^n + T ε + S · C(T, k+1) · 4^{k²} / (2^{nk} ε^{2k})`,
for every learner with memory of dimension `S`, every `k ≥ 1` and every `ε > 0`. -/
theorem main_bound_explicit (L : Learner n m ι) (T k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    succProb L T ≤ 2 ^ k / 2 ^ n + T * ε
      + Fintype.card m * (T.choose (k + 1)) * 4 ^ (k ^ 2) / (2 ^ (n * k) * ε ^ (2 * k)) := by
  haveI : Nonempty m := by
    by_contra h
    haveI : IsEmpty m := not_nonempty_iff.mp h
    have h1 := L.ρ0_tr
    simp [Matrix.trace] at h1
  exact main_bound' L T k hk hε

/-- The exponent of the last term of (9) with `k = ⌊n/4⌋` and `ε = 2^{-3cn}`. Here `x = n`,
`y = k` and `δ = 1/8 - κ - 7c/4`. -/
lemma exponent_bound {κ c δ x y : ℝ} (hc : 0 < c) (hδ : δ = 1 / 8 - κ - 7 * c / 4)
    (hx : 4 ≤ x) (hy1 : 4 * y ≤ x) (hy2 : x < 4 * y + 4) (hδx : 2 * c + 5 / 2 ≤ δ * x) :
    κ * x ^ 2 + c * x * (y + 1) + 2 * y ^ 2 - (x * y + -(3 * c * x) * (2 * y))
      ≤ -(c * x) - 2 := by
  have hs0 : 0 ≤ x / 4 - y := by linarith
  have hs1 : x / 4 - y ≤ 1 := by linarith
  have hsq : (x / 4 - y) * (x / 4 - y) ≤ 1 * 1 := mul_le_mul hs1 hs1 hs0 zero_le_one
  have hx0 : 0 ≤ x := by linarith
  have h2 : c * x * (7 * y + 1) ≤ c * x * (7 * (x / 4) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc.le hx0)
  have h3 : (2 * c + 5 / 2) * x ≤ δ * x * x := mul_le_mul_of_nonneg_right hδx hx0
  subst hδ
  nlinarith [hsq, h2, h3]

/-- **Theorem 3.1 with an explicit constant.** Let `0 ≤ κ` and `0 < c < (4/7)(1/8 - κ)`.
For all sufficiently large `n`, every learner for parity on `n` bits whose memory has dimension at
most `2^{κ n²}` and which receives at most `2^{cn}` samples outputs the secret with probability at
most `2^{-cn}`. -/
theorem parity_learning_bound {κ c : ℝ} (hc : 0 < c) (hcκ : c < 4 / 7 * (1 / 8 - κ)) (hκ : 0 ≤ κ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (m : Type) [Fintype m] [DecidableEq m] (ι : Type) [Fintype ι]
        (L : Learner n m ι) (T : ℕ),
        (Fintype.card m : ℝ) ≤ (2 : ℝ) ^ (κ * (n : ℝ) ^ 2) →
        (T : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ)) →
        succProb L T ≤ (2 : ℝ) ^ (-(c * (n : ℝ))) := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / 8 - κ - 7 * c / 4 := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hc14 : c ≤ 1 / 14 := by linarith
  obtain ⟨N1, hN1⟩ := exists_nat_ge ((2 * c + 5 / 2) / δ)
  obtain ⟨N2, hN2⟩ := exists_nat_ge (2 / c)
  refine ⟨max (max N1 N2) 4, ?_⟩
  intro n hn m _ _ ι _ L T hS hT
  have two_pos : (0 : ℝ) < 2 := by norm_num
  have one_le_two : (1 : ℝ) ≤ 2 := by norm_num
  -- `n` is large
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hx4 : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hx0 : (0 : ℝ) ≤ n := by linarith
  have hδn : 2 * c + 5 / 2 ≤ δ * n := by
    have h1 : (2 * c + 5 / 2) / δ ≤ n := le_trans hN1 (by exact_mod_cast hnN1)
    rw [div_le_iff₀ hδpos] at h1
    linarith
  have hcn : 2 ≤ c * n := by
    have h1 : 2 / c ≤ n := le_trans hN2 (by exact_mod_cast hnN2)
    rw [div_le_iff₀ hc] at h1
    linarith
  -- the parameters `k = ⌊n/4⌋` and `ε = 2^{-3cn}`
  obtain ⟨k, hkdef⟩ : ∃ k : ℕ, k = n / 4 := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hk4 : 4 * k ≤ n := by omega
  have hk4' : n < 4 * k + 4 := by omega
  have hy1 : (4 : ℝ) * k ≤ n := by exact_mod_cast hk4
  have hy2 : (n : ℝ) < 4 * k + 4 := by exact_mod_cast hk4'
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = (2 : ℝ) ^ (-(3 * c * (n : ℝ))) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; exact Real.rpow_pos_of_pos two_pos _
  have hmain := main_bound_explicit L T k hk1 hε
  -- each of the three terms is at most `B = 2^{-cn-2}`
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (2 : ℝ) ^ (-(c * (n : ℝ)) - 2) := ⟨_, rfl⟩
  have hgoal : (2 : ℝ) ^ (-(c * (n : ℝ))) = 4 * B := by
    rw [hB, Real.rpow_sub two_pos, Real.rpow_two]
    ring
  have hBpos : 0 < B := by rw [hB]; exact Real.rpow_pos_of_pos two_pos _
  -- the first term
  have ht1 : (2 : ℝ) ^ k / 2 ^ n ≤ B := by
    have e : (2 : ℝ) ^ k / 2 ^ n = (2 : ℝ) ^ ((k : ℝ) - (n : ℝ)) := by
      rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast]
    rw [e, hB]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    have h1 : c * (n : ℝ) ≤ 1 / 14 * (n : ℝ) := mul_le_mul_of_nonneg_right hc14 hx0
    linarith
  -- the second term
  have ht2 : (T : ℝ) * ε ≤ B := by
    calc (T : ℝ) * ε ≤ (2 : ℝ) ^ (c * (n : ℝ)) * ε := mul_le_mul_of_nonneg_right hT hε.le
      _ = (2 : ℝ) ^ (c * (n : ℝ) + -(3 * c * (n : ℝ))) := by
          rw [hεdef, ← Real.rpow_add two_pos]
      _ ≤ B := by
          rw [hB]
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          linarith
  -- the third term
  have h1 : (Fintype.card m : ℝ) ≤ (2 : ℝ) ^ (κ * (n : ℝ) ^ 2) := hS
  have h2 : ((T.choose (k + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
    calc ((T.choose (k + 1) : ℕ) : ℝ) ≤ ((T ^ (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_le_pow T (k + 1)
      _ = (T : ℝ) ^ (k + 1) := by push_cast; rfl
      _ ≤ ((2 : ℝ) ^ (c * (n : ℝ))) ^ (k + 1) := pow_le_pow_left₀ (Nat.cast_nonneg T) hT _
      _ = (2 : ℝ) ^ (c * (n : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_mul two_pos.le (c * (n : ℝ)) ((k + 1 : ℕ) : ℝ), Real.rpow_natCast]
  have h3 : (4 : ℝ) ^ (k ^ 2) = (2 : ℝ) ^ (((2 * k ^ 2 : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast, pow_mul]
    norm_num
  have h4 : (2 : ℝ) ^ (n * k) = (2 : ℝ) ^ (((n * k : ℕ) : ℝ)) := (Real.rpow_natCast 2 (n * k)).symm
  have h5 : ε ^ (2 * k) = (2 : ℝ) ^ (-(3 * c * (n : ℝ)) * ((2 * k : ℕ) : ℝ)) := by
    rw [hεdef, Real.rpow_mul two_pos.le, Real.rpow_natCast]
  have ht3 : (Fintype.card m : ℝ) * (T.choose (k + 1)) * 4 ^ (k ^ 2) / (2 ^ (n * k) * ε ^ (2 * k))
      ≤ B := by
    have hnum : (Fintype.card m : ℝ) * (T.choose (k + 1)) * 4 ^ (k ^ 2)
        ≤ (2 : ℝ) ^ (κ * (n : ℝ) ^ 2) * (2 : ℝ) ^ (c * (n : ℝ) * ((k + 1 : ℕ) : ℝ))
          * (2 : ℝ) ^ (((2 * k ^ 2 : ℕ) : ℝ)) := by
      rw [h3]
      exact mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _)
        (Real.rpow_pos_of_pos two_pos _).le) le_rfl
        (Real.rpow_pos_of_pos two_pos _).le
        (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos two_pos _)).le
    have hden : (0 : ℝ) ≤ (2 : ℝ) ^ (((n * k : ℕ) : ℝ))
        * (2 : ℝ) ^ (-(3 * c * (n : ℝ)) * ((2 * k : ℕ) : ℝ)) :=
      (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos two_pos _)).le
    calc (Fintype.card m : ℝ) * (T.choose (k + 1)) * 4 ^ (k ^ 2) / (2 ^ (n * k) * ε ^ (2 * k))
        = (Fintype.card m : ℝ) * (T.choose (k + 1)) * 4 ^ (k ^ 2)
            / ((2 : ℝ) ^ (((n * k : ℕ) : ℝ))
              * (2 : ℝ) ^ (-(3 * c * (n : ℝ)) * ((2 * k : ℕ) : ℝ))) := by rw [h4, h5]
      _ ≤ (2 : ℝ) ^ (κ * (n : ℝ) ^ 2) * (2 : ℝ) ^ (c * (n : ℝ) * ((k + 1 : ℕ) : ℝ))
            * (2 : ℝ) ^ (((2 * k ^ 2 : ℕ) : ℝ))
            / ((2 : ℝ) ^ (((n * k : ℕ) : ℝ))
              * (2 : ℝ) ^ (-(3 * c * (n : ℝ)) * ((2 * k : ℕ) : ℝ))) :=
          div_le_div_of_nonneg_right hnum hden
      _ = (2 : ℝ) ^ (κ * (n : ℝ) ^ 2 + c * (n : ℝ) * ((k + 1 : ℕ) : ℝ) + ((2 * k ^ 2 : ℕ) : ℝ)
            - (((n * k : ℕ) : ℝ) + -(3 * c * (n : ℝ)) * ((2 * k : ℕ) : ℝ))) := by
          rw [Real.rpow_sub two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos,
            Real.rpow_add two_pos]
      _ ≤ B := by
          rw [hB]
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          have hE := exponent_bound (κ := κ) (x := (n : ℝ)) (y := (k : ℝ)) hc hδ hx4 hy1 hy2 hδn
          push_cast
          linarith
  rw [hgoal]
  linarith

/-- **Theorem 3.1.** For every `0 ≤ κ < 1/8` there is `c > 0` such that, for all sufficiently
large `n`, every learner for parity on `n` bits whose memory has dimension at most `2^{κ n²}` and
which receives at most `2^{cn}` samples outputs the secret with probability at most `2^{-cn}`. -/
theorem parity_learning_lower_bound {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1 / 8) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (m : Type) [Fintype m] [DecidableEq m] (ι : Type) [Fintype ι]
        (L : Learner n m ι) (T : ℕ),
        (Fintype.card m : ℝ) ≤ (2 : ℝ) ^ (κ * (n : ℝ) ^ 2) →
        (T : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ)) →
        succProb L T ≤ (2 : ℝ) ^ (-(c * (n : ℝ))) :=
  ⟨2 / 7 * (1 / 8 - κ), by linarith, parity_learning_bound (by linarith) (by linarith) hκ0⟩

/-- The example after Theorem 3.1: `κ = 1/10` and `c = 1/100` suffice. -/
theorem parity_learning_example :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (m : Type) [Fintype m] [DecidableEq m] (ι : Type) [Fintype ι]
        (L : Learner n m ι) (T : ℕ),
        (Fintype.card m : ℝ) ≤ (2 : ℝ) ^ ((1 / 10 : ℝ) * (n : ℝ) ^ 2) →
        (T : ℝ) ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) →
        succProb L T ≤ (2 : ℝ) ^ (-((1 / 100 : ℝ) * (n : ℝ))) :=
  parity_learning_bound (by norm_num) (by norm_num) (by norm_num)

end

end ParityLearning
