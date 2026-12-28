import ParityLearning.Model

/-!
# A sanity check of the model

The theorem is only as meaningful as the definitions of `Learner` and `succProb`. As a check
that they compute what they should, we evaluate them on the simplest learner: a one-dimensional
memory, updates that ignore the samples, and the answer `x = 0`. Its success probability is
exactly `2^{-n}`, after any number of samples.
-/

namespace ParityLearning

noncomputable section
open Classical Finset Matrix
open scoped ComplexOrder

/-- The learner that ignores its samples and answers `0`. -/
def guessZero (n : ℕ) : Learner n Unit Unit where
  ρ0 := 1
  ρ0_psd := Matrix.PosSemidef.one
  ρ0_tr := by simp
  K := fun _ _ _ => 1
  K_tp := by
    intro t u
    simp
  M := fun x => if x = 0 then 1 else 0
  M_psd := by
    intro x
    show (if x = 0 then (1 : Matrix Unit Unit ℂ) else 0).PosSemidef
    split_ifs
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  M_sum := by simp

lemma state_guessZero (n t : ℕ) (x : V n) :
    state (guessZero n) t x = ((w0 n : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show step (guessZero n) t (state (guessZero n) t) x = _
    unfold step
    rw [ih]
    have h : ∀ a : V n, chan ((guessZero n).K t (a, dot a x))
        (((w0 n : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)) = ((w0 n : ℝ) : ℂ) • 1 := by
      intro a
      simp [chan_apply, guessZero]
    simp only [h]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul,
      w0_mul_card, one_mul]

/-- The learner `guessZero` succeeds with probability exactly `2^{-n}`. -/
theorem succProb_guessZero (n T : ℕ) : succProb (guessZero n) T = 1 / 2 ^ n := by
  unfold succProb pair
  have h : ∀ x : V n, (((guessZero n).M x) * state (guessZero n) T x).trace.re
      = if x = 0 then w0 n else 0 := by
    intro x
    rw [state_guessZero]
    by_cases hx : x = 0
    · simp [guessZero, hx]
    · simp [guessZero, hx]
  simp only [h]
  rw [Finset.sum_ite_eq' Finset.univ (0 : V n) (fun _ => w0 n), if_pos (Finset.mem_univ _), w0,
    one_div]

end

end ParityLearning
