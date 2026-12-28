import ParityLearning.Model

/-!
# Prepared states (Definition 4.1 and Fact 4.2 of the paper)

A preparation is a family `W G` of positive semidefinite matrices indexed by systems, with
`W G = ν(G) τ_G` in the paper's notation (we keep the weights inside the matrices, so that no
division by `ν(G)` is needed). The state it prepares is `ρₓ = ∑_G μ_G(x) W_G`.

* `guess_le`        : a state prepared from at most `k` equations is guessed with probability
  at most `2^k / 2^n` (Fact 4.2, first item);
* `state_stepPrep`  : one step of the learner on a prepared state is again prepared, by the
  preparation `stepPrep` (Fact 4.2, second item);
* `stepPrep_valid`  : `stepPrep` raises the number of equations by at most one;
* `wt_stepPrep`     : the weights of `stepPrep` (used by the reaching lemma).
-/

namespace ParityLearning

noncomputable section
open Classical Finset Matrix
open scoped ComplexOrder

variable {n : ℕ} {m : Type} [Fintype m] [DecidableEq m] {ι : Type} [Fintype ι]

/-- A preparation: `W G = ν(G) τ_G`. -/
structure Prep (n : ℕ) (m : Type) [Fintype m] where
  W : Sys n → Matrix m m ℂ

namespace Prep

/-- The prepared state `ρₓ = ∑_G μ_G(x) W_G`. -/
def state (P : Prep n m) (x : V n) : Matrix m m ℂ := ∑ G, ((G.mu x : ℝ) : ℂ) • P.W G

/-- The weight `ν(G) = Tr W_G`. -/
def wt (P : Prep n m) (G : Sys n) : ℝ := (P.W G).trace.re

/-- `P` is a preparation from at most `k` equations. -/
structure Valid (P : Prep n m) (k : ℕ) : Prop where
  psd : ∀ G, (P.W G).PosSemidef
  rank : ∀ G, k < G.rk → P.W G = 0
  total : ∑ G, P.wt G = 1

lemma wt_nonneg {P : Prep n m} (hP : ∀ G, (P.W G).PosSemidef) (G : Sys n) : 0 ≤ P.wt G :=
  trace_re_nonneg (hP G)

lemma trace_W {P : Prep n m} (hP : ∀ G, (P.W G).PosSemidef) (G : Sys n) :
    (P.W G).trace = ((P.wt G : ℝ) : ℂ) :=
  trace_real (hP G).1

end Prep

omit [DecidableEq m] in
/-- `∑ₓ Re Tr(Qₓ ρₓ) = ∑_G Re Tr(Q_G W_G)` with `Q_G = E_{μ_G} Qₓ`. -/
lemma pair_prep (Q : V n → Matrix m m ℂ) (P : Prep n m) :
    pair Q P.state = ∑ G, ((avg G Q) * P.W G).trace.re := by
  unfold pair Prep.state avg
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, Complex.re_sum]
  rw [Finset.sum_comm]

omit [DecidableEq m] in
lemma avg_psd {Q : V n → Matrix m m ℂ} (hQ : ∀ x, (Q x).PosSemidef) (J : Sys n) :
    (avg J Q).PosSemidef :=
  psd_sum _ _ (fun x _ => psd_smul_real (hQ x) (J.mu_nonneg x))

lemma avg_isTest {Q : V n → Matrix m m ℂ} (hQ : ∀ x, IsTest (Q x)) (J : Sys n) :
    IsTest (avg J Q) := by
  refine ⟨avg_psd (fun x => (hQ x).1) J, ?_⟩
  have h : 1 - avg J Q = avg J (fun x => 1 - Q x) := by
    rw [avg_sub, avg_const]
  rw [h]
  exact avg_psd (fun x => (hQ x).2) J

omit [DecidableEq m] in
lemma trace_avg_mul (J : Sys n) (Q : V n → Matrix m m ℂ) (W : Matrix m m ℂ) :
    ((avg J Q) * W).trace.re = ∑ x, J.mu x * (Q x * W).trace.re := by
  unfold avg
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Fact 4.2 (guessing): a state prepared from at most `k` equations is guessed with
probability at most `2^k / 2^n`. -/
theorem guess_le (P : Prep n m) {k : ℕ} (hP : P.Valid k) (M : V n → Matrix m m ℂ)
    (hM : ∀ x, (M x).PosSemidef) (hsum : ∑ x, M x = 1) :
    pair M P.state ≤ (2 : ℝ) ^ k / 2 ^ n := by
  rw [pair_prep]
  have hterm : ∀ G, ((avg G M) * P.W G).trace.re ≤ ((2 : ℝ) ^ k / 2 ^ n) * P.wt G := by
    intro G
    by_cases hG : k < G.rk
    · simp [Prep.wt, hP.rank G hG]
    · have hmu : ∀ x, G.mu x ≤ (2 : ℝ) ^ k / 2 ^ n := by
        intro x
        calc G.mu x ≤ (G.card : ℝ) / 2 ^ n := G.mu_le x
          _ ≤ (2 : ℝ) ^ k / 2 ^ n := by
            gcongr
            rw [G.card_eq_pow]
            push_cast
            have hk : G.rk ≤ k := by omega
            exact pow_le_pow_right₀ (by norm_num) hk
      rw [trace_avg_mul]
      calc ∑ x, G.mu x * (M x * P.W G).trace.re
          ≤ ∑ x, ((2 : ℝ) ^ k / 2 ^ n) * (M x * P.W G).trace.re :=
            Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hmu x)
              (trace_mul_nonneg (hM x) (hP.psd G)))
        _ = ((2 : ℝ) ^ k / 2 ^ n) * P.wt G := by
            rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hsum,
              Matrix.one_mul]
            rfl
  calc ∑ G, ((avg G M) * P.W G).trace.re ≤ ∑ G, ((2 : ℝ) ^ k / 2 ^ n) * P.wt G :=
        Finset.sum_le_sum (fun G _ => hterm G)
    _ = (2 : ℝ) ^ k / 2 ^ n := by rw [← Finset.mul_sum, hP.total, mul_one]

/-! ### One step on a prepared state -/

/-- The preparation of the state after one step (Fact 4.2, second item):
`W'_{G'} = ∑_{J,u : J+⟨u⟩ = G'} 2^{-n} θ(J,u) Φ_u(W_J)`. -/
def stepPrep (L : Learner n m ι) (t : ℕ) (P : Prep n m) : Prep n m :=
  ⟨fun G' => ∑ J, ∑ u : Eqn n,
    if J.extend u = G' then ((w0 n * J.theta u : ℝ) : ℂ) • chan (L.K t u) (P.W J) else 0⟩

theorem state_stepPrep (L : Learner n m ι) (t : ℕ) (P : Prep n m) :
    (stepPrep L t P).state = step L t P.state := by
  funext x
  have lhs : (stepPrep L t P).state x = ∑ J, ∑ u : Eqn n,
      (((J.extend u).mu x : ℝ) : ℂ) • (((w0 n * J.theta u : ℝ) : ℂ) • chan (L.K t u) (P.W J)) := by
    unfold Prep.state stepPrep
    simp only [Finset.smul_sum, smul_ite, smul_zero]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_ite_eq]
    simp
  have rhs : step L t P.state x = ∑ J, ∑ u : Eqn n,
      (((J.extend u).mu x : ℝ) : ℂ) • (((w0 n * J.theta u : ℝ) : ℂ) • chan (L.K t u) (P.W J)) := by
    unfold step Prep.state
    simp only [map_sum, _root_.map_smul]
    conv_lhs => rw [Finset.sum_comm]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single (dot a x)]
    · have h := J.mu_mul_ind (a, dot a x) x
      have hres : res x (a, dot a x) = 0 := by
        rw [res_apply]
        exact add_self_F2mod _
      rw [if_pos hres, mul_one] at h
      rw [smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h]
      congr 2
      ring
    · intro b _ hb
      have h := J.mu_mul_ind (a, b) x
      have hres : res x (a, b) ≠ 0 := by
        rw [res_apply]
        intro h'
        exact hb (F2mod_eq_of_add_eq_zero h').symm
      rw [if_neg hres, mul_zero] at h
      have h0 : (J.extend (a, b)).mu x * (w0 n * J.theta (a, b)) = 0 := by
        rw [show (J.extend (a, b)).mu x * (w0 n * J.theta (a, b))
            = w0 n * (J.theta (a, b) * (J.extend (a, b)).mu x) by ring, ← h, mul_zero]
      rw [smul_smul, ← Complex.ofReal_mul, h0, Complex.ofReal_zero, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [lhs, rhs]

theorem wt_stepPrep (L : Learner n m ι) (t : ℕ) (P : Prep n m) (G' : Sys n) :
    (stepPrep L t P).wt G'
      = ∑ J, ∑ u : Eqn n, if J.extend u = G' then w0 n * J.theta u * P.wt J else 0 := by
  unfold Prep.wt stepPrep
  simp only [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun J _ => Finset.sum_congr rfl (fun u _ => ?_))
  split_ifs
  · rw [Matrix.trace_smul, trace_chan _ (L.K_tp t u), smul_eq_mul, Complex.re_ofReal_mul]
  · simp

lemma sum_theta_all (J : Sys n) : ∑ u : Eqn n, J.theta u = 2 ^ n := by
  rw [Fintype.sum_prod_type]
  simp only [Sys.sum_theta, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact card_V

theorem stepPrep_valid (L : Learner n m ι) (t : ℕ) {P : Prep n m} {j : ℕ} (hP : P.Valid j) :
    (stepPrep L t P).Valid (j + 1) where
  psd G' := by
    simp only [stepPrep]
    apply psd_sum
    intro J _
    apply psd_sum
    intro u _
    split_ifs
    · exact psd_smul_real (chan_psd _ (hP.psd J))
        (mul_nonneg (le_of_lt w0_pos) (J.theta_nonneg u))
    · exact psd_zero
  rank G' hG' := by
    show (∑ J, ∑ u : Eqn n, if J.extend u = G' then
      ((w0 n * J.theta u : ℝ) : ℂ) • chan (L.K t u) (P.W J) else 0) = 0
    apply Finset.sum_eq_zero
    intro J _
    apply Finset.sum_eq_zero
    intro u _
    split_ifs with h
    · by_cases hJ : j < J.rk
      · rw [hP.rank J hJ, map_zero, smul_zero]
      · exfalso
        have h1 := J.rk_extend_le u
        rw [h] at h1
        omega
    · rfl
  total := by
    simp only [wt_stepPrep]
    rw [Finset.sum_comm]
    have h : ∀ J : Sys n, ∑ G', ∑ u : Eqn n,
        (if J.extend u = G' then w0 n * J.theta u * P.wt J else 0) = P.wt J := by
      intro J
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_theta_all, w0_mul_pow, one_mul]
    simp only [h]
    exact hP.total

end

end ParityLearning
