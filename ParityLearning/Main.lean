import ParityLearning.Counting
import ParityLearning.Reach

/-!
# The main theorem (Section 4.4 of the paper, "Proof of Theorem 3.1")

The simulated process: `sim 0` is prepared from the zero system; `sim (t+1)` forgets the hidden
system against the test `Qt t` (the final measurement pulled back to time `t`) and then applies
the learner's update to a fresh sample.

Pairing with `Qt t`, the real process is constant (`succProb_eq`), while one step of the simulated
process loses at most `ε + ∑_{G essential} ν_t(G)` (`forget_loss`). The essential systems are
few (`card_ess`), and every full system has small weight (`reach_full`).

**Main theorem** (`main_bound`). For `1 ≤ k ≤ n`, `ε > 0`, every learner with memory of dimension
`S` satisfies, after `T` samples,
`P_succ ≤ 2^k/2^n + T ε + S 2^{k(k+1)/2} ε^{-2k} · C(T, k+1) · ∏_{i=1}^k (2^i - 1) (2^{k-1}/2^n)^k`.
`main_bound'` simplifies the last term to `S · C(T, k+1) · 4^{k²} / (2^{nk} ε^{2k})`, which is the
last line of (9) in the paper.
-/

namespace ParityLearning

noncomputable section
open Classical Finset Matrix
open scoped ComplexOrder

variable {n : ℕ} {m : Type} [Fintype m] [DecidableEq m] [Nonempty m] {ι : Type} [Fintype ι]
variable (L : Learner n m ι) (T k : ℕ)

/-- The preparation of the initial state from the zero system. -/
def prep0 : Prep n m := ⟨fun G => if G = Sys.bot then L.ρ0 else 0⟩

/-- The simulated process. -/
def sim : ℕ → Prep n m
  | 0 => prep0 L
  | t + 1 => stepPrep L t (forgetPrep (Qt L T t) k (sim t))

lemma mu_bot (x : V n) : (Sys.bot : Sys n).mu x = w0 n := by
  have hx : x ∈ (Sys.bot : Sys n).sol := by
    rw [Sys.mem_sol]
    intro u hu
    have hu0 : u = 0 := by
      have h : u ∈ (⊥ : Submodule F2 (Eqn n)) := hu
      exact (Submodule.mem_bot F2).mp h
    rw [hu0, map_zero]
  rw [Sys.mu_of_mem hx, Sys.card_eq_pow, Sys.rk_bot, w0]
  simp

lemma state_sim0 : (sim L T k 0).state = state L 0 := by
  funext x
  show (∑ G, ((G.mu x : ℝ) : ℂ) • (if G = Sys.bot then L.ρ0 else 0)) = ((w0 n : ℝ) : ℂ) • L.ρ0
  rw [Finset.sum_eq_single Sys.bot]
  · rw [if_pos rfl, mu_bot]
  · intro G _ hG
    rw [if_neg hG, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Nonempty m] in
lemma wt_prep0 (G : Sys n) : (prep0 L).wt G = if G = Sys.bot then 1 else 0 := by
  show ((if G = Sys.bot then L.ρ0 else 0) : Matrix m m ℂ).trace.re = _
  split_ifs
  · rw [L.ρ0_tr, Complex.one_re]
  · simp

lemma wt_sim0 (G : Sys n) : (sim L T k 0).wt G = if G = Sys.bot then 1 else 0 :=
  wt_prep0 L G

omit [Nonempty m] in
lemma prep0_valid : (prep0 L).Valid k where
  psd G := by
    show (if G = Sys.bot then L.ρ0 else 0).PosSemidef
    split_ifs
    · exact L.ρ0_psd
    · exact psd_zero
  rank G hG := by
    show (if G = Sys.bot then L.ρ0 else 0) = 0
    rw [if_neg]
    rintro rfl
    rw [Sys.rk_bot] at hG
    omega
  total := by
    simp only [wt_prep0 L]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

theorem sim_valid (hk : 1 ≤ k) : ∀ t, (sim L T k t).Valid k
  | 0 => prep0_valid L k
  | t + 1 => by
    have h1 := forgetPrep_valid (Qt_isTest L T t) hk (sim_valid hk t)
    have h2 := stepPrep_valid L t h1
    rwa [Nat.sub_add_cancel hk] at h2

lemma sum_range_choose (k : ℕ) : ∀ T : ℕ, ∑ t ∈ range T, t.choose k = T.choose (k + 1)
  | 0 => by simp
  | T + 1 => by
    rw [Finset.sum_range_succ, sum_range_choose k T, Nat.choose_succ_succ', add_comm]

/-- **Main theorem**, explicit form. -/
theorem main_bound (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    succProb L T ≤ 2 ^ k / 2 ^ n + T * ε
      + Fintype.card m * 2 ^ (∑ j ∈ range k, (k - j)) / ε ^ (2 * k)
        * (T.choose (k + 1)) * cR n k k := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Fintype.card m * 2 ^ (∑ j ∈ range k, (k - j)) / ε ^ (2 * k) :=
    ⟨_, rfl⟩
  rw [← hB]
  have hval := sim_valid L T k hk
  -- the hypotheses of the reaching lemma, for the weights of the simulated process
  have hstepw : ∀ t G', (sim L T k (t + 1)).wt G' = ∑ J, ∑ u : Eqn n,
      if J.extend u = G' then w0 n * J.theta u
        * (∑ G, if keep (Qt L T t) k G = J then (sim L T k t).wt G else 0) else 0 := by
    intro t G'
    show (stepPrep L t (forgetPrep (Qt L T t) k (sim L T k t))).wt G' = _
    rw [wt_stepPrep]
    simp only [wt_forgetPrep (Qt_isTest L T t) (hval t)]
  have hreach : ∀ t (G : Sys n), G.rk = k → (sim L T k t).wt G ≤ (t.choose k : ℝ) * cR n k k :=
    fun t G hG => reach_full hk (fun t => (sim L T k t).wt) (fun t => keep (Qt L T t) k)
      (wt_sim0 L T k)
      (fun t G => Prep.wt_nonneg (hval t).psd G)
      (fun t => (hval t).total)
      (fun t G h => by
        show ((sim L T k t).W G).trace.re = 0
        rw [(hval t).rank G h]
        simp)
      (fun t G h => keep_spec (Qt L T t) hk h)
      hstepw t G hG
  -- the essential systems carry little weight
  have hess : ∀ t, ∑ G ∈ ess (Qt L T t) ε k, (sim L T k t).wt G
      ≤ B * ((t.choose k : ℝ) * cR n k k) := by
    intro t
    have hc := card_ess (Q := Qt L T t) (ε := ε) (k := k) (Qt_isTest L T t) hε
    have hnn : (0 : ℝ) ≤ (t.choose k : ℝ) * cR n k k :=
      mul_nonneg (Nat.cast_nonneg _) (cR_nonneg _ _ _)
    calc ∑ G ∈ ess (Qt L T t) ε k, (sim L T k t).wt G
        ≤ ∑ _G ∈ ess (Qt L T t) ε k, (t.choose k : ℝ) * cR n k k :=
          Finset.sum_le_sum (fun G hG => hreach t G (Finset.mem_filter.mp hG).2.1)
      _ = ((ess (Qt L T t) ε k).card : ℝ) * ((t.choose k : ℝ) * cR n k k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B * ((t.choose k : ℝ) * cR n k k) := by
          apply mul_le_mul_of_nonneg_right _ hnn
          rw [hB]
          exact (le_div_iff₀ (pow_pos hε _)).mpr hc
  -- one step of the simulated process
  have hstep : ∀ t, t < T → pair (Qt L T t) (sim L T k t).state
      ≤ pair (Qt L T (t + 1)) (sim L T k (t + 1)).state
        + (ε + B * ((t.choose k : ℝ) * cR n k k)) := by
    intro t ht
    have h1 := forget_loss (Qt_isTest L T t) hε.le (hval t)
    have h2 : pair (Qt L T (t + 1)) (sim L T k (t + 1)).state
        = pair (Qt L T t) (forgetPrep (Qt L T t) k (sim L T k t)).state := by
      show pair (Qt L T (t + 1)) (stepPrep L t (forgetPrep (Qt L T t) k (sim L T k t))).state = _
      rw [state_stepPrep, pair_step, ← Qt_succ L ht]
    have h3 := hess t
    linarith
  have hchain : ∀ s, s ≤ T → pair (Qt L T 0) (sim L T k 0).state
      ≤ pair (Qt L T s) (sim L T k s).state
        + ∑ t ∈ range s, (ε + B * ((t.choose k : ℝ) * cR n k k)) := by
    intro s
    induction s with
    | zero =>
      intro _
      simp
    | succ s ih =>
      intro hs
      have h1 := ih (by omega)
      have h2 := hstep s (by omega)
      rw [Finset.sum_range_succ]
      linarith
  have hT := hchain T le_rfl
  have hguess : pair (Qt L T T) (sim L T k T).state ≤ 2 ^ k / 2 ^ n := by
    rw [Qt_self]
    exact guess_le _ (hval T) L.M L.M_psd L.M_sum
  have h0 : succProb L T = pair (Qt L T 0) (sim L T k 0).state := by
    rw [succProb_eq, state_sim0]
  have hsum : ∑ t ∈ range T, (ε + B * ((t.choose k : ℝ) * cR n k k))
      = T * ε + B * (T.choose (k + 1)) * cR n k k := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum, sum_range_choose]
    ring
  rw [h0]
  linarith [hT, hguess, hsum]

/-! ### The simplified bound -/

lemma sum_range_sub (k : ℕ) : 2 * ∑ j ∈ range k, (k - j) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : ∑ j ∈ range k, (k + 1 - j) = ∑ j ∈ range k, (k - j) + k := by
      have e : ∀ j ∈ range k, k + 1 - j = (k - j) + 1 := by
        intro j hj
        have := Finset.mem_range.mp hj
        omega
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one]
    rw [Finset.sum_range_succ, h, show k + 1 - k = 1 by omega]
    nlinarith [ih]

lemma prod_le_pow (k : ℕ) :
    ∏ i ∈ range k, ((2 : ℝ) ^ (i + 1) - 1) ≤ 2 ^ (∑ j ∈ range k, (k - j)) := by
  have h1 : ∏ i ∈ range k, ((2 : ℝ) ^ (i + 1) - 1) ≤ ∏ i ∈ range k, (2 : ℝ) ^ (i + 1) := by
    apply Finset.prod_le_prod
    · intro i _
      have : (1 : ℝ) ≤ 2 ^ (i + 1) := by
        have : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
        exact_mod_cast this
      linarith
    · intro i _
      linarith
  have h2 : ∏ i ∈ range k, (2 : ℝ) ^ (i + 1) = 2 ^ (∑ i ∈ range k, (i + 1)) :=
    Finset.prod_pow_eq_pow_sum _ _ _
  have h3 : ∑ i ∈ range k, (i + 1) = ∑ j ∈ range k, (k - j) := by
    rw [← Finset.sum_range_reflect (fun i => i + 1) k]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have := Finset.mem_range.mp hj
    omega
  rw [h2, h3] at h1
  exact h1

/-- **Main theorem**, in the form of the last line of the paper's (9):
`P_succ ≤ 2^k/2^n + T ε + S · C(T, k+1) · 4^{k²} / (2^{nk} ε^{2k})`. -/
theorem main_bound' (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    succProb L T ≤ 2 ^ k / 2 ^ n + T * ε
      + Fintype.card m * (T.choose (k + 1)) * 4 ^ (k ^ 2) / (2 ^ (n * k) * ε ^ (2 * k)) := by
  have h := main_bound L T k hk hε
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ∑ j ∈ range k, (k - j) := ⟨_, rfl⟩
  have hprod := prod_le_pow k
  rw [← hs] at h hprod
  have hs2 : 2 * s = k * (k + 1) := by rw [hs]; exact sum_range_sub k
  have hcR : cR n k k ≤ 2 ^ s * ((2 : ℝ) ^ (k - 1) / 2 ^ n) ^ k := by
    unfold cR
    exact mul_le_mul_of_nonneg_right hprod (by positivity)
  have hexp : (2 : ℝ) ^ s * 2 ^ s * ((2 : ℝ) ^ (k - 1)) ^ k = 4 ^ (k ^ 2) := by
    rw [← pow_add, ← pow_mul, ← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have e : (k - 1) * k + k = k * k := by
      calc (k - 1) * k + k = (k - 1 + 1) * k := by ring
        _ = k * k := by rw [hk1]
    nlinarith [hs2, e]
  have hS : (0 : ℝ) ≤ Fintype.card m := Nat.cast_nonneg _
  have hC : (0 : ℝ) ≤ T.choose (k + 1) := Nat.cast_nonneg _
  have hε2 : (0 : ℝ) < ε ^ (2 * k) := pow_pos hε _
  have hεne : ε ≠ 0 := hε.ne'
  have hfac : (0 : ℝ) ≤ Fintype.card m * 2 ^ s / ε ^ (2 * k) * (T.choose (k + 1)) :=
    mul_nonneg (div_nonneg (mul_nonneg hS (pow_nonneg (by norm_num) _)) hε2.le) hC
  have key : Fintype.card m * 2 ^ s / ε ^ (2 * k) * (T.choose (k + 1)) * cR n k k
      ≤ Fintype.card m * (T.choose (k + 1)) * 4 ^ (k ^ 2) / (2 ^ (n * k) * ε ^ (2 * k)) := by
    calc Fintype.card m * 2 ^ s / ε ^ (2 * k) * (T.choose (k + 1)) * cR n k k
        ≤ Fintype.card m * 2 ^ s / ε ^ (2 * k) * (T.choose (k + 1))
            * (2 ^ s * ((2 : ℝ) ^ (k - 1) / 2 ^ n) ^ k) :=
          mul_le_mul_of_nonneg_left hcR hfac
      _ = Fintype.card m * (T.choose (k + 1)) * (2 ^ s * 2 ^ s * ((2 : ℝ) ^ (k - 1)) ^ k)
            / (2 ^ (n * k) * ε ^ (2 * k)) := by
          rw [div_pow]
          field_simp
          ring
      _ = Fintype.card m * (T.choose (k + 1)) * 4 ^ (k ^ 2) / (2 ^ (n * k) * ε ^ (2 * k)) := by
          rw [hexp]
  linarith [h, key]

end

end ParityLearning
