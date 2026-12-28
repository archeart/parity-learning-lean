import ParityLearning.Prepared

/-!
# Forgetting against one test (Section 5 of the paper, "The best forgetting against one test")

Fix a test `Q` (a family `0 ⪯ Qₓ ⪯ 1`). For a system `J` let `Q_J = E_{μ_J} Qₓ` and
`q_J = λ₁(Q_J)` (`qv`). On each full system `G`, the rule keeps a proper subsystem `best G`
maximizing `q_J`, and replaces the memory by a top eigenvector of `Q_{best G}` (`topvec`).

* `forgetPrep_valid` : the forgotten state is prepared from at most `k - 1` equations;
* `forget_loss`      : `pair Q ρ ≤ pair Q ρ̂ + ε + ∑_{G essential} ν(G)`  (the paper's (12)
  combined with the definition of essential systems).

The paper then takes a minimax over all tests; here the test is the final measurement pulled back
to the current time (see `Main.lean`), so one test per step suffices.
-/

namespace ParityLearning

noncomputable section
open Classical Finset Matrix
open scoped ComplexOrder

variable {n : ℕ} {m : Type} [Fintype m] [DecidableEq m] [Nonempty m]

variable (Q : V n → Matrix m m ℂ)

/-- `q_J = λ₁(E_{μ_J} Qₓ)`. -/
def qv (J : Sys n) : ℝ := lmax (avg J Q)

/-- A proper subsystem of `G` with the largest `q_J` (or `G` itself if there is none). -/
def best (G : Sys n) : Sys n :=
  if h : (univ.filter (fun J : Sys n => J < G)).Nonempty then
    Classical.choose (Finset.exists_max_image _ (qv Q) h)
  else G

lemma best_spec (G : Sys n) (h : (univ.filter (fun J : Sys n => J < G)).Nonempty) :
    best Q G < G ∧ ∀ J, J < G → qv Q J ≤ qv Q (best Q G) := by
  have hs := Classical.choose_spec (Finset.exists_max_image _ (qv Q) h)
  rw [best, dif_pos h]
  refine ⟨(Finset.mem_filter.mp hs.1).2, fun J hJ => hs.2 J ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩

lemma lower_nonempty {G : Sys n} (hG : 1 ≤ G.rk) :
    (univ.filter (fun J : Sys n => J < G)).Nonempty := by
  refine ⟨Sys.bot, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact Sys.lt_of_le_of_rk_lt (Sys.bot_le_sys G) (by rw [Sys.rk_bot]; omega)

lemma best_lt {G : Sys n} (hG : 1 ≤ G.rk) : best Q G < G :=
  (best_spec Q G (lower_nonempty hG)).1

lemma le_qv_best {G J : Sys n} (hJ : J < G) : qv Q J ≤ qv Q (best Q G) := by
  have hG : 1 ≤ G.rk := by
    have := Sys.rk_lt_of_lt hJ
    omega
  exact (best_spec Q G (lower_nonempty hG)).2 J hJ

lemma rk_best_lt {G : Sys n} (hG : 1 ≤ G.rk) : (best Q G).rk < G.rk :=
  Sys.rk_lt_of_lt (best_lt Q hG)

/-- A unit top eigenvector of `Q_J`. -/
def topvec (J : Sys n) : m → ℂ :=
  if h : (avg J Q).IsHermitian then Classical.choose (exists_eig_lmax h) else 0

lemma topvec_spec {Q : V n → Matrix m m ℂ} (hQ : ∀ x, IsTest (Q x)) (J : Sys n) :
    nsq (topvec Q J) = 1 ∧ (avg J Q) *ᵥ topvec Q J = ((qv Q J : ℝ) : ℂ) • topvec Q J := by
  have hH : (avg J Q).IsHermitian := (avg_isTest hQ J).1.1
  unfold topvec
  rw [dif_pos hH]
  exact Classical.choose_spec (exists_eig_lmax hH)

lemma qv_nonneg {Q : V n → Matrix m m ℂ} (hQ : ∀ x, IsTest (Q x)) (J : Sys n) : 0 ≤ qv Q J :=
  lmax_nonneg_of_psd (avg_isTest hQ J).1

lemma qv_le_one {Q : V n → Matrix m m ℂ} (hQ : ∀ x, IsTest (Q x)) (J : Sys n) : qv Q J ≤ 1 :=
  lmax_le_one (avg_isTest hQ J).1.1 (avg_isTest hQ J).2

/-- Essential systems for the test `Q` (Definition 5.1). -/
def ess (ε : ℝ) (k : ℕ) : Finset (Sys n) :=
  univ.filter (fun G : Sys n => G.rk = k ∧ ∀ J : Sys n, J < G → qv Q J + ε < qv Q G)

/-- The forgotten state of `P` under the deterministic rule `best`, `topvec`. -/
def forgetPrep (k : ℕ) (P : Prep n m) : Prep n m :=
  ⟨fun J => (if J.rk < k then P.W J else 0)
    + ∑ G, if G.rk = k ∧ best Q G = J then ((P.wt G : ℝ) : ℂ) • proj (topvec Q J) else 0⟩

/-- The system kept from `G`. -/
def keep (k : ℕ) (G : Sys n) : Sys n := if G.rk < k then G else best Q G

lemma keep_spec {k : ℕ} (hk : 1 ≤ k) {G : Sys n} (hG : G.rk ≤ k) :
    keep Q k G ≤ G ∧ (keep Q k G).rk < k := by
  unfold keep
  by_cases h : G.rk < k
  · rw [if_pos h]
    exact ⟨le_rfl, h⟩
  · rw [if_neg h]
    have hGk : G.rk = k := by omega
    have h1 : 1 ≤ G.rk := by omega
    exact ⟨le_of_lt (best_lt Q h1), by have := rk_best_lt Q h1; omega⟩

variable {Q}

theorem forgetPrep_valid (hQ : ∀ x, IsTest (Q x)) {k : ℕ} (hk : 1 ≤ k) {P : Prep n m}
    (hP : P.Valid k) : (forgetPrep Q k P).Valid (k - 1) where
  psd J := by
    show Matrix.PosSemidef ((if J.rk < k then P.W J else 0)
      + ∑ G, if G.rk = k ∧ best Q G = J then ((P.wt G : ℝ) : ℂ) • proj (topvec Q J) else 0)
    refine Matrix.PosSemidef.add ?_ ?_
    · split_ifs
      · exact hP.psd J
      · exact psd_zero
    · apply psd_sum
      intro G _
      split_ifs
      · exact psd_smul_real (proj_psd _) (Prep.wt_nonneg hP.psd G)
      · exact psd_zero
  rank J hJ := by
    show (if J.rk < k then P.W J else 0)
      + ∑ G, (if G.rk = k ∧ best Q G = J then ((P.wt G : ℝ) : ℂ) • proj (topvec Q J) else 0) = 0
    rw [if_neg (show ¬ J.rk < k by omega), zero_add]
    apply Finset.sum_eq_zero
    intro G _
    rw [if_neg]
    rintro ⟨hG, rfl⟩
    have := rk_best_lt Q (G := G) (by omega)
    omega
  total := by
    have hw : ∀ J, (forgetPrep Q k P).wt J
        = (if J.rk < k then P.wt J else 0)
          + ∑ G, if G.rk = k ∧ best Q G = J then P.wt G else 0 := by
      intro J
      show (Matrix.trace ((if J.rk < k then P.W J else 0)
        + ∑ G, if G.rk = k ∧ best Q G = J then ((P.wt G : ℝ) : ℂ) • proj (topvec Q J) else 0)).re
          = _
      rw [Matrix.trace_add, Complex.add_re, Matrix.trace_sum, Complex.re_sum]
      congr 1
      · split_ifs
        · rfl
        · simp
      · refine Finset.sum_congr rfl (fun G _ => ?_)
        split_ifs
        · rw [Matrix.trace_smul, trace_proj, (topvec_spec hQ J).1, smul_eq_mul,
            Complex.ofReal_one, mul_one, Complex.ofReal_re]
        · simp
    simp only [hw]
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := univ) (t := univ)]
    have h2 : ∀ G : Sys n, ∑ J : Sys n, (if G.rk = k ∧ best Q G = J then P.wt G else 0)
        = if G.rk = k then P.wt G else 0 := by
      intro G
      by_cases hG : G.rk = k
      · have e : ∀ J : Sys n, (if G.rk = k ∧ best Q G = J then P.wt G else 0)
            = if best Q G = J then P.wt G else 0 := by
          intro J
          by_cases hb : best Q G = J
          · rw [if_pos ⟨hG, hb⟩, if_pos hb]
          · rw [if_neg (fun h => hb h.2), if_neg hb]
        simp only [e]
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), if_pos hG]
      · have e : ∀ J : Sys n, (if G.rk = k ∧ best Q G = J then P.wt G else 0) = 0 :=
          fun J => if_neg (fun h => hG h.1)
        simp only [e, Finset.sum_const_zero]
        rw [if_neg hG]
    simp only [h2]
    rw [← Finset.sum_add_distrib, ← hP.total]
    refine Finset.sum_congr rfl (fun G _ => ?_)
    by_cases h1 : G.rk < k
    · rw [if_pos h1, if_neg (show ¬ G.rk = k by omega), add_zero]
    · by_cases h2 : G.rk = k
      · rw [if_neg h1, if_pos h2, zero_add]
      · have h3 : k < G.rk := by omega
        rw [if_neg h1, if_neg h2, add_zero]
        show 0 = (P.W G).trace.re
        rw [hP.rank G h3]
        simp

/-- The weights of the forgotten preparation: the mass of `G` moves to `keep G`. -/
theorem wt_forgetPrep (hQ : ∀ x, IsTest (Q x)) {k : ℕ} {P : Prep n m} (hP : P.Valid k)
    (J : Sys n) :
    (forgetPrep Q k P).wt J = ∑ G, if keep Q k G = J then P.wt G else 0 := by
  have hw : (forgetPrep Q k P).wt J
      = (if J.rk < k then P.wt J else 0)
        + ∑ G, if G.rk = k ∧ best Q G = J then P.wt G else 0 := by
    show (Matrix.trace ((if J.rk < k then P.W J else 0)
      + ∑ G, if G.rk = k ∧ best Q G = J then ((P.wt G : ℝ) : ℂ) • proj (topvec Q J) else 0)).re
        = _
    rw [Matrix.trace_add, Complex.add_re, Matrix.trace_sum, Complex.re_sum]
    congr 1
    · split_ifs
      · rfl
      · simp
    · refine Finset.sum_congr rfl (fun G _ => ?_)
      split_ifs
      · rw [Matrix.trace_smul, trace_proj, (topvec_spec hQ J).1, smul_eq_mul,
          Complex.ofReal_one, mul_one, Complex.ofReal_re]
      · simp
  rw [hw]
  have hsplit : ∀ G : Sys n, (if keep Q k G = J then P.wt G else 0)
      = (if G.rk < k ∧ G = J then P.wt G else 0)
        + (if G.rk = k ∧ best Q G = J then P.wt G else 0) := by
    intro G
    unfold keep
    by_cases h1 : G.rk < k
    · have h2 : ¬ G.rk = k := by omega
      simp [h1, h2]
    · by_cases h2 : G.rk = k
      · simp [h1, h2]
      · have h3 : k < G.rk := by omega
        have h0 : P.wt G = 0 := by
          show (P.W G).trace.re = 0
          rw [hP.rank G h3]
          simp
        simp [h1, h2, h0]
  simp only [hsplit]
  rw [Finset.sum_add_distrib]
  congr 1
  by_cases hJ : J.rk < k
  · rw [if_pos hJ]
    rw [Finset.sum_eq_single J]
    · simp [hJ]
    · intro G _ hGJ
      simp [hGJ]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hJ]
    symm
    apply Finset.sum_eq_zero
    intro G _
    rw [if_neg]
    rintro ⟨h1, rfl⟩
    exact hJ h1

/-- The acceptance probability of `Q` on the forgotten state. -/
theorem pair_forgetPrep (hQ : ∀ x, IsTest (Q x)) {k : ℕ} (P : Prep n m) :
    pair Q (forgetPrep Q k P).state
      = ∑ G, ((if G.rk < k then ((avg G Q) * P.W G).trace.re else 0)
          + (if G.rk = k then P.wt G * qv Q (best Q G) else 0)) := by
  rw [pair_prep]
  have hJ : ∀ J : Sys n, ((avg J Q) * (forgetPrep Q k P).W J).trace.re
      = (if J.rk < k then ((avg J Q) * P.W J).trace.re else 0)
        + ∑ G, if G.rk = k ∧ best Q G = J then P.wt G * qv Q J else 0 := by
    intro J
    show (Matrix.trace ((avg J Q) * ((if J.rk < k then P.W J else 0)
      + ∑ G, if G.rk = k ∧ best Q G = J then ((P.wt G : ℝ) : ℂ) • proj (topvec Q J) else 0))).re
        = _
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Finset.mul_sum, Matrix.trace_sum,
      Complex.re_sum]
    congr 1
    · split_ifs
      · rfl
      · simp
    · refine Finset.sum_congr rfl (fun G _ => ?_)
      split_ifs
      · rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_proj, smul_eq_mul,
          Complex.re_ofReal_mul, (topvec_spec hQ J).2, ip_smul_right, ip_self,
          (topvec_spec hQ J).1, Complex.ofReal_one, mul_one, Complex.ofReal_re]
      · simp
  simp only [hJ]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := univ) (t := univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun G _ => ?_)
  congr 1
  by_cases hG : G.rk = k
  · have e : ∀ J : Sys n, (if G.rk = k ∧ best Q G = J then P.wt G * qv Q J else 0)
        = if best Q G = J then P.wt G * qv Q J else 0 := by
      intro J
      by_cases hb : best Q G = J
      · rw [if_pos ⟨hG, hb⟩, if_pos hb]
      · rw [if_neg (fun h => hb h.2), if_neg hb]
    simp only [e]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), if_pos hG]
  · have e : ∀ J : Sys n, (if G.rk = k ∧ best Q G = J then P.wt G * qv Q J else 0) = 0 :=
      fun J => if_neg (fun h => hG h.1)
    simp only [e, Finset.sum_const_zero]
    rw [if_neg hG]

/-- The loss of forgetting against one test. -/
theorem forget_loss (hQ : ∀ x, IsTest (Q x)) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    {P : Prep n m} (hP : P.Valid k) :
    pair Q P.state ≤ pair Q (forgetPrep Q k P).state + ε + ∑ G ∈ ess Q ε k, P.wt G := by
  rw [pair_forgetPrep hQ P, pair_prep]
  have hwt := Prep.wt_nonneg hP.psd
  have hpt : ∀ G : Sys n, ((avg G Q) * P.W G).trace.re
      ≤ ((if G.rk < k then ((avg G Q) * P.W G).trace.re else 0)
          + (if G.rk = k then P.wt G * qv Q (best Q G) else 0))
        + ε * P.wt G + (if G ∈ ess Q ε k then P.wt G else 0) := by
    intro G
    by_cases h1 : G.rk < k
    · have h2 : ¬ G.rk = k := by omega
      have h3 : G ∉ ess Q ε k := by
        intro h
        exact h2 (Finset.mem_filter.mp h).2.1
      rw [if_pos h1, if_neg h2, if_neg h3]
      nlinarith [hwt G]
    · by_cases h2 : G.rk = k
      · rw [if_neg h1, if_pos h2, zero_add]
        have hq : ((avg G Q) * P.W G).trace.re ≤ qv Q G * P.wt G :=
          trace_mul_le (avg_isTest hQ G).1.1 (hP.psd G)
        have hb : qv Q G ≤ qv Q (best Q G) + ε + (if G ∈ ess Q ε k then 1 else 0) := by
          by_cases he : G ∈ ess Q ε k
          · rw [if_pos he]
            have := qv_le_one hQ G
            have := qv_nonneg hQ (best Q G)
            linarith
          · rw [if_neg he]
            have hne : ¬ ∀ J : Sys n, J < G → qv Q J + ε < qv Q G := by
              intro hall
              exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hall⟩)
            push_neg at hne
            obtain ⟨J, hJG, hJ⟩ := hne
            have := le_qv_best Q hJG
            linarith
        have hw := hwt G
        by_cases he : G ∈ ess Q ε k
        · rw [if_pos he] at hb ⊢
          nlinarith
        · rw [if_neg he] at hb ⊢
          nlinarith
      · have h3 : k < G.rk := by omega
        have h4 : G ∉ ess Q ε k := by
          intro h
          exact h2 (Finset.mem_filter.mp h).2.1
        rw [if_neg h1, if_neg h2, if_neg h4, hP.rank G h3]
        simp only [Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
        nlinarith [hwt G]
  calc ∑ G, ((avg G Q) * P.W G).trace.re
      ≤ ∑ G, (((if G.rk < k then ((avg G Q) * P.W G).trace.re else 0)
          + (if G.rk = k then P.wt G * qv Q (best Q G) else 0))
        + ε * P.wt G + (if G ∈ ess Q ε k then P.wt G else 0)) :=
        Finset.sum_le_sum (fun G _ => hpt G)
    _ = ∑ G, ((if G.rk < k then ((avg G Q) * P.W G).trace.re else 0)
          + (if G.rk = k then P.wt G * qv Q (best Q G) else 0))
        + ε + ∑ G ∈ ess Q ε k, P.wt G := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hP.total, mul_one,
          Finset.sum_ite_mem, Finset.univ_inter]

end

end ParityLearning
