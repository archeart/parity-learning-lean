import ParityLearning.Forget

/-!
# Counting essential systems (Lemma 5.2 of the paper, proved in Section 6)

Fix a test `Q`. For every essential `G` let `ψ_G = topvec Q G`, a unit top eigenvector of `Q_G`,
and for every system `J` let `N_J = ∑_{G ⊇ J essential} |ψ_G⟩⟨ψ_G|` (`Nop`).

* `chain_step` : if `rk J < k` and `‖N_J‖ > 0` then some `K ≻ J` has
  `ε² ‖N_J‖ < 2^{k - rk J} ‖N_K‖`  (the paper's (13));
* `card_ess`   : `#{essential} · ε^{2k} ≤ S · 2^{∑_{j<k} (k-j)}`, i.e. at most
  `S ε^{-2k} 2^{k(k+1)/2}` essential systems.
-/

namespace ParityLearning

noncomputable section
open Classical Finset Matrix
open scoped ComplexOrder

variable {n : ℕ} {m : Type} [Fintype m] [DecidableEq m] [Nonempty m]

/-- `N_J = ∑_{G ⊇ J essential} |ψ_G⟩⟨ψ_G|`. -/
def Nop (Q : V n → Matrix m m ℂ) (ε : ℝ) (k : ℕ) (J : Sys n) : Matrix m m ℂ :=
  ∑ G ∈ (ess Q ε k).filter (fun G => J ≤ G), proj (topvec Q G)

variable {Q : V n → Matrix m m ℂ} {ε : ℝ} {k : ℕ}

lemma Nop_mulVec (J : Sys n) (v : m → ℂ) :
    Nop Q ε k J *ᵥ v
      = ∑ G ∈ (ess Q ε k).filter (fun G => J ≤ G), ip (topvec Q G) v • topvec Q G := by
  unfold Nop
  rw [sum_mulVec']
  exact Finset.sum_congr rfl (fun G _ => proj_mulVec _ _)

lemma Nop_psd (Q : V n → Matrix m m ℂ) (ε : ℝ) (k : ℕ) (J : Sys n) :
    (Nop Q ε k J).PosSemidef :=
  psd_sum _ _ (fun _ _ => proj_psd _)

lemma re_ip_Nop (J : Sys n) (v : m → ℂ) :
    (ip v (Nop Q ε k J *ᵥ v)).re
      = ∑ G ∈ (ess Q ε k).filter (fun G => J ≤ G), Complex.normSq (ip (topvec Q G) v) := by
  rw [Nop_mulVec, ip_sum_right, Complex.re_sum]
  refine Finset.sum_congr rfl (fun G _ => ?_)
  rw [ip_smul_right, ← ip_conj (topvec Q G) v, mul_comm, star_mul_self_eq, Complex.ofReal_re]

omit [DecidableEq m] [Nonempty m] in
lemma avg_mulVec (J : Sys n) (Q : V n → Matrix m m ℂ) (v : m → ℂ) :
    avg J Q *ᵥ v = avg J (fun x => Q x *ᵥ v) := by
  unfold avg
  exact sum_smul_mulVec _ _ _ v

/-- The number of essential systems is at most `S · ‖N_0‖`. -/
theorem card_ess_le (hQ : ∀ x, IsTest (Q x)) :
    ((ess Q ε k).card : ℝ) ≤ Fintype.card m * lmax (Nop Q ε k Sys.bot) := by
  have hfilt : (ess Q ε k).filter (fun G => Sys.bot ≤ G) = ess Q ε k :=
    Finset.filter_true_of_mem (fun G _ => Sys.bot_le_sys G)
  have h1 : ((ess Q ε k).card : ℝ)
      = ∑ i : m, (ip (Pi.single i 1) (Nop Q ε k Sys.bot *ᵥ Pi.single i 1)).re := by
    simp only [re_ip_Nop, hfilt, ip_single, normSq_star]
    rw [Finset.sum_comm]
    have h : ∀ G ∈ ess Q ε k, ∑ i, Complex.normSq (topvec Q G i) = 1 :=
      fun G _ => (topvec_spec hQ G).1
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1]
  calc ∑ i : m, (ip (Pi.single i 1) (Nop Q ε k Sys.bot *ᵥ Pi.single i 1)).re
      ≤ ∑ _i : m, lmax (Nop Q ε k Sys.bot) * 1 := by
        apply Finset.sum_le_sum
        intro i _
        have h := rayleigh_le (Nop_psd Q ε k Sys.bot).1 (Pi.single i 1)
        rw [nsq_single] at h
        exact h
    _ = Fintype.card m * lmax (Nop Q ε k Sys.bot) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- `‖N_J‖ ≤ 1` for a full system `J`: only `G = J` can contribute. -/
theorem lmax_Nop_le_one (hQ : ∀ x, IsTest (Q x)) {J : Sys n} (hJ : J.rk = k) :
    lmax (Nop Q ε k J) ≤ 1 := by
  obtain ⟨e, he1, he⟩ := exists_eig_lmax (Nop_psd Q ε k J).1
  rw [← ip_eig he1 he, re_ip_Nop]
  have hsub : (ess Q ε k).filter (fun G => J ≤ G) ⊆ {J} := by
    intro G hG
    rw [Finset.mem_filter] at hG
    rw [Finset.mem_singleton]
    have hGk : G.rk = k := (Finset.mem_filter.mp hG.1).2.1
    exact (Sys.eq_of_le_of_rk_eq hG.2 (by rw [hJ, hGk])).symm
  calc ∑ G ∈ (ess Q ε k).filter (fun G => J ≤ G), Complex.normSq (ip (topvec Q G) e)
      ≤ ∑ G ∈ ({J} : Finset (Sys n)), Complex.normSq (ip (topvec Q G) e) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Complex.normSq_nonneg _)
    _ ≤ 1 := by
        rw [Finset.sum_singleton]
        exact normSq_ip_le_one (topvec_spec hQ J).1 he1

/-- One more equation (the paper's (13)). -/
theorem chain_step (hQ : ∀ x, IsTest (Q x)) (hε : 0 < ε) {J : Sys n} (hJk : J.rk < k)
    (hpos : 0 < lmax (Nop Q ε k J)) :
    ∃ K ∈ J.exts, ε ^ 2 * lmax (Nop Q ε k J) < 2 ^ (k - J.rk) * lmax (Nop Q ε k K) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨v, hv1, hv⟩ := exists_eig_lmax (Nop_psd Q ε k J).1
  have ha2 : (2 : ℝ) ≤ 2 ^ (k - J.rk) := by
    have h1 : 1 ≤ k - J.rk := by omega
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - J.rk) := by
        exact pow_le_pow_right₀ (by norm_num) h1
  -- `∑_{K ≻ J} ⟨v, N_K v⟩ = (2^{k - rk J} - 1) ‖N_J‖`
  have hsumN : ∑ K ∈ J.exts, (ip v (Nop Q ε k K *ᵥ v)).re
      = ((2 : ℝ) ^ (k - J.rk) - 1) * lmax (Nop Q ε k J) := by
    have h1 : ∑ K ∈ J.exts, (ip v (Nop Q ε k K *ᵥ v)).re
        = ∑ G ∈ ess Q ε k, ((J.exts.filter (fun K => K ≤ G)).card : ℝ)
            * Complex.normSq (ip (topvec Q G) v) := by
      simp only [re_ip_Nop, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun G _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∀ G ∈ ess Q ε k, ((J.exts.filter (fun K => K ≤ G)).card : ℝ)
          * Complex.normSq (ip (topvec Q G) v)
        = ((2 : ℝ) ^ (k - J.rk) - 1)
          * (if J ≤ G then Complex.normSq (ip (topvec Q G) v) else 0) := by
      intro G hG
      by_cases hJG : J ≤ G
      · rw [if_pos hJG, Sys.card_exts_le J G hJG, (Finset.mem_filter.mp hG).2.1]
      · rw [if_neg hJG, Sys.exts_filter_empty hJG, Finset.card_empty, Nat.cast_zero, zero_mul,
          mul_zero]
    rw [h1, Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.sum_filter, ← re_ip_Nop, hv,
      ip_smul_right, ip_self, hv1, Complex.ofReal_one, mul_one, Complex.ofReal_re]
  -- (A): `2^{k - rk J} ∑_K ‖N_K v‖² ≤ ε² ‖N_J‖ (2^{k - rk J} - 1) ‖N_J‖`
  have hA : (2 : ℝ) ^ (k - J.rk) * ∑ K ∈ J.exts, nsq (Nop Q ε k K *ᵥ v)
      ≤ ε ^ 2 * lmax (Nop Q ε k J)
        * (((2 : ℝ) ^ (k - J.rk) - 1) * lmax (Nop Q ε k J)) := by
    rw [← hsumN, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro K hK
    have h1 := nsq_mulVec_le_lmax (Nop_psd Q ε k K) v
    have h2 := hcon K hK
    have h3 := re_ip_nonneg_of_psd (Nop_psd Q ε k K) v
    have h4 : (0 : ℝ) ≤ 2 ^ (k - J.rk) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h4, mul_le_mul_of_nonneg_right h2 h3]
  -- (B): `∑_K ‖D_K v‖² ≤ 1/2`, by Parseval's identity
  have hB : ∑ K ∈ J.exts, nsq (avg K Q *ᵥ v - avg J Q *ᵥ v) ≤ 1 / 2 := by
    have hf : ∀ K : Sys n, avg K Q *ᵥ v = avg K (fun x => Q x *ᵥ v) :=
      fun K => avg_mulVec K Q v
    simp only [hf]
    rw [parseval_exts]
    have h1 : ∑ x, J.mu x * nsq (Q x *ᵥ v) ≤ (ip v (avg J (fun x => Q x *ᵥ v))).re := by
      rw [avg, ip_sum_right, Complex.re_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [ip_smul_right, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left (nsq_mulVec_le_of_test (hQ x).1 (hQ x).2 v) (J.mu_nonneg x)
    have h2 : (ip v (avg J (fun x => Q x *ᵥ v))).re ^ 2 ≤ nsq (avg J (fun x => Q x *ᵥ v)) :=
      re_ip_sq_le hv1
    nlinarith [sq_nonneg (2 * (ip v (avg J (fun x => Q x *ᵥ v))).re - 1)]
  -- (R): `ε ‖N_J‖ ≤ Re ∑_K ⟨N_K v, D_K v⟩`
  have hR1 : ∑ K ∈ J.exts, ip (Nop Q ε k K *ᵥ v) (avg K Q *ᵥ v - avg J Q *ᵥ v)
      = ∑ G ∈ (ess Q ε k).filter (fun G => J ≤ G),
          star (ip (topvec Q G) v) * ip (topvec Q G) ((avg G Q - avg J Q) *ᵥ v) := by
    have e1 : ∀ K : Sys n, ip (Nop Q ε k K *ᵥ v) (avg K Q *ᵥ v - avg J Q *ᵥ v)
        = ∑ G ∈ ess Q ε k, if K ≤ G then
            star (ip (topvec Q G) v) * ip (topvec Q G) (avg K Q *ᵥ v - avg J Q *ᵥ v) else 0 := by
      intro K
      rw [Nop_mulVec, ip_sum_left, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun G _ => ?_)
      split_ifs
      · rw [ip_smul_left]
      · rfl
    simp only [e1]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun G _ => ?_)
    rw [← Finset.sum_filter, ← Finset.mul_sum, ← ip_sum_right]
    by_cases hJG : J ≤ G
    · rw [if_pos hJG]
      congr 2
      rw [← telescope J G hJG Q, sum_mulVec']
      refine Finset.sum_congr rfl (fun K _ => ?_)
      rw [Matrix.sub_mulVec]
    · rw [if_neg hJG, Sys.exts_filter_empty hJG, Finset.sum_empty, ip_zero_right, mul_zero]
  have hR2 : ∀ G : Sys n,
      star (ip (topvec Q G) v) * ip (topvec Q G) ((avg G Q - avg J Q) *ᵥ v)
        = ((qv Q G * Complex.normSq (ip (topvec Q G) v) : ℝ) : ℂ)
          - star (ip (topvec Q G) v) * ip (topvec Q G) (avg J Q *ᵥ v) := by
    intro G
    rw [Matrix.sub_mulVec, ip_sub_right, mul_sub]
    congr 1
    rw [ip_mulVec_herm (avg_isTest hQ G).1.1, (topvec_spec hQ G).2, ip_smul_left,
      Complex.ofReal_mul, ← star_mul_self_eq,
      show star ((qv Q G : ℝ) : ℂ) = ((qv Q G : ℝ) : ℂ) from Complex.conj_ofReal _]
    ring
  have hR3 : ∑ G ∈ (ess Q ε k).filter (fun G => J ≤ G),
        star (ip (topvec Q G) v) * ip (topvec Q G) (avg J Q *ᵥ v)
      = ((lmax (Nop Q ε k J) : ℝ) : ℂ) * ip v (avg J Q *ᵥ v) := by
    calc ∑ G ∈ (ess Q ε k).filter (fun G => J ≤ G),
          star (ip (topvec Q G) v) * ip (topvec Q G) (avg J Q *ᵥ v)
        = ip (Nop Q ε k J *ᵥ v) (avg J Q *ᵥ v) := by
          rw [Nop_mulVec, ip_sum_left]
          simp only [ip_smul_left]
      _ = ((lmax (Nop Q ε k J) : ℝ) : ℂ) * ip v (avg J Q *ᵥ v) := by
          rw [hv, ip_smul_left,
            show star ((lmax (Nop Q ε k J) : ℝ) : ℂ) = ((lmax (Nop Q ε k J) : ℝ) : ℂ)
              from Complex.conj_ofReal _]
  have hR : ε * lmax (Nop Q ε k J)
      ≤ ∑ K ∈ J.exts, (ip (Nop Q ε k K *ᵥ v) (avg K Q *ᵥ v - avg J Q *ᵥ v)).re := by
    rw [← Complex.re_sum, hR1, Finset.sum_congr rfl (fun G _ => hR2 G), Finset.sum_sub_distrib,
      hR3, Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul]
    simp only [Complex.ofReal_re]
    have hF : ∀ G ∈ (ess Q ε k).filter (fun G => J ≤ G),
        (qv Q J + ε) * Complex.normSq (ip (topvec Q G) v)
          ≤ qv Q G * Complex.normSq (ip (topvec Q G) v) := by
      intro G hG
      rw [Finset.mem_filter] at hG
      have hGe := (Finset.mem_filter.mp hG.1).2
      have hlt : J < G := Sys.lt_of_le_of_rk_lt hG.2 (by rw [hGe.1]; exact hJk)
      exact mul_le_mul_of_nonneg_right (le_of_lt (hGe.2 J hlt)) (Complex.normSq_nonneg _)
    have hsum := Finset.sum_le_sum hF
    rw [← Finset.mul_sum] at hsum
    have hlam : ∑ G ∈ (ess Q ε k).filter (fun G => J ≤ G), Complex.normSq (ip (topvec Q G) v)
        = lmax (Nop Q ε k J) := by
      rw [← re_ip_Nop, hv, ip_smul_right, ip_self, hv1, Complex.ofReal_one, mul_one,
        Complex.ofReal_re]
    rw [hlam] at hsum
    have hray : (ip v (avg J Q *ᵥ v)).re ≤ qv Q J := by
      have h := rayleigh_le (avg_isTest hQ J).1.1 v
      rw [hv1, mul_one] at h
      exact h
    nlinarith [hpos]
  -- the arithmetic–geometric mean inequality, summed over the extensions
  have hAM : 2 * (ε * lmax (Nop Q ε k J))
        * ∑ K ∈ J.exts, (ip (Nop Q ε k K *ᵥ v) (avg K Q *ᵥ v - avg J Q *ᵥ v)).re
      ≤ (ε * lmax (Nop Q ε k J)) ^ 2 * ∑ K ∈ J.exts, nsq (avg K Q *ᵥ v - avg J Q *ᵥ v)
        + ∑ K ∈ J.exts, nsq (Nop Q ε k K *ᵥ v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro K _
    rw [re_ip_comm]
    exact two_mul_re_ip_le _ _ _
  -- the contradiction
  have hs : 0 < ε * lmax (Nop Q ε k J) := mul_pos hε hpos
  have e1 : (ε * lmax (Nop Q ε k J)) * (ε * lmax (Nop Q ε k J))
      ≤ (ε * lmax (Nop Q ε k J))
        * ∑ K ∈ J.exts, (ip (Nop Q ε k K *ᵥ v) (avg K Q *ᵥ v - avg J Q *ᵥ v)).re :=
    mul_le_mul_of_nonneg_left hR hs.le
  have e2 : (ε * lmax (Nop Q ε k J)) ^ 2 * ∑ K ∈ J.exts, nsq (avg K Q *ᵥ v - avg J Q *ᵥ v)
      ≤ (ε * lmax (Nop Q ε k J)) ^ 2 * (1 / 2) :=
    mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  have e3 : 3 / 2 * (ε * lmax (Nop Q ε k J)) ^ 2 ≤ ∑ K ∈ J.exts, nsq (Nop Q ε k K *ᵥ v) := by
    nlinarith [hAM, e1, e2]
  have e4 : (2 : ℝ) ^ (k - J.rk) * (3 / 2 * (ε * lmax (Nop Q ε k J)) ^ 2)
      ≤ (2 : ℝ) ^ (k - J.rk) * ∑ K ∈ J.exts, nsq (Nop Q ε k K *ᵥ v) :=
    mul_le_mul_of_nonneg_left e3 (by positivity)
  have e5 : 0 < (ε * lmax (Nop Q ε k J)) ^ 2 := by positivity
  nlinarith [hA, e4, ha2, e5]

/-- The chain of common equations. -/
theorem chain (hQ : ∀ x, IsTest (Q x)) (hε : 0 < ε) (hpos0 : 0 < lmax (Nop Q ε k Sys.bot)) :
    ∀ i, i ≤ k → ∃ J : Sys n, J.rk = i ∧
      ε ^ (2 * i) * lmax (Nop Q ε k Sys.bot)
        ≤ (2 : ℝ) ^ (∑ j ∈ range i, (k - j)) * lmax (Nop Q ε k J)
  | 0, _ => ⟨Sys.bot, Sys.rk_bot, by simp⟩
  | i + 1, hi => by
    obtain ⟨J, hJ, hJb⟩ := chain hQ hε hpos0 i (by omega)
    have hJk : J.rk < k := by omega
    have hpos : 0 < lmax (Nop Q ε k J) := by
      have h1 : 0 < ε ^ (2 * i) * lmax (Nop Q ε k Sys.bot) := mul_pos (pow_pos hε _) hpos0
      have h2 : (0 : ℝ) < 2 ^ (∑ j ∈ range i, (k - j)) := by positivity
      by_contra hc
      push_neg at hc
      nlinarith [mul_le_mul_of_nonneg_left hc h2.le]
    obtain ⟨K, hK, hKb⟩ := chain_step hQ hε hJk hpos
    rw [hJ] at hKb
    refine ⟨K, by rw [Sys.rk_exts hK, hJ], ?_⟩
    rw [Finset.sum_range_succ, pow_add]
    have hS : (0 : ℝ) ≤ 2 ^ (∑ j ∈ range i, (k - j)) := by positivity
    calc ε ^ (2 * (i + 1)) * lmax (Nop Q ε k Sys.bot)
        = ε ^ 2 * (ε ^ (2 * i) * lmax (Nop Q ε k Sys.bot)) := by ring
      _ ≤ ε ^ 2 * (2 ^ (∑ j ∈ range i, (k - j)) * lmax (Nop Q ε k J)) :=
          mul_le_mul_of_nonneg_left hJb (sq_nonneg ε)
      _ = 2 ^ (∑ j ∈ range i, (k - j)) * (ε ^ 2 * lmax (Nop Q ε k J)) := by ring
      _ ≤ 2 ^ (∑ j ∈ range i, (k - j)) * (2 ^ (k - i) * lmax (Nop Q ε k K)) :=
          mul_le_mul_of_nonneg_left (le_of_lt hKb) hS
      _ = 2 ^ (∑ j ∈ range i, (k - j)) * 2 ^ (k - i) * lmax (Nop Q ε k K) := by ring

/-- Lemma 5.2: at most `S ε^{-2k} 2^{∑_{j<k} (k-j)}` full systems are essential. -/
theorem card_ess (hQ : ∀ x, IsTest (Q x)) (hε : 0 < ε) :
    ((ess Q ε k).card : ℝ) * ε ^ (2 * k)
      ≤ Fintype.card m * (2 : ℝ) ^ (∑ j ∈ range k, (k - j)) := by
  have h1 := card_ess_le (ε := ε) (k := k) hQ
  have hS : (0 : ℝ) ≤ Fintype.card m := Nat.cast_nonneg _
  have hl0 := lmax_nonneg_of_psd (Nop_psd Q ε k Sys.bot)
  rcases eq_or_lt_of_le hl0 with h0 | hpos0
  · rw [← h0, mul_zero] at h1
    have hc : ((ess Q ε k).card : ℝ) = 0 := le_antisymm h1 (Nat.cast_nonneg _)
    rw [hc, zero_mul]
    positivity
  · obtain ⟨J, hJ, hJb⟩ := chain hQ hε hpos0 k le_rfl
    have hJ1 := lmax_Nop_le_one (ε := ε) hQ hJ
    have hp : (0 : ℝ) ≤ ε ^ (2 * k) := (pow_pos hε _).le
    calc ((ess Q ε k).card : ℝ) * ε ^ (2 * k)
        ≤ (Fintype.card m * lmax (Nop Q ε k Sys.bot)) * ε ^ (2 * k) :=
          mul_le_mul_of_nonneg_right h1 hp
      _ = Fintype.card m * (ε ^ (2 * k) * lmax (Nop Q ε k Sys.bot)) := by ring
      _ ≤ Fintype.card m * ((2 : ℝ) ^ (∑ j ∈ range k, (k - j)) * lmax (Nop Q ε k J)) :=
          mul_le_mul_of_nonneg_left hJb hS
      _ ≤ Fintype.card m * ((2 : ℝ) ^ (∑ j ∈ range k, (k - j)) * 1) := by
          apply mul_le_mul_of_nonneg_left _ hS
          exact mul_le_mul_of_nonneg_left hJ1 (by positivity)
      _ = Fintype.card m * (2 : ℝ) ^ (∑ j ∈ range k, (k - j)) := by ring

end

end ParityLearning
