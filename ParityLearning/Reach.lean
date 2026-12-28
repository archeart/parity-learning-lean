import ParityLearning.Prepared

/-!
# Reaching a fixed system (Lemma 4.5 of the paper, proved in Section 7)

The hidden system evolves as follows: a system `G` of rank at most `k` is replaced by a subsystem
`φ G` of rank less than `k` (`φ` may depend on the time and is otherwise arbitrary), then a fresh
uniform equation `u` consistent with `φ G` is added. We bound the probability that the space of
normals of the hidden system contains a fixed subspace `M` of dimension `j`:

  `Pr[M ⊆ Ḡ_t] ≤ C(t, j) · ∏_{i ≤ j} (2^i - 1) · (2^{k-1} / 2^n)^j`.

The heart is `count_complete`: if `M ⊄ J̄`, the fresh normal `a` completes `M` only if, for one of
the `2^j - 1` hyperplanes `H` of `M` (here indexed by nonzero functionals `c`), `H ⊆ J̄` and `a`
lies in a fixed coset of `J̄`.
-/

namespace ParityLearning

noncomputable section
open Classical Finset

variable {n : ℕ}

/-- `Pr_ν[M ⊆ Ḡ]`. -/
def prSub (ν : Sys n → ℝ) (M : Submodule F2 (V n)) : ℝ :=
  ∑ G, ν G * (if M ≤ G.nrm then 1 else 0)

/-- `c_j = ∏_{i=1}^{j} (2^i - 1) · (2^{k-1} / 2^n)^j`. -/
def cR (n k j : ℕ) : ℝ :=
  (∏ i ∈ range j, ((2 : ℝ) ^ (i + 1) - 1)) * ((2 : ℝ) ^ (k - 1) / 2 ^ n) ^ j

lemma cR_succ (n k j : ℕ) :
    cR n k (j + 1) = ((2 : ℝ) ^ (j + 1) - 1) * ((2 : ℝ) ^ (k - 1) / 2 ^ n) * cR n k j := by
  unfold cR
  rw [Finset.prod_range_succ, pow_succ]
  ring

lemma cR_nonneg (n k j : ℕ) : 0 ≤ cR n k j := by
  unfold cR
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro i _
    have h : (1 : ℝ) ≤ 2 ^ (i + 1) := by
      have : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
      exact_mod_cast this
    linarith
  · positivity

/-! ### Hyperplanes of `M`, indexed by nonzero functionals -/

/-- The kernel of the functional with values `c` on the basis `b` of `M`. -/
def Hc {M : Submodule F2 (V n)} {j : ℕ} (b : Basis (Fin j) F2 M) (c : Fin j → F2) :
    Submodule F2 (V n) :=
  (LinearMap.ker (b.constr F2 c)).map M.subtype

/-- A basis vector on which `c` is nonzero. -/
def ellc {M : Submodule F2 (V n)} {j : ℕ} (b : Basis (Fin j) F2 M) (c : Fin j → F2) : V n :=
  if h : ∃ i, c i ≠ 0 then (b (Classical.choose h) : V n) else 0

lemma finrank_Hc {M : Submodule F2 (V n)} {j : ℕ} (hM : Module.finrank F2 M = j + 1)
    (b : Basis (Fin (j + 1)) F2 M) {c : Fin (j + 1) → F2} (hc : c ≠ 0) :
    Module.finrank F2 (Hc b c) = j := by
  have hφ : b.constr F2 c ≠ 0 := by
    intro h
    apply hc
    funext i
    have h' := congrArg (fun f : M →ₗ[F2] F2 => f (b i)) h
    simpa [Basis.constr_basis] using h'
  have hrange : LinearMap.range (b.constr F2 c) = ⊤ := by
    obtain ⟨z, hz⟩ : ∃ z, b.constr F2 c z ≠ 0 := by
      by_contra h
      push_neg at h
      exact hφ (LinearMap.ext h)
    rw [eq_top_iff]
    intro r _
    have h1 : b.constr F2 c z = 1 := F2_eq_one_of_ne_zero hz
    exact ⟨r • z, by rw [map_smul, h1, smul_eq_mul, mul_one]⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (b.constr F2 c)
  rw [hrange, finrank_top, Module.finrank_self, hM] at h1
  have hinj : Function.Injective M.subtype := by
    exact M.injective_subtype
  have h2 : Module.finrank F2 (Hc b c) = Module.finrank F2 (LinearMap.ker (b.constr F2 c)) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).symm
  rw [h2]
  omega

lemma exists_functional {J : Submodule F2 (V n)} {a : V n} (ha : a ∉ J) :
    ∃ ψ : V n →ₗ[F2] F2, (∀ y ∈ J, ψ y = 0) ∧ ψ a = 1 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F2 (V n ⧸ J), φ (J.mkQ a) ≠ 0 := by
    by_contra h
    push_neg at h
    have h0 : J.mkQ a = 0 := (Module.forall_dual_apply_eq_zero_iff F2 (J.mkQ a)).mp h
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact ha h0
  refine ⟨φ.comp J.mkQ, fun y hy => ?_, F2_eq_one_of_ne_zero hφ⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero J).mpr hy,
    map_zero]

/-- One fresh normal completes `M` only through a hyperplane of `M` already kept. -/
theorem count_complete {M J G : Submodule F2 (V n)} (hJG : J ≤ G) {j : ℕ}
    (b : Basis (Fin (j + 1)) F2 M) :
    ((univ.filter (fun a : V n => M ≤ J ⊔ Submodule.span F2 {a})).card : ℝ)
      ≤ 2 ^ n * (if M ≤ G then 1 else 0)
        + ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0),
            (if Hc b c ≤ G then 1 else 0) * ((univ.filter (fun a : V n => a ∈ J)).card : ℝ) := by
  have hnn : 0 ≤ ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0),
      (if Hc b c ≤ G then (1 : ℝ) else 0) * ((univ.filter (fun a : V n => a ∈ J)).card : ℝ) := by
    apply Finset.sum_nonneg
    intro c _
    split_ifs <;> positivity
  by_cases hMJ : M ≤ J
  · have hMG : M ≤ G := le_trans hMJ hJG
    rw [if_pos hMG, mul_one]
    have h : ((univ.filter (fun a : V n => M ≤ J ⊔ Submodule.span F2 {a})).card : ℝ) ≤ 2 ^ n := by
      rw [← card_V]
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    linarith
  · have hsub : univ.filter (fun a : V n => M ≤ J ⊔ Submodule.span F2 {a})
        ⊆ (univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0 ∧ Hc b c ≤ J)).biUnion
            (fun c => (univ.filter (fun y : V n => y ∈ J)).image (fun y => ellc b c + y)) := by
      intro a ha
      have hMa : M ≤ J ⊔ Submodule.span F2 {a} := (Finset.mem_filter.mp ha).2
      have haJ : a ∉ J := by
        intro haJ
        apply hMJ
        have he : J ⊔ Submodule.span F2 {a} = J :=
          sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem a J).mpr haJ)
        rw [he] at hMa
        exact hMa
      obtain ⟨ψ, hψJ, hψa⟩ := exists_functional haJ
      have key : ∀ w ∈ M, (ψ w = 0 → w ∈ J) ∧ (ψ w ≠ 0 → w + a ∈ J) := by
        intro w hw
        rcases mem_sup_span_F2.mp (hMa hw) with h | h
        · exact ⟨fun _ => h, fun h' => absurd (hψJ w h) h'⟩
        · have hw1 : ψ w = 1 := by
            have e : w = (w + a) + a := by rw [add_assoc, add_self_F2mod, add_zero]
            rw [e, map_add, hψJ _ h, hψa, zero_add]
          refine ⟨fun h0 => absurd hw1 ?_, fun _ => h⟩
          rw [h0]
          exact F2_one_ne_zero.symm
      obtain ⟨c, hcdef⟩ : ∃ c : Fin (j + 1) → F2, c = fun i => ψ (b i : V n) := ⟨_, rfl⟩
      have hconstr : b.constr F2 c = ψ.comp M.subtype := by
        apply b.ext
        intro i
        rw [Basis.constr_basis, hcdef]
        rfl
      obtain ⟨w0, hw0M, hw0J⟩ : ∃ w ∈ M, w ∉ J := by
        by_contra h
        push_neg at h
        exact hMJ h
      have hψw0 : ψ w0 ≠ 0 := fun h0 => hw0J ((key w0 hw0M).1 h0)
      have hc : c ≠ 0 := by
        intro hc0
        apply hψw0
        have h1 : b.constr F2 c ⟨w0, hw0M⟩ = 0 := by
          rw [hc0, map_zero, LinearMap.zero_apply]
        rw [hconstr] at h1
        exact h1
      have hHc : Hc b c ≤ J := by
        intro h hh
        rcases Submodule.mem_map.mp hh with ⟨z, hz, rfl⟩
        rw [LinearMap.mem_ker, hconstr] at hz
        exact (key z z.2).1 hz
      have hex : ∃ i, c i ≠ 0 := by
        by_contra h
        push_neg at h
        exact hc (funext h)
      have hell : ellc b c = (b (Classical.choose hex) : V n) := by
        unfold ellc
        rw [dif_pos hex]
      have hellM : ellc b c ∈ M := by
        rw [hell]
        exact (b _).2
      have hψell : ψ (ellc b c) ≠ 0 := by
        rw [hell]
        have h1 : c (Classical.choose hex) ≠ 0 := Classical.choose_spec hex
        exact fun h0 => h1 ((congrFun hcdef _).trans h0)
      have hella : ellc b c + a ∈ J := (key _ hellM).2 hψell
      rw [Finset.mem_biUnion]
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hHc⟩, ?_⟩
      rw [Finset.mem_image]
      refine ⟨ellc b c + a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hella⟩, ?_⟩
      rw [← add_assoc, add_self_F2mod, zero_add]
    have hcard := Finset.card_le_card hsub
    have hbu := Finset.card_biUnion_le
      (s := univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0 ∧ Hc b c ≤ J))
      (t := fun c => (univ.filter (fun y : V n => y ∈ J)).image (fun y => ellc b c + y))
    have himg : ∀ c : Fin (j + 1) → F2,
        ((univ.filter (fun y : V n => y ∈ J)).image (fun y => ellc b c + y)).card
          = (univ.filter (fun y : V n => y ∈ J)).card :=
      fun c => Finset.card_image_of_injective _ (add_right_injective _)
    simp only [himg] at hbu
    have h1 : ((univ.filter (fun a : V n => M ≤ J ⊔ Submodule.span F2 {a})).card : ℝ)
        ≤ ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0 ∧ Hc b c ≤ J),
            ((univ.filter (fun y : V n => y ∈ J)).card : ℝ) := by
      exact_mod_cast le_trans hcard hbu
    have h2 : ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0 ∧ Hc b c ≤ J),
          ((univ.filter (fun y : V n => y ∈ J)).card : ℝ)
        ≤ ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0),
            (if Hc b c ≤ G then 1 else 0) * ((univ.filter (fun a : V n => a ∈ J)).card : ℝ) := by
      calc ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0 ∧ Hc b c ≤ J),
            ((univ.filter (fun y : V n => y ∈ J)).card : ℝ)
          = ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0 ∧ Hc b c ≤ J),
              (if Hc b c ≤ G then 1 else 0) * ((univ.filter (fun a : V n => a ∈ J)).card : ℝ) := by
            refine Finset.sum_congr rfl (fun c hc => ?_)
            rw [if_pos (le_trans (Finset.mem_filter.mp hc).2.2 hJG), one_mul]
        _ ≤ ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0),
              (if Hc b c ≤ G then 1 else 0) * ((univ.filter (fun a : V n => a ∈ J)).card : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro c hc
              rw [Finset.mem_filter] at hc ⊢
              exact ⟨hc.1, hc.2.1⟩
            · intro c _ _
              split_ifs <;> positivity
    have h3 : (0 : ℝ) ≤ 2 ^ n * (if M ≤ G then 1 else 0) := by
      split_ifs <;> positivity
    linarith only [h1, h2, h3]

lemma card_nonzero (j : ℕ) :
    ((univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0)).card : ℝ) = 2 ^ (j + 1) - 1 := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-! ### One step of the hidden system -/

/-- `∑_u θ(J, u) 1[M ⊆ normals(J + ⟨u⟩)] = #{a : M ⊆ J̄ + ⟨a⟩}`. -/
lemma sum_u_theta_ind (J : Sys n) (M : Submodule F2 (V n)) :
    ∑ u : Eqn n, J.theta u * (if M ≤ (J.extend u).nrm then 1 else 0)
      = ((univ.filter (fun a : V n => M ≤ J.nrm ⊔ Submodule.span F2 {a})).card : ℝ) := by
  rw [Fintype.sum_prod_type, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have h : ∀ b : F2, J.theta (a, b) * (if M ≤ (J.extend (a, b)).nrm then (1 : ℝ) else 0)
      = J.theta (a, b) * (if M ≤ J.nrm ⊔ Submodule.span F2 {a} then 1 else 0) := by
    intro b
    by_cases hθ : J.theta (a, b) = 0
    · rw [hθ, zero_mul, zero_mul]
    · rw [Sys.nrm_extend J hθ]
  simp only [h]
  rw [← Finset.sum_mul, Sys.sum_theta, one_mul]

/-- **Lemma 4.5** (reaching a fixed system); the induction step is the recurrence (14). -/
theorem reach {k : ℕ} (hk : 1 ≤ k) (ν : ℕ → Sys n → ℝ) (φ : ℕ → Sys n → Sys n)
    (h0 : ∀ G, ν 0 G = if G = Sys.bot then 1 else 0)
    (hnn : ∀ t G, 0 ≤ ν t G) (htot : ∀ t, ∑ G, ν t G = 1)
    (hsupp : ∀ t G, k < G.rk → ν t G = 0)
    (hφ : ∀ t G, G.rk ≤ k → φ t G ≤ G ∧ (φ t G).rk < k)
    (hstep : ∀ t G', ν (t + 1) G' = ∑ J, ∑ u : Eqn n,
        if J.extend u = G' then w0 n * J.theta u * (∑ G, if φ t G = J then ν t G else 0)
        else 0) :
    ∀ t j (M : Submodule F2 (V n)), Module.finrank F2 M = j →
      prSub (ν t) M ≤ (t.choose j : ℝ) * cR n k j := by
  intro t
  induction t with
  | zero =>
    intro j M hM
    unfold prSub
    simp only [h0, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    cases j with
    | zero =>
      have hc : ((Nat.choose 0 0 : ℕ) : ℝ) * cR n k 0 = 1 := by simp [cR]
      rw [hc]
      split_ifs <;> norm_num
    | succ j =>
      have hMbot : ¬ M ≤ (Sys.bot : Sys n).nrm := by
        intro h
        have hb : (Sys.bot : Sys n).nrm = ⊥ := by simp [Sys.nrm, Sys.bot]
        rw [hb, le_bot_iff] at h
        rw [h, finrank_bot] at hM
        omega
      rw [if_neg hMbot]
      exact mul_nonneg (Nat.cast_nonneg _) (cR_nonneg _ _ _)
  | succ t ih =>
    intro j M hM
    -- `Pr_{t+1}[M] = ∑_G ν_t(G) 2^{-n} #{a : M ⊆ normals(φ G) + ⟨a⟩}`
    have hpr : prSub (ν (t + 1)) M = ∑ G, ν t G * (w0 n *
        ((univ.filter (fun a : V n => M ≤ (φ t G).nrm ⊔ Submodule.span F2 {a})).card : ℝ)) := by
      have step1 : prSub (ν (t + 1)) M = ∑ J, (∑ G, if φ t G = J then ν t G else 0) * (w0 n *
          ((univ.filter (fun a : V n => M ≤ J.nrm ⊔ Submodule.span F2 {a})).card : ℝ)) := by
        unfold prSub
        have e : ∀ G' : Sys n, ν (t + 1) G' * (if M ≤ G'.nrm then (1 : ℝ) else 0)
            = ∑ J, ∑ u : Eqn n,
                if J.extend u = G' then (∑ G, if φ t G = J then ν t G else 0)
                  * (w0 n * (J.theta u * (if M ≤ (J.extend u).nrm then 1 else 0))) else 0 := by
          intro G'
          rw [hstep, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun J _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          by_cases h : J.extend u = G'
          · rw [if_pos h, if_pos h, h]
            ring
          · rw [if_neg h, if_neg h, zero_mul]
        rw [Finset.sum_congr rfl (fun G' _ => e G'), Finset.sum_comm]
        refine Finset.sum_congr rfl (fun J _ => ?_)
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [← sum_u_theta_ind J M, Finset.mul_sum, Finset.mul_sum]
      rw [step1]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun G _ => ?_)
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    cases j with
    | zero =>
      have h1 : prSub (ν (t + 1)) M ≤ ∑ G, ν (t + 1) G := by
        apply Finset.sum_le_sum
        intro G _
        have := hnn (t + 1) G
        split_ifs
        · rw [mul_one]
        · rw [mul_zero]
          exact this
      rw [htot] at h1
      have hc : (((t + 1).choose 0 : ℕ) : ℝ) * cR n k 0 = 1 := by simp [cR]
      rw [hc]
      exact h1
    | succ j =>
      rw [hpr]
      have b : Basis (Fin (j + 1)) F2 M := by
        exact Module.finBasisOfFinrankEq F2 M hM
      have hpt : ∀ G, ν t G * (w0 n *
          ((univ.filter (fun a : V n => M ≤ (φ t G).nrm ⊔ Submodule.span F2 {a})).card : ℝ))
          ≤ ν t G * ((if M ≤ G.nrm then 1 else 0) + ((2 : ℝ) ^ (k - 1) / 2 ^ n)
              * ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0),
                  (if Hc b c ≤ G.nrm then 1 else 0)) := by
        intro G
        by_cases hG : k < G.rk
        · rw [hsupp t G hG]
          simp
        · have hGk : G.rk ≤ k := by omega
          obtain ⟨hle, hrk⟩ := hφ t G hGk
          refine mul_le_mul_of_nonneg_left ?_ (hnn t G)
          have hc := count_complete (J := (φ t G).nrm) (G := G.nrm) (Sys.nrm_mono hle) b
          have hJcard : ((univ.filter (fun a : V n => a ∈ (φ t G).nrm)).card : ℝ)
              ≤ 2 ^ (k - 1) := by
            rw [Sys.card_nrm]
            push_cast
            have hr : (φ t G).rk ≤ k - 1 := by omega
            exact pow_le_pow_right₀ (by norm_num) hr
          have hsum_le : ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0),
                (if Hc b c ≤ G.nrm then (1 : ℝ) else 0)
                  * ((univ.filter (fun a : V n => a ∈ (φ t G).nrm)).card : ℝ)
              ≤ ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0),
                (if Hc b c ≤ G.nrm then (1 : ℝ) else 0) * 2 ^ (k - 1) :=
            Finset.sum_le_sum (fun c _ =>
              mul_le_mul_of_nonneg_left hJcard (by split_ifs <;> norm_num))
          have hw := (w0_pos (n := n)).le
          calc w0 n * ((univ.filter (fun a : V n => M ≤ (φ t G).nrm ⊔ Submodule.span F2 {a})).card : ℝ)
              ≤ w0 n * (2 ^ n * (if M ≤ G.nrm then 1 else 0)
                  + ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0),
                    (if Hc b c ≤ G.nrm then 1 else 0)
                      * ((univ.filter (fun a : V n => a ∈ (φ t G).nrm)).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hc hw
            _ ≤ w0 n * (2 ^ n * (if M ≤ G.nrm then 1 else 0)
                  + ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0),
                    (if Hc b c ≤ G.nrm then (1 : ℝ) else 0) * 2 ^ (k - 1)) :=
                mul_le_mul_of_nonneg_left (by linarith [hsum_le]) hw
            _ = (if M ≤ G.nrm then 1 else 0) + ((2 : ℝ) ^ (k - 1) / 2 ^ n)
                  * ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0),
                    (if Hc b c ≤ G.nrm then 1 else 0) := by
                rw [← Finset.sum_mul, w0]
                field_simp
                ring
      have hsplit : ∑ G, ν t G * ((if M ≤ G.nrm then 1 else 0) + ((2 : ℝ) ^ (k - 1) / 2 ^ n)
              * ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0),
                  (if Hc b c ≤ G.nrm then 1 else 0))
          = prSub (ν t) M + ((2 : ℝ) ^ (k - 1) / 2 ^ n)
              * ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0), prSub (ν t) (Hc b c) := by
        unfold prSub
        have e : ∀ G : Sys n, ν t G * ((if M ≤ G.nrm then (1 : ℝ) else 0)
              + ((2 : ℝ) ^ (k - 1) / 2 ^ n)
                * ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0),
                    (if Hc b c ≤ G.nrm then 1 else 0))
            = ν t G * (if M ≤ G.nrm then 1 else 0)
              + ((2 : ℝ) ^ (k - 1) / 2 ^ n)
                * ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0),
                    ν t G * (if Hc b c ≤ G.nrm then 1 else 0) := by
          intro G
          rw [← Finset.mul_sum]
          ring
        rw [Finset.sum_congr rfl (fun G _ => e G), Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_comm]
      have hIH1 : prSub (ν t) M ≤ (t.choose (j + 1) : ℝ) * cR n k (j + 1) := ih (j + 1) M hM
      have hIH2 : ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0), prSub (ν t) (Hc b c)
          ≤ ((2 : ℝ) ^ (j + 1) - 1) * ((t.choose j : ℝ) * cR n k j) := by
        calc ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0), prSub (ν t) (Hc b c)
            ≤ ∑ _c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0),
                (t.choose j : ℝ) * cR n k j :=
              Finset.sum_le_sum (fun c hc =>
                ih j (Hc b c) (finrank_Hc hM b (Finset.mem_filter.mp hc).2))
          _ = ((2 : ℝ) ^ (j + 1) - 1) * ((t.choose j : ℝ) * cR n k j) := by
              rw [Finset.sum_const, nsmul_eq_mul, card_nonzero]
      have hr : (0 : ℝ) ≤ 2 ^ (k - 1) / 2 ^ n := by positivity
      calc ∑ G, ν t G * (w0 n *
            ((univ.filter (fun a : V n => M ≤ (φ t G).nrm ⊔ Submodule.span F2 {a})).card : ℝ))
          ≤ ∑ G, ν t G * ((if M ≤ G.nrm then 1 else 0) + ((2 : ℝ) ^ (k - 1) / 2 ^ n)
              * ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0),
                  (if Hc b c ≤ G.nrm then 1 else 0)) :=
            Finset.sum_le_sum (fun G _ => hpt G)
        _ = prSub (ν t) M + ((2 : ℝ) ^ (k - 1) / 2 ^ n)
              * ∑ c ∈ univ.filter (fun c : Fin (j + 1) → F2 => c ≠ 0), prSub (ν t) (Hc b c) :=
            hsplit
        _ ≤ (t.choose (j + 1) : ℝ) * cR n k (j + 1) + ((2 : ℝ) ^ (k - 1) / 2 ^ n)
              * (((2 : ℝ) ^ (j + 1) - 1) * ((t.choose j : ℝ) * cR n k j)) := by
            have := mul_le_mul_of_nonneg_left hIH2 hr
            linarith
        _ = ((t + 1).choose (j + 1) : ℝ) * cR n k (j + 1) := by
            rw [Nat.choose_succ_succ', cR_succ]
            push_cast
            ring

/-- A full system is reached with probability at most `C(t, k) c_k`. -/
theorem reach_full {k : ℕ} (hk : 1 ≤ k) (ν : ℕ → Sys n → ℝ) (φ : ℕ → Sys n → Sys n)
    (h0 : ∀ G, ν 0 G = if G = Sys.bot then 1 else 0)
    (hnn : ∀ t G, 0 ≤ ν t G) (htot : ∀ t, ∑ G, ν t G = 1)
    (hsupp : ∀ t G, k < G.rk → ν t G = 0)
    (hφ : ∀ t G, G.rk ≤ k → φ t G ≤ G ∧ (φ t G).rk < k)
    (hstep : ∀ t G', ν (t + 1) G' = ∑ J, ∑ u : Eqn n,
        if J.extend u = G' then w0 n * J.theta u * (∑ G, if φ t G = J then ν t G else 0)
        else 0)
    (t : ℕ) (G : Sys n) (hG : G.rk = k) :
    ν t G ≤ (t.choose k : ℝ) * cR n k k := by
  have hR := reach hk ν φ h0 hnn htot hsupp hφ hstep t k G.nrm (by rw [Sys.finrank_nrm, hG])
  calc ν t G = ν t G * (if G.nrm ≤ G.nrm then 1 else 0) := by rw [if_pos le_rfl, mul_one]
    _ ≤ prSub (ν t) G.nrm := by
        unfold prSub
        exact Finset.single_le_sum
          (f := fun G' => ν t G' * (if G.nrm ≤ G'.nrm then (1 : ℝ) else 0))
          (fun G' _ => mul_nonneg (hnn t G') (by split_ifs <;> norm_num)) (Finset.mem_univ G)
    _ ≤ (t.choose k : ℝ) * cR n k k := hR

end

end ParityLearning
