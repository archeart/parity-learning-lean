import ParityLearning.Systems
import ParityLearning.Vec

/-!
# Averages over a flat: Parseval's identity (Fact 2.2 of the paper)

For a family `f : V n → E` and a system `J`, `avg J f = E_{x ∼ μ_J} f x` (the paper's `U_J`).
For an extension `K ≻ J` let `D_K = avg K f - avg J f`.

* `telescope`      : `avg G f - avg J f = ∑_{J ≺ K ⊆ G} D_K`  (the paper's (1));
* `parseval_exts`  : `∑_{K ≻ J} ‖D_K‖² = 2 E_{μ_J} ‖f x‖² - 2 ‖avg J f‖²` for vectors
  (the paper's (2), evaluated on a vector: this is all the counting lemma uses).
-/

namespace ParityLearning

noncomputable section
open Classical Finset

variable {n : ℕ}

section avg

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- `E_{x ∼ μ_J} f x`. -/
def avg (J : Sys n) (f : V n → E) : E := ∑ x, ((J.mu x : ℝ) : ℂ) • f x

/-- `E_{x ∼ μ_J} (-1)^{res x u} f x`. For `u` outside `J` this is `D_{J + ⟨u⟩}`. -/
def Dv (J : Sys n) (u : Eqn n) (f : V n → E) : E :=
  ∑ x, ((J.mu x * sgn (res x u) : ℝ) : ℂ) • f x

lemma avg_const (J : Sys n) (A : E) : avg J (fun _ => A) = A := by
  unfold avg
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, Sys.sum_mu, Complex.ofReal_one, one_smul]

lemma avg_sub (J : Sys n) (f g : V n → E) : avg J (fun x => f x - g x) = avg J f - avg J g := by
  unfold avg
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [smul_sub]

lemma avg_extend (J : Sys n) {u : Eqn n} (hu : u ∈ J.Uc) (f : V n → E) :
    avg (J.extend u) f = avg J f + Dv J u f := by
  unfold avg Dv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Sys.mu_extend J hu, ← add_smul]
  congr 1
  push_cast
  ring

/-- `∑_{u ∈ G} D_u = |J| · avg G f` for `J ⊆ G`. -/
lemma sum_Dv (J G : Sys n) (hJG : J ≤ G) (f : V n → E) :
    ∑ u ∈ G.elems, Dv J u f = ((J.card : ℝ) : ℂ) • avg G f := by
  unfold Dv avg
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have key : ∑ u ∈ G.elems, J.mu x * sgn (res x u) = (J.card : ℝ) * G.mu x := by
    rw [← Finset.mul_sum, Sys.sum_sgn_res]
    by_cases hx : x ∈ G.sol
    · have hxJ : x ∈ J.sol := Sys.sol_anti hJG hx
      rw [if_pos hx, Sys.mu_of_mem hxJ, Sys.mu_of_mem hx]
      ring
    · rw [if_neg hx, Sys.mu_of_not_mem hx]
      ring
  rw [← Finset.sum_smul, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul, ← key, Complex.ofReal_sum]

lemma smul_avg_sub (J G : Sys n) (hJG : J ≤ G) (f : V n → E) :
    ((J.card : ℝ) : ℂ) • (avg G f - avg J f) = ∑ u ∈ G.elems \ J.elems, Dv J u f := by
  have h1 := sum_Dv J G hJG f
  have h2 := sum_Dv J J le_rfl f
  rw [smul_sub, ← h1, ← h2, ← Finset.sum_sdiff (Sys.elems_subset hJG)]
  abel

/-- Fact 2.2 (1): `avg G f - avg J f = ∑_{J ≺ K ⊆ G} (avg K f - avg J f)`. -/
theorem telescope (J G : Sys n) (hJG : J ≤ G) (f : V n → E) :
    ∑ K ∈ J.exts.filter (fun K => K ≤ G), (avg K f - avg J f) = avg G f - avg J f := by
  have hc : ((J.card : ℝ) : ℂ) ≠ 0 := by
    have := J.card_pos
    exact_mod_cast this.ne'
  apply smul_right_injective E hc
  show ((J.card : ℝ) : ℂ) • ∑ K ∈ J.exts.filter (fun K => K ≤ G), (avg K f - avg J f)
      = ((J.card : ℝ) : ℂ) • (avg G f - avg J f)
  rw [smul_avg_sub J G hJG]
  have h := Sys.sum_exts_le J G hJG (fun K => avg K f - avg J f)
  beta_reduce at h
  have hcast : ((J.card : ℝ) : ℂ) = ((J.card : ℕ) : ℂ) := by norm_cast
  rw [hcast, Nat.cast_smul_eq_nsmul, h]
  apply Finset.sum_congr rfl
  intro u hu
  have hu' : u ∈ J.Uc := by
    rw [← Sys.Uc_filter_le J G hJG] at hu
    exact (Finset.mem_filter.mp hu).1
  rw [avg_extend J hu', add_sub_cancel_left]

lemma Dv_of_mem (J : Sys n) {u : Eqn n} (hu : u ∈ J.1) (f : V n → E) : Dv J u f = avg J f := by
  unfold Dv avg
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h : J.mu x * sgn (res x u) = J.mu x := by
    by_cases hx : x ∈ J.sol
    · rw [(Sys.mem_sol.mp hx) u hu, sgn_zero, mul_one]
    · rw [Sys.mu_of_not_mem hx, zero_mul]
  rw [h]

lemma Dv_of_add_mem (J : Sys n) {u : Eqn n} (hu : u + e0 ∈ J.1) (f : V n → E) :
    Dv J u f = - avg J f := by
  unfold Dv avg
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h : J.mu x * sgn (res x u) = - J.mu x := by
    by_cases hx : x ∈ J.sol
    · rw [Sys.res_eq_one_of_add_e0_mem hu hx, sgn_one, mul_neg_one]
    · rw [Sys.mu_of_not_mem hx, zero_mul, neg_zero]
  rw [h, Complex.ofReal_neg, neg_smul]

end avg

/-! ### Parseval's identity for vectors -/

section parseval

variable {m : Type*} [Fintype m]

lemma parseval_real (c r : V n → ℝ) :
    ∑ u : Eqn n, (∑ x, c x * sgn (res x u) * r x) ^ 2
      = 2 ^ (n + 1) * ∑ x, (c x) ^ 2 * (r x) ^ 2 := by
  have expand : ∀ u : Eqn n, (∑ x, c x * sgn (res x u) * r x) ^ 2
      = ∑ x, ∑ y, (c x * r x * (c y * r y)) * (sgn (res x u) * sgn (res y u)) := by
    intro u
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    ring
  calc ∑ u : Eqn n, (∑ x, c x * sgn (res x u) * r x) ^ 2
      = ∑ u : Eqn n, ∑ x, ∑ y, (c x * r x * (c y * r y)) * (sgn (res x u) * sgn (res y u)) := by
        simp only [expand]
    _ = ∑ x, ∑ y, ∑ u : Eqn n,
          (c x * r x * (c y * r y)) * (sgn (res x u) * sgn (res y u)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ x, ∑ y, (c x * r x * (c y * r y)) * (if x = y then (2 : ℝ) ^ (n + 1) else 0) := by
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
        rw [← Finset.mul_sum, sum_sgn_res_mul]
    _ = ∑ x, (c x * r x * (c x * r x)) * (2 : ℝ) ^ (n + 1) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq]
        simp
    _ = 2 ^ (n + 1) * ∑ x, (c x) ^ 2 * (r x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        ring

lemma normSq_sum_ofReal_mul (a : V n → ℝ) (g : V n → ℂ) :
    Complex.normSq (∑ x, (a x : ℂ) * g x)
      = (∑ x, a x * (g x).re) ^ 2 + (∑ x, a x * (g x).im) ^ 2 := by
  rw [Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero]
  ring

omit [Fintype m] in
lemma Dv_apply (J : Sys n) (u : Eqn n) (f : V n → (m → ℂ)) (i : m) :
    Dv J u f i = ∑ x, ((J.mu x * sgn (res x u) : ℝ) : ℂ) * f x i := by
  simp only [Dv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma parseval_all (J : Sys n) (f : V n → (m → ℂ)) :
    ∑ u : Eqn n, nsq (Dv J u f) = 2 * (J.card : ℝ) * ∑ x, J.mu x * nsq (f x) := by
  have lhs : ∑ u : Eqn n, nsq (Dv J u f)
      = ∑ i, ∑ x, 2 ^ (n + 1) * (J.mu x ^ 2 * Complex.normSq (f x i)) := by
    unfold nsq
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Dv_apply, normSq_sum_ofReal_mul]
    rw [Finset.sum_add_distrib, parseval_real, parseval_real, ← mul_add,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Complex.normSq_apply]
    ring
  have rhs : 2 * (J.card : ℝ) * ∑ x, J.mu x * nsq (f x)
      = ∑ i, ∑ x, 2 ^ (n + 1) * (J.mu x ^ 2 * Complex.normSq (f x i)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold nsq
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Sys.mu_sq]
    field_simp
    ring
  rw [lhs, rhs]

lemma card_shift (J : Sys n) :
    (univ.filter (fun u : Eqn n => u + e0 ∈ J.1)).card = J.card := by
  have h : univ.filter (fun u : Eqn n => u + e0 ∈ J.1) = J.elems.image (fun u => u + e0) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Sys.mem_elems]
    constructor
    · intro h
      exact ⟨u + e0, h, by rw [add_assoc, add_self_F2mod, add_zero]⟩
    · rintro ⟨w, hw, rfl⟩
      rwa [add_assoc, add_self_F2mod, add_zero]
  rw [h, Finset.card_image_of_injective _ (add_left_injective e0), Sys.card]

/-- Fact 2.2 (2), on vectors: `∑_{K ≻ J} ‖D_K‖² = 2 E_{μ_J} ‖f‖² - 2 ‖avg J f‖²`. -/
theorem parseval_exts (J : Sys n) (f : V n → (m → ℂ)) :
    ∑ K ∈ J.exts, nsq (avg K f - avg J f)
      = 2 * ∑ x, J.mu x * nsq (f x) - 2 * nsq (avg J f) := by
  have hcard : (0 : ℝ) < J.card := by exact_mod_cast J.card_pos
  have h1 : (J.card : ℝ) * ∑ K ∈ J.exts, nsq (avg K f - avg J f)
      = ∑ u ∈ J.Uc, nsq (Dv J u f) := by
    have h := Sys.sum_exts J (fun K => nsq (avg K f - avg J f))
    beta_reduce at h
    rw [nsmul_eq_mul] at h
    rw [h]
    refine Finset.sum_congr rfl (fun u hu => ?_)
    rw [avg_extend J hu, add_sub_cancel_left]
  have h2 := parseval_all J f
  have hsplit : ∑ u : Eqn n, nsq (Dv J u f)
      = ∑ u ∈ J.elems, nsq (Dv J u f)
        + ∑ u ∈ univ.filter (fun u : Eqn n => u + e0 ∈ J.1), nsq (Dv J u f)
        + ∑ u ∈ J.Uc, nsq (Dv J u f) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun u : Eqn n => u ∈ J.1)]
    rw [← Finset.sum_filter_add_sum_filter_not (univ.filter (fun u : Eqn n => ¬ u ∈ J.1))
      (fun u => u + e0 ∈ J.1)]
    have e1 : univ.filter (fun u : Eqn n => u ∈ J.1) = J.elems := rfl
    have e2 : (univ.filter (fun u : Eqn n => ¬ u ∈ J.1)).filter (fun u => u + e0 ∈ J.1)
        = univ.filter (fun u : Eqn n => u + e0 ∈ J.1) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨fun hu => ?_, h⟩
        have h3 := J.1.add_mem h hu
        rw [add_e0_add_self] at h3
        exact J.2 h3
    have e3 : (univ.filter (fun u : Eqn n => ¬ u ∈ J.1)).filter (fun u => ¬ (u + e0 ∈ J.1))
        = J.Uc := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sys.mem_Uc]
    rw [e1, e2, e3, add_assoc]
  have hJ : ∑ u ∈ J.elems, nsq (Dv J u f) = ∑ u ∈ J.elems, nsq (avg J f) :=
    Finset.sum_congr rfl (fun u hu => by rw [Dv_of_mem J (Sys.mem_elems.mp hu)])
  rw [Finset.sum_const, nsmul_eq_mul] at hJ
  have hJ' : ∑ u ∈ univ.filter (fun u : Eqn n => u + e0 ∈ J.1), nsq (Dv J u f)
      = ∑ u ∈ univ.filter (fun u : Eqn n => u + e0 ∈ J.1), nsq (avg J f) :=
    Finset.sum_congr rfl (fun u hu => by
      rw [Dv_of_add_mem J (Finset.mem_filter.mp hu).2, nsq_neg])
  rw [Finset.sum_const, nsmul_eq_mul, card_shift] at hJ'
  have hJc : (J.elems.card : ℝ) = (J.card : ℝ) := rfl
  rw [hJc] at hJ
  have key : (J.card : ℝ) * ∑ K ∈ J.exts, nsq (avg K f - avg J f)
      = (J.card : ℝ) * (2 * ∑ x, J.mu x * nsq (f x) - 2 * nsq (avg J f)) := by
    linear_combination h1 - hsplit + h2 - hJ - hJ'
  exact mul_left_cancel₀ hcard.ne' key

end parseval

end

end ParityLearning
