import ParityLearning.Basic

/-!
# Systems of linear equations

A *system* (Definition 2.1 of the paper) is a subspace `J ≤ V n × 𝔽₂` that does not contain
the inconsistent equation `e0 = (0, 1)`. We define its rank, its set of solutions `F_J`
(`sol`), the uniform law `μ_J` on `F_J` (`mu`), its space of normals `J̄` (`nrm`),
the extension `J + ⟨u⟩` (`extend`), the set of extensions `K ≻ J` (`exts`), and the
counting facts used later:

* `card_mul_card_sol` : `|J| · |F_J| = 2ⁿ`;
* `mu_mul_ind`        : `μ_J(x) · 1[x satisfies u] = θ(J,u) · μ_{J+⟨u⟩}(x)` (one sample);
* `sum_exts`          : each extension `K ≻ J` is hit by exactly `|J|` equations;
* `card_exts_le`      : a system `G ⊇ J` contains `2^{rk G - rk J} - 1` extensions of `J`.
-/

namespace ParityLearning

noncomputable section
open Classical Finset

variable {n : ℕ}

/-- The inconsistent equation `0 · x = 1`. -/
def e0 : Eqn n := (0, 1)

lemma e0_ne_zero : (e0 : Eqn n) ≠ 0 := by
  intro h
  have h' := congrArg Prod.snd h
  simp [e0] at h'

lemma res_e0 (x : V n) : res x e0 = 1 := by
  simp [res_apply, e0, dot_zero_left]

/-- A system of linear equations. -/
abbrev Sys (n : ℕ) := {S : Submodule F2 (Eqn n) // (e0 : Eqn n) ∉ S}

instance instFiniteSubmoduleEqn : Finite (Submodule F2 (Eqn n)) := by
  refine Finite.of_injective
    (fun S : Submodule F2 (Eqn n) => (Finset.univ.filter (fun u => u ∈ S))) ?_
  intro S T h
  ext u
  have h' := congrArg (fun s : Finset (Eqn n) => u ∈ s) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h'
  exact Iff.of_eq h'

instance instFintypeSys : Fintype (Sys n) := Fintype.ofFinite _

/-- `u + u = 0`, `u + v = 0 → ...` : we use these for equations constantly. -/
lemma add_e0_add_self (u : Eqn n) : (u + e0) + u = e0 := by
  rw [add_comm u e0, add_assoc, add_self_F2mod, add_zero]

namespace Sys

def rk (J : Sys n) : ℕ := Module.finrank F2 J.1

/-- The equations of `J`, as a finset. -/
def elems (J : Sys n) : Finset (Eqn n) := univ.filter (fun u => u ∈ J.1)

/-- The number of equations of `J`, that is `2 ^ rk J`. -/
def card (J : Sys n) : ℕ := J.elems.card

/-- The set of solutions `F_J`. -/
def sol (J : Sys n) : Finset (V n) := univ.filter (fun x => ∀ u ∈ J.1, res x u = 0)

/-- The uniform distribution `μ_J` on `F_J`. -/
def mu (J : Sys n) (x : V n) : ℝ := if x ∈ J.sol then (J.card : ℝ) / 2 ^ n else 0

/-- The space of normals `J̄`. -/
def nrm (J : Sys n) : Submodule F2 (V n) := J.1.map (LinearMap.fst F2 (V n) F2)

/-- The zero system. -/
def bot : Sys n := ⟨⊥, by rw [Submodule.mem_bot]; exact e0_ne_zero⟩

@[simp] lemma mem_elems {J : Sys n} {u : Eqn n} : u ∈ J.elems ↔ u ∈ J.1 := by
  simp [elems]

@[simp] lemma mem_sol {J : Sys n} {x : V n} : x ∈ J.sol ↔ ∀ u ∈ J.1, res x u = 0 := by
  simp [sol]

lemma le_def {J G : Sys n} : J ≤ G ↔ J.1 ≤ G.1 := Iff.rfl

lemma mem_of_le {J G : Sys n} (h : J ≤ G) {u : Eqn n} (hu : u ∈ J.1) : u ∈ G.1 :=
  (show J.1 ≤ G.1 from h) hu

lemma bot_le_sys (G : Sys n) : bot ≤ G := by
  show (⊥ : Submodule F2 (Eqn n)) ≤ G.1
  exact _root_.bot_le

lemma rk_bot : (bot : Sys n).rk = 0 := by
  simp [rk, bot]

lemma elems_subset {J G : Sys n} (h : J ≤ G) : J.elems ⊆ G.elems := by
  intro u hu
  rw [mem_elems] at hu ⊢
  exact mem_of_le h hu

lemma sol_anti {J G : Sys n} (h : J ≤ G) {x : V n} (hx : x ∈ G.sol) : x ∈ J.sol := by
  rw [mem_sol] at hx ⊢
  exact fun u hu => hx u (mem_of_le h hu)

lemma card_pos (J : Sys n) : 0 < J.card :=
  Finset.card_pos.mpr ⟨0, by simp [J.1.zero_mem]⟩

lemma card_eq_fintype (J : Sys n) : J.card = Fintype.card J.1 := by
  unfold card elems
  convert (Fintype.card_subtype (fun u : Eqn n => u ∈ J.1)).symm

lemma card_eq_pow (J : Sys n) : J.card = 2 ^ J.rk := by
  rw [card_eq_fintype, card_eq_two_pow_finrank]
  rfl

lemma rk_mono {J G : Sys n} (h : J ≤ G) : J.rk ≤ G.rk :=
  Submodule.finrank_mono (le_def.mp h)

lemma eq_of_le_of_rk_eq {J G : Sys n} (h : J ≤ G) (hr : J.rk = G.rk) : J = G :=
  Subtype.ext (Submodule.eq_of_le_of_finrank_eq (le_def.mp h) hr)

lemma rk_lt_of_lt {J G : Sys n} (h : J < G) : J.rk < G.rk :=
  Submodule.finrank_lt_finrank_of_lt (show J.1 < G.1 from h)

lemma lt_of_le_of_rk_lt {J G : Sys n} (h : J ≤ G) (hr : J.rk < G.rk) : J < G := by
  refine lt_of_le_of_ne h ?_
  intro heq
  rw [heq] at hr
  exact lt_irrefl _ hr

/-! ### Character sums on a system -/

/-- The residual restricted to `J`. -/
def resJ (J : Sys n) (x : V n) : J.1 →ₗ[F2] F2 := (res x).comp J.1.subtype

lemma resJ_eq_zero_iff (J : Sys n) (x : V n) : J.resJ x = 0 ↔ x ∈ J.sol := by
  constructor
  · intro h
    rw [mem_sol]
    intro u hu
    have := LinearMap.congr_fun h ⟨u, hu⟩
    simpa [resJ] using this
  · intro h
    apply LinearMap.ext
    intro u
    simpa [resJ] using (mem_sol.mp h) u u.2

lemma sum_sgn_res (J : Sys n) (x : V n) :
    ∑ u ∈ J.elems, sgn (res x u) = if x ∈ J.sol then (J.card : ℝ) else 0 := by
  have h := sum_sgn_linear (J.resJ x)
  rw [resJ_eq_zero_iff] at h
  have hsub : ∑ u ∈ J.elems, sgn (res x u) = ∑ u : J.1, sgn (res x u) := by
    apply Finset.sum_subtype
    intro u
    simp
  rw [hsub, card_eq_fintype]
  by_cases hx : x ∈ J.sol
  · rw [if_pos hx] at h ⊢
    exact h
  · rw [if_neg hx] at h ⊢
    exact h

lemma card_mul_card_sol (J : Sys n) : (J.card : ℝ) * J.sol.card = 2 ^ n := by
  have hfilt : (univ.filter (fun x => x ∈ J.sol)) = J.sol := by
    ext x
    simp
  have h1 : ∑ x : V n, ∑ u ∈ J.elems, sgn (res x u) = (J.card : ℝ) * J.sol.card := by
    simp only [sum_sgn_res]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilt, mul_comm]
  have h2 : ∑ x : V n, ∑ u ∈ J.elems, sgn (res x u) = 2 ^ n := by
    rw [Finset.sum_comm]
    simp only [sum_sgn_res_x]
    have hterm : ∀ u ∈ J.elems,
        sgn u.2 * (if u.1 = 0 then (2 : ℝ) ^ n else 0) = if u = 0 then (2 : ℝ) ^ n else 0 := by
      intro u hu
      rw [mem_elems] at hu
      by_cases h1 : u.1 = 0
      · have h2 : u.2 = 0 := by
          by_contra h2
          have he : u = e0 := Prod.ext h1 (F2_eq_one_of_ne_zero h2)
          exact J.2 (by rw [he] at hu; exact hu)
        have hu0 : u = 0 := Prod.ext h1 h2
        rw [if_pos h1, if_pos hu0, h2, sgn_zero, one_mul]
      · have hu0 : u ≠ 0 := fun h => h1 (by simp [h])
        rw [if_neg h1, if_neg hu0, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    rw [if_pos (mem_elems.mpr J.1.zero_mem)]
  rw [← h1, h2]

/-! ### The uniform distribution on the solutions -/

lemma mu_nonneg (J : Sys n) (x : V n) : 0 ≤ J.mu x := by
  unfold mu
  split_ifs <;> positivity

lemma mu_of_mem {J : Sys n} {x : V n} (hx : x ∈ J.sol) : J.mu x = (J.card : ℝ) / 2 ^ n := by
  unfold mu
  rw [if_pos hx]

lemma mu_of_not_mem {J : Sys n} {x : V n} (hx : x ∉ J.sol) : J.mu x = 0 := by
  unfold mu
  rw [if_neg hx]

lemma mem_sol_of_mu_ne_zero {J : Sys n} {x : V n} (h : J.mu x ≠ 0) : x ∈ J.sol := by
  by_contra hx
  exact h (mu_of_not_mem hx)

lemma sum_mu (J : Sys n) : ∑ x, J.mu x = 1 := by
  unfold mu
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (univ.filter (fun x => x ∈ J.sol)) = J.sol := by
    ext x
    simp
  rw [hfilt]
  calc (J.sol.card : ℝ) * ((J.card : ℝ) / 2 ^ n) = ((J.card : ℝ) * J.sol.card) / 2 ^ n := by
        ring
    _ = 1 := by rw [J.card_mul_card_sol, div_self (by positivity)]

lemma mu_le (J : Sys n) (x : V n) : J.mu x ≤ (J.card : ℝ) / 2 ^ n := by
  unfold mu
  split_ifs
  · exact le_rfl
  · positivity

lemma mu_sq (J : Sys n) (x : V n) : J.mu x ^ 2 = J.mu x * ((J.card : ℝ) / 2 ^ n) := by
  unfold mu
  split_ifs <;> ring

/-! ### Extensions -/

def span1 (u : Eqn n) : Submodule F2 (Eqn n) := Submodule.span F2 {u}

lemma mem_span1_self (u : Eqn n) : u ∈ span1 u := Submodule.mem_span_singleton_self u

lemma span1_le {S : Submodule F2 (Eqn n)} {u : Eqn n} (hu : u ∈ S) : span1 u ≤ S := by
  rw [span1, Submodule.span_le, Set.singleton_subset_iff]
  exact hu

lemma mem_sup_span1 {S : Submodule F2 (Eqn n)} {u w : Eqn n} :
    w ∈ S ⊔ span1 u ↔ w ∈ S ∨ w + u ∈ S := mem_sup_span_F2

lemma consistent_iff (J : Sys n) (u : Eqn n) :
    (e0 : Eqn n) ∉ J.1 ⊔ span1 u ↔ u + e0 ∉ J.1 := by
  rw [mem_sup_span1]
  constructor
  · intro h h'
    apply h
    right
    rwa [add_comm]
  · rintro h (h' | h')
    · exact J.2 h'
    · apply h
      rwa [add_comm]

/-- `J + ⟨u⟩` if this is consistent, and `J` otherwise. -/
def extend (J : Sys n) (u : Eqn n) : Sys n :=
  if h : (e0 : Eqn n) ∉ J.1 ⊔ span1 u then ⟨J.1 ⊔ span1 u, h⟩ else J

lemma extend_val_of (J : Sys n) {u : Eqn n} (h : u + e0 ∉ J.1) :
    (J.extend u).1 = J.1 ⊔ span1 u := by
  have h' : (e0 : Eqn n) ∉ J.1 ⊔ span1 u := (consistent_iff J u).mpr h
  rw [extend, dif_pos h']

lemma extend_of_mem (J : Sys n) {u : Eqn n} (hu : u ∈ J.1) : J.extend u = J := by
  have hsup : J.1 ⊔ span1 u = J.1 := sup_eq_left.mpr (span1_le hu)
  have h' : (e0 : Eqn n) ∉ J.1 ⊔ span1 u := by
    rw [hsup]
    exact J.2
  apply Subtype.ext
  rw [extend, dif_pos h']
  exact hsup

lemma le_extend (J : Sys n) (u : Eqn n) : J ≤ J.extend u := by
  by_cases h : (e0 : Eqn n) ∉ J.1 ⊔ span1 u
  · show J.1 ≤ (J.extend u).1
    rw [extend, dif_pos h]
    exact le_sup_left
  · have he : J.extend u = J := by rw [extend, dif_neg h]
    exact le_of_eq he.symm

/-- The equations whose addition gives a consistent system of larger rank. -/
def Uc (J : Sys n) : Finset (Eqn n) := univ.filter (fun u => u ∉ J.1 ∧ u + e0 ∉ J.1)

@[simp] lemma mem_Uc {J : Sys n} {u : Eqn n} : u ∈ J.Uc ↔ u ∉ J.1 ∧ u + e0 ∉ J.1 := by
  simp [Uc]

lemma inf_span1_eq_bot {S : Submodule F2 (Eqn n)} {u : Eqn n} (hu : u ∉ S) :
    S ⊓ span1 u = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rw [Submodule.mem_inf] at hw
  obtain ⟨hwS, hwu⟩ := hw
  rcases Submodule.mem_span_singleton.mp hwu with ⟨c, rfl⟩
  rcases F2_cases c with rfl | rfl
  · simp
  · exact absurd (by simpa using hwS) hu

lemma rk_extend (J : Sys n) {u : Eqn n} (hu : u ∈ J.Uc) : (J.extend u).rk = J.rk + 1 := by
  rw [mem_Uc] at hu
  unfold rk
  rw [extend_val_of J hu.2]
  have hu0 : u ≠ 0 := by
    intro h
    apply hu.1
    rw [h]
    exact J.1.zero_mem
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq J.1 (span1 u)
  rw [inf_span1_eq_bot hu.1, finrank_bot, add_zero, span1, finrank_span_singleton hu0] at h1
  rw [span1]
  exact h1

lemma rk_extend_le (J : Sys n) (u : Eqn n) : (J.extend u).rk ≤ J.rk + 1 := by
  by_cases h : (e0 : Eqn n) ∉ J.1 ⊔ span1 u
  · have he : (J.extend u).1 = J.1 ⊔ span1 u := by rw [extend, dif_pos h]
    unfold rk
    rw [he]
    calc Module.finrank F2 ↥(J.1 ⊔ span1 u)
        ≤ Module.finrank F2 J.1 + Module.finrank F2 (span1 u) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ Module.finrank F2 J.1 + 1 := by
          by_cases hu : u = 0
          · have hb : span1 u = ⊥ := by
              rw [span1, hu]
              exact Submodule.span_singleton_eq_bot.mpr rfl
            rw [hb, finrank_bot]
            omega
          · exact le_of_eq (by rw [span1, finrank_span_singleton hu])
  · have he : J.extend u = J := by rw [extend, dif_neg h]
    rw [he]
    omega

lemma card_extend (J : Sys n) {u : Eqn n} (hu : u ∈ J.Uc) : (J.extend u).card = 2 * J.card := by
  rw [card_eq_pow, card_eq_pow, rk_extend J hu, pow_succ, mul_comm]

lemma mem_sol_extend (J : Sys n) {u : Eqn n} (hu : u ∈ J.Uc) (x : V n) :
    x ∈ (J.extend u).sol ↔ x ∈ J.sol ∧ res x u = 0 := by
  rw [mem_Uc] at hu
  simp only [mem_sol, extend_val_of J hu.2]
  constructor
  · intro h
    exact ⟨fun w hw => h w (Submodule.mem_sup_left hw),
      h u (Submodule.mem_sup_right (mem_span1_self u))⟩
  · rintro ⟨h1, h2⟩ w hw
    rcases mem_sup_span1.mp hw with hw | hw
    · exact h1 w hw
    · have h3 := h1 _ hw
      rw [map_add, h2, add_zero] at h3
      exact h3

/-- Adding a new equation halves the set of solutions:
`μ_{J+⟨u⟩}(x) = μ_J(x) (1 + (-1)^{res x u})`. -/
lemma mu_extend (J : Sys n) {u : Eqn n} (hu : u ∈ J.Uc) (x : V n) :
    (J.extend u).mu x = J.mu x * (1 + sgn (res x u)) := by
  have hc : ((J.extend u).card : ℝ) = 2 * J.card := by
    exact_mod_cast card_extend J hu
  unfold mu
  simp only [mem_sol_extend J hu, hc]
  by_cases h1 : x ∈ J.sol
  · by_cases h2 : res x u = 0
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, h2, sgn_zero]
      ring
    · rw [if_neg (fun h => h2 h.2), if_pos h1, F2_eq_one_of_ne_zero h2, sgn_one]
      ring
  · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]

/-- The weight with which the sample `u` keeps the mass of `J`. -/
def theta (J : Sys n) (u : Eqn n) : ℝ :=
  if u ∈ J.1 then 1 else if u + e0 ∈ J.1 then 0 else 1 / 2

lemma theta_nonneg (J : Sys n) (u : Eqn n) : 0 ≤ J.theta u := by
  unfold theta
  split_ifs <;> norm_num

lemma res_eq_one_of_add_e0_mem {J : Sys n} {u : Eqn n} (h : u + e0 ∈ J.1) {x : V n}
    (hx : x ∈ J.sol) : res x u = 1 := by
  have h1 := (mem_sol.mp hx) _ h
  rw [map_add, res_e0] at h1
  rcases F2_cases (res x u) with h' | h'
  · rw [h', zero_add] at h1
    exact absurd h1 F2_one_ne_zero
  · exact h'

/-- One sample on a prepared state:
`μ_J(x) · 1[res x u = 0] = θ(J,u) · μ_{J+⟨u⟩}(x)`. -/
lemma mu_mul_ind (J : Sys n) (u : Eqn n) (x : V n) :
    J.mu x * (if res x u = 0 then 1 else 0) = J.theta u * (J.extend u).mu x := by
  by_cases h1 : u ∈ J.1
  · rw [extend_of_mem J h1]
    unfold theta
    rw [if_pos h1, one_mul]
    by_cases hx : x ∈ J.sol
    · rw [if_pos ((mem_sol.mp hx) u h1), mul_one]
    · rw [mu_of_not_mem hx, zero_mul]
  · by_cases h2 : u + e0 ∈ J.1
    · unfold theta
      rw [if_neg h1, if_pos h2, zero_mul]
      by_cases hx : x ∈ J.sol
      · rw [res_eq_one_of_add_e0_mem h2 hx, if_neg F2_one_ne_zero, mul_zero]
      · rw [mu_of_not_mem hx, zero_mul]
    · have hu : u ∈ J.Uc := mem_Uc.mpr ⟨h1, h2⟩
      unfold theta
      rw [if_neg h1, if_neg h2, mu_extend J hu]
      by_cases h3 : res x u = 0
      · rw [if_pos h3, h3, sgn_zero]
        ring
      · rw [if_neg h3, F2_eq_one_of_ne_zero h3, sgn_one]
        ring

lemma sum_ind_eq_one (c : F2) : ∑ b : F2, (if c + b = 0 then (1 : ℝ) else 0) = 1 := by
  have hb : ∀ b : F2, (c + b = 0 ↔ b = c) := by
    intro b
    constructor
    · intro h
      exact (F2mod_eq_of_add_eq_zero h).symm
    · intro h
      rw [h]
      exact add_self_F2mod c
  simp only [hb]
  rw [Finset.sum_ite_eq']
  simp

lemma sum_theta (J : Sys n) (a : V n) : ∑ b : F2, J.theta (a, b) = 1 := by
  have h : ∀ b : F2,
      J.theta (a, b) = ∑ x, J.mu x * (if res x (a, b) = 0 then (1 : ℝ) else 0) := by
    intro b
    simp only [mu_mul_ind]
    rw [← Finset.mul_sum, sum_mu, mul_one]
  simp only [h]
  rw [Finset.sum_comm]
  have h2 : ∀ x : V n,
      ∑ b : F2, J.mu x * (if res x (a, b) = 0 then (1 : ℝ) else 0) = J.mu x := by
    intro x
    rw [← Finset.mul_sum]
    have := sum_ind_eq_one (dot a x)
    simp only [res_apply]
    rw [this, mul_one]
  simp only [h2]
  exact sum_mu J

/-! ### Normals -/

lemma nrm_mono {J G : Sys n} (h : J ≤ G) : J.nrm ≤ G.nrm :=
  Submodule.map_mono (le_def.mp h)

lemma theta_ne_zero_consistent {J : Sys n} {u : Eqn n} (h : J.theta u ≠ 0) : u + e0 ∉ J.1 := by
  intro hc
  unfold theta at h
  by_cases h1 : u ∈ J.1
  · apply J.2
    have h3 := J.1.add_mem hc h1
    rwa [add_e0_add_self] at h3
  · rw [if_neg h1, if_pos hc] at h
    exact h rfl

lemma nrm_extend (J : Sys n) {u : Eqn n} (h : J.theta u ≠ 0) :
    (J.extend u).nrm = J.nrm ⊔ Submodule.span F2 {u.1} := by
  have hc := theta_ne_zero_consistent h
  unfold nrm
  rw [extend_val_of J hc, Submodule.map_sup, span1, Submodule.map_span, Set.image_singleton,
    LinearMap.fst_apply]

lemma fst_injOn (J : Sys n) :
    Function.Injective ((LinearMap.fst F2 (V n) F2).comp J.1.subtype) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro w hw
  rw [LinearMap.mem_ker] at hw
  rw [Submodule.mem_bot]
  have hw1 : (w : Eqn n).1 = 0 := hw
  have h2 : (w : Eqn n).2 = 0 := by
    by_contra h
    have he : (w : Eqn n) = e0 := Prod.ext hw1 (F2_eq_one_of_ne_zero h)
    exact J.2 (by have hw2 := w.2; rw [he] at hw2; exact hw2)
  exact Subtype.ext (Prod.ext hw1 h2)

lemma finrank_nrm (J : Sys n) : Module.finrank F2 J.nrm = J.rk := by
  have h := LinearMap.finrank_range_of_inj (fst_injOn J)
  rw [LinearMap.range_comp, Submodule.range_subtype] at h
  exact h

/-- `|J̄| = 2^{rk J}`. -/
lemma card_nrm (J : Sys n) : (univ.filter (fun a => a ∈ J.nrm)).card = 2 ^ J.rk := by
  have h : Fintype.card J.nrm = 2 ^ Module.finrank F2 J.nrm := card_eq_two_pow_finrank
  rw [finrank_nrm] at h
  rw [← h]
  convert (Fintype.card_subtype (fun a : V n => a ∈ J.nrm)).symm

/-! ### The extensions of a system -/

/-- The extensions `K ≻ J`. -/
def exts (J : Sys n) : Finset (Sys n) := J.Uc.image J.extend

lemma mem_exts {J K : Sys n} : K ∈ J.exts ↔ ∃ u ∈ J.Uc, J.extend u = K := by
  simp [exts]

lemma exts_le {J K : Sys n} (hK : K ∈ J.exts) : J ≤ K := by
  obtain ⟨u, -, rfl⟩ := mem_exts.mp hK
  exact le_extend J u

lemma rk_exts {J K : Sys n} (hK : K ∈ J.exts) : K.rk = J.rk + 1 := by
  obtain ⟨u, hu, rfl⟩ := mem_exts.mp hK
  exact rk_extend J hu

lemma card_exts {J K : Sys n} (hK : K ∈ J.exts) : K.card = 2 * J.card := by
  obtain ⟨u, hu, rfl⟩ := mem_exts.mp hK
  exact card_extend J hu

lemma eq_extend_of_mem {J K : Sys n} (hK : K ∈ J.exts) {w : Eqn n} (hwK : w ∈ K.1)
    (hwJ : w ∉ J.1) : w ∈ J.Uc ∧ J.extend w = K := by
  have hJK := exts_le hK
  have hw0 : w + e0 ∉ J.1 := by
    intro h
    have h' : (w + e0) + w ∈ K.1 := K.1.add_mem (mem_of_le hJK h) hwK
    rw [add_e0_add_self] at h'
    exact K.2 h'
  refine ⟨mem_Uc.mpr ⟨hwJ, hw0⟩, ?_⟩
  apply Subtype.ext
  rw [extend_val_of J hw0]
  apply Submodule.eq_of_le_of_finrank_eq
  · exact sup_le (le_def.mp hJK) (span1_le hwK)
  · have h1 := rk_extend J (mem_Uc.mpr ⟨hwJ, hw0⟩)
    have h2 := rk_exts hK
    unfold rk at h1 h2
    rw [extend_val_of J hw0] at h1
    rw [h1, h2]

lemma card_fiber {J K : Sys n} (hK : K ∈ J.exts) :
    (J.Uc.filter (fun w => J.extend w = K)).card = J.card := by
  have hset : J.Uc.filter (fun w => J.extend w = K) = K.elems \ J.elems := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_elems]
    constructor
    · rintro ⟨hw, rfl⟩
      rw [mem_Uc] at hw
      refine ⟨?_, hw.1⟩
      rw [extend_val_of J hw.2]
      exact Submodule.mem_sup_right (mem_span1_self w)
    · rintro ⟨hwK, hwJ⟩
      exact eq_extend_of_mem hK hwK hwJ
  rw [hset, Finset.card_sdiff (elems_subset (exts_le hK))]
  show K.card - J.card = J.card
  rw [card_exts hK]
  omega

/-- Each extension `K ≻ J` comes from exactly `|J|` equations `u`. -/
lemma sum_exts {β : Type*} [AddCommMonoid β] (J : Sys n) (F : Sys n → β) :
    J.card • ∑ K ∈ J.exts, F K = ∑ u ∈ J.Uc, F (J.extend u) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := J.Uc) (t := J.exts) (g := J.extend)
    (fun u hu => Finset.mem_image_of_mem _ hu)]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro K hK
  have h : ∑ u ∈ J.Uc.filter (fun w => J.extend w = K), F (J.extend u)
      = ∑ u ∈ J.Uc.filter (fun w => J.extend w = K), F K :=
    Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2])
  rw [h, Finset.sum_const, card_fiber hK]

lemma Uc_filter_le (J G : Sys n) (hJG : J ≤ G) :
    J.Uc.filter (fun u => J.extend u ≤ G) = G.elems \ J.elems := by
  ext u
  simp only [Finset.mem_filter, mem_Uc, Finset.mem_sdiff, mem_elems]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h1⟩
    have hu : u ∈ (J.extend u).1 := by
      rw [extend_val_of J h2]
      exact Submodule.mem_sup_right (mem_span1_self u)
    exact mem_of_le h3 hu
  · rintro ⟨h1, h2⟩
    have h3 : u + e0 ∉ J.1 := by
      intro h
      have h' : (u + e0) + u ∈ G.1 := G.1.add_mem (mem_of_le hJG h) h1
      rw [add_e0_add_self] at h'
      exact G.2 h'
    refine ⟨⟨h2, h3⟩, ?_⟩
    rw [le_def, extend_val_of J h3]
    exact sup_le (le_def.mp hJG) (span1_le h1)

lemma sum_exts_le {β : Type*} [AddCommMonoid β] (J G : Sys n) (hJG : J ≤ G)
    (F : Sys n → β) :
    J.card • ∑ K ∈ J.exts.filter (fun K => K ≤ G), F K
      = ∑ u ∈ G.elems \ J.elems, F (J.extend u) := by
  have h := sum_exts J (fun K => if K ≤ G then F K else 0)
  beta_reduce at h
  rw [Finset.sum_filter, h, ← Uc_filter_le J G hJG, Finset.sum_filter]

/-- A system `G ⊇ J` contains exactly `2^{rk G - rk J} - 1` extensions of `J`. -/
lemma card_exts_le (J G : Sys n) (hJG : J ≤ G) :
    ((J.exts.filter (fun K => K ≤ G)).card : ℝ) = 2 ^ (G.rk - J.rk) - 1 := by
  have h := sum_exts_le J G hJG (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [Finset.card_sdiff (elems_subset hJG)] at h
  have h' : J.card * (J.exts.filter (fun K => K ≤ G)).card = G.card - J.card := h
  have hr := rk_mono hJG
  rw [card_eq_pow, card_eq_pow] at h'
  have hpow : 2 ^ G.rk = 2 ^ J.rk * 2 ^ (G.rk - J.rk) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at h'
  have hpos : 0 < 2 ^ J.rk := by positivity
  have h1 : 1 ≤ 2 ^ (G.rk - J.rk) := Nat.one_le_two_pow
  have hc : (J.exts.filter (fun K => K ≤ G)).card = 2 ^ (G.rk - J.rk) - 1 := by
    have : 2 ^ J.rk * (J.exts.filter (fun K => K ≤ G)).card
        = 2 ^ J.rk * (2 ^ (G.rk - J.rk) - 1) := by
      rw [h', Nat.mul_sub_one]
    exact Nat.eq_of_mul_eq_mul_left hpos this
  rw [hc, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]

/-- Extensions of `J` inside `G` require `J ≤ G`. -/
lemma exts_filter_empty {J G : Sys n} (h : ¬ J ≤ G) : J.exts.filter (fun K => K ≤ G) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro K hK hKG
  exact h (le_trans (exts_le hK) hKG)

end Sys

end

end ParityLearning
