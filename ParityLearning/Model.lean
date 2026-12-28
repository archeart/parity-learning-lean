import ParityLearning.Fourier
import ParityLearning.Spectral

/-!
# The model (Section 3 of the paper)

The memory is `ℂ^m`, of dimension `S = |m|`; a memory of `u` bits and `v` qubits is the case
`|m| = 2^{u+v}`, and a smaller retained register embeds in a fixed one. Classical memory is
the special case of diagonal states.

At time `t + 1` the learner receives a classical sample `u = (a, a·x)` and applies the channel
`ρ ↦ ∑ᵢ Kᵢ ρ Kᵢᴴ`, where the Kraus operators `K t u i` may depend arbitrarily on `t` and on `u`.
Every CPTP map has such a form; we use a single finite index type `ι` for all of them,
which loses no generality (pad with zero operators). At time `T` it measures `{M x}`.

The joint state of the secret and the memory is a family `ρ : V n → Matrix m m ℂ`,
where `ρ x` includes the probability of `x`.

We also define the *pulled-back test* `pull L t Q`: the Heisenberg picture of one step, so that
`pair Q (step L t ρ) = pair (pull L t Q) ρ` (`pair_step`). Pulling the final measurement back
through the remaining steps gives one test per time step; this replaces the minimax argument
of Section 5 of the paper.
-/

namespace ParityLearning

noncomputable section
open Classical Finset Matrix
open scoped ComplexOrder

variable {n : ℕ} {m : Type} [Fintype m] [DecidableEq m] {ι : Type} [Fintype ι]

/-- `2^{-n}`. -/
def w0 (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹

lemma w0_pos : 0 < w0 n := by
  unfold w0
  positivity

lemma w0_mul_pow : w0 n * 2 ^ n = 1 := by
  unfold w0
  exact inv_mul_cancel₀ (by positivity)

lemma w0_mul_card : ((w0 n : ℝ) : ℂ) * ((Fintype.card (V n) : ℕ) : ℂ) = 1 := by
  have h2 : ((Fintype.card (V n) : ℕ) : ℂ) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by
    rw [← card_V]
    norm_cast
  rw [h2, ← Complex.ofReal_mul, w0_mul_pow, Complex.ofReal_one]

/-- A quantum learner for parity learning with memory `ℂ^m`. -/
structure Learner (n : ℕ) (m : Type) [Fintype m] [DecidableEq m] (ι : Type) [Fintype ι] where
  /-- the initial state of the memory, independent of the secret -/
  ρ0 : Matrix m m ℂ
  ρ0_psd : ρ0.PosSemidef
  ρ0_tr : ρ0.trace = 1
  /-- Kraus operators of the update at step `t + 1` on the sample `u` -/
  K : ℕ → Eqn n → ι → Matrix m m ℂ
  K_tp : ∀ t u, ∑ i, (K t u i)ᴴ * K t u i = 1
  /-- the final measurement -/
  M : V n → Matrix m m ℂ
  M_psd : ∀ x, (M x).PosSemidef
  M_sum : ∑ x, M x = 1

/-! ### Channels and their adjoints -/

/-- The channel `ρ ↦ ∑ᵢ Kᵢ ρ Kᵢᴴ`. -/
def chan (K : ι → Matrix m m ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun ρ := ∑ i, K i * ρ * (K i)ᴴ
  map_add' ρ σ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

omit [DecidableEq m] in
lemma chan_apply (K : ι → Matrix m m ℂ) (ρ : Matrix m m ℂ) :
    chan K ρ = ∑ i, K i * ρ * (K i)ᴴ := rfl

/-- The adjoint (Heisenberg picture) `Q ↦ ∑ᵢ Kᵢᴴ Q Kᵢ`. -/
def adj (K : ι → Matrix m m ℂ) (Q : Matrix m m ℂ) : Matrix m m ℂ := ∑ i, (K i)ᴴ * Q * K i

lemma trace_chan (K : ι → Matrix m m ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (ρ : Matrix m m ℂ) :
    (chan K ρ).trace = ρ.trace := by
  rw [chan_apply, Matrix.trace_sum]
  have h : ∀ i, (K i * ρ * (K i)ᴴ).trace = ((K i)ᴴ * K i * ρ).trace := by
    intro i
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp only [h]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

omit [DecidableEq m] in
lemma trace_mul_chan (K : ι → Matrix m m ℂ) (Q ρ : Matrix m m ℂ) :
    (Q * chan K ρ).trace = (adj K Q * ρ).trace := by
  rw [chan_apply, adj, Finset.mul_sum, Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  conv_lhs => rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]

omit [DecidableEq m] in
lemma chan_psd (K : ι → Matrix m m ℂ) {W : Matrix m m ℂ} (hW : W.PosSemidef) :
    (chan K W).PosSemidef := by
  rw [chan_apply]
  exact psd_sum _ _ (fun i _ => hW.mul_mul_conjTranspose_same (K i))

omit [DecidableEq m] in
lemma adj_psd (K : ι → Matrix m m ℂ) {Q : Matrix m m ℂ} (hQ : Q.PosSemidef) :
    (adj K Q).PosSemidef :=
  psd_sum _ _ (fun i _ => hQ.conjTranspose_mul_mul_same (K i))

lemma one_sub_adj (K : ι → Matrix m m ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (Q : Matrix m m ℂ) :
    adj K (1 - Q) = 1 - adj K Q := by
  unfold adj
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib, hK]

/-! ### The real process -/

variable (L : Learner n m ι)

/-- One step: `(𝒜ₜ ρ)ₓ = E_a Φ_{(a, a·x)}(ρₓ)`. -/
def step (t : ℕ) (ρ : V n → Matrix m m ℂ) : V n → Matrix m m ℂ :=
  fun x => ((w0 n : ℝ) : ℂ) • ∑ a : V n, chan (L.K t (a, dot a x)) (ρ x)

/-- The joint state of the secret and the memory after `t` samples. -/
def state : ℕ → V n → Matrix m m ℂ
  | 0 => fun _ => ((w0 n : ℝ) : ℂ) • L.ρ0
  | t + 1 => step L t (state t)

/-- `∑ₓ Re Tr(Qₓ ρₓ)`: the acceptance probability of the test `Q` on `ρ`. -/
def pair (Q ρ : V n → Matrix m m ℂ) : ℝ := ∑ x, (Q x * ρ x).trace.re

/-- The success probability of the learner after `T` samples. -/
def succProb (T : ℕ) : ℝ := pair L.M (state L T)

/-- The Heisenberg picture of one step. -/
def pull (t : ℕ) (Q : V n → Matrix m m ℂ) : V n → Matrix m m ℂ :=
  fun x => ((w0 n : ℝ) : ℂ) • ∑ a : V n, adj (L.K t (a, dot a x)) (Q x)

lemma pair_step (t : ℕ) (Q ρ : V n → Matrix m m ℂ) :
    pair Q (step L t ρ) = pair (pull L t Q) ρ := by
  unfold pair step pull
  refine Finset.sum_congr rfl (fun x _ => ?_)
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, Finset.mul_sum,
    Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
  congr 1
  exact Finset.sum_congr rfl (fun a _ => trace_mul_chan _ _ _)

/-! ### Tests -/

/-- A test: `0 ⪯ Q ⪯ 1`. -/
def IsTest (Q : Matrix m m ℂ) : Prop := Q.PosSemidef ∧ (1 - Q).PosSemidef

lemma pull_isTest (t : ℕ) {Q : V n → Matrix m m ℂ} (hQ : ∀ x, IsTest (Q x)) (x : V n) :
    IsTest (pull L t Q x) := by
  constructor
  · exact psd_smul_real (psd_sum _ _ (fun a _ => adj_psd _ (hQ x).1)) (le_of_lt w0_pos)
  · have h : 1 - pull L t Q x
        = ((w0 n : ℝ) : ℂ) • ∑ a : V n, adj (L.K t (a, dot a x)) (1 - Q x) := by
      unfold pull
      have e : ∀ a : V n, adj (L.K t (a, dot a x)) (1 - Q x)
          = 1 - adj (L.K t (a, dot a x)) (Q x) :=
        fun a => one_sub_adj _ (L.K_tp _ _) _
      simp only [e]
      rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, w0_mul_card, one_smul]
    rw [h]
    exact psd_smul_real (psd_sum _ _ (fun a _ => adj_psd _ (hQ x).2)) (le_of_lt w0_pos)

lemma M_isTest (x : V n) : IsTest (L.M x) := by
  refine ⟨L.M_psd x, ?_⟩
  have h : 1 - L.M x = ∑ y ∈ univ.erase x, L.M y := by
    rw [← L.M_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), add_sub_cancel_left]
  rw [h]
  exact psd_sum _ _ (fun y _ => L.M_psd y)

/-- The final measurement pulled back by `r` steps, starting at time `t`. -/
def back : ℕ → ℕ → V n → Matrix m m ℂ
  | 0, _ => L.M
  | r + 1, t => pull L t (back r (t + 1))

/-- The test faced at time `t` when the final measurement happens at time `T`. -/
def Qt (T t : ℕ) : V n → Matrix m m ℂ := back L (T - t) t

lemma back_isTest : ∀ (r t : ℕ) (x : V n), IsTest (back L r t x)
  | 0, _, x => M_isTest L x
  | r + 1, t, x => pull_isTest L t (fun y => back_isTest r (t + 1) y) x

lemma Qt_isTest (T t : ℕ) (x : V n) : IsTest (Qt L T t x) := back_isTest L _ _ x

lemma Qt_self (T : ℕ) : Qt L T T = L.M := by
  simp [Qt, back]

lemma Qt_succ {T t : ℕ} (ht : t < T) : Qt L T t = pull L t (Qt L T (t + 1)) := by
  have h : T - t = (T - (t + 1)) + 1 := by omega
  simp only [Qt, h, back]

/-- In the real process, `pair (Qt t) (state t)` does not depend on `t`. -/
lemma pair_Qt_state {T : ℕ} : ∀ t, t ≤ T → pair (Qt L T t) (state L t) = pair (Qt L T 0) (state L 0)
  | 0, _ => rfl
  | t + 1, ht => by
    have ht' : t < T := by omega
    rw [← pair_Qt_state t (le_of_lt ht')]
    simp only [state]
    rw [pair_step, ← Qt_succ L ht']

lemma succProb_eq (T : ℕ) : succProb L T = pair (Qt L T 0) (state L 0) := by
  rw [succProb, ← Qt_self L T]
  exact pair_Qt_state L T le_rfl

end

end ParityLearning
