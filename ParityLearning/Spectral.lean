import ParityLearning.Vec

/-!
# Spectral facts about Hermitian matrices

Everything we need from the spectral theorem is packaged in `SpecData`:
a unitary `U` and real eigenvalues `lam` with `A = U diag(lam) Uᴴ`.
The only place where Mathlib's spectral theorem is used is `specData`.

* `lmax A`          : the largest eigenvalue `λ₁(A)` of a Hermitian matrix;
* `rayleigh_le`     : `Re⟨v, A v⟩ ≤ λ₁(A) ‖v‖²`;
* `exists_eig_lmax` : a unit eigenvector for `λ₁(A)`;
* `nsq_mulVec_le_lmax` : `‖A v‖² ≤ λ₁(A) Re⟨v, A v⟩` for `A ⪰ 0` (the paper's `N² ⪯ ‖N‖ N`);
* `nsq_mulVec_le_of_test` : `‖Q v‖² ≤ Re⟨v, Q v⟩` for `0 ⪯ Q ⪯ 1`;
* `trace_mul_le`    : `Re Tr(Q W) ≤ λ₁(Q) Re Tr W` for `W ⪰ 0`;
* `trace_mul_nonneg`: `0 ≤ Re Tr(Q W)` for `Q, W ⪰ 0`.
-/

namespace ParityLearning

noncomputable section
open Finset Matrix
open scoped ComplexOrder

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A spectral decomposition `A = U diag(lam) Uᴴ` with `U` unitary. -/
structure SpecData (A : Matrix m m ℂ) where
  U : Matrix m m ℂ
  lam : m → ℝ
  hU1 : Uᴴ * U = 1
  hU2 : U * Uᴴ = 1
  hA : A = U * Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) * Uᴴ

/-- The spectral theorem (the only use of Mathlib's spectral API). -/
def specData {A : Matrix m m ℂ} (hA : A.IsHermitian) : SpecData A where
  U := (hA.eigenvectorUnitary : Matrix m m ℂ)
  lam := hA.eigenvalues
  hU1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  hU2 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  hA := by
    have h := hA.spectral_theorem
    rw [Matrix.star_eq_conjTranspose] at h
    have hd : Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
        = Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
      rfl
    rw [hd] at h
    exact h

namespace SpecData

variable {A : Matrix m m ℂ} (S : SpecData A)

lemma ip_U (x y : m → ℂ) : ip (S.U *ᵥ x) (S.U *ᵥ y) = ip x y := by
  rw [ip_mulVec, Matrix.mulVec_mulVec, S.hU1, Matrix.one_mulVec]

lemma nsq_U (x : m → ℂ) : nsq (S.U *ᵥ x) = nsq x := by
  rw [← ip_self_re, ← ip_self_re, S.ip_U]

lemma U_coeff (v : m → ℂ) : S.U *ᵥ (S.Uᴴ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, S.hU2, Matrix.one_mulVec]

lemma nsq_coeff (v : m → ℂ) : nsq (S.Uᴴ *ᵥ v) = nsq v := by
  calc nsq (S.Uᴴ *ᵥ v) = nsq (S.U *ᵥ (S.Uᴴ *ᵥ v)) := (S.nsq_U _).symm
    _ = nsq v := by rw [S.U_coeff]

lemma A_mulVec (v : m → ℂ) :
    A *ᵥ v = S.U *ᵥ (fun i => ((S.lam i : ℝ) : ℂ) * (S.Uᴴ *ᵥ v) i) := by
  conv_lhs => rw [S.hA]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h : Matrix.diagonal (fun i => ((S.lam i : ℝ) : ℂ)) *ᵥ (S.Uᴴ *ᵥ v)
      = fun i => ((S.lam i : ℝ) : ℂ) * (S.Uᴴ *ᵥ v) i := by
    funext i
    rw [Matrix.mulVec_diagonal]
  rw [h]

lemma ip_A (v : m → ℂ) :
    ip v (A *ᵥ v) = ∑ i, ((S.lam i * Complex.normSq ((S.Uᴴ *ᵥ v) i) : ℝ) : ℂ) := by
  have h1 : ip v (A *ᵥ v)
      = ip (S.U *ᵥ (S.Uᴴ *ᵥ v)) (S.U *ᵥ (fun i => ((S.lam i : ℝ) : ℂ) * (S.Uᴴ *ᵥ v) i)) := by
    rw [S.U_coeff v, ← S.A_mulVec v]
  rw [h1, S.ip_U]
  unfold ip
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_left_comm, star_mul_self_eq, Complex.ofReal_mul]

lemma nsq_A (v : m → ℂ) :
    nsq (A *ᵥ v) = ∑ i, S.lam i ^ 2 * Complex.normSq ((S.Uᴴ *ᵥ v) i) := by
  rw [S.A_mulVec v, S.nsq_U]
  unfold nsq
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.normSq_mul, Complex.normSq_ofReal]
  ring

lemma eigvec (i : m) :
    A *ᵥ (S.U *ᵥ Pi.single i 1) = ((S.lam i : ℝ) : ℂ) • (S.U *ᵥ Pi.single i 1) := by
  rw [S.A_mulVec, Matrix.mulVec_mulVec, S.hU1, Matrix.one_mulVec, ← Matrix.mulVec_smul]
  have h : (fun j => ((S.lam j : ℝ) : ℂ) * (Pi.single i (1 : ℂ) : m → ℂ) j)
      = ((S.lam i : ℝ) : ℂ) • (Pi.single i (1 : ℂ) : m → ℂ) := by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [Pi.single_apply, h]
  rw [h]

lemma nsq_eigvec (i : m) : nsq (S.U *ᵥ Pi.single i 1) = 1 := by
  rw [S.nsq_U, nsq_single]

lemma lam_eq_ip (i : m) :
    ((S.lam i : ℝ) : ℂ) = ip (S.U *ᵥ Pi.single i 1) (A *ᵥ (S.U *ᵥ Pi.single i 1)) := by
  rw [S.eigvec, ip_smul_right, ip_self, S.nsq_eigvec, Complex.ofReal_one, mul_one]

lemma ip_real (S : SpecData A) (v : m → ℂ) :
    ip v (A *ᵥ v) = (((ip v (A *ᵥ v)).re : ℝ) : ℂ) := by
  rw [S.ip_A, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- The column `i` of `U`, as a vector. -/
lemma col_eq (i : m) : (fun j => S.U j i) = S.U *ᵥ Pi.single i 1 := by
  funext j
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

end SpecData

/-! ### Positivity -/

omit [DecidableEq m] in
lemma re_ip_nonneg_of_psd {A : Matrix m m ℂ} (hA : A.PosSemidef) (v : m → ℂ) :
    0 ≤ (ip v (A *ᵥ v)).re := by
  have h := hA.2 v
  have h' : ip v (A *ᵥ v) = star v ⬝ᵥ (A *ᵥ v) := rfl
  rw [h']
  exact (Complex.nonneg_iff.mp h).1

lemma SpecData.lam_nonneg {A : Matrix m m ℂ} (S : SpecData A) (hA : A.PosSemidef) (i : m) :
    0 ≤ S.lam i := by
  have h := congrArg Complex.re (S.lam_eq_ip i)
  rw [Complex.ofReal_re] at h
  rw [h]
  exact re_ip_nonneg_of_psd hA _

lemma SpecData.lam_le_one {A : Matrix m m ℂ} (S : SpecData A) (h1 : (1 - A).PosSemidef)
    (i : m) : S.lam i ≤ 1 := by
  have h := re_ip_nonneg_of_psd h1 (S.U *ᵥ Pi.single i 1)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ip_sub_right, Complex.sub_re, ← S.lam_eq_ip,
    ip_self, S.nsq_eigvec, Complex.ofReal_re, Complex.ofReal_re] at h
  linarith

/-! ### Traces -/

lemma trace_mul_spec {W : Matrix m m ℂ} (S : SpecData W) (Q : Matrix m m ℂ) :
    (Q * W).trace
      = ∑ i, ((S.lam i : ℝ) : ℂ) * ip (fun j => S.U j i) (Q *ᵥ (fun j => S.U j i)) := by
  conv_lhs => rw [S.hA]
  have h1 : (Q * (S.U * Matrix.diagonal (fun i => ((S.lam i : ℝ) : ℂ)) * S.Uᴴ)).trace
      = (S.Uᴴ * Q * S.U * Matrix.diagonal (fun i => ((S.lam i : ℝ) : ℂ))).trace := by
    rw [show Q * (S.U * Matrix.diagonal (fun i => ((S.lam i : ℝ) : ℂ)) * S.Uᴴ)
        = (Q * S.U * Matrix.diagonal (fun i => ((S.lam i : ℝ) : ℂ))) * S.Uᴴ by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_comm]
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ip, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

lemma trace_eq_sum_lam {W : Matrix m m ℂ} (S : SpecData W) :
    W.trace = ∑ i, ((S.lam i : ℝ) : ℂ) := by
  have h := trace_mul_spec S 1
  rw [Matrix.one_mul] at h
  rw [h]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.one_mulVec, ip_self, S.col_eq, S.nsq_eigvec, Complex.ofReal_one, mul_one]

lemma trace_re_nonneg {W : Matrix m m ℂ} (hW : W.PosSemidef) : 0 ≤ W.trace.re := by
  rw [trace_eq_sum_lam (specData hW.1), Complex.re_sum]
  exact Finset.sum_nonneg (fun i _ => by rw [Complex.ofReal_re]; exact (specData hW.1).lam_nonneg hW i)

lemma trace_real {W : Matrix m m ℂ} (hW : W.IsHermitian) : W.trace = ((W.trace.re : ℝ) : ℂ) := by
  rw [trace_eq_sum_lam (specData hW), ← Complex.ofReal_sum, Complex.ofReal_re]

theorem trace_mul_nonneg {Q W : Matrix m m ℂ} (hQ : Q.PosSemidef) (hW : W.PosSemidef) :
    0 ≤ (Q * W).trace.re := by
  set S := specData hW.1 with hS
  rw [trace_mul_spec S Q, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg (S.lam_nonneg hW i) (re_ip_nonneg_of_psd hQ _)

/-! ### Rank-one projections -/

/-- `|v⟩⟨v|`. -/
def proj (v : m → ℂ) : Matrix m m ℂ := Matrix.vecMulVec v (star v)

omit [DecidableEq m] in
lemma proj_mulVec (v w : m → ℂ) : proj v *ᵥ w = ip v w • v := vecMulVec_star_mulVec v v w

omit [DecidableEq m] in
lemma trace_mul_proj (A : Matrix m m ℂ) (v : m → ℂ) : (A * proj v).trace = ip v (A *ᵥ v) := by
  simp only [proj, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, ip, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

omit [DecidableEq m] in
lemma proj_psd (v : m → ℂ) : (proj v).PosSemidef := by
  have h : proj v = (Matrix.of (fun (_ : Unit) (j : m) => star (v j)))ᴴ
      * Matrix.of (fun (_ : Unit) (j : m) => star (v j)) := by
    ext i j
    simp [proj, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma trace_proj (v : m → ℂ) : (proj v).trace = (nsq v : ℂ) := by
  have h := trace_mul_proj 1 v
  rw [Matrix.one_mul, Matrix.one_mulVec, ip_self] at h
  exact h

/-! ### Sums and scalings of positive semidefinite matrices -/

omit [DecidableEq m] in
lemma psd_sum {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Matrix m m ℂ)
    (h : ∀ a ∈ s, (f a).PosSemidef) : (∑ a ∈ s, f a).PosSemidef := by
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert ha ih =>
    rw [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih (fun a hb => h a (Finset.mem_insert_of_mem hb)))

omit [DecidableEq m] in
lemma psd_smul_real {A : Matrix m m ℂ} (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    (((r : ℝ) : ℂ) • A).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, hA.1.eq]
    congr 1
    exact Complex.conj_ofReal r
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (Complex.zero_le_real.mpr hr) (hA.2 x)

omit [DecidableEq m] in
lemma psd_zero : (0 : Matrix m m ℂ).PosSemidef := Matrix.PosSemidef.zero

/-! ### The largest eigenvalue -/

section Top

variable [Nonempty m]

def SpecData.top {A : Matrix m m ℂ} (S : SpecData A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty S.lam

/-- The largest eigenvalue of a Hermitian matrix (`0` for other matrices). -/
def lmax (A : Matrix m m ℂ) : ℝ := if h : A.IsHermitian then (specData h).top else 0

lemma lmax_eq {A : Matrix m m ℂ} (hA : A.IsHermitian) : lmax A = (specData hA).top := by
  rw [lmax, dif_pos hA]

lemma SpecData.lam_le_top {A : Matrix m m ℂ} (S : SpecData A) (i : m) : S.lam i ≤ S.top :=
  Finset.le_sup' S.lam (Finset.mem_univ i)

theorem rayleigh_le {A : Matrix m m ℂ} (hA : A.IsHermitian) (v : m → ℂ) :
    (ip v (A *ᵥ v)).re ≤ lmax A * nsq v := by
  rw [lmax_eq hA, (specData hA).ip_A, Complex.re_sum, ← (specData hA).nsq_coeff v, nsq,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right ((specData hA).lam_le_top i) (Complex.normSq_nonneg _)

theorem exists_eig_lmax {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    ∃ e : m → ℂ, nsq e = 1 ∧ A *ᵥ e = ((lmax A : ℝ) : ℂ) • e := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (specData hA).lam
  refine ⟨(specData hA).U *ᵥ Pi.single i 1, (specData hA).nsq_eigvec i, ?_⟩
  rw [lmax_eq hA, SpecData.top, hi, (specData hA).eigvec]

lemma ip_eig {A : Matrix m m ℂ} {e : m → ℂ} (he1 : nsq e = 1)
    (he : A *ᵥ e = ((lmax A : ℝ) : ℂ) • e) : (ip e (A *ᵥ e)).re = lmax A := by
  rw [he, ip_smul_right, ip_self, he1, Complex.ofReal_one, mul_one, Complex.ofReal_re]

theorem lmax_nonneg_of_psd {A : Matrix m m ℂ} (hA : A.PosSemidef) : 0 ≤ lmax A := by
  obtain ⟨e, he1, he⟩ := exists_eig_lmax hA.1
  rw [← ip_eig he1 he]
  exact re_ip_nonneg_of_psd hA e

theorem lmax_le_one {A : Matrix m m ℂ} (hA : A.IsHermitian) (h1 : (1 - A).PosSemidef) :
    lmax A ≤ 1 := by
  rw [lmax_eq hA, SpecData.top]
  exact Finset.sup'_le _ _ (fun i _ => (specData hA).lam_le_one h1 i)

theorem nsq_mulVec_le_lmax {A : Matrix m m ℂ} (hA : A.PosSemidef) (v : m → ℂ) :
    nsq (A *ᵥ v) ≤ lmax A * (ip v (A *ᵥ v)).re := by
  set S := specData hA.1 with hS
  rw [S.nsq_A, S.ip_A, Complex.re_sum, Finset.mul_sum, lmax_eq hA.1, ← hS]
  apply Finset.sum_le_sum
  intro i _
  rw [Complex.ofReal_re]
  have h1 := S.lam_nonneg hA i
  have h2 := S.lam_le_top i
  have h3 := Complex.normSq_nonneg ((S.Uᴴ *ᵥ v) i)
  nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg h1 h3)]

omit [Nonempty m] in
theorem nsq_mulVec_le_of_test {A : Matrix m m ℂ} (hA : A.PosSemidef) (h1 : (1 - A).PosSemidef)
    (v : m → ℂ) : nsq (A *ᵥ v) ≤ (ip v (A *ᵥ v)).re := by
  set S := specData hA.1 with hS
  rw [S.nsq_A, S.ip_A, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Complex.ofReal_re]
  have g1 := S.lam_nonneg hA i
  have g2 := S.lam_le_one h1 i
  have g3 := Complex.normSq_nonneg ((S.Uᴴ *ᵥ v) i)
  nlinarith [mul_le_mul_of_nonneg_right g2 (mul_nonneg g1 g3)]

theorem trace_mul_le {Q W : Matrix m m ℂ} (hQ : Q.IsHermitian) (hW : W.PosSemidef) :
    (Q * W).trace.re ≤ lmax Q * W.trace.re := by
  set S := specData hW.1 with hS
  rw [trace_mul_spec S Q, trace_eq_sum_lam S, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Complex.re_ofReal_mul, Complex.ofReal_re]
  have h1 := rayleigh_le hQ (fun j => S.U j i)
  rw [S.col_eq, S.nsq_eigvec, mul_one] at h1
  rw [S.col_eq]
  have h2 := S.lam_nonneg hW i
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

end Top

end

end ParityLearning
