import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Spectrum
import ParityLearning.Basic

/-!
# Vectors of the memory space

We work with vectors `m → ℂ` and matrices `Matrix m m ℂ` directly, with our own
inner product `ip v w = ∑ i, conj (v i) * w i` and squared norm `nsq v = ∑ i, |v i|²`
(Mathlib puts the sup norm on `m → ℂ`).
-/

namespace ParityLearning

noncomputable section
open Finset Matrix

variable {m : Type*} [Fintype m]

def ip (v w : m → ℂ) : ℂ := ∑ i, star (v i) * w i

def nsq (v : m → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

lemma star_mul_self_eq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

lemma cstar_re (z : ℂ) : (star z).re = z.re := rfl

lemma cstar_im (z : ℂ) : (star z).im = -z.im := rfl

lemma normSq_star (z : ℂ) : Complex.normSq (star z) = Complex.normSq z :=
  Complex.normSq_conj z

lemma nsq_nonneg (v : m → ℂ) : 0 ≤ nsq v :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

lemma ip_self (v : m → ℂ) : ip v v = (nsq v : ℂ) := by
  unfold ip nsq
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun i _ => star_mul_self_eq (v i))

lemma ip_self_re (v : m → ℂ) : (ip v v).re = nsq v := by
  rw [ip_self, Complex.ofReal_re]

lemma nsq_neg (v : m → ℂ) : nsq (-v) = nsq v := by
  simp [nsq]

lemma nsq_smul (c : ℂ) (v : m → ℂ) : nsq (c • v) = Complex.normSq c * nsq v := by
  simp [nsq, Complex.normSq_mul, Finset.mul_sum]

lemma ip_conj (v w : m → ℂ) : star (ip v w) = ip w v := by
  unfold ip
  rw [star_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [star_mul', star_star, mul_comm]

lemma re_ip_comm (v w : m → ℂ) : (ip v w).re = (ip w v).re := by
  rw [← ip_conj v w]
  rfl

lemma ip_add_right (v w w' : m → ℂ) : ip v (w + w') = ip v w + ip v w' := by
  simp only [ip, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma ip_sub_right (v w w' : m → ℂ) : ip v (w - w') = ip v w - ip v w' := by
  simp only [ip, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma ip_smul_right (c : ℂ) (v w : m → ℂ) : ip v (c • w) = c * ip v w := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma ip_smul_left (c : ℂ) (v w : m → ℂ) : ip (c • v) w = star c * ip v w := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma ip_sum_right {α : Type*} (s : Finset α) (v : m → ℂ) (f : α → m → ℂ) :
    ip v (∑ a ∈ s, f a) = ∑ a ∈ s, ip v (f a) := by
  simp only [ip, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma ip_sum_left {α : Type*} (s : Finset α) (f : α → m → ℂ) (w : m → ℂ) :
    ip (∑ a ∈ s, f a) w = ∑ a ∈ s, ip (f a) w := by
  simp only [ip, Finset.sum_apply, star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma ip_zero_left (w : m → ℂ) : ip 0 w = 0 := by simp [ip]

lemma ip_zero_right (v : m → ℂ) : ip v 0 = 0 := by simp [ip]

/-- The adjoint of a matrix for `ip`. -/
lemma ip_mulVec (A : Matrix m m ℂ) (v w : m → ℂ) : ip v (A *ᵥ w) = ip (Aᴴ *ᵥ v) w := by
  simp only [ip, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma ip_mulVec_herm {A : Matrix m m ℂ} (hA : A.IsHermitian) (v w : m → ℂ) :
    ip v (A *ᵥ w) = ip (A *ᵥ v) w := by
  rw [ip_mulVec, hA.eq]

/-- The arithmetic–geometric mean form of the Cauchy–Schwarz inequality:
`2 t Re⟨a, b⟩ ≤ t² ‖a‖² + ‖b‖²`. -/
lemma two_mul_re_ip_le (t : ℝ) (a b : m → ℂ) :
    2 * t * (ip a b).re ≤ t ^ 2 * nsq a + nsq b := by
  simp only [ip, nsq, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Complex.mul_re, cstar_re, cstar_im, Complex.normSq_apply]
  nlinarith [sq_nonneg (t * (a i).re - (b i).re), sq_nonneg (t * (a i).im - (b i).im)]

/-- `(Re⟨v, w⟩)² ≤ ‖w‖²` for a unit vector `v`. -/
lemma re_ip_sq_le {v w : m → ℂ} (hv : nsq v = 1) : (ip v w).re ^ 2 ≤ nsq w := by
  have h := two_mul_re_ip_le (ip v w).re v w
  rw [hv] at h
  nlinarith [h]

/-- `|⟨a, b⟩|² ≤ 1` for unit vectors. -/
lemma normSq_ip_le_one {a b : m → ℂ} (ha : nsq a = 1) (hb : nsq b = 1) :
    Complex.normSq (ip a b) ≤ 1 := by
  set z := ip a b with hz
  have h := two_mul_re_ip_le 1 a (star z • b)
  rw [ip_smul_right, ← hz, star_mul_self_eq, Complex.ofReal_re, nsq_smul, ha, hb,
    normSq_star] at h
  nlinarith [h]

/-- A matrix–vector product is linear in the matrix. -/
lemma sum_smul_mulVec {α : Type*} [DecidableEq α] (s : Finset α) (c : α → ℂ)
    (A : α → Matrix m m ℂ) (v : m → ℂ) :
    (∑ a ∈ s, c a • A a) *ᵥ v = ∑ a ∈ s, c a • (A a *ᵥ v) := by
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, Matrix.smul_mulVec_assoc, ih]

lemma sum_mulVec' {α : Type*} [DecidableEq α] (s : Finset α) (A : α → Matrix m m ℂ)
    (v : m → ℂ) : (∑ a ∈ s, A a) *ᵥ v = ∑ a ∈ s, A a *ᵥ v := by
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]

/-- The rank-one matrix `|w⟩⟨w|` applied to `v`. -/
lemma vecMulVec_star_mulVec (a w v : m → ℂ) :
    Matrix.vecMulVec a (star w) *ᵥ v = ip w v • a := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, ip,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma nsq_single [DecidableEq m] (i : m) : nsq (Pi.single i (1 : ℂ)) = 1 := by
  unfold nsq
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma ip_single [DecidableEq m] (v : m → ℂ) (i : m) :
    ip v (Pi.single i (1 : ℂ)) = star (v i) := by
  unfold ip
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

end

end ParityLearning
