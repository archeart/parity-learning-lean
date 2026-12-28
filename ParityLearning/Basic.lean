import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.LinearAlgebra.Dual
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-!
# Basic objects over `𝔽₂`

* `V n = 𝔽₂ⁿ`, the secrets and the normals of equations;
* `Eqn n = V n × 𝔽₂`, an equation `u = (a, b)` stands for `a · x = b`;
* `res x u = a · x + b`, so `x` satisfies `u` iff `res x u = 0`;
* `sgn b = (-1)^b`, and the character sums used for Parseval's identity.

Paper: *Parity learning by forgetting equations*, Section 2.
-/

namespace ParityLearning

noncomputable section
open Classical Finset

abbrev F2 := ZMod 2
abbrev V (n : ℕ) := Fin n → F2
abbrev Eqn (n : ℕ) := V n × F2

variable {n : ℕ}

/-! ### Arithmetic in `𝔽₂` -/

lemma F2_cases : ∀ b : F2, b = 0 ∨ b = 1 := by decide

lemma F2_one_ne_zero : (1 : F2) ≠ 0 := by decide

lemma F2_one_add_one : (1 : F2) + 1 = 0 := by decide

lemma F2_eq_one_of_ne_zero {b : F2} (h : b ≠ 0) : b = 1 := by
  rcases F2_cases b with h' | h'
  · exact absurd h' h
  · exact h'

/-- In any `𝔽₂`-module, `w + w = 0`. -/
lemma add_self_F2mod {W : Type*} [AddCommGroup W] [Module F2 W] (w : W) : w + w = 0 := by
  have h2 : (2 : F2) = 0 := by decide
  rw [← two_smul F2 w, h2, zero_smul]

lemma F2mod_eq_of_add_eq_zero {W : Type*} [AddCommGroup W] [Module F2 W] {x y : W}
    (h : x + y = 0) : x = y := by
  calc x = x + (y + y) := by rw [add_self_F2mod, add_zero]
    _ = (x + y) + y := by rw [add_assoc]
    _ = y := by rw [h, zero_add]

/-- In an `𝔽₂`-module, `w ∈ S ⊔ ⟨u⟩` iff `w ∈ S` or `w + u ∈ S`. -/
lemma mem_sup_span_F2 {W : Type*} [AddCommGroup W] [Module F2 W] {S : Submodule F2 W}
    {u w : W} : w ∈ S ⊔ Submodule.span F2 {u} ↔ w ∈ S ∨ w + u ∈ S := by
  constructor
  · intro h
    rcases Submodule.mem_sup.mp h with ⟨y, hy, z, hz, rfl⟩
    rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
    rcases F2_cases c with rfl | rfl
    · left
      simpa using hy
    · right
      rw [one_smul, add_assoc, add_self_F2mod, add_zero]
      exact hy
  · rintro (h | h)
    · exact Submodule.mem_sup_left h
    · have e : w = (w + u) + u := by rw [add_assoc, add_self_F2mod, add_zero]
      rw [e]
      exact Submodule.add_mem_sup h (Submodule.mem_span_singleton_self u)

/-! ### The dot product -/

def dot (a x : V n) : F2 := ∑ i, a i * x i

lemma dot_add_left (a a' x : V n) : dot (a + a') x = dot a x + dot a' x := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right (a x x' : V n) : dot a (x + x') = dot a x + dot a x' := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_smul_left (c : F2) (a x : V n) : dot (c • a) x = c * dot a x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma dot_comm (a x : V n) : dot a x = dot x a := by
  simp only [dot, mul_comm]

lemma dot_zero_left (x : V n) : dot 0 x = 0 := by
  simp [dot]

lemma dot_single (i : Fin n) (x : V n) : dot (Pi.single i 1) x = x i := by
  simp [dot, Pi.single_apply]

/-- `a ↦ a · z` as a linear functional. -/
def dotL (z : V n) : V n →ₗ[F2] F2 where
  toFun a := dot a z
  map_add' a a' := dot_add_left a a' z
  map_smul' c a := by simp only [dot_smul_left, smul_eq_mul, RingHom.id_apply]

@[simp] lemma dotL_apply (z a : V n) : dotL z a = dot a z := rfl

lemma dotL_eq_zero_iff (z : V n) : dotL z = 0 ↔ z = 0 := by
  constructor
  · intro h
    funext i
    have := LinearMap.congr_fun h (Pi.single i 1)
    simpa [dot_single] using this
  · rintro rfl
    apply LinearMap.ext
    intro a
    simp [dot]

/-- The residual of `u = (a, b)` at `x`: `a · x + b`. The secret `x` satisfies `u` iff it is `0`. -/
def res (x : V n) : Eqn n →ₗ[F2] F2 where
  toFun u := dot u.1 x + u.2
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, dot_add_left]
    ring
  map_smul' c u := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dot_smul_left, RingHom.id_apply]
    ring

lemma res_apply (x : V n) (u : Eqn n) : res x u = dot u.1 x + u.2 := rfl

lemma res_add_res (x y : V n) (u : Eqn n) : res x u + res y u = dot u.1 (x + y) := by
  rw [res_apply, res_apply, dot_add_right]
  calc dot u.1 x + u.2 + (dot u.1 y + u.2) = (dot u.1 x + dot u.1 y) + (u.2 + u.2) := by ring
    _ = dot u.1 x + dot u.1 y := by rw [add_self_F2mod, add_zero]

/-! ### Signs and character sums -/

/-- `sgn b = (-1)^b`. -/
def sgn (b : F2) : ℝ := if b = 0 then 1 else -1

@[simp] lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

@[simp] lemma sgn_one : sgn 1 = -1 := by simp [sgn, F2_one_ne_zero]

lemma sgn_add (a b : F2) : sgn (a + b) = sgn a * sgn b := by
  rcases F2_cases a with rfl | rfl <;> rcases F2_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [F2_one_add_one]; simp

/-- The character sum of a linear functional on a finite `𝔽₂`-space. -/
lemma sum_sgn_linear {W : Type*} [AddCommGroup W] [Module F2 W] [Fintype W]
    (f : W →ₗ[F2] F2) :
    ∑ w, sgn (f w) = if f = 0 then (Fintype.card W : ℝ) else 0 := by
  split_ifs with hf
  · simp [hf]
  · obtain ⟨w0, hw0⟩ : ∃ w0, f w0 ≠ 0 := by
      by_contra h
      push_neg at h
      exact hf (LinearMap.ext h)
    have h1 : f w0 = 1 := F2_eq_one_of_ne_zero hw0
    have key : ∑ w, sgn (f w) = - ∑ w, sgn (f w) := by
      calc ∑ w, sgn (f w) = ∑ w, sgn (f (w + w0)) :=
            (Fintype.sum_equiv (Equiv.addRight w0) (fun w => sgn (f (w + w0)))
              (fun w => sgn (f w)) (fun w => rfl)).symm
        _ = ∑ w, - sgn (f w) := by
            refine Finset.sum_congr rfl (fun w _ => ?_)
            rw [map_add, h1, sgn_add, sgn_one]
            ring
        _ = - ∑ w, sgn (f w) := by rw [Finset.sum_neg_distrib]
    linarith

/-- A finite `𝔽₂`-module has `2 ^ dim` elements. -/
lemma card_eq_two_pow_finrank {W : Type*} [AddCommGroup W] [Module F2 W] [Fintype W] :
    Fintype.card W = 2 ^ Module.finrank F2 W := by
  have b := IsNoetherian.finsetBasis F2 W
  rw [Module.card_fintype b, ← Module.finrank_eq_card_basis b, ZMod.card]

lemma card_V : (Fintype.card (V n) : ℝ) = 2 ^ n := by
  simp [V, Fintype.card_fun, ZMod.card]

lemma sum_sgn_dot (z : V n) :
    ∑ a : V n, sgn (dot a z) = if z = 0 then (2 : ℝ) ^ n else 0 := by
  have h := sum_sgn_linear (dotL z)
  simp only [dotL_apply, dotL_eq_zero_iff, card_V] at h
  exact h

/-- Orthogonality of the characters `x ↦ (-1)^{res x u}`, summed over all equations. -/
lemma sum_sgn_res_mul (x y : V n) :
    ∑ u : Eqn n, sgn (res x u) * sgn (res y u) = if x = y then (2 : ℝ) ^ (n + 1) else 0 := by
  have h1 : ∀ u : Eqn n, sgn (res x u) * sgn (res y u) = sgn (dot u.1 (x + y)) := by
    intro u
    rw [← sgn_add, res_add_res]
  calc ∑ u : Eqn n, sgn (res x u) * sgn (res y u)
      = ∑ a : V n, ∑ _b : F2, sgn (dot a (x + y)) := by
        simp only [h1]
        rw [Fintype.sum_prod_type]
    _ = ∑ a : V n, 2 * sgn (dot a (x + y)) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        norm_num
    _ = 2 * ∑ a : V n, sgn (dot a (x + y)) := by rw [Finset.mul_sum]
    _ = if x = y then (2 : ℝ) ^ (n + 1) else 0 := by
        rw [sum_sgn_dot]
        by_cases h : x = y
        · subst h
          rw [if_pos (add_self_F2mod x), if_pos rfl]
          ring
        · have hxy : x + y ≠ 0 := fun h' => h (F2mod_eq_of_add_eq_zero h')
          rw [if_neg hxy, if_neg h, mul_zero]

/-- The character sum over the secrets, for a fixed equation. -/
lemma sum_sgn_res_x (u : Eqn n) :
    ∑ x : V n, sgn (res x u) = sgn u.2 * (if u.1 = 0 then (2 : ℝ) ^ n else 0) := by
  have h : ∀ x : V n, sgn (res x u) = sgn u.2 * sgn (dot x u.1) := by
    intro x
    rw [res_apply, sgn_add, dot_comm, mul_comm]
  simp only [h]
  rw [← Finset.mul_sum, sum_sgn_dot]

end

end ParityLearning
