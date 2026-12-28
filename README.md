# Parity learning by forgetting equations — Lean 4 formalization

A Lean 4 / Mathlib formalization of the proof in `parity-learning-by-forgetting-paper.tex`
(Hamoudi, Magniez, Vidick, Wu), for classical and quantum memory alike.

> **Status: compiles.** `lake build` succeeds with Lean `v4.15.0` and Mathlib `v4.15.0`, with no
> errors and no warnings (checked on 2026-12-24, with Mathlib built from source). There is no
> `sorry` and no `axiom` in the files, and `#print axioms` on the main theorems reports only the
> three standard axioms of Lean and Mathlib: `propext`, `Classical.choice`, `Quot.sound`.

## Building

```bash
lake exe cache get   # downloads prebuilt Mathlib (needs network access to the Mathlib cache)
lake build
```

`lean-toolchain` and `lakefile.lean` pin Lean / Mathlib `v4.15.0`. The files import only the parts
of Mathlib they use (there is no `import Mathlib`), about a third of the library. So the project
can also be built without the Mathlib cache: `lake build` alone compiles those 1,800 Mathlib
files from source, which took about 50 minutes on two cores, and then this project in one minute.

To see the axioms, add a file with `import ParityLearning` and
`#print axioms ParityLearning.parity_learning_lower_bound`.

## The main theorem

`ParityLearning.parity_learning_lower_bound` (in `Theorem.lean`) is Theorem 3.1 of the paper:

```lean
theorem parity_learning_lower_bound {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1 / 8) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (m : Type) [Fintype m] [DecidableEq m] (ι : Type) [Fintype ι]
        (L : Learner n m ι) (T : ℕ),
        (Fintype.card m : ℝ) ≤ (2 : ℝ) ^ (κ * (n : ℝ) ^ 2) →
        (T : ℝ) ≤ (2 : ℝ) ^ (c * (n : ℝ)) →
        succProb L T ≤ (2 : ℝ) ^ (-(c * (n : ℝ)))
```

In words: for every `0 ≤ κ < 1/8` there is `c > 0` such that, for all sufficiently large `n`,
every learner whose memory has dimension at most `2^{κn²}` and which receives at most `2^{cn}`
samples outputs the secret with probability at most `2^{-cn}`. The powers of two with real
exponents are Mathlib's `Real.rpow`. Two companions:

* `parity_learning_bound` : the same conclusion for every `0 < c < (4/7)(1/8 - κ)`, the range in
  the paper's "Choice of parameters";
* `parity_learning_example` : the case `κ = 1/10`, `c = 1/100` mentioned after the theorem.

They follow from the explicit bound `main_bound_explicit` (`Theorem.lean`; `main_bound'` in
`Main.lean` is the same statement with a `Nonempty` assumption on the memory):

```lean
theorem main_bound_explicit (L : Learner n m ι) (T k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    succProb L T ≤ 2 ^ k / 2 ^ n + T * ε
      + Fintype.card m * (T.choose (k + 1)) * 4 ^ (k ^ 2) / (2 ^ (n * k) * ε ^ (2 * k))
```

This is the last line of the paper's (9), `p_succ ≤ 2^{k-n} + Tε + S·C(T,k+1)·ε^{-2k}·2^{-k(n-2k)}`,
with `S = Fintype.card m` the dimension of the memory. `main_bound` is the same statement before
the final simplification of the constants.

### The model (`Model.lean`)

`Learner n m ι` is a learner with memory `ℂ^m`:

| field | meaning |
|---|---|
| `ρ0`, `ρ0_psd`, `ρ0_tr` | initial memory state, independent of the secret |
| `K t u i`, `K_tp` | Kraus operators of the update at step `t+1` on the sample `u = (a, a·x)`; arbitrary dependence on `t` and `u` |
| `M x`, `M_psd`, `M_sum` | the final measurement |

`state L t x` is the joint (classical–quantum) state after `t` samples, with `a` uniform on
`𝔽₂ⁿ` (including `0`), and `succProb L T = ∑ₓ Re Tr(Mₓ ρₓ^{(T)})`.

The statement of the theorem depends only on these definitions, on `dot` in `Basic.lean`, and on
Mathlib. Everything else (systems, prepared states, forgetting, essential systems) appears only
in the proof, where Lean checks it. So an audit of the statement is an audit of `Model.lean`.
`Sanity.lean` evaluates the definitions on the simplest learner (one-dimensional memory, answer
`0`): its success probability is exactly `2^{-n}` (`succProb_guessZero`).

Where the Lean model differs in form from Section 3 of the paper:

* The update on a sample `u` is given by Kraus operators on the memory, `ρ ↦ ∑ᵢ Kᵢ ρ Kᵢᴴ` with
  `∑ᵢ Kᵢᴴ Kᵢ = 1`, where the paper has a channel `Φ^{(t)}` on the memory and the sample and sets
  `Φ_u(τ) = Φ(τ ⊗ |u⟩⟨u|)`. That every channel has such a form is standard and is not formalized.
  A single finite index type `ι` for all steps loses no generality.
* The memory is a fixed space `ℂ^m`. A register whose dimension varies from step to step embeds in
  one of the largest dimension; this embedding is not formalized.
* Classical memory, and a memory with classical records, are the special case of diagonal and
  block-diagonal matrices, so the theorem covers them.
* The number of samples is exactly `T`. Since the theorem holds for every `T ≤ 2^{cn}`, this
  covers learners that receive at most `2^{cn}` samples. Early stopping (Remark 4.6) is not
  formalized.

## One change from the paper's proof

The paper proves the forgetting lemma (Lemma 4.4) for all tests at once, through trace distance
and the minimax theorem. The formalization avoids both. Since only the final measurement matters,
it pulls the measurement back through the remaining steps (`Qt L T t`, the Heisenberg picture,
`Model.lean`) and, at step `t`, forgets against that single test with the deterministic rule of
Section 5 ("The best forgetting against one test"). Pairing with `Qt t`, the real process is
constant (`succProb_eq`), and each simulated step loses at most `ε + ∑_{G essential} ν_t(G)`
(`forget_loss`). The final bound is the same. The rest follows the paper: Parseval on a flat,
the count of essential systems by a chain of common equations, and the reaching lemma.

A side effect worth considering for the paper: with the pulled-back test, Section 5 no longer
needs the minimax theorem, and the forgetting rule becomes deterministic.

## Map: paper ↔ Lean

| Paper | Lean | File |
|---|---|---|
| systems of equations, `F_J`, `μ_J`, `J̄`, `K ≻ J` (Def. 2.1) | `Sys`, `Sys.sol`, `Sys.mu`, `Sys.nrm`, `Sys.exts` | `Systems.lean` |
| `G ⊇ J` has `2^{k-j}-1` extensions of `J` | `Sys.card_exts_le` | `Systems.lean` |
| Fact 2.2, item 1, (1) | `telescope` | `Fourier.lean` |
| Fact 2.2, item 2, (2), on a vector | `parseval_exts` | `Fourier.lean` |
| top eigenvalue, Rayleigh, `N² ⪯ ‖N‖N` | `lmax`, `rayleigh_le`, `nsq_mulVec_le_lmax` | `Spectral.lean` |
| Section 3, the model, `𝒜_t` in (4) | `Learner`, `step`, `state`, `succProb` | `Model.lean` |
| (new) Heisenberg picture | `pull`, `pair_step`, `Qt`, `succProb_eq` | `Model.lean` |
| Def. 4.1, prepared states, (5) | `Prep`, `Prep.Valid`, `Prep.state` | `Prepared.lean` |
| Fact 4.2, guessing | `guess_le` | `Prepared.lean` |
| Fact 4.2, a step | `stepPrep`, `state_stepPrep`, `stepPrep_valid` | `Prepared.lean` |
| Def. 4.3 and Section 5, the rule against one test | `forgetPrep`, `best`, `topvec`, `keep` | `Forget.lean` |
| (12) and Def. 5.1 (essential) | `forget_loss`, `ess` | `Forget.lean` |
| Lemma 5.2, (13) "one more equation" | `chain_step`, `chain`, `card_ess` | `Counting.lean` |
| Lemma 4.5, recurrence (14) | `count_complete`, `reach`, `reach_full` | `Reach.lean` |
| proof of Theorem 3.1, (9) | `main_bound`, `main_bound'` | `Main.lean` |
| "Choice of parameters", Theorem 3.1 | `parity_learning_bound`, `parity_learning_lower_bound`, `parity_learning_example` | `Theorem.lean` |
| (check of the model) | `guessZero`, `succProb_guessZero` | `Sanity.lean` |

## What is and is not formalized

Lean certifies the theorem, by the proof in these files. It does not certify each intermediate
statement of the paper as the paper states it:

* **Lemma 4.4 (forgetting) and the minimax step of Section 5** are not formalized. The
  formal proof never needs a forgetting rule that works against all tests, nor trace distance:
  it uses the one-test bound (12) against the pulled-back measurement (`forget_loss`).
* **Lemma 4.5 (reaching)** is formalized for deterministic rules, `G ↦ φ_t(G)` with `φ_t`
  arbitrary (`reach`, `reach_full`), which is what the formal proof uses. The paper states it for
  arbitrary, possibly randomized, forgetting rules.
* **Fact 2.2** is proved in the form the counting lemma uses: telescoping for any module
  (`telescope`), and Parseval's identity evaluated on vectors (`parseval_exts`), not as an
  operator inequality.
* **Lemma 5.2 (counting)** and **Fact 4.2** are formalized as stated (`card_ess`, `guess_le`,
  `state_stepPrep`). The bound of Lemma 4.5 is proved in the slightly sharper form
  `C(t,j) ∏_{i≤j}(2^i - 1) (2^{k-1}/2^n)^j`, by the recurrence (14).
* Remark 4.6 (classical records, early stopping) and the last clause of Lemma 4.4 (diagonal
  forgetting rule) are not formalized; see the remarks on the model above.

## Notes on proof engineering

* Preparations keep weights inside the matrices (`W_G = ν(G) τ_G`), so no division by `ν(G)`.
* Extensions `K ≻ J` are indexed by equations: each `K` comes from exactly `|J|` equations
  (`Sys.sum_exts`). This replaces cosets of `J` in Parseval's identity.
* The Cauchy–Schwarz steps are done with the arithmetic–geometric mean form
  `2t·Re⟨a,b⟩ ≤ t²‖a‖² + ‖b‖²` (`two_mul_re_ip_le`), which avoids square roots.
* The spectral theorem is used in one place only (`specData`); everything else goes through
  the structure `SpecData`.
* The first version of these files was written without a compiler. Making it compile took a few
  dozen local fixes (a missing `open Classical`, a Mathlib lemma from a module that is not
  imported, `rw`/`congr`/`nlinarith` steps that did not go through, a `show` split across
  lines, unused hypotheses and instances) and no change to any definition or to the statement
  of `main_bound'`. The original files are in the git history.
* In the reaching lemma the hyperplanes of `M` are indexed by nonzero functionals `c`, written in
  a basis of `M` (`Hc`), which gives the factor `2^j - 1` without counting subspaces.
