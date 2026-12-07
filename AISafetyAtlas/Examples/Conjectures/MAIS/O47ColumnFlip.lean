module

public import AISafetyAtlas.Examples.Conjectures.MAIS.O47Lift
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# MAIS-O47 at `S = 0`: a symmetry of `L` and `R` outside the group, for every `m` and `n`

At sparsity `S = 0` every feature fires, uniformly on `[0,1]`, and the law of
`x` is unchanged when any set of inputs `x_j` is replaced by `1 − x_j`. That
gives the task loss symmetries that the group `G = O(n) × Σ_m` does not have.

`colFlip k` negates column `W_k` and adds to each bias `b_i` the sum of
`⟨W_i, W_j⟩` over the inputs `j` that output `i` now reads reflected: `j = k`
when `i ≠ k`, and every `j ≠ k` when `i = k`. So `b_i` gains `⟨W_i, W_k⟩` for
`i ≠ k`, and `b_k` gains `∑_{j ≠ k} ⟨W_k, W_j⟩`.

* `network_colFlip`: output `i` of the new network at `x` is output `i` of
  the old network at `x` with those inputs reflected, and input `i` itself is
  not reflected.
* `taskLoss_colFlip`, `interference_colFlip`, `objective_colFlip`: at `S = 0`
  the task loss is unchanged, and the interference is unchanged at every `S`,
  so `L + λR` is unchanged for every `λ`.
* `gramSum`, the sum of all entries of `WᵀW`, is constant on every `G`-orbit
  (`gramSum_act`), and `colFlip k` lowers it by `4 c`, where
  `c = ∑_{j ≠ k} ⟨W_k, W_j⟩` (`gramSum_colFlip`). So when `c ≠ 0` the flipped
  point is not in the orbit of the original (`not_inOrbit_colFlip`).
* `not_identifiable_of_minimiser`: at `S = 0`, for any `λ`, if some minimiser
  of `L + λR` has a column `k` with `c ≠ 0`, the objective is not identifiable.

At `(m, n) = (2, 1)` and `k = 1` this is MAIS issue #37's involution
`(u, w, b₁, b₂) ↦ (u, −w, b₁ + uw, b₂ + uw)`. Nothing here says whether the
minimisers at a given `(m, n, λ)` have a column with `c ≠ 0`.

Written by an AI agent (Claude); no person has reviewed it. The construction was
suggested by a reviewer of the atlas's pull request #93.
-/

open MeasureTheory Matrix
open AISafetyAtlas.Conjectures.Intake.MaisO47
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Checks
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Lift

namespace AISafetyAtlas.Examples.Conjectures.MAIS.O47ColumnFlip

/-! ## Reflecting inputs at `S = 0` -/

/-- Replace `x_j` by `1 − x_j` for the inputs `j` in `s`. -/
@[expose] public def reflect {m : ℕ} (s : Fin m → Prop) [DecidablePred s] (x : Fin m → ℝ) :
    Fin m → ℝ :=
  fun j => if s j then 1 - x j else x j

public theorem coordLaw_zero : coordLaw 0 = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  simp [coordLaw]

public theorem measurePreserving_one_sub :
    MeasurePreserving (fun t : ℝ => 1 - t) (volume.restrict (Set.Icc (0 : ℝ) 1))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have h := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  have hpre : (fun t : ℝ => 1 - t) ⁻¹' Set.Icc 0 1 = Set.Icc 0 1 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rwa [hpre] at h

/-- At `S = 0`, reflecting any set of inputs leaves the data law unchanged. -/
public theorem integral_reflect {m : ℕ} (s : Fin m → Prop) [DecidablePred s]
    {g : (Fin m → ℝ) → ℝ} (hg : Continuous g) :
    ∫ x, g (reflect s x) ∂(dataLaw m 0) = ∫ x, g x ∂(dataLaw m 0) := by
  have hf : ∀ j : Fin m, MeasurePreserving (fun t : ℝ => if s j then 1 - t else t)
      (coordLaw 0) (coordLaw 0) := by
    intro j
    rw [coordLaw_zero]
    by_cases h : s j
    · simp only [h, if_true]; exact measurePreserving_one_sub
    · simp only [h, if_false]; exact MeasurePreserving.id _
  have hmp := measurePreserving_pi (fun _ : Fin m => coordLaw 0) (fun _ => coordLaw 0) hf
  unfold dataLaw
  calc ∫ x, g (reflect s x) ∂(Measure.pi fun _ => coordLaw 0)
      = ∫ y, g y ∂(Measure.map (fun (a : Fin m → ℝ) j => if s j then 1 - a j else a j)
          (Measure.pi fun _ => coordLaw 0)) :=
        (integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ y, g y ∂(Measure.pi fun _ => coordLaw 0) := by rw [hmp.map_eq]

/-! ## The column flip -/

/-- `−1` on column `k`, `1` elsewhere. -/
@[expose] public noncomputable def sgn {m : ℕ} (k i : Fin m) : ℝ := if i = k then -1 else 1

/-- The inputs that output `i` reads reflected after column `k` is negated:
`j` is one exactly when one of `i`, `j` is `k` and the other is not. -/
@[expose] public def reflected {m : ℕ} (k i j : Fin m) : Prop := (j = k ↔ ¬ i = k)

public instance {m : ℕ} (k i : Fin m) : DecidablePred (reflected k i) :=
  fun j => inferInstanceAs (Decidable (j = k ↔ ¬ i = k))

/-- Negate column `k` and move the biases to compensate. -/
@[expose] public noncomputable def colFlip {n m : ℕ} (k : Fin m) (p : Params n m) : Params n m :=
  (Matrix.of fun a i => sgn k i * p.1 a i,
    fun i => p.2 i + ∑ j, if reflected k i j then (p.1ᵀ * p.1) i j else 0)

public theorem sgn_mul {m : ℕ} (k i j : Fin m) :
    sgn k i * sgn k j = if reflected k i j then -1 else 1 := by
  unfold sgn reflected
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]

public theorem not_reflected_self {m : ℕ} (k i : Fin m) : ¬ reflected k i i := by
  unfold reflected
  tauto

public theorem gram_colFlip {n m : ℕ} (k : Fin m) (p : Params n m) (i j : Fin m) :
    ((colFlip k p).1ᵀ * (colFlip k p).1) i j = sgn k i * sgn k j * (p.1ᵀ * p.1) i j := by
  simp only [colFlip, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Output `i` after the flip is output `i` before it, at the reflected input. -/
public theorem network_colFlip {n m : ℕ} (k : Fin m) (p : Params n m) (x : Fin m → ℝ)
    (i : Fin m) :
    network (colFlip k p) x i = network p (reflect (reflected k i) x) i := by
  unfold network
  congr 1
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, gram_colFlip]
  have hb : (colFlip k p).2 i
      = p.2 i + ∑ j, if reflected k i j then (p.1ᵀ * p.1) i j else 0 := rfl
  rw [hb, ← add_assoc, add_right_comm, add_left_inj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sgn_mul]
  unfold reflect
  split_ifs <;> ring

/-- At `S = 0` the flip leaves the task loss unchanged. -/
public theorem taskLoss_colFlip {n m : ℕ} (k : Fin m) (p : Params n m) :
    taskLoss 0 (colFlip k p) = taskLoss 0 p := by
  have I : ∀ (q : Params n m) (i : Fin m),
      Integrable (fun x : Fin m → ℝ => (x i - network q x i) ^ 2) (dataLaw m 0) :=
    fun q i => integrable_dataLaw le_rfl zero_le_one (by simp only [network]; fun_prop)
  unfold taskLoss
  rw [integral_finsetSum _ (fun i _ => I _ i), integral_finsetSum _ (fun i _ => I _ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : Continuous fun y : Fin m → ℝ => (y i - network p y i) ^ 2 := by
    simp only [network]; fun_prop
  rw [← integral_reflect (reflected k i) hc]
  congr 1
  funext x
  rw [network_colFlip]
  simp only [reflect, not_reflected_self, if_false]

/-- The flip leaves the interference unchanged. -/
public theorem interference_colFlip {n m : ℕ} (k : Fin m) (p : Params n m) :
    interference (colFlip k p).1 = interference p.1 := by
  rw [interference_eq_gram, interference_eq_gram]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · rw [gram_colFlip, sgn_mul]
    split_ifs <;> ring

/-- At `S = 0` the flip leaves `L + λR` unchanged, for every `λ`. -/
public theorem objective_colFlip {n m : ℕ} (lam : ℝ) (k : Fin m) (p : Params n m) :
    objective 0 lam (colFlip k p) = objective 0 lam p := by
  unfold objective
  rw [taskLoss_colFlip, interference_colFlip]

/-! ## An invariant of the group that the flip changes -/

/-- The sum of all entries of `WᵀW`, which is `‖W_1 + ⋯ + W_m‖²`. -/
@[expose] public noncomputable def gramSum {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ i, ∑ j, (Wᵀ * W) i j

/-- `c = ∑_{j ≠ k} ⟨W_k, W_j⟩`. -/
@[expose] public noncomputable def crossSum {n m : ℕ} (k : Fin m) (W : Matrix (Fin n) (Fin m) ℝ) :
    ℝ :=
  ∑ j, if j = k then 0 else (Wᵀ * W) k j

public theorem gramSum_act {n m : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (σ : Equiv.Perm (Fin m)) (p : Params n m) :
    gramSum (act Q σ p).1 = gramSum p.1 := by
  unfold gramSum
  simp only [gram_act]
  rw [← Equiv.sum_comp σ (fun i => ∑ j, (p.1ᵀ * p.1) i j)]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => (p.1ᵀ * p.1) (σ i) j)

public theorem gram_symm {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (i j : Fin m) :
    (Wᵀ * W) i j = (Wᵀ * W) j i := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

public theorem gramSum_colFlip {n m : ℕ} (k : Fin m) (p : Params n m) :
    gramSum (colFlip k p).1 = gramSum p.1 - 4 * crossSum k p.1 := by
  set G := p.1ᵀ * p.1 with hG
  have h1 : ∀ i j, ((colFlip k p).1ᵀ * (colFlip k p).1) i j
      = G i j - 2 * ((if j = k then (if i = k then 0 else G i k) else 0)
          + (if i = k then (if j = k then 0 else G k j) else 0)) := by
    intro i j
    rw [gram_colFlip, sgn_mul, ← hG]
    unfold reflected
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj] <;> ring
  have h2 : ∑ i, (if i = k then (0 : ℝ) else G i k) = crossSum k p.1 := by
    unfold crossSum
    exact Finset.sum_congr rfl fun i _ => by rw [gram_symm]
  unfold gramSum
  simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, h2]
  unfold crossSum
  rw [← hG]
  ring

/-- When `c ≠ 0`, the flipped point is not in the `G`-orbit of the original. -/
public theorem not_inOrbit_colFlip {n m : ℕ} (k : Fin m) (p : Params n m)
    (hc : crossSum k p.1 ≠ 0) : ¬ InOrbit p (colFlip k p) := by
  rintro ⟨Q, σ, h⟩
  have := congrArg (fun q : Params n m => gramSum q.1) h
  simp only [gramSum_act, gramSum_colFlip] at this
  exact hc (by linarith)

/-- At `S = 0`, for any `λ`: if a minimiser of `L + λR` has a column `k` with
`c ≠ 0`, the objective is not identifiable. -/
public theorem not_identifiable_of_minimiser {n m : ℕ} (lam : ℝ) (p : Params n m)
    (hp : p ∈ argminSet (n := n) (m := m) 0 lam) (k : Fin m) (hc : crossSum k p.1 ≠ 0) :
    ¬ Identifiable n m 0 lam := by
  rintro ⟨p₀, h⟩
  have hp' : colFlip k p ∈ argminSet (n := n) (m := m) 0 lam := by
    intro q
    rw [objective_colFlip]
    exact hp q
  rw [h] at hp hp'
  obtain ⟨Q, σ, rfl⟩ := hp
  obtain ⟨Q', σ', hq⟩ := hp'
  have e1 := congrArg (fun q : Params n m => gramSum q.1) hq
  simp only [gramSum_act, gramSum_colFlip] at e1
  exact hc (by linarith)

end AISafetyAtlas.Examples.Conjectures.MAIS.O47ColumnFlip
