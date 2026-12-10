module

public import AISafetyAtlas.Examples.Conjectures.MAIS.O47Orbit
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# MAIS-O47: issue #37's witness, rows IN-006 and IN-001

Issue #37's boxed claim is that `(m, n, S, λ) = (2, 1, 0, 1/6)` is a witness
for part (2): the regularised objective is identifiable and the unregularised
loss is not. This file proves `issue37_witness` (row IN-006) and with it
`maisO47_partTwoWitnessExists` (row IN-001), both exactly as the intake module
states them, and so refutes `maisO47_partTwoNeverCreates` (row IN-002).

The first half is the case `λ = 1/6 > v = 1/12` of row IN-004, proved in
`O47Orbit`. The work here is the second half, at `λ = 0`.

The route takes issue #37, Section 2, but skips its attainment step (2.3):
"not identifiable" also holds when the argmin is empty, so it is enough to
show that the argmin is not a single orbit if it is not empty.

* `sigmaMap`, issue #37's involution `(u, w, b₁, b₂) ↦ (u, −w, b₁ + uw, b₂ + uw)`,
  leaves the task loss unchanged at `S = 0` (`taskLoss_sigmaMap`): each output's
  loss is the old one with the other input `t` read as `1 − t`, and
  `t ↦ 1 − t` preserves the uniform law on `[0,1]`.
* `cross p = u w` is unchanged by the group (`cross_act`) and `sigmaMap` negates
  it (`cross_sigmaMap`).
* If the argmin were the orbit of `p`, then `sigmaMap p` would be in it, so
  `u w = −u w`, so the penalty is `2 (u w)² = 0`, and the lower bound of
  row IN-003 gives `L(p) ≥ 1/12`.
* The test point `W = (3/5, 4/5)`, `b = (2/25, −3/50)` has `L < 1/12`
  (`taskLoss_testP_lt`): its loss is at most that of the same map without the
  rectifier, which is exactly `1/12`, and strictly less on a box of positive
  measure near the origin where the second preactivation is negative. The
  issue's exact value `1/12 − 369/40960000` is not computed here.

Issue #37's Section 2 claim `issue37_unregularisedTwoOrbits` (row IN-005),
which needs attainment, is not proved here.

Eighth of the proofs for the intake rows to be moved into the atlas's layout.
Written by an AI agent (Claude); no person has reviewed it.
-/

open MeasureTheory Matrix
open AISafetyAtlas.Conjectures.Intake.MaisO47
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Checks
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Lift
open AISafetyAtlas.Examples.Conjectures.MAIS.O47LowerBound
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Attain
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Invariance
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Orbit

namespace AISafetyAtlas.Examples.Conjectures.MAIS.O47Witness

/-! ## The case `n = 1`, `m = 2` written out -/

public theorem gram12 (W : Matrix (Fin 1) (Fin 2) ℝ) (i j : Fin 2) :
    (Wᵀ * W) i j = W 0 i * W 0 j := by
  simp [Matrix.mul_apply]

public theorem interference12 (W : Matrix (Fin 1) (Fin 2) ℝ) :
    interference W = 2 * (W 0 0 * W 0 1) ^ 2 := by
  rw [interference_eq_gram]
  simp only [Fin.sum_univ_two, gram12]
  norm_num
  ring

/-- Output 0's squared error, for `W = (u, w)` and bias `b₀`. -/
@[expose] public noncomputable def row0 (u w b₀ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (x 0 - max (u ^ 2 * x 0 + u * w * x 1 + b₀) 0) ^ 2

/-- Output 1's squared error, for `W = (u, w)` and bias `b₁`. -/
@[expose] public noncomputable def row1 (u w b₁ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (x 1 - max (u * w * x 0 + w ^ 2 * x 1 + b₁) 0) ^ 2

public theorem continuous_row0 (u w b₀ : ℝ) : Continuous (row0 u w b₀) := by
  unfold row0; fun_prop

public theorem continuous_row1 (u w b₁ : ℝ) : Continuous (row1 u w b₁) := by
  unfold row1; fun_prop

public theorem taskLoss12 (S : ℝ) (p : Params 1 2) :
    taskLoss S p = ∫ x, (row0 (p.1 0 0) (p.1 0 1) (p.2 0) x +
      row1 (p.1 0 0) (p.1 0 1) (p.2 1) x) ∂(dataLaw 2 S) := by
  unfold taskLoss
  congr 1
  funext x
  simp only [Fin.sum_univ_two, network, row0, row1, Pi.add_apply, Matrix.mulVec, dotProduct,
    gram12]
  ring_nf

/-! ## The reflection `t ↦ 1 − t` of one input, at `S = 0` -/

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

/-- Reflecting input `j` leaves the data law at `S = 0` unchanged. -/
public theorem integral_flip (j : Fin 2) {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    ∫ x, g (fun i => if i = j then 1 - x i else x i) ∂(dataLaw 2 0) =
      ∫ x, g x ∂(dataLaw 2 0) := by
  have : IsFiniteMeasure (coordLaw 0) := by rw [coordLaw_zero]; infer_instance
  have hf : ∀ i : Fin 2, MeasurePreserving (fun t : ℝ => if i = j then 1 - t else t)
      (coordLaw 0) (coordLaw 0) := by
    intro i
    rw [coordLaw_zero]
    by_cases h : i = j
    · simp only [h, if_true]; exact measurePreserving_one_sub
    · simp only [h, if_false]; exact MeasurePreserving.id _
  have hmp := measurePreserving_pi (fun _ : Fin 2 => coordLaw 0) (fun _ => coordLaw 0) hf
  unfold dataLaw
  calc ∫ x, g (fun i => if i = j then 1 - x i else x i) ∂(Measure.pi fun _ => coordLaw 0)
      = ∫ y, g y ∂(Measure.map (fun (a : Fin 2 → ℝ) i => if i = j then 1 - a i else a i)
          (Measure.pi fun _ => coordLaw 0)) :=
        (integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ y, g y ∂(Measure.pi fun _ => coordLaw 0) := by rw [hmp.map_eq]

/-! ## Issue #37's involution -/

/-- `Σ(u, w, b₁, b₂) = (u, −w, b₁ + uw, b₂ + uw)`. -/
@[expose] public noncomputable def sigmaMap (p : Params 1 2) : Params 1 2 :=
  (Matrix.of ![![p.1 0 0, -p.1 0 1]], fun i => p.2 i + p.1 0 0 * p.1 0 1)

public theorem taskLoss_sigmaMap (p : Params 1 2) : taskLoss 0 (sigmaMap p) = taskLoss 0 p := by
  have I : ∀ {g : (Fin 2 → ℝ) → ℝ}, Continuous g → Integrable g (dataLaw 2 0) :=
    fun hg => integrable_dataLaw le_rfl zero_le_one hg
  rw [taskLoss12, taskLoss12]
  simp only [sigmaMap, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [integral_add (I (continuous_row0 _ _ _)) (I (continuous_row1 _ _ _)),
    integral_add (I (continuous_row0 _ _ _)) (I (continuous_row1 _ _ _))]
  congr 1
  · rw [← integral_flip 1 (continuous_row0 (p.1 0 0) (p.1 0 1) (p.2 0))]
    congr 1
    funext x
    simp only [row0, if_neg (show (0 : Fin 2) ≠ 1 by decide), ↓reduceIte]
    ring_nf
  · rw [← integral_flip 0 (continuous_row1 (p.1 0 0) (p.1 0 1) (p.2 1))]
    congr 1
    funext x
    simp only [row1, if_neg (show (1 : Fin 2) ≠ 0 by decide), ↓reduceIte]
    ring_nf

/-! ## The product `u w` -/

/-- `u w`, the off-diagonal entry of `WᵀW`. -/
@[expose] public noncomputable def cross (p : Params 1 2) : ℝ := p.1 0 0 * p.1 0 1

public theorem cross_sigmaMap (p : Params 1 2) : cross (sigmaMap p) = - cross p := by
  simp [cross, sigmaMap]

public theorem cross_act (Q : Matrix.orthogonalGroup (Fin 1) ℝ) (σ : Equiv.Perm (Fin 2))
    (p : Params 1 2) : cross (act Q σ p) = cross p := by
  have h : cross (act Q σ p) = ((act Q σ p).1ᵀ * (act Q σ p).1) 0 1 := by
    rw [gram12]; rfl
  rw [h, gram_act_submatrix, Matrix.submatrix_apply, gram12, cross]
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have key : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  rcases key _ _ hne with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
  · rw [h0, h1, mul_comm]

public theorem inOrbit_refl {n m : ℕ} (p : Params n m) : InOrbit p p := by
  refine ⟨1, 1, ?_⟩
  refine Prod.ext ?_ ?_
  · rw [act_fst]; ext i j; simp
  · rw [act_snd]; rfl

/-! ## A configuration with `L < 1/12` -/

/-- Issue #37's test point: `W = (3/5, 4/5)`, `b = (2/25, −3/50)`. -/
@[expose] public noncomputable def testP : Params 1 2 :=
  (Matrix.of ![![3 / 5, 4 / 5]], ![2 / 25, -3 / 50])

/-- Polynomials of degree two against the data law at `S = 0`. -/
public theorem integral_quad (a b c d e f : ℝ) :
    ∫ x, (a * x 0 ^ 2 + b * x 1 ^ 2 + c * (x 0 * x 1) + d * x 0 + e * x 1 + f)
      ∂(dataLaw 2 0) = a / 3 + b / 3 + c / 4 + d / 2 + e / 2 + f := by
  have I : ∀ {g : (Fin 2 → ℝ) → ℝ}, Continuous g → Integrable g (dataLaw 2 0) :=
    fun hg => integrable_dataLaw le_rfl zero_le_one hg
  have : IsProbabilityMeasure (dataLaw 2 0) := by
    have : IsProbabilityMeasure (coordLaw 0) := by
      rw [coordLaw_zero]; exact ⟨by simp⟩
    unfold dataLaw; infer_instance
  have hsq : ∀ j : Fin 2, ∫ x, x j ^ 2 ∂(dataLaw 2 0) = 1 / 3 := by
    intro j
    rw [integral_dataLaw_eval le_rfl zero_le_one (g := fun t => t ^ 2) (by fun_prop) j,
      integral_coordLaw le_rfl zero_le_one (by fun_prop)]
    simp
    norm_num
  have hlin : ∀ j : Fin 2, ∫ x, x j ∂(dataLaw 2 0) = 1 / 2 := by
    intro j
    rw [integral_dataLaw_eval le_rfl zero_le_one (g := fun t => t) (by fun_prop) j,
      integral_coordLaw le_rfl zero_le_one (by fun_prop)]
    simp
  have hprod : ∫ x, x 0 * x 1 ∂(dataLaw 2 0) = 1 / 4 := by
    have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (_ : Fin 2) (t : ℝ) => t)
      (μ := fun _ : Fin 2 => coordLaw 0)
    simp only [Fin.prod_univ_two] at h
    unfold dataLaw
    rw [h, coordLaw_mean le_rfl zero_le_one]
    norm_num
  rw [integral_add (I (by fun_prop)) (I (by fun_prop)),
    integral_add (I (by fun_prop)) (I (by fun_prop)),
    integral_add (I (by fun_prop)) (I (by fun_prop)),
    integral_add (I (by fun_prop)) (I (by fun_prop)),
    integral_add (I (by fun_prop)) (I (by fun_prop)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const, hsq, hsq, hprod, hlin, hlin]
  simp
  ring

/-- For `t ≥ 0`, rectifying a prediction never increases its squared error. -/
public theorem sq_sub_max_le {t z : ℝ} (ht : 0 ≤ t) : (t - max z 0) ^ 2 ≤ (t - z) ^ 2 := by
  rcases le_total 0 z with hz | hz
  · rw [max_eq_left hz]
  · rw [max_eq_right hz]; nlinarith

/-- The test point's loss without the rectifier. -/
@[expose] public noncomputable def affineLoss (x : Fin 2 → ℝ) : ℝ :=
  (x 0 - (9 / 25 * x 0 + 12 / 25 * x 1 + 2 / 25)) ^ 2 +
    (x 1 - (12 / 25 * x 0 + 16 / 25 * x 1 + -3 / 50)) ^ 2

public theorem integral_affineLoss : ∫ x, affineLoss x ∂(dataLaw 2 0) = 1 / 12 := by
  have h : affineLoss = fun x : Fin 2 → ℝ => 16 / 25 * x 0 ^ 2 + 9 / 25 * x 1 ^ 2 +
      (-24 / 25) * (x 0 * x 1) + (-4 / 25) * x 0 + 3 / 25 * x 1 + 1 / 100 := by
    funext x; unfold affineLoss; ring
  rw [h, integral_quad]
  norm_num

/-- The test point's integrand. -/
@[expose] public noncomputable def testLoss (x : Fin 2 → ℝ) : ℝ :=
  row0 (3 / 5) (4 / 5) (2 / 25) x + row1 (3 / 5) (4 / 5) (-3 / 50) x

public theorem testLoss_le {x : Fin 2 → ℝ} (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1) :
    testLoss x ≤ affineLoss x := by
  unfold testLoss affineLoss row0 row1
  have a := sq_sub_max_le (z := (3 / 5 : ℝ) ^ 2 * x 0 + 3 / 5 * (4 / 5) * x 1 + 2 / 25) h0
  have b := sq_sub_max_le (z := (3 / 5 : ℝ) * (4 / 5) * x 0 + (4 / 5) ^ 2 * x 1 + -3 / 50) h1
  have e1 : (3 / 5 : ℝ) ^ 2 * x 0 + 3 / 5 * (4 / 5) * x 1 + 2 / 25 =
      9 / 25 * x 0 + 12 / 25 * x 1 + 2 / 25 := by ring
  have e2 : (3 / 5 : ℝ) * (4 / 5) * x 0 + (4 / 5) ^ 2 * x 1 + -3 / 50 =
      12 / 25 * x 0 + 16 / 25 * x 1 + -3 / 50 := by ring
  rw [e1] at a ⊢
  rw [e2] at b ⊢
  linarith

public theorem testLoss_lt {x : Fin 2 → ℝ} (h0 : 0 < x 0) (h0' : x 0 < 1 / 100)
    (h1 : 0 < x 1) (h1' : x 1 < 1 / 100) : testLoss x < affineLoss x := by
  unfold testLoss affineLoss row0 row1
  have a := sq_sub_max_le (z := (3 / 5 : ℝ) ^ 2 * x 0 + 3 / 5 * (4 / 5) * x 1 + 2 / 25) h0.le
  have e1 : (3 / 5 : ℝ) ^ 2 * x 0 + 3 / 5 * (4 / 5) * x 1 + 2 / 25 =
      9 / 25 * x 0 + 12 / 25 * x 1 + 2 / 25 := by ring
  rw [e1] at a ⊢
  have hz : (3 / 5 : ℝ) * (4 / 5) * x 0 + (4 / 5) ^ 2 * x 1 + -3 / 50 < 0 := by
    nlinarith
  rw [max_eq_right hz.le]
  have e2 : (3 / 5 : ℝ) * (4 / 5) * x 0 + (4 / 5) ^ 2 * x 1 + -3 / 50 =
      12 / 25 * x 0 + 16 / 25 * x 1 + -3 / 50 := by ring
  rw [e2] at hz
  nlinarith

public theorem taskLoss_testP_lt : taskLoss 0 testP < 1 / 12 := by
  have I : ∀ {g : (Fin 2 → ℝ) → ℝ}, Continuous g → Integrable g (dataLaw 2 0) :=
    fun hg => integrable_dataLaw le_rfl zero_le_one hg
  have hT : taskLoss 0 testP = ∫ x, testLoss x ∂(dataLaw 2 0) := by
    rw [taskLoss12]
    simp [testP, testLoss]
  have hcT : Continuous testLoss := by
    unfold testLoss; exact (continuous_row0 _ _ _).add (continuous_row1 _ _ _)
  have hcA : Continuous affineLoss := by unfold affineLoss; fun_prop
  rw [hT, ← integral_affineLoss, ← sub_pos, ← integral_sub (I hcA) (I hcT),
    integral_pos_iff_support_of_nonneg_ae]
  · -- the box `(0, 1/100)²` lies in the support and has positive measure
    let box : Set (Fin 2 → ℝ) := Set.univ.pi fun _ => Set.Ioo (0 : ℝ) (1 / 100)
    have hsub : box ⊆ Function.support (affineLoss - testLoss) := by
      intro x hx
      have hx' := Set.mem_univ_pi.1 hx
      have h0 := hx' 0
      have h1 := hx' 1
      simp only [Set.mem_Ioo] at h0 h1
      exact (sub_pos.2 (testLoss_lt h0.1 h0.2 h1.1 h1.2)).ne'
    have hbox : (dataLaw 2 0) box ≠ 0 := by
      unfold dataLaw
      rw [Measure.pi_pi, coordLaw_zero]
      simp only [Fin.prod_univ_two]
      rw [Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.2 (Set.Ioo_subset_Icc_self.trans
          (Set.Icc_subset_Icc le_rfl (by norm_num))), Real.volume_Ioo]
      norm_num
    exact pos_iff_ne_zero.2 (fun h => hbox (measure_mono_null hsub h))
  · filter_upwards [dataLaw_ae_cube 2 0] with x hx
    have hx' := Set.mem_univ_pi.1 hx
    exact sub_nonneg.2 (testLoss_le (hx' 0).1 (hx' 1).1)
  · exact (I hcA).sub (I hcT)

/-! ## The theorems -/

/-- At `(m, n, S) = (2, 1, 0)` the unregularised loss is not identifiable. -/
public theorem not_identifiable_unregularised : ¬ Identifiable 1 2 0 0 := by
  rintro ⟨p, hp⟩
  have hobj : ∀ q : Params 1 2, objective 0 0 q = taskLoss 0 q := fun q => by
    simp [objective]
  have hpp : p ∈ argminSet (n := 1) (m := 2) 0 0 := by
    rw [hp]; exact inOrbit_refl p
  have hsig : sigmaMap p ∈ argminSet (n := 1) (m := 2) 0 0 := by
    intro q
    rw [hobj, taskLoss_sigmaMap, ← hobj]
    exact hpp q
  rw [hp] at hsig
  obtain ⟨Q, σ, hq⟩ := hsig
  have hc : cross (sigmaMap p) = cross p := by rw [hq, cross_act]
  rw [cross_sigmaMap] at hc
  have hc0 : p.1 0 0 * p.1 0 1 = 0 := by unfold cross at hc; linarith
  have hlow := issue37LowerBound 1 2 0 le_rfl (by norm_num) le_rfl (by norm_num) p
  rw [interference12, hc0] at hlow
  have htest := hpp testP
  rw [hobj, hobj] at htest
  have hlt := taskLoss_testP_lt
  norm_num [coordVar] at hlow
  linarith


/-- Row IN-006, `issue37_witness`, exactly as the intake module states it. -/
public theorem issue37Witness : issue37_witness :=
  ⟨(issue37StrongRegularisation 1 2 0 (1 / 6) le_rfl (by norm_num) le_rfl (by norm_num)
      (by norm_num [coordVar])).1,
    not_identifiable_unregularised⟩

/-- Row IN-001, `maisO47_partTwoWitnessExists`, exactly as the intake module
states it: regularisation by the penalty can create identifiability. -/
public theorem partTwoWitnessExists : maisO47_partTwoWitnessExists :=
  ⟨1, 2, 0, 1 / 6, by norm_num, le_rfl, by norm_num, by norm_num, issue37Witness.1,
    issue37Witness.2⟩

/-- Row IN-002, `maisO47_partTwoNeverCreates`, is false. -/
public theorem not_partTwoNeverCreates : ¬ maisO47_partTwoNeverCreates :=
  fun h => h partTwoWitnessExists

end AISafetyAtlas.Examples.Conjectures.MAIS.O47Witness
