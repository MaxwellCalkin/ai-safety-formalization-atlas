module

public import AISafetyAtlas.Examples.Conjectures.MAIS.O47Witness
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# MAIS-O47: issue #37's Section 2 claim, row IN-005

At `(m, n, S) = (2, 1, 0)` the unregularised loss attains its minimum, and two
of its minimisers lie in different orbits. This file proves the intake row
`issue37_unregularisedTwoOrbits` (row IN-005) exactly as the intake module
states it.

`O47Witness` proved `¬ Identifiable 1 2 0 0`, which would also hold if the
argmin were empty. This file proves the argmin is not empty, which is the
issue's §2.3, and then the issue's §2.1 argument gives two orbits.

Attainment, by a cruder route than the issue's function `ψ`:

* If `u² ≥ 16`, output 0's error is at least `1/12`. Fix `x₁`; the
  preactivation is `a x₀ + z` with `a = u² ≥ 16`. If `z ≤ −3a/4` the output
  is `0` on `[0, 3/4]`, and `∫₀^{3/4} t² = 9/64`. Otherwise the preactivation
  is at least `a/8 ≥ 2` on `[7/8, 1]`, so the error there is at least `1`, and
  that interval has length `1/8`. Lifted to the product law as in `O47Lift`.
  The same for `w²` and output 1.
* If `|u|, |w| ≤ 4` and a bias has absolute value at least `40`, the
  preactivation stays within `32` of the bias on the square. A bias of at
  least `40` gives error at least `49`; one of at most `−40` gives output `0`
  and error `xᵢ²`, whose mean is `1/3`.
* So every point with loss below `1/12` lies in the cube `[−40, 40]⁴` of
  coordinates `(u, w, b₀, b₁)`. The loss is continuous there (a parametric
  integral of a continuous integrand over the compact square), so it has a
  minimiser on the cube. Issue #37's test point is in the cube and has loss
  below `1/12`, so that minimiser is global.

Then, as in the issue: a minimiser `p` and its image `σ p` are both minimisers;
if they were in one orbit, `uw = 0`, the penalty would vanish and the lower
bound of row IN-003 would give `L(p) ≥ 1/12`, against the test point.

Ninth of the proofs for the intake rows to be moved into the atlas's layout.
Written by an AI agent (Claude); no person has reviewed it.
-/

open MeasureTheory Matrix
open AISafetyAtlas.Conjectures.Intake.MaisO47
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Checks
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Lift
open AISafetyAtlas.Examples.Conjectures.MAIS.O47LowerBound
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Attain
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Witness

namespace AISafetyAtlas.Examples.Conjectures.MAIS.O47TwoOrbits

/-! ## One output, bounded below slice by slice -/

/-- If every one-dimensional slice of output `i`'s error has mean at least `B`,
so does the output's error under the data law. The proof is the first branch of
`output_lower_bound` with the slice bound left as a hypothesis. -/
public theorem output_ge_of_slice {n k : ℕ} {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1)
    (p : Params n (k + 1)) (i : Fin (k + 1)) {B : ℝ}
    (hB : ∀ z : ℝ, B ≤ ∫ t, (t - max ((p.1ᵀ * p.1) i i * t + z) 0) ^ 2 ∂(coordLaw S)) :
    B ≤ ∫ x, (x i - network p x i) ^ 2 ∂(dataLaw (k + 1) S) := by
  have : Fact (0 ≤ S) := ⟨h0⟩
  have : Fact (S ≤ 1) := ⟨h1⟩
  set G := p.1ᵀ * p.1 with hG
  set a := G i i
  set f : (Fin (k + 1) → ℝ) → ℝ := fun x => (x i - network p x i) ^ 2 with hf
  have hfc : Continuous f := by
    simp only [hf, network]; fun_prop
  have e := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => coordLaw S) i
  have hint : Integrable f (dataLaw (k + 1) S) := integrable_dataLaw h0 h1 hfc
  set g : ℝ × (Fin k → ℝ) → ℝ := fun q => f ((MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (k + 1) => ℝ) i).symm q) with hg
  have hcomp : g ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i) = f := by
    funext x; simp only [hg, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  have hgint : Integrable g ((coordLaw S).prod (Measure.pi fun _ : Fin k => coordLaw S)) := by
    have := e.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i).measurableEmbedding (g := g)
    rw [hcomp] at this
    exact this.1 hint
  have htrans : ∫ x, f x ∂(dataLaw (k + 1) S)
      = ∫ q, g q ∂((coordLaw S).prod (Measure.pi fun _ : Fin k => coordLaw S)) := by
    rw [← e.integral_comp' g]
    exact congrArg (fun F => ∫ x, F x ∂(dataLaw (k + 1) S)) hcomp.symm
  rw [htrans, integral_prod_symm g hgint]
  have inner : ∀ y : Fin k → ℝ, B ≤ ∫ t, g (t, y) ∂(coordLaw S) := by
    intro y
    set z := ∑ j, G i (i.succAbove j) * y j + p.2 i
    have hgt : ∀ t, g (t, y) = (t - max (a * t + z) 0) ^ 2 := by
      intro t
      simp only [hg, hf, network, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_apply_same, Pi.add_apply, Matrix.mulVec,
        dotProduct]
      rw [Fin.sum_univ_succAbove _ i]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ← hG]
      congr 2
      simp only [z, a]; ring_nf
    simp_rw [hgt]
    exact hB z
  calc B = ∫ _y, B ∂(Measure.pi fun _ : Fin k => coordLaw S) := by simp
    _ ≤ _ := integral_mono (integrable_const _) hgint.integral_prod_right inner

/-! ## A steep slice has error at least `1/12` -/

public theorem slice_ge {a z : ℝ} (ha : 16 ≤ a) :
    1 / 12 ≤ ∫ t, (t - max (a * t + z) 0) ^ 2 ∂(coordLaw 0) := by
  rw [coordLaw_zero]
  set f : ℝ → ℝ := fun t => (t - max (a * t + z) 0) ^ 2 with hf
  have hfc : Continuous f := by simp only [hf]; fun_prop
  have hint : IntegrableOn f (Set.Icc (0 : ℝ) 1) := hfc.integrableOn_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] f :=
    Filter.Eventually.of_forall fun t => sq_nonneg _
  rcases le_or_gt z (-(3 / 4) * a) with hz | hz
  · calc (1 : ℝ) / 12 ≤ ∫ t in Set.Icc (0 : ℝ) (3 / 4), t ^ 2 := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
            integral_pow]
          norm_num
      _ = ∫ t in Set.Icc (0 : ℝ) (3 / 4), f t := by
          refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
          have h : a * t + z ≤ 0 := by nlinarith [ht.2]
          simp only [hf, max_eq_right h, sub_zero]
      _ ≤ ∫ t in Set.Icc (0 : ℝ) 1, f t :=
          setIntegral_mono_set hint hnn
            (Set.Icc_subset_Icc le_rfl (by norm_num)).eventuallyLE
  · calc (1 : ℝ) / 12 ≤ ∫ _t in Set.Icc (7 / 8 : ℝ) 1, (1 : ℝ) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc]
          norm_num
      _ ≤ ∫ t in Set.Icc (7 / 8 : ℝ) 1, f t := by
          refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
            (hint.mono_set (Set.Icc_subset_Icc (by norm_num) le_rfl)) measurableSet_Icc
            fun t ht => ?_
          have h2 : 2 ≤ a * t + z := by nlinarith [ht.1]
          simp only [hf, max_eq_left (by linarith : (0 : ℝ) ≤ a * t + z)]
          nlinarith [ht.2]
      _ ≤ ∫ t in Set.Icc (0 : ℝ) 1, f t :=
          setIntegral_mono_set hint hnn
            (Set.Icc_subset_Icc (by norm_num) le_rfl).eventuallyLE

/-! ## Lower bounds on the loss at `(m, n, S) = (2, 1, 0)` -/

/-- The loss is at least the error of any one output. -/
public theorem output_le_taskLoss (p : Params 1 2) (i : Fin 2) :
    ∫ x, (x i - network p x i) ^ 2 ∂(dataLaw 2 0) ≤ taskLoss 0 p := by
  unfold taskLoss
  rw [integral_finsetSum _ (fun j _ => integrable_dataLaw le_rfl zero_le_one
    (by simp only [network]; fun_prop))]
  exact Finset.single_le_sum (f := fun j => ∫ x, (x j - network p x j) ^ 2 ∂(dataLaw 2 0))
    (fun j _ => integral_nonneg fun x => sq_nonneg _) (Finset.mem_univ i)

/-- A long column: if `(W 0 i)² ≥ 16`, the loss is at least `1/12`. -/
public theorem taskLoss_ge_of_weight (p : Params 1 2) (i : Fin 2) (h : 16 ≤ p.1 0 i ^ 2) :
    1 / 12 ≤ taskLoss 0 p := by
  refine le_trans ?_ (output_le_taskLoss p i)
  exact output_ge_of_slice (k := 1) le_rfl zero_le_one p i fun z => by
    rw [gram12]
    exact slice_ge (by nlinarith [h])

public theorem network12 (p : Params 1 2) (x : Fin 2 → ℝ) (i : Fin 2) :
    network p x i = max (p.1 0 i * p.1 0 0 * x 0 + p.1 0 i * p.1 0 1 * x 1 + p.2 i) 0 := by
  simp only [network, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, gram12]

public theorem le_integral_of_cube {f g : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : Fin 2 → ℝ, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → g x ≤ f x) :
    ∫ x, g x ∂(dataLaw 2 0) ≤ ∫ x, f x ∂(dataLaw 2 0) := by
  refine integral_mono_ae (integrable_dataLaw le_rfl zero_le_one hg)
    (integrable_dataLaw le_rfl zero_le_one hf) ?_
  filter_upwards [dataLaw_ae_cube 2 0] with x hx
  exact h x (Set.mem_univ_pi.1 hx)

/-- A large bias with short columns: the loss is at least `1/12`. -/
public theorem taskLoss_ge_of_bias (p : Params 1 2) (i : Fin 2) (hu : |p.1 0 0| ≤ 4)
    (hw : |p.1 0 1| ≤ 4) (hb : 40 ≤ |p.2 i|) : 1 / 12 ≤ taskLoss 0 p := by
  refine le_trans ?_ (output_le_taskLoss p i)
  have hc : Continuous fun x : Fin 2 → ℝ => (x i - network p x i) ^ 2 := by
    simp only [network]; fun_prop
  have hW : ∀ k : Fin 2, |p.1 0 k| ≤ 4 := by
    intro k; fin_cases k
    · exact hu
    · exact hw
  have hP : ∀ x : Fin 2 → ℝ, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) →
      |p.1 0 i * p.1 0 0 * x 0 + p.1 0 i * p.1 0 1 * x 1| ≤ 32 := by
    intro x hx
    have e : ∀ k : Fin 2, |p.1 0 i * p.1 0 k * x k| ≤ 16 := by
      intro k
      have hxk : |x k| ≤ 1 := abs_le.2 ⟨by linarith [(hx k).1], (hx k).2⟩
      rw [abs_mul, abs_mul]
      calc |p.1 0 i| * |p.1 0 k| * |x k| ≤ 4 * 4 * 1 := by
            gcongr
            · exact hW i
            · exact hW k
        _ = 16 := by norm_num
    calc _ ≤ |p.1 0 i * p.1 0 0 * x 0| + |p.1 0 i * p.1 0 1 * x 1| := abs_add_le _ _
      _ ≤ 16 + 16 := add_le_add (e 0) (e 1)
      _ = 32 := by norm_num
  have : IsProbabilityMeasure (dataLaw 2 0) := by
    have : IsProbabilityMeasure (coordLaw 0) := by
      rw [coordLaw_zero]; exact ⟨by simp⟩
    unfold dataLaw; infer_instance
  rcases le_abs.1 hb with hpos | hneg
  · calc (1 : ℝ) / 12 = ∫ _x, (1 / 12 : ℝ) ∂(dataLaw 2 0) := by simp
      _ ≤ _ := le_integral_of_cube hc continuous_const fun x hx => by
          have h32 := (abs_le.1 (hP x hx)).1
          have hpre : 8 ≤ p.1 0 i * p.1 0 0 * x 0 + p.1 0 i * p.1 0 1 * x 1 + p.2 i := by
            linarith
          rw [network12, max_eq_left (by linarith)]
          have := (hx i).2
          nlinarith
  · calc (1 : ℝ) / 12 ≤ ∫ x, x i ^ 2 ∂(dataLaw 2 0) := by
          rw [integral_dataLaw_eval le_rfl zero_le_one (g := fun t => t ^ 2) (by fun_prop) i,
            integral_coordLaw le_rfl zero_le_one (by fun_prop)]
          simp
          norm_num
      _ ≤ _ := le_integral_of_cube hc (by fun_prop) fun x hx => by
          have h32 := (abs_le.1 (hP x hx)).2
          rw [network12, max_eq_right (by linarith), sub_zero]

/-- Off the box `|u|, |w| ≤ 4`, `|b₀|, |b₁| ≤ 40`, the loss is at least `1/12`. -/
public theorem taskLoss_ge_off_box {p : Params 1 2}
    (hp : ¬ (|p.1 0 0| ≤ 4 ∧ |p.1 0 1| ≤ 4 ∧ |p.2 0| ≤ 40 ∧ |p.2 1| ≤ 40)) :
    1 / 12 ≤ taskLoss 0 p := by
  by_cases hu : |p.1 0 0| ≤ 4
  · by_cases hw : |p.1 0 1| ≤ 4
    · by_cases hb0 : |p.2 0| ≤ 40
      · have hb1 : ¬ |p.2 1| ≤ 40 := fun h => hp ⟨hu, hw, hb0, h⟩
        exact taskLoss_ge_of_bias p 1 hu hw (by linarith [not_le.1 hb1])
      · exact taskLoss_ge_of_bias p 0 hu hw (by linarith [not_le.1 hb0])
    · exact taskLoss_ge_of_weight p 1
        (by nlinarith [sq_abs (p.1 0 1), not_le.1 hw, abs_nonneg (p.1 0 1)])
  · exact taskLoss_ge_of_weight p 0
      (by nlinarith [sq_abs (p.1 0 0), not_le.1 hu, abs_nonneg (p.1 0 0)])

/-! ## Coordinates `(u, w, b₀, b₁)`, continuity and compactness -/

@[expose] public noncomputable def ofVec (q : Fin 4 → ℝ) : Params 1 2 :=
  (Matrix.of ![![q 0, q 1]], ![q 2, q 3])

@[expose] public noncomputable def toVec (p : Params 1 2) : Fin 4 → ℝ :=
  ![p.1 0 0, p.1 0 1, p.2 0, p.2 1]

public theorem ofVec_toVec (p : Params 1 2) : ofVec (toVec p) = p := by
  obtain ⟨W, b⟩ := p
  refine Prod.ext ?_ ?_
  · ext i j
    fin_cases i
    fin_cases j <;> simp [ofVec, toVec]
  · ext j
    fin_cases j <;> simp [ofVec, toVec]

/-- The loss in coordinates. -/
@[expose] public noncomputable def lossVec (q : Fin 4 → ℝ) : ℝ := taskLoss 0 (ofVec q)

public theorem continuous_lossVec : Continuous lossVec := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hG : Continuous (Function.uncurry fun (q : Fin 4 → ℝ) (x : Fin 2 → ℝ) =>
      row0 (q 0) (q 1) (q 2) x + row1 (q 0) (q 1) (q 3) x) := by
    simp only [Function.uncurry_def, row0, row1]
    fun_prop
  have : IsFiniteMeasure (dataLaw 2 0) := by unfold dataLaw; infer_instance
  have h := continuous_parametric_integral_of_continuous (μ := dataLaw 2 0) hG hK
  rw [Measure.restrict_eq_self_of_ae_mem (dataLaw_ae_cube 2 0)] at h
  have he : lossVec = fun q => ∫ x, (row0 (q 0) (q 1) (q 2) x + row1 (q 0) (q 1) (q 3) x)
      ∂(dataLaw 2 0) := by
    funext q
    unfold lossVec
    rw [taskLoss12]
    rfl
  rw [he]
  exact h

@[expose] public def cube4 : Set (Fin 4 → ℝ) := Set.univ.pi fun _ => Set.Icc (-40 : ℝ) 40

public theorem toVec_mem {p : Params 1 2} (h0 : |p.1 0 0| ≤ 40) (h1 : |p.1 0 1| ≤ 40)
    (h2 : |p.2 0| ≤ 40) (h3 : |p.2 1| ≤ 40) : toVec p ∈ cube4 := by
  refine Set.mem_univ_pi.2 fun k => ?_
  fin_cases k
  · simpa [toVec] using abs_le.1 h0
  · simpa [toVec] using abs_le.1 h1
  · simpa [toVec] using abs_le.1 h2
  · simpa [toVec] using abs_le.1 h3

/-! ## Attainment, and two orbits -/

/-- Issue #37, §2.3: at `(m, n, S) = (2, 1, 0)` the unregularised loss attains
its minimum. -/
public theorem argmin_nonempty_unregularised : (argminSet (n := 1) (m := 2) 0 0).Nonempty := by
  have hC : IsCompact cube4 := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨q, -, hq⟩ := hC.exists_isMinOn ⟨0, Set.mem_univ_pi.2 fun _ => by norm_num⟩
    continuous_lossVec.continuousOn
  have hobj : ∀ r : Params 1 2, objective 0 0 r = taskLoss 0 r := fun r => by
    simp [objective]
  have hmin : ∀ r ∈ cube4, taskLoss 0 (ofVec q) ≤ lossVec r := fun r hr =>
    isMinOn_iff.1 hq r hr
  refine ⟨ofVec q, fun p => ?_⟩
  rw [hobj, hobj]
  by_cases hp : |p.1 0 0| ≤ 4 ∧ |p.1 0 1| ≤ 4 ∧ |p.2 0| ≤ 40 ∧ |p.2 1| ≤ 40
  · obtain ⟨h0, h1, h2, h3⟩ := hp
    have := hmin (toVec p) (toVec_mem (by linarith) (by linarith) h2 h3)
    rwa [lossVec, ofVec_toVec] at this
  · have hoff := taskLoss_ge_off_box hp
    have ht := hmin (toVec testP) (toVec_mem (by norm_num [testP]) (by norm_num [testP])
      (by norm_num [testP, abs_le]) (by norm_num [testP, abs_le]))
    rw [lossVec, ofVec_toVec] at ht
    linarith [taskLoss_testP_lt]

/-- Issue #37, Section 2, exactly as the intake row `issue37_unregularisedTwoOrbits` states it:
the unregularised loss at `(2, 1, 0)` has two minimisers in different orbits. -/
public theorem issue37UnregularisedTwoOrbits : issue37_unregularisedTwoOrbits := by
  obtain ⟨p, hp⟩ := argmin_nonempty_unregularised
  have hobj : ∀ q : Params 1 2, objective 0 0 q = taskLoss 0 q := fun q => by
    simp [objective]
  have hsig : sigmaMap p ∈ argminSet (n := 1) (m := 2) 0 0 := by
    intro q
    rw [hobj, taskLoss_sigmaMap, ← hobj]
    exact hp q
  refine ⟨p, hp, sigmaMap p, hsig, ?_⟩
  rintro ⟨Q, σ, hq⟩
  have hc : cross (sigmaMap p) = cross p := by rw [hq, cross_act]
  rw [cross_sigmaMap] at hc
  have hc0 : p.1 0 0 * p.1 0 1 = 0 := by unfold cross at hc; linarith
  have hlow := issue37LowerBound 1 2 0 le_rfl (by norm_num) le_rfl (by norm_num) p
  rw [interference12, hc0] at hlow
  have htest := hp testP
  rw [hobj, hobj] at htest
  have hlt := taskLoss_testP_lt
  norm_num [coordVar] at hlow
  linarith

end AISafetyAtlas.Examples.Conjectures.MAIS.O47TwoOrbits
