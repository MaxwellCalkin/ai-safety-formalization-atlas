module

public import AISafetyAtlas.Examples.Conjectures.MAIS.O47Attain
public import AISafetyAtlas.Examples.Conjectures.MAIS.O47Invariance
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# MAIS-O47: issue #37's minimisers are one orbit (row IN-004)

`O47Attain` proved that for `λ ≥ v` the representative `storeRep` is a
minimiser and that every minimiser has objective `(m − n) v`. `O47Invariance`
proved that the orbit of a minimiser lies in the argmin. This file proves the
other inclusion for `λ > v` and `0 ≤ S < 1`: every minimiser is in the orbit of
`storeRep`. With the two earlier files that is `issue37_strongRegularisation`,
row IN-004, exactly as the intake module states it.

The route is shorter than the issue's equality cases and uses none of the
matrix step:

* `interference_eq_zero_of_mem_argmin`: at a minimiser, `L + λR = (m − n) v`
  and `L + vR ≥ (m − n) v`, so `(λ − v) R ≤ 0` and `R = 0`: the columns are
  pairwise orthogonal.
* `taskLoss_of_diag`: with orthogonal columns `WᵀW` is diagonal, output `i`
  reads only input `i`, and the task loss is a sum of one-coordinate losses
  `rowLoss S aᵢ bᵢ`, with `aᵢ = ‖Wᵢ‖²`.
* `card_nonzero_le`: nonzero orthogonal columns are linearly independent in
  `ℝⁿ`, so at most `n` columns are nonzero.
* `rowLoss_zero`: a zero column's loss is `v + (μ − bᵢ₊)²`, at least `v`, with
  equality only at `bᵢ = μ = (1 − S)/2` (`rowLoss_zero_eq`).
* `rowLoss_eq_zero`: a loss of `0` forces `aᵢ = 1` and `bᵢ = 0`, because the
  coordinate law puts mass `1 − S > 0` on the uniform law on `[0,1]`.
* Counting: the losses add up to `(m − n) v`, at least `m − n` columns are
  zero and each costs at least `v`, so exactly `n` columns are nonzero, each
  of them a unit vector with bias `0`, and each zero column has bias `μ`.
* `argminSet_subset_orbit`: a permutation puts the `n` unit columns first, and
  the matrix with those columns is orthogonal; together they carry `storeRep`
  to the minimiser.

The issue's hypothesis `n ≥ 1` is not used.

Seventh of the proofs for the intake rows to be moved into the atlas's layout.
Written by an AI agent (Claude); no person has reviewed it.
-/

open MeasureTheory Matrix
open AISafetyAtlas.Conjectures.Intake.MaisO47
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Checks
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Lift
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Attain
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Invariance

namespace AISafetyAtlas.Examples.Conjectures.MAIS.O47Orbit

/-! ## One coordinate -/

/-- The task loss of one output that reads only its own input, with weight `a`
and bias `b`: `𝔼 (X − (a X + b)₊)²`. -/
@[expose] public noncomputable def rowLoss (S a b : ℝ) : ℝ :=
  ∫ t, (t - max (a * t + b) 0) ^ 2 ∂(coordLaw S)

public theorem rowLoss_nonneg (S a b : ℝ) : 0 ≤ rowLoss S a b :=
  integral_nonneg fun _ => sq_nonneg _

public theorem coordVar_pos {S : ℝ} (h0 : 0 ≤ S) (h1 : S < 1) : 0 < coordVar S := by
  unfold coordVar
  exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)

/-- A zero column: the loss is the variance plus the squared distance of the
output `b₊` from the mean. -/
public theorem rowLoss_zero {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) (b : ℝ) :
    rowLoss S 0 b = coordVar S + ((1 - S) / 2 - max b 0) ^ 2 := by
  unfold rowLoss
  simp only [zero_mul, zero_add]
  rw [integral_coordLaw h0 h1 (f := fun t => (t - max b 0) ^ 2) (by fun_prop),
    intervalIntegral.integral_comp_sub_right (fun x => x ^ 2), integral_pow, coordVar]
  ring

public theorem rowLoss_zero_eq {S : ℝ} (h0 : 0 ≤ S) (h1 : S < 1) {b : ℝ}
    (h : rowLoss S 0 b = coordVar S) : b = (1 - S) / 2 := by
  rw [rowLoss_zero h0 h1.le] at h
  have hsq : ((1 - S) / 2 - max b 0) ^ 2 = 0 := by linarith
  have h' : (1 - S) / 2 - max b 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp hsq
  rcases max_cases b 0 with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at h' <;> linarith

/-- A loss of `0` forces the identity on `[0,1]`: weight `1` and bias `0`. -/
public theorem rowLoss_eq_zero {S : ℝ} (h0 : 0 ≤ S) (h1 : S < 1) {a b : ℝ}
    (h : rowLoss S a b = 0) : a = 1 ∧ b = 0 := by
  set f : ℝ → ℝ := fun t => (t - max (a * t + b) 0) ^ 2 with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hI := integral_coordLaw h0 h1.le hfc
  have hrow : ∫ t, f t ∂(coordLaw S) = 0 := h
  have hf0 : 0 ≤ f 0 := sq_nonneg _
  have hint0 : 0 ≤ ∫ x in (0 : ℝ)..1, f x :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hS : 0 < 1 - S := by linarith
  have hprod : (1 - S) * ∫ x in (0 : ℝ)..1, f x = 0 := by
    linarith [mul_nonneg h0 hf0, mul_nonneg hS.le hint0]
  have hint : ∫ x in (0 : ℝ)..1, f x = 0 := (mul_eq_zero.mp hprod).resolve_left hS.ne'
  have hae : f =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
      (Filter.Eventually.of_forall fun x => (sq_nonneg _ : (0 : ℝ) ≤ f x))
      (hfc.intervalIntegrable 0 1)).mp hint
  have hEq : Set.EqOn f 0 (Set.Ioc (0 : ℝ) 1) :=
    Measure.eqOn_Ioc_of_ae_eq volume hae hfc.continuousOn continuousOn_const
  have key : ∀ t ∈ Set.Ioc (0 : ℝ) 1, a * t + b = t := by
    intro t ht
    have h2 : (t - max (a * t + b) 0) ^ 2 = 0 := hEq ht
    have h' : t - max (a * t + b) 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp h2
    rcases max_cases (a * t + b) 0 with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at h'
    · linarith
    · linarith [ht.1]
  have k1 := key (1 / 2) ⟨by norm_num, by norm_num⟩
  have k2 := key 1 ⟨by norm_num, le_rfl⟩
  constructor <;> linarith

/-! ## Orthogonal columns -/

public theorem gram_eq_sum {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (i j : Fin m) :
    (Wᵀ * W) i j = ∑ r, W r i * W r j := by
  simp [Matrix.mul_apply]

/-- `R(W) = 0` makes distinct columns orthogonal. -/
public theorem gram_eq_zero_of_interference_eq_zero {n m : ℕ} {W : Matrix (Fin n) (Fin m) ℝ}
    (h : interference W = 0) {i j : Fin m} (hij : i ≠ j) : (Wᵀ * W) i j = 0 := by
  rw [interference_eq_gram] at h
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ ∑ j, (if i = j then (0 : ℝ) else ((Wᵀ * W) i j) ^ 2) :=
    fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h i (Finset.mem_univ _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => by split_ifs <;> positivity)).mp hi j (Finset.mem_univ _)
  rw [if_neg hij] at hj
  exact (pow_eq_zero_iff two_ne_zero).mp hj

/-- With a diagonal Gram matrix the task loss is a sum of one-coordinate
losses. -/
public theorem taskLoss_of_diag {n m : ℕ} {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) (p : Params n m)
    (hd : ∀ i j, i ≠ j → (p.1ᵀ * p.1) i j = 0) :
    taskLoss S p = ∑ i, rowLoss S ((p.1ᵀ * p.1) i i) (p.2 i) := by
  have hpt : ∀ x : Fin m → ℝ, ∑ i, (x i - network p x i) ^ 2
      = ∑ i, (x i - max ((p.1ᵀ * p.1) i i * x i + p.2 i) 0) ^ 2 := by
    intro x
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmv : ((p.1ᵀ * p.1) *ᵥ x) i = (p.1ᵀ * p.1) i i * x i := by
      simp only [mulVec, dotProduct]
      exact Finset.sum_eq_single i (fun j _ hji => by rw [hd i j (Ne.symm hji), zero_mul])
        (fun h => absurd (Finset.mem_univ i) h)
    simp only [network, Pi.add_apply, hmv]
  unfold taskLoss
  simp_rw [hpt]
  rw [integral_finsetSum _ (fun i _ => integrable_dataLaw h0 h1 (by fun_prop))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_dataLaw_eval h0 h1
    (g := fun t => (t - max ((p.1ᵀ * p.1) i i * t + p.2 i) 0) ^ 2) (by fun_prop) i

/-- Pairwise orthogonal columns: at most `n` of them are nonzero. -/
public theorem card_nonzero_le {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (hd : ∀ i j, i ≠ j → (Wᵀ * W) i j = 0) :
    (Finset.univ.filter fun i => (Wᵀ * W) i i ≠ 0).card ≤ n := by
  set N := Finset.univ.filter fun i => (Wᵀ * W) i i ≠ 0 with hN
  let v : N → (Fin n → ℝ) := fun i r => W r i
  have hdot : ∀ i j : N, v i ⬝ᵥ v j = (Wᵀ * W) i j := by
    intro i j
    rw [gram_eq_sum]
    rfl
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun w => w ⬝ᵥ v i) hg
    simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at h
    rw [Finset.sum_eq_single i] at h
    · have hii : v i ⬝ᵥ v i ≠ 0 := by
        rw [hdot]
        exact (Finset.mem_filter.mp i.2).2
      exact (mul_eq_zero.mp h).resolve_right hii
    · intro j _ hji
      rw [hdot, hd _ _ (fun h => hji (Subtype.ext h)), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have := hli.fintype_card_le_finrank
  simpa [Module.finrank_fin_fun] using this

/-! ## A permutation that puts chosen coordinates first -/

public theorem exists_perm_lt_iff_mem {n m : ℕ} (hnm : n ≤ m) (N : Finset (Fin m))
    (hN : N.card = n) : ∃ τ : Equiv.Perm (Fin m), ∀ k : Fin m, ((k : ℕ) < n ↔ τ k ∈ N) := by
  let e : {k : Fin m // (k : ℕ) < n} ≃ Fin n :=
    { toFun := fun k => ⟨k.1, k.2⟩
      invFun := fun j => ⟨⟨j, lt_of_lt_of_le j.2 hnm⟩, j.2⟩
      left_inv := fun k => Subtype.ext (Fin.ext rfl)
      right_inv := fun j => Fin.ext rfl }
  have hc : Fintype.card {k : Fin m // (k : ℕ) < n} = Fintype.card {i : Fin m // i ∈ N} := by
    rw [Fintype.card_congr e, Fintype.card_fin, Fintype.card_coe, hN]
  have hc' : Fintype.card {k : Fin m // ¬ (k : ℕ) < n}
      = Fintype.card {i : Fin m // ¬ i ∈ N} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc]
  let e₁ := Fintype.equivOfCardEq hc
  let e₂ := Fintype.equivOfCardEq hc'
  refine ⟨Equiv.subtypeCongr e₁ e₂, fun k => ?_⟩
  by_cases hk : (k : ℕ) < n
  · have h : Equiv.subtypeCongr e₁ e₂ k = e₁ ⟨k, hk⟩ := by simp [Equiv.subtypeCongr, hk]
    rw [h]
    exact ⟨fun _ => (e₁ ⟨k, hk⟩).2, fun _ => hk⟩
  · have h : Equiv.subtypeCongr e₁ e₂ k = e₂ ⟨k, hk⟩ := by simp [Equiv.subtypeCongr, hk]
    rw [h]
    exact ⟨fun h' => absurd h' hk, fun h' => absurd h' (e₂ ⟨k, hk⟩).2⟩

/-! ## Every minimiser is in the representative's orbit -/

/-- At a minimiser with `λ > v` the penalty is `0`. -/
public theorem interference_eq_zero_of_mem_argmin {n m : ℕ} {S lam : ℝ} (h0 : 0 ≤ S) (h1 : S < 1)
    (hnm : n ≤ m) (hlam : coordVar S < lam) {p : Params n m}
    (hp : p ∈ argminSet (n := n) (m := m) S lam) :
    interference p.1 = 0 ∧ taskLoss S p = ((m : ℝ) - n) * coordVar S := by
  have hval : objective S lam p = ((m : ℝ) - n) * coordVar S := by
    refine le_antisymm ?_ (objective_lower_bound h0 h1.le hlam.le p)
    have := hp (storeRep n m S)
    rwa [objective_storeRep h0 h1.le hnm] at this
  have hlow := objective_lower_bound h0 h1.le (le_refl (coordVar S)) p
  have hR0 := interference_nonneg p.1
  unfold objective at hval hlow
  have hR : interference p.1 = 0 := by
    by_contra hne
    have hpos : 0 < interference p.1 := lt_of_le_of_ne hR0 (Ne.symm hne)
    nlinarith [mul_pos (sub_pos.mpr hlam) hpos]
  refine ⟨hR, ?_⟩
  rw [hR, mul_zero, add_zero] at hval
  exact hval

/-- The converse inclusion: for `0 ≤ S < 1`, `n ≤ m` and `λ > v`, every
minimiser lies in the orbit of `storeRep`. -/
public theorem argminSet_subset_orbit {n m : ℕ} {S lam : ℝ} (h0 : 0 ≤ S) (h1 : S < 1)
    (hnm : n ≤ m) (hlam : coordVar S < lam) :
    argminSet (n := n) (m := m) S lam ⊆ {q | InOrbit (storeRep n m S) q} := by
  intro p hp
  have hv := coordVar_pos h0 h1
  obtain ⟨hR, hL⟩ := interference_eq_zero_of_mem_argmin h0 h1 hnm hlam hp
  set G := p.1ᵀ * p.1 with hG
  have hd : ∀ i j, i ≠ j → G i j = 0 := fun i j hij =>
    gram_eq_zero_of_interference_eq_zero hR hij
  rw [taskLoss_of_diag h0 h1.le p hd] at hL
  set N := Finset.univ.filter fun i : Fin m => G i i ≠ 0 with hN
  set Z := Finset.univ.filter fun i : Fin m => ¬ G i i ≠ 0 with hZ
  have hcardN : N.card ≤ n := card_nonzero_le p.1 hd
  have hcard : N.card + Z.card = m := by
    rw [hN, hZ, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fin]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => G i i ≠ 0)
    (fun i => rowLoss S (G i i) (p.2 i))
  rw [← hN, ← hZ, hL] at hsplit
  -- On `Z` each loss is at least `v`; on `N` each is at least `0`.
  have hZge : ∀ i ∈ Z, coordVar S ≤ rowLoss S (G i i) (p.2 i) := by
    intro i hi
    have hz : G i i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
    rw [hz, rowLoss_zero h0 h1.le]
    nlinarith [sq_nonneg ((1 - S) / 2 - max (p.2 i) 0)]
  have hsN : 0 ≤ ∑ i ∈ N, rowLoss S (G i i) (p.2 i) :=
    Finset.sum_nonneg fun i _ => rowLoss_nonneg _ _ _
  have hsZ : (Z.card : ℝ) * coordVar S ≤ ∑ i ∈ Z, rowLoss S (G i i) (p.2 i) := by
    have := Finset.card_nsmul_le_sum Z (fun i => rowLoss S (G i i) (p.2 i)) (coordVar S) hZge
    rwa [nsmul_eq_mul] at this
  have hcardR : (N.card : ℝ) + Z.card = m := by exact_mod_cast hcard
  have hcardNR : (N.card : ℝ) ≤ n := by exact_mod_cast hcardN
  have hZm : ((m : ℝ) - n) * coordVar S ≤ (Z.card : ℝ) * coordVar S :=
    mul_le_mul_of_nonneg_right (by linarith) hv.le
  have hsN0 : ∑ i ∈ N, rowLoss S (G i i) (p.2 i) = 0 := by linarith
  have hsZeq : ∑ i ∈ Z, (rowLoss S (G i i) (p.2 i) - coordVar S) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hNn : (N.card : ℝ) = n := by
    have h3 : ((Z.card : ℝ) - ((m : ℝ) - n)) * coordVar S = 0 := by linarith
    have h4 := (mul_eq_zero.mp h3).resolve_right hv.ne'
    linarith
  have hNcard : N.card = n := by exact_mod_cast hNn
  -- What each column must be.
  have hstored : ∀ i ∈ N, G i i = 1 ∧ p.2 i = 0 := fun i hi =>
    rowLoss_eq_zero h0 h1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => rowLoss_nonneg _ _ _).mp hsN0 i hi)
  have hdropped : ∀ i, i ∉ N → (∀ r, p.1 r i = 0) ∧ p.2 i = (1 - S) / 2 := by
    intro i hi
    have hiZ : i ∈ Z := by
      rw [hZ, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun h => hi (by rw [hN, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩)⟩
    have hz : G i i = 0 := not_not.mp (Finset.mem_filter.mp hiZ).2
    refine ⟨?_, ?_⟩
    · have hcol : (fun r => p.1 r i) ⬝ᵥ (fun r => p.1 r i) = 0 := by
        rw [← hz, hG, gram_eq_sum]
        rfl
      intro r
      exact congrFun (dotProduct_self_eq_zero.mp hcol) r
    · have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => sub_nonneg.mpr (hZge j hj))).mp
        hsZeq i hiZ
      have hrow : rowLoss S 0 (p.2 i) = coordVar S := by rw [← hz]; linarith
      exact rowLoss_zero_eq h0 h1 hrow
  -- The permutation and the orthogonal matrix.
  obtain ⟨τ, hτ⟩ := exists_perm_lt_iff_mem hnm N hNcard
  let Qm : Matrix (Fin n) (Fin n) ℝ := fun r j => p.1 r (τ (Fin.castLE hnm j))
  have hcast : ∀ j : Fin n, τ (Fin.castLE hnm j) ∈ N := fun j =>
    (hτ _).mp (by simp)
  have hQ : Qmᵀ * Qm = 1 := by
    ext j j'
    have e1 : (Qmᵀ * Qm) j j' = G (τ (Fin.castLE hnm j)) (τ (Fin.castLE hnm j')) := by
      rw [hG, gram_eq_sum]
      simp [Matrix.mul_apply, Qm]
    rw [e1, Matrix.one_apply]
    by_cases hjj : j = j'
    · subst hjj
      rw [if_pos rfl]
      exact (hstored _ (hcast j)).1
    · rw [if_neg hjj]
      refine hd _ _ fun h => hjj ?_
      have := τ.injective h
      exact Fin.castLE_injective hnm this
  have hQmem : Qm ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr hQ
  refine ⟨⟨Qm, hQmem⟩, τ.symm, ?_⟩
  ext1
  · rw [act_fst]
    ext r k
    simp only [storeRep, Matrix.mul_apply, Matrix.submatrix_apply, id, storeW]
    by_cases hk : ((τ.symm k : Fin m) : ℕ) < n
    · rw [Finset.sum_eq_single (⟨(τ.symm k : ℕ), hk⟩ : Fin n)]
      · simp only [if_true, mul_one, Qm]
        have : Fin.castLE hnm (⟨(τ.symm k : ℕ), hk⟩ : Fin n) = τ.symm k := Fin.ext rfl
        rw [this, Equiv.apply_symm_apply]
      · intro j _ hj
        have : (j : ℕ) ≠ (τ.symm k : ℕ) := fun h => hj (Fin.ext h)
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hkN : k ∉ N := by
        intro h
        apply hk
        rw [hτ, Equiv.apply_symm_apply]
        exact h
      rw [(hdropped k hkN).1 r]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      have : (j : ℕ) ≠ (τ.symm k : ℕ) := fun h => hk (h ▸ j.2)
      simp [this]
  · rw [act_snd]
    funext k
    simp only [storeRep, Function.comp, storeB]
    by_cases hk : ((τ.symm k : Fin m) : ℕ) < n
    · have hkN : k ∈ N := by
        have := (hτ (τ.symm k)).mp hk
        rwa [Equiv.apply_symm_apply] at this
      rw [if_pos hk]
      exact (hstored k hkN).2
    · have hkN : k ∉ N := by
        intro h
        apply hk
        rw [hτ, Equiv.apply_symm_apply]
        exact h
      rw [if_neg hk]
      exact (hdropped k hkN).2

/-! ## The theorem -/

/-- Row IN-004, `issue37_strongRegularisation`, exactly as the intake module
states it: for every `λ > v` the argmin is one orbit, so the objective is
identifiable, and every minimiser has objective `(m − n) v`. -/
public theorem issue37StrongRegularisation : issue37_strongRegularisation := by
  intro n m S lam hn hnm h0 h1 hlam
  refine ⟨⟨storeRep n m S, Set.Subset.antisymm (argminSet_subset_orbit h0 h1 hnm.le hlam)
    (inOrbit_subset_argminSet (storeRep_mem_argmin h0 h1.le hnm.le hlam.le))⟩, ?_⟩
  exact issue37_minimum_value n m S lam hn hnm h0 h1 hlam

end AISafetyAtlas.Examples.Conjectures.MAIS.O47Orbit
