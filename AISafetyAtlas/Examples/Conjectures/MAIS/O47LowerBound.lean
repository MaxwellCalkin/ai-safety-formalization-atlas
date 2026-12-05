module

public import AISafetyAtlas.Examples.Conjectures.MAIS.O47Lift
public import AISafetyAtlas.Examples.Conjectures.MAIS.O47Matrix
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# MAIS-O47: issue #37's lower bound, intake row IN-003

Issue #37, Section 1, first display: for every `m > n ≥ 1` and `S ∈ [0,1)`,
`L(W,b) + v R(W) ≥ (m − n) v`. This file proves the intake statement
`issue37_lowerBound` as deposited, unchanged.

It is the sum of two facts proved beside this file:
`taskLoss_lower_bound` (`L ≥ v ∑ᵢ (1 − aᵢ)₊²`) and
`le_posPart_sq_add_interference` (`∑ᵢ (1 − aᵢ)₊² + R ≥ m − n`), with `v ≥ 0`.
The proof does not use `n ≥ 1`.

Fourth of the proofs for the intake rows to be moved into the atlas's layout.
Written by an AI agent (Claude); no person has reviewed it.
-/

open AISafetyAtlas.Conjectures.Intake.MaisO47
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Lift
open AISafetyAtlas.Examples.Conjectures.MAIS.O47Matrix

namespace AISafetyAtlas.Examples.Conjectures.MAIS.O47LowerBound

/-- The variance `v = (1 − S)(1 + 3S)/12` is nonnegative for `0 ≤ S ≤ 1`. -/
public theorem coordVar_nonneg {S : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) : 0 ≤ coordVar S := by
  unfold coordVar
  have : 0 ≤ 1 - S := by linarith
  have : 0 ≤ 1 + 3 * S := by linarith
  positivity

/-- Intake row IN-003: `L(W,b) + v R(W) ≥ (m − n) v`. -/
public theorem issue37LowerBound : issue37_lowerBound := by
  intro n m S _ _ h0 h1 p
  have hv := coordVar_nonneg h0 h1.le
  have hL := taskLoss_lower_bound h0 h1.le p
  have hM := le_posPart_sq_add_interference p.1
  unfold interference
  nlinarith [mul_le_mul_of_nonneg_right hM hv]

end AISafetyAtlas.Examples.Conjectures.MAIS.O47LowerBound
