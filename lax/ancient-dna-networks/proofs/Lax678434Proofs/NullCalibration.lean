/-
Copyright (c) 2026 Robert Nicely. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Nicely
-/
import Lax678434Proofs.PermTest

/-!
# Why two resampling nulls can contradict each other, and what survives

A set statistic is reported as `z = (obs - m) / s` with `m` and `s` the mean
and spread of the statistic over a resampling null. Two different nulls for
the same observed set -- one preserving gene composition, one preserving
genomic position -- gave opposite signs on the same data. This file says why
that is possible and which conclusions it cannot touch.

`z_sign_reverses_across_nulls` exhibits the failure: one observed value, two
admissible null calibrations, conclusions of opposite sign. Nothing about the
statistic rules this out, so a single null is never self-validating.

`fpr_uninformative_across_families` is the calibration consequence. A
threshold no member of one null family reaches is exceeded by every member of
another, so measured calibration on one family bounds nothing on a second.

The two positive results are the ones the analysis now relies on.
`z_order_iff_of_shared_null`: when several variables are scored on the SAME
set against the SAME null, their ordering is fixed by the observed values and
no miscalibration can permute it. `z_order_can_reverse_with_separate_nulls`:
when each variable carries its own null, that protection is gone. Together
they are the formal content of "relative comparisons survive, absolute
significance does not".
-/

namespace Lax678434Proofs

/-- A z-score against a resampling null with mean `m` and spread `s`. -/
noncomputable def zOf (obs m s : ℝ) : ℝ := (obs - m) / s

/-- **Two admissible nulls, opposite conclusions.** The same observation is
significantly low against one null and significantly high against another. -/
theorem z_sign_reverses_across_nulls :
    ∃ obs m₁ s₁ m₂ s₂ : ℝ, 0 < s₁ ∧ 0 < s₂ ∧
      zOf obs m₁ s₁ < 0 ∧ 0 < zOf obs m₂ s₂ := by
  refine ⟨1, 2, 1, 0, 1, one_pos, one_pos, ?_, ?_⟩
  · norm_num [zOf]
  · norm_num [zOf]

/-- **Calibration does not transfer.** A threshold that no member of one null
family reaches is exceeded by every member of another, so a measured
false-positive rate on one family bounds nothing on a second. -/
theorem fpr_uninformative_across_families :
    ∃ (a b : Fin 2 → ℝ) (t : ℝ), (∀ i, a i < t) ∧ (∀ i, t ≤ b i) := by
  refine ⟨fun _ => 0, fun _ => 10, 1, ?_, ?_⟩
  · intro i; norm_num
  · intro i; norm_num

/-- **What survives.** Variables scored on one set against one shared null are
ordered by their observed values alone: the null cancels, so miscalibration
cannot permute the ranking. -/
theorem z_order_iff_of_shared_null (a b m s : ℝ) (hs : 0 < s) :
    zOf a m s ≤ zOf b m s ↔ a ≤ b := by
  unfold zOf
  rw [div_le_div_iff_of_pos_right hs]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- The same contrast, strict. -/
theorem z_lt_iff_of_shared_null (a b m s : ℝ) (hs : 0 < s) :
    zOf a m s < zOf b m s ↔ a < b := by
  unfold zOf
  rw [div_lt_div_iff_of_pos_right hs]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- **And what does not.** Give each variable its own null and the ordering can
invert even though the observed values are unchanged: `a < b` yet `a` scores
higher. This is the case where a reported ranking carries no information
beyond the nulls chosen. -/
theorem z_order_can_reverse_with_separate_nulls :
    ∃ a b m₁ s₁ m₂ s₂ : ℝ, 0 < s₁ ∧ 0 < s₂ ∧ a < b ∧
      zOf b m₂ s₂ < zOf a m₁ s₁ := by
  refine ⟨1, 2, 0, 1, 10, 1, one_pos, one_pos, by norm_num, ?_⟩
  norm_num [zOf]

end Lax678434Proofs
