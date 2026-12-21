/-
Copyright (c) 2026 Robert Nicely. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Nicely
-/
/-
Enrichment, stratification, and detection-rate verification.

The other modules verify the arithmetic SUBSTRATE of the analysis -- dose,
decoding, jackknife, LOD differences, factor decomposition, subtraction.
This module covers the three statistics the paper's CLAIMS are stated in,
which were previously outside the formalized boundary:

- the coverage-fraction enrichment ratio (the "~1.4x" of Section 3.7);
- the length-decile stratified mean ratio (the refinement that decides
  whether an enrichment is real or a length artifact);
- sensitivity and precision (the Section 3.2 validation gate), and the
  inference drawn from them -- that with no missed truth segments, the
  entire precision shortfall is additive extra calls.

Scope, stated as plainly as the other modules state theirs: these are the
bookkeeping identities and invariants of the statistics. Nothing here
proves that any particular measured value is correct, that the gene sets
were assembled correctly, or that the empirical thresholds (|loading|
>= 0.5, decile boundaries, LOD 4.0) are the right ones. Those are
empirical and are covered, if at all, by the validation in Section 3.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Lax678434Proofs

/-! ### Means -/

/-- Mean of a list (0 on the empty list, by Lean's `x / 0 = 0`). -/
noncomputable def meanOf (l : List ℝ) : ℝ := l.sum / l.length

/-- Scaling every element scales the sum. -/
theorem sum_map_scale (c : ℝ) : ∀ l : List ℝ,
    (l.map (fun x => c * x)).sum = c * l.sum
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, sum_map_scale c xs]
    ring

/-- Scaling every element scales the mean. -/
theorem meanOf_scale (c : ℝ) (l : List ℝ) :
    meanOf (l.map (fun x => c * x)) = c * meanOf l := by
  unfold meanOf
  rw [sum_map_scale, List.length_map]
  ring

/-- A mean of nonnegative values is nonnegative. -/
theorem meanOf_nonneg {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ meanOf l := by
  unfold meanOf
  apply div_nonneg _ (by positivity)
  exact List.sum_nonneg h

/-! ### Coverage-fraction enrichment -/

/-- Per-gene coverage fraction: archaic base pairs over gene length. -/
noncomputable def coverageFrac (covered len : ℝ) : ℝ := covered / len

/-- A coverage fraction of a gene no more than fully covered is at most 1. -/
theorem coverageFrac_le_one {covered len : ℝ} (hlen : 0 < len)
    (h : covered ≤ len) : coverageFrac covered len ≤ 1 := by
  unfold coverageFrac
  rw [div_le_one hlen]
  exact h

/-- The enrichment ratio: mean coverage fraction of the marked gene set
divided by the mean over the rest. This is the "~1.4x" statistic. -/
noncomputable def enrichRatio (strong rest : List ℝ) : ℝ :=
  meanOf strong / meanOf rest

/-- An enrichment ratio of nonnegative coverage fractions is nonnegative. -/
theorem enrichRatio_nonneg {strong rest : List ℝ}
    (hs : ∀ x ∈ strong, 0 ≤ x) (hr : ∀ x ∈ rest, 0 ≤ x) :
    0 ≤ enrichRatio strong rest :=
  div_nonneg (meanOf_nonneg hs) (meanOf_nonneg hr)

/-- Equal group means give a ratio of exactly 1: no enrichment. -/
theorem enrichRatio_eq_one {strong rest : List ℝ}
    (hne : meanOf rest ≠ 0) (h : meanOf strong = meanOf rest) :
    enrichRatio strong rest = 1 := by
  unfold enrichRatio
  rw [h, div_self hne]

/-- SCALE INVARIANCE, the property that makes the ratio meaningful: a
common rescaling of both groups -- a change of unit, or a uniform change
in calling depth -- leaves the enrichment unchanged. An enrichment that
moved under rescaling would be reporting the unit, not the biology. -/
theorem enrichRatio_scale {strong rest : List ℝ} (c : ℝ) (hc : c ≠ 0) :
    enrichRatio (strong.map (fun x => c * x)) (rest.map (fun x => c * x)) =
      enrichRatio strong rest := by
  unfold enrichRatio
  rw [meanOf_scale, meanOf_scale, mul_div_mul_left _ _ hc]

/-! ### Length-decile stratification -/

/-- The stratified statistic: the mean of the per-stratum ratios. Used to
ask whether an enrichment survives once gene length is held fixed. -/
noncomputable def stratMeanRatio (ratios : List ℝ) : ℝ := meanOf ratios

/-- If every stratum ratio is 1, the stratified mean is 1. This is the
shape of the paper's negative result for hit rate: once length is held
fixed, the gap closes. -/
theorem sum_eq_length_of_all_one : ∀ l : List ℝ,
    (∀ r ∈ l, r = 1) → l.sum = (l.length : ℝ)
  | [], _ => by simp
  | a :: as, h => by
    have ha : a = 1 := h a (List.mem_cons_self ..)
    have has : ∀ r ∈ as, r = 1 := fun r hr => h r (List.mem_cons_of_mem a hr)
    rw [List.sum_cons, List.length_cons, sum_eq_length_of_all_one as has, ha]
    push_cast; ring

theorem stratMeanRatio_eq_one {ratios : List ℝ} (hne : ratios ≠ [])
    (h : ∀ r ∈ ratios, r = 1) : stratMeanRatio ratios = 1 := by
  unfold stratMeanRatio meanOf
  have hlen : (ratios.length : ℝ) ≠ 0 := by
    simp [List.length_eq_zero_iff, hne]
  rw [sum_eq_length_of_all_one ratios h, div_self hlen]

/-- STRATIFICATION IS NOT A FORMALITY: the stratified mean of ratios and
the pooled ratio can disagree, and the pooled figure can fall outside the
range of every stratum it is built from. Concretely, strata with ratios
1/2 and 3/4 -- stratified mean 5/8 -- pool to 3/7, which is below BOTH.
Reporting the pooled number alone can therefore misstate the
within-stratum picture in the direction of a result that holds in no
stratum, which is exactly why the length-decile refinement in Section 3.7
is required and not optional. -/
theorem pooled_ne_stratified :
    enrichRatio [(1:ℝ), 1, 1, 3] [(2:ℝ), 4, 4, 4] ≠
      stratMeanRatio [enrichRatio [(1:ℝ), 1, 1] [(2:ℝ)],
                      enrichRatio [(3:ℝ)] [(4:ℝ), 4, 4]] := by
  unfold enrichRatio stratMeanRatio meanOf
  norm_num

/-! ### Detection rates -/

/-- Base-pair sensitivity: recovered truth over all truth. -/
noncomputable def sensitivity (tp fn : ℝ) : ℝ := tp / (tp + fn)

/-- Base-pair precision: recovered truth over everything called. -/
noncomputable def precision (tp fp : ℝ) : ℝ := tp / (tp + fp)

/-- Sensitivity lies in [0, 1]. -/
theorem sensitivity_nonneg {tp fn : ℝ} (htp : 0 ≤ tp) (hfn : 0 ≤ fn) :
    0 ≤ sensitivity tp fn :=
  div_nonneg htp (by linarith)

theorem sensitivity_le_one {tp fn : ℝ} (_htp : 0 ≤ tp) (hfn : 0 ≤ fn)
    (hpos : 0 < tp + fn) : sensitivity tp fn ≤ 1 := by
  unfold sensitivity
  rw [div_le_one hpos]
  linarith

/-- Precision lies in [0, 1]. -/
theorem precision_nonneg {tp fp : ℝ} (htp : 0 ≤ tp) (hfp : 0 ≤ fp) :
    0 ≤ precision tp fp :=
  div_nonneg htp (by linarith)

theorem precision_le_one {tp fp : ℝ} (_htp : 0 ≤ tp) (hfp : 0 ≤ fp)
    (hpos : 0 < tp + fp) : precision tp fp ≤ 1 := by
  unfold precision
  rw [div_le_one hpos]
  linarith

/-- Perfect sensitivity means nothing was missed. -/
theorem sensitivity_eq_one_iff {tp fn : ℝ} (htp : 0 < tp) (hfn : 0 ≤ fn) :
    sensitivity tp fn = 1 ↔ fn = 0 := by
  unfold sensitivity
  have hpos : 0 < tp + fn := by linarith
  rw [div_eq_one_iff_eq (ne_of_gt hpos)]
  constructor
  · intro h; linarith
  · intro h; rw [h]; ring

/-- THE SECTION 3.2 INFERENCE, stated as an identity: whatever precision
falls short of 1 is exactly the called-but-not-truth share. Combined with
`sensitivity_eq_one_iff`, a run with no false negatives has a precision
shortfall that is entirely ADDITIVE -- extra calls layered on top of
complete recovery, not truth that was missed. That is the step from
"sensitivity 0.998-0.999, precision ~0.5" to "the discrepancy is an
additive background layer, not missed detection". -/
theorem precision_shortfall_is_additive {tp fp : ℝ} (htp : 0 < tp)
    (hfp : 0 ≤ fp) : 1 - precision tp fp = fp / (tp + fp) := by
  unfold precision
  have hpos : (0:ℝ) < tp + fp := by linarith
  field_simp
  ring

end Lax678434Proofs
