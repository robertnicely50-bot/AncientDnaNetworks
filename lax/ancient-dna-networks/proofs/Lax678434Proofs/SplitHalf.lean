/-
Copyright (c) 2026 Robert Nicely. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Nicely
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# The split-half admission gate

The South American matrices admit a population only if its split-half
reproducibility is high enough. The population's own individuals are split in
two at random, each half aggregated to per-gene frequencies independently, and
the two halves rank-correlated across genes. That correlation `r` is a
HALF-LENGTH reliability: it measures the agreement of two half-sized samples,
not of the full one. The Spearman-Brown prophecy converts it to the reliability
of the whole, `2r / (1 + r)`, and the bar `bar_reliability = 0.8` is applied to
THAT, not to `r`.

`spearmanBrown_ge_four_fifths_iff` is the content of the gate: a reliability bar
of 4/5 is exactly a raw split-half bar of 2/3. The implementation stores the bar
as 0.8 and recomputes the prophecy per population, so the 2/3 figure is a
consequence rather than a constant in the code; this file is what licenses
quoting it.

`gate_decides_measured` and `gate_not_knife_edge` pin the gate to the data as
measured. The highest rejected population sits at r = 0.6431 and the lowest
admitted at r = 0.6796, so 2/3 falls in a gap no population occupies and the
21-of-28 split does not turn on floating-point behaviour at the boundary.

`spearmanBrown_ge_self` is the sanity property that makes the prophecy the right
direction of correction: lengthening a test cannot lower its reliability, so
applying the bar to `r` directly would have been strictly harsher than intended.
-/

namespace Lax678434Proofs

/-- Spearman-Brown prophecy for a test doubled in length: the reliability of the
whole from the correlation between two half-length halves. -/
noncomputable def spearmanBrown (r : ℝ) : ℝ := 2 * r / (1 + r)

theorem spearmanBrown_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ spearmanBrown r := by
  unfold spearmanBrown
  apply div_nonneg <;> linarith

/-- The prophecy is monotone, so the gate is a genuine threshold on `r`. -/
theorem spearmanBrown_mono {r s : ℝ} (hr : -1 < r) (hrs : r ≤ s) :
    spearmanBrown r ≤ spearmanBrown s := by
  have h1 : (0:ℝ) < 1 + r := by linarith
  have h2 : (0:ℝ) < 1 + s := by linarith
  unfold spearmanBrown
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- A reliability of 1 is only reached by two halves in perfect agreement. -/
theorem spearmanBrown_le_one {r : ℝ} (hr : -1 < r) (h1 : r ≤ 1) :
    spearmanBrown r ≤ 1 := by
  have h : (0:ℝ) < 1 + r := by linarith
  unfold spearmanBrown
  rw [div_le_one h]
  linarith

/-- Lengthening the test cannot lower reliability: `r ≤ spearmanBrown r` on
`[0,1]`. Applying the 0.8 bar to the raw split-half `r` would therefore have
been strictly harsher than applying it to the prophecy. -/
theorem spearmanBrown_ge_self {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    r ≤ spearmanBrown r := by
  have h : (0:ℝ) < 1 + r := by linarith
  unfold spearmanBrown
  rw [le_div_iff₀ h]
  nlinarith

/-- **The gate.** A whole-test reliability bar of 4/5 is exactly a raw
split-half bar of 2/3. -/
theorem spearmanBrown_ge_four_fifths_iff {r : ℝ} (hr : -1 < r) :
    4 / 5 ≤ spearmanBrown r ↔ 2 / 3 ≤ r := by
  have h : (0:ℝ) < 1 + r := by linarith
  unfold spearmanBrown
  rw [le_div_iff₀ h]
  constructor <;> intro h2 <;> linarith

/-- The boundary value, exactly. -/
theorem spearmanBrown_two_thirds : spearmanBrown (2 / 3) = 4 / 5 := by
  unfold spearmanBrown; norm_num

/-- The gate as it actually decided: the highest rejected population (r =
0.6431) falls below the bar and the lowest admitted (r = 0.6796) clears it. -/
theorem gate_decides_measured :
    spearmanBrown 0.6431 < 4 / 5 ∧ 4 / 5 < spearmanBrown 0.6796 := by
  unfold spearmanBrown; norm_num

/-- No population sits in the decision gap, so the 21-of-28 admission does not
turn on behaviour at the boundary. -/
theorem gate_not_knife_edge :
    (0.6431 : ℝ) < 2 / 3 ∧ (2 : ℝ) / 3 < 0.6796 := by norm_num

end Lax678434Proofs
