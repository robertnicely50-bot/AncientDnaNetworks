/-
Copyright (c) 2026 Robert Nicely. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Nicely
-/
import Mathlib.Tactic

/-!
# The carriage formula: orientation, stratified pooling, and correction scope

Three pieces of arithmetic carry the archaic-carriage result, and each was
first got wrong in the analysis rather than in theory. This module states what
each one actually requires, so the code path can be checked against a theorem
instead of against a recollection.

As elsewhere in this development the scope is narrow: each theorem says one
arithmetic step is valid. None asserts that a scientific conclusion holds.

## 1. Orientation

Archaic genotypes are stored as a count of REFERENCE copies, `g ∈ {0,1,2}`,
so whether an individual carries the DERIVED allele depends on which of the
panel's two alleles is derived:

    derived is ALT  ↦  carries iff  g ≤ 1
    derived is REF  ↦  carries iff  g ≥ 1

Dropping that branch — assuming derived = ALT everywhere — is the error of
AMENDMENT-01, and it recurred twice more. `carry_orientation_differs` says the
two orientations disagree at *every* genotype except the heterozygote. The
error is therefore not marginal: on a site set where homozygotes dominate it is
wrong almost everywhere, which is why it produced 571 carriers where the
correct count was 261.

`refCount_involutive` is the companion fact for the dosage convention: turning
a REF count into an ALT count is its own inverse, so applying the conversion
twice is the identity and an even number of flips cannot be detected
downstream.

## 2. Stratified pooling

Direction of effect tracks association strength, and the carried stratum is
stronger than its comparator, so the marginal contrast is confounded.
`mh_eq_zero_of_within_eq` says the Mantel-Haenszel pooled difference is exactly
zero whenever the two groups agree within every stratum, for any positive
weights — pure confounding cannot survive it. `simpson_witness` supplies the
other half: an explicit allocation with *no* within-stratum difference whose
marginal difference is strictly positive. Together they are the formal content
of the simulation check in which the unmatched estimate returned z = 13.03 and
the pooled estimate returned 0.78.

## 3. Correction scope

Benjamini-Hochberg over `m` tests scales the smallest p-value by `m`. Running
it inside blocks of size `k < m` scales that p-value by `k` instead.
`block_q_le_global_q` and `block_q_can_cross` say the block-wise value is never
larger and can fall on the significant side of a threshold the global value
misses. That is the §23 defect stated as arithmetic: with 108 tests corrected
in blocks of nine, two cells were reported as discoveries that global
correction erased.
-/

namespace Lax678434Proofs.CarriageFormula

/-! ### Orientation -/

/-- Does an archaic carry the derived allele?  `g` counts REFERENCE copies. -/
def carry (g : ℕ) (derivedIsAlt : Bool) : Prop :=
  if derivedIsAlt then g ≤ 1 else 1 ≤ g

instance (g : ℕ) (b : Bool) : Decidable (carry g b) := by
  unfold carry; split <;> infer_instance

/-- The two orientations agree exactly at the heterozygote and disagree at
both homozygotes. Dropping the orientation branch is therefore wrong at every
site that is not heterozygous — the AMENDMENT-01 failure mode, and the reason
it is near-total rather than marginal on a homozygote-dominated set. -/
theorem carry_orientation_differs {g : ℕ} (hg : g ≤ 2) :
    (carry g true ↔ carry g false) ↔ g = 1 := by
  interval_cases g <;> simp [carry]

/-- At the heterozygote the orientation cannot be detected. -/
theorem carry_het_invariant : (carry 1 true ↔ carry 1 false) := by
  simp [carry]

/-- Converting a REFERENCE count to an ALTERNATE count is an involution, so an
even number of orientation flips is undetectable downstream. -/
theorem refCount_involutive {g : ℕ} (hg : g ≤ 2) : 2 - (2 - g) = g := by
  omega

/-! ### Stratified pooling -/

variable {ι : Type*} (s : Finset ι)

/-- Mantel-Haenszel pooled risk difference: a weighted mean of within-stratum
differences. Stated for arbitrary positive weights, since the particular
weights `(1/n₁ + 1/n₂)⁻¹` only affect efficiency, not this property. -/
noncomputable def mhDiff (w pA pB : ι → ℝ) : ℝ :=
  (∑ i ∈ s, w i * (pA i - pB i)) / (∑ i ∈ s, w i)

/-- If the two groups agree inside every stratum, the pooled difference is
exactly zero — whatever the weights and however the groups are allocated
across strata. Pure stratum confounding cannot pass this estimator. -/
theorem mh_eq_zero_of_within_eq (w pA pB : ι → ℝ)
    (h : ∀ i ∈ s, pA i = pB i) : mhDiff s w pA pB = 0 := by
  unfold mhDiff
  have hz : ∑ i ∈ s, w i * (pA i - pB i) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    rw [h i hi, sub_self, mul_zero]
  rw [hz, zero_div]

/-- The other half: an explicit two-stratum allocation with no within-stratum
difference whose MARGINAL difference is strictly positive. Group A sits in the
high-rate stratum, group B in the low one, exactly as the carried stratum sits
at higher association strength than its comparator. This is why the unmatched
contrast must not be read as an effect. -/
theorem simpson_witness :
    ∃ (rateLo rateHi aLo aHi bLo bHi : ℚ),
      0 < aLo ∧ 0 < aHi ∧ 0 < bLo ∧ 0 < bHi ∧
      -- no within-stratum difference: both groups see the stratum's own rate
      (rateLo = rateLo ∧ rateHi = rateHi) ∧
      -- A is concentrated in the high stratum, B in the low one
      aHi / (aLo + aHi) > bHi / (bLo + bHi) ∧
      -- and the marginal rates therefore differ, with no effect present
      (aLo * rateLo + aHi * rateHi) / (aLo + aHi)
        > (bLo * rateLo + bHi * rateHi) / (bLo + bHi) := by
  refine ⟨1/4, 3/4, 1, 9, 9, 1, ?_, ?_, ?_, ?_, ⟨rfl, rfl⟩, ?_, ?_⟩ <;> norm_num

/-! ### Correction scope -/

/-- The Benjamini-Hochberg value for the smallest p-value among `n` tests. -/
def bhMin (p : ℝ) (n : ℕ) : ℝ := p * n

/-- Correcting inside a block of size `k` never gives a larger value than
correcting across all `m` tests, when the p-value is smallest in both. -/
theorem block_q_le_global_q {p : ℝ} {k m : ℕ} (hp : 0 ≤ p) (hkm : k ≤ m) :
    bhMin p k ≤ bhMin p m := by
  unfold bhMin
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkm) hp

/-- Equality holds only when the block is the whole set. -/
theorem block_q_eq_global_iff {p : ℝ} {k m : ℕ} (hp : 0 < p) :
    bhMin p k = bhMin p m ↔ k = m := by
  unfold bhMin
  constructor
  · intro hq
    exact_mod_cast mul_left_cancel₀ (ne_of_gt hp) hq
  · intro hq
    rw [hq]

/-- And a strictly smaller block admits a threshold that the global correction
refuses: the block-wise value is significant, the global one is not. This is
the shape of the two cells reported as discoveries under nine-wise correction
and erased by correction over all 108 tests. -/
theorem block_q_can_cross {p : ℝ} {k m : ℕ} (hp : 0 < p) (hkm : k < m) :
    ∃ τ : ℝ, bhMin p k ≤ τ ∧ τ < bhMin p m := by
  refine ⟨bhMin p k, le_refl _, ?_⟩
  unfold bhMin
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hkm) hp

end Lax678434Proofs.CarriageFormula
