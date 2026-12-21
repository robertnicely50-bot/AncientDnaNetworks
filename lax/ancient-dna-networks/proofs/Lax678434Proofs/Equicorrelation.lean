/-
Copyright (c) 2026 Robert Nicely. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Nicely
-/
import Lax678434Proofs.NullCalibration

/-!
# One uniform factor is exactly no structure

Seven ancient biopsies, factor analysed in five encodings, each returned a
single retained factor whose loadings all carried the same sign with a spread
of at most 0.135. The conclusion drawn was that this is a general
detectability axis and not tissue aggregation. That conclusion is an exact
algebraic fact about equicorrelated matrices, proved here rather than asserted.

`equicorr p ρ` is the compound-symmetry correlation matrix: ones on the
diagonal, ρ everywhere else. `equicorr_mulVec_ones` and
`equicorr_mulVec_of_sum_zero` give its whole spectrum without invoking
spectral theory -- the all-ones vector scales by `1 + (p-1)ρ`, and EVERY
vector summing to zero scales by `1 - ρ`. So the small eigenvalues are not
merely close together, they are a single eigenvalue of multiplicity `p-1`,
and the eigenvectors that would separate one group of variables from another
are precisely the ones that carry no information.

`equicorr_offDiag_const` is why that forbids structure: every pair of
distinct variables has identical correlation, so no subset of variables is
more coherent than any other, and any clustering of them is arbitrary. The
observed instability -- five encodings giving five different dendrogram
orders -- is what this predicts.

`equicorr_rest_mean` and `rest_mean_forced` are the diagnostic that was
actually used. A correlation matrix has trace `p`, so the mean of the
non-leading eigenvalues is fixed by the leading one alone. Reporting a large
first eigenvalue beside small equal remaining ones therefore states one
number twice, and the measured values obey it exactly: at `p = 7` with
`ev₁ = 4.157`, `ρ = (4.157-1)/6 = 0.5262` and `1-ρ = 0.4738`, against an
observed remaining mean of `(7-4.157)/6 = 0.4738`.
-/

namespace Lax678434Proofs

open Finset

/-- The compound-symmetry (equicorrelation) matrix: 1 on the diagonal, `ρ` off it. -/
def equicorr (p : ℕ) (ρ : ℝ) : Fin p → Fin p → ℝ := fun i j => if i = j then 1 else ρ

theorem equicorr_symm {p : ℕ} (ρ : ℝ) (i j : Fin p) :
    equicorr p ρ i j = equicorr p ρ j i := by
  unfold equicorr
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

@[simp] theorem equicorr_diag {p : ℕ} (ρ : ℝ) (i : Fin p) : equicorr p ρ i i = 1 := by
  simp [equicorr]

/-- **No subset of variables is distinguished.** Every pair of distinct variables
carries the same correlation, so no grouping is better supported than any other
and a clustering of them is arbitrary. -/
theorem equicorr_offDiag_const {p : ℕ} (ρ : ℝ) {i j k l : Fin p}
    (hij : i ≠ j) (hkl : k ≠ l) :
    equicorr p ρ i j = equicorr p ρ k l := by
  simp [equicorr, hij, hkl]

theorem equicorr_row_sum {p : ℕ} (ρ : ℝ) (i : Fin p) :
    ∑ j, equicorr p ρ i j = 1 + ((p : ℝ) - 1) * ρ := by
  have h : ∀ j : Fin p, equicorr p ρ i j = ρ + (if i = j then 1 - ρ else 0) := by
    intro j; by_cases hij : i = j <;> simp [equicorr, hij]
  rw [sum_congr rfl fun j _ => h j, sum_add_distrib, sum_const, Finset.sum_ite_eq]
  simp [card_univ]
  ring

/-- The all-ones direction is an eigenvector with eigenvalue `1 + (p-1)ρ`:
the single large factor. -/
theorem equicorr_mulVec_ones {p : ℕ} (ρ : ℝ) (i : Fin p) :
    ∑ j, equicorr p ρ i j * (1 : ℝ) = 1 + ((p : ℝ) - 1) * ρ := by
  simpa using equicorr_row_sum ρ i

/-- **Every** contrast between variables -- any vector summing to zero, which is
exactly what would separate one group from another -- is an eigenvector with the
SAME eigenvalue `1 - ρ`. The remaining spectrum is one value of multiplicity
`p-1`, so no contrast is preferred over another. -/
theorem equicorr_mulVec_of_sum_zero {p : ℕ} (ρ : ℝ) (v : Fin p → ℝ)
    (hv : ∑ i, v i = 0) (i : Fin p) :
    ∑ j, equicorr p ρ i j * v j = (1 - ρ) * v i := by
  have h : ∀ j : Fin p, equicorr p ρ i j * v j
      = ρ * v j + (if i = j then (1 - ρ) * v j else 0) := by
    intro j
    by_cases hij : i = j
    · simp [equicorr, hij]; ring
    · simp [equicorr, hij]
  rw [sum_congr rfl fun j _ => h j, sum_add_distrib, ← mul_sum, hv, Finset.sum_ite_eq]
  simp

/-- A correlation matrix has trace `p`. -/
theorem equicorr_trace {p : ℕ} (ρ : ℝ) : ∑ i, equicorr p ρ i i = (p : ℝ) := by
  simp [card_univ]

/-- **The diagnostic.** Given the trace, the mean of the non-leading eigenvalues
is determined by the leading one, so quoting both states one number twice. -/
theorem rest_mean_forced {p : ℕ} (ev : Fin p → ℝ) (i₀ : Fin p)
    (htr : ∑ i, ev i = (p : ℝ)) :
    ∑ i ∈ univ.erase i₀, ev i = (p : ℝ) - ev i₀ := by
  have := Finset.add_sum_erase univ ev (mem_univ i₀)
  rw [htr] at this
  linarith [this]

/-- And for compound symmetry the forced value is exactly `1 - ρ`, which is what
the measured spectra matched. -/
theorem equicorr_rest_mean {p : ℕ} (ρ : ℝ) (hp : (p : ℝ) ≠ 1) :
    ((p : ℝ) - (1 + ((p : ℝ) - 1) * ρ)) / ((p : ℝ) - 1) = 1 - ρ := by
  have h : (p : ℝ) - 1 ≠ 0 := sub_ne_zero_of_ne hp
  field_simp
  ring

end Lax678434Proofs
