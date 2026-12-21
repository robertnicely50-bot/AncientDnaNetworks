/-
Copyright (c) 2026 Robert Nicely. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Nicely
-/
import Lax678434Proofs.Enrichment

/-!
# The sign-flip permutation test, and the paired discordance identity

Every p-value reported in this analysis comes from a sign-flip permutation
blocked on the anchor gene: the per-block paired differences are multiplied
by independent random signs and the statistic recomputed. Its validity rests
on one structural fact, proved here as `signflip_neg` and
`signflip_abs_eq`: flipping every sign negates the statistic and leaves its
absolute value unchanged, so `s ↦ -s` is an involution on sign assignments
that preserves the two-sided test statistic. The null distribution is
therefore symmetric about zero by construction, which is what makes the
two-sided tail count a calibrated p-value under exchangeability.

`mcnemar_sum` is the paired-discordance identity behind the eQTL tables: the
mean paired difference of two binary outcomes depends only on the discordant
pairs, so the concordant pairs carry no information about the contrast -- the
reason the test is reported on `b` and `c` alone.
-/

namespace Lax678434Proofs

open Finset

/-! ### Sign-flip permutation -/

/-- The permutation statistic: paired differences `d` under sign assignment
`s`. In the blocked test `s` is constant within a block. -/
def signStat {n : ℕ} (s d : Fin n → ℝ) : ℝ := ∑ i, s i * d i

/-- Flipping every sign negates the statistic. -/
theorem signflip_neg {n : ℕ} (s d : Fin n → ℝ) :
    signStat (fun i => -(s i)) d = -(signStat s d) := by
  unfold signStat
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The null distribution is symmetric about zero.** `s ↦ -s` is an
involution on sign assignments that preserves the two-sided statistic, so
the achievable values of `|signStat|` pair up and the tail count is a
calibrated two-sided p-value under exchangeability. -/
theorem signflip_abs_eq {n : ℕ} (s d : Fin n → ℝ) :
    |signStat (fun i => -(s i)) d| = |signStat s d| := by
  rw [signflip_neg, abs_neg]

/-- The flip is an involution, so it pairs sign assignments without fixed
points away from the zero statistic. -/
theorem signflip_involution {n : ℕ} (s : Fin n → ℝ) :
    (fun i => -(-(s i))) = s := by
  funext i; ring

/-- The all-ones assignment recovers the observed statistic, so the observed
value is always a member of the permutation null -- the reason the tail count
is `(count + 1) / (reps + 1)` and never zero. -/
theorem signStat_one {n : ℕ} (d : Fin n → ℝ) :
    signStat (fun _ => 1) d = ∑ i, d i := by
  unfold signStat
  exact Finset.sum_congr rfl fun i _ => one_mul (d i)

/-! ### Paired discordance -/

/-- **Only discordant pairs carry the contrast.** For paired binary outcomes
the summed difference equals the count of `in-tract yes / control no` minus
the count of `in-tract no / control yes`. Concordant pairs contribute exactly
zero, which is why the eQTL comparison is reported on `b` and `c` alone. -/
theorem mcnemar_sum {n : ℕ} (x y : Fin n → ℝ)
    (hx : ∀ i, x i = 0 ∨ x i = 1) (hy : ∀ i, y i = 0 ∨ y i = 1) :
    ∑ i, (x i - y i)
      = (∑ i, if x i = 1 ∧ y i = 0 then (1:ℝ) else 0)
        - ∑ i, if x i = 0 ∧ y i = 1 then (1:ℝ) else 0 := by
  have hpt : ∀ i : Fin n, x i - y i
      = (if x i = 1 ∧ y i = 0 then (1:ℝ) else 0)
        - (if x i = 0 ∧ y i = 1 then (1:ℝ) else 0) := by
    intro i
    rcases hx i with h1 | h1 <;> rcases hy i with h2 | h2 <;>
      simp [h1, h2]
  rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_sub_distrib]

/-! ### Subset selection changes the estimand -/

/-- **A selected subset estimates a different population.** The
length-balanced control subset is 16-23% of pairs and is selected on a
criterion correlated with the outcome, so its ratio is not an estimate of
the all-pairs ratio. Stated at its simplest: a sub-list's mean need not be
the whole list's mean, so a figure computed on a filtered table has to be
reported as a figure for that table. -/
theorem subset_mean_ne_whole :
    meanOf [(1:ℝ), 2, 3, 4] ≠ meanOf [(1:ℝ), 2] := by
  unfold meanOf; norm_num

end Lax678434Proofs
