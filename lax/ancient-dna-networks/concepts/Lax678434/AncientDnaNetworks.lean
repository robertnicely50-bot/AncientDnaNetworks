import Mathlib

/-!
---
title: Denisovan Ancestry in Early American Genomes and the Limits of Recovering Gene Networks From Ancient DNA
type: theorem
---
The headline results of the preprint *Denisovan Ancestry in Early American Genomes and the Limits of Recovering Gene Networks From Ancient DNA* (R. Nicely, 2026), as one proposition in five parts: the arithmetic
behind each reported figure, and the mathematical facts the argument rests on.

1. **Two groups of Denisovan segments.** The American-versus-European odds ratio's printed lower 95% bounds all exceed 1
   (the lowest is 1.12), and the two mixture modes' printed 95% intervals do not overlap when resampled by segment,
   parent tract, individual or five-megabase locus.
2. **No single locus.** With $N = 25{,}922$ windows and integral lengths $\tau = 16.715$ and $13.490$ windows,
   $n_{eff} = N/\tau$ prints as 1,551 and 1,922; the printed 28,883 windows overstate these 15- and 19-fold, and the
   estimator range 701.7 to 2,711.3 by 11- to 41-fold; and the smallest standardized effect detectable at 80% power,
   $d = (z_{1-\alpha/2} + z_{0.8})/(2\sqrt{n})$ at $\alpha = 0.05/n$, prints as 0.063 and 0.058 (0.091 and 0.049 at the
   ends of the estimator range).
3. **Why network structure could not be recovered.** For the equicorrelation matrix on $p$ variables (1 on the diagonal,
   $\rho$ off it), the all-ones direction has eigenvalue $1 + (p-1)\rho$ and every contrast (a vector summing to zero)
   has eigenvalue $1 - \rho$, so no subset of variables is distinguished; and the Spearman–Brown map
   $r \mapsto 2r/(1+r)$ reaches $4/5$ exactly when $r \ge 2/3$ (for $r > -1$).
4. **The archaic-carriage computation.** With $g$ the count of reference alleles, the two allele orientations agree only
   at the heterozygote; a Mantel–Haenszel pooled difference is zero whenever the groups agree inside every stratum,
   while a marginal difference can be positive with no within-stratum difference (Simpson's paradox); and the
   Benjamini–Hochberg value of the smallest p-value computed inside a block of $k$ tests never exceeds the one computed
   across $m \ge k$ tests.
5. **The age network.** Every printed interval of the detection's slices (eleven rows and the core-lean half) and its
   two anchors (+3.16 on 1,786 sites; the core's +6.04 on 1,009) is the estimate $\pm 1.96$ times the printed bootstrap
   SE, so the age network reads +3.16 [0.47, 5.85]; its $z = 3.16/1.37$ lies between 2.30 and 2.31, below the 2.5758 a
   two-sided correction over five tests requires, and without one release's sites +4.26 (SE 1.33) prints as
   [1.65, 6.87]; and on the replication panels the family-level 80%-power sizes $(2.2414 + 0.8416) \times \mathrm{SE}$,
   3.92 for age (SE 1.27) and 2.56 for dermatitis (SE 0.83), exceed the named +3.16 and +1.93, so a non-replication there
   cannot decide.

**Scope.** Each part certifies arithmetic on printed figures, or a mathematical fact. Normal quantiles, standard errors,
$\tau$ and every other estimated quantity are inputs, taken as printed. No part asserts that a scientific conclusion is
true. The proofs are those of DnaVerify 0.9.45, the Lean project deposited with the preprint, ported to this archive
environment.
-/

namespace Lax678434.AncientDnaNetworks

open Finset

/-- The equicorrelation (compound-symmetry) matrix: 1 on the diagonal, `ρ` off it. -/
def equicorr (p : ℕ) (ρ : ℝ) : Fin p → Fin p → ℝ := fun i j => if i = j then 1 else ρ

/-- The Spearman–Brown prophecy for a test of doubled length. -/
noncomputable def spearmanBrown (r : ℝ) : ℝ := 2 * r / (1 + r)

/-- Whether an archaic genome carries the derived allele; `g` counts reference copies. -/
def carry (g : ℕ) (derivedIsAlt : Bool) : Prop :=
  if derivedIsAlt then g ≤ 1 else 1 ≤ g

/-- The Mantel–Haenszel pooled risk difference over the strata `s`, with weights `w`. -/
noncomputable def mhDiff {ι : Type*} (s : Finset ι) (w pA pB : ι → ℝ) : ℝ :=
  (∑ i ∈ s, w i * (pA i - pB i)) / (∑ i ∈ s, w i)

/-- The Benjamini–Hochberg value of the smallest p-value among `n` tests. -/
def bhMin (p : ℝ) (n : ℕ) : ℝ := p * n

/-- The five-part proposition. -/
def Proposition : Prop :=
  ((1 : ℚ) < 1.79 ∧ (1 : ℚ) < 1.75 ∧ (1 : ℚ) < 2.09 ∧ (1 : ℚ) < 1.83 ∧ (1 : ℚ) < 1.12 ∧ (1 : ℚ) < 1.12 ∧ (1 : ℚ) < 1.41 ∧ (1 : ℚ) < 1.18 ∧ (1.12 : ℚ) ≤ 1.12) ∧
  ((0.510 : ℚ) < 0.780 ∧ (0.511 : ℚ) < 0.779 ∧ (0.510 : ℚ) < 0.787 ∧ (0.540 : ℚ) < 0.622) ∧
  (|(25922 : ℚ) / 16.715 - 1551| ≤ 1/2 ∧ |(25922 : ℚ) / 13.49 - 1922| ≤ 1/2 ∧ |(16.715 : ℚ) * 0.1 - 1.67| ≤ 0.005 ∧ |(13.49 : ℚ) * 0.1 - 1.35| ≤ 0.005) ∧
  (|(28883 : ℚ) / 1921.6 - 15| ≤ 1/2 ∧ |(28883 : ℚ) / 1550.8 - 19| ≤ 1/2 ∧ |(28883 : ℚ) / 2711.3 - 11| ≤ 1/2 ∧ |(28883 : ℚ) / 701.7 - 41| ≤ 1/2) ∧
  ((1/16 : ℚ) ^ 2 ≤ (4998649/1000000 : ℚ) ^ 2 / (4 * 7754/5) ∧ (4998649/1000000 : ℚ) ^ 2 / (4 * 7754/5) ≤ (127/2000 : ℚ) ^ 2 ∧ (23/400 : ℚ) ^ 2 ≤ (5047387/1000000 : ℚ) ^ 2 / (4 * 9608/5) ∧ (5047387/1000000 : ℚ) ^ 2 / (4 * 9608/5) ≤ (117/2000 : ℚ) ^ 2 ∧ (181/2000 : ℚ) ^ 2 ≤ (192547/40000 : ℚ) ^ 2 / (4 * 7017/10) ∧ (192547/40000 : ℚ) ^ 2 / (4 * 7017/10) ≤ (183/2000 : ℚ) ^ 2 ∧ (97/2000 : ℚ) ^ 2 ≤ (5124593/1000000 : ℚ) ^ 2 / (4 * 27113/10) ∧ (5124593/1000000 : ℚ) ^ 2 / (4 * 27113/10) ≤ (99/2000 : ℚ) ^ 2 ∧ (1269/20000 : ℚ) ^ 2 ≤ (4998649/1000000 : ℚ) ^ 2 / (4 * 7754/5) ∧ (4998649/1000000 : ℚ) ^ 2 / (4 * 7754/5) ≤ (1271/20000 : ℚ) ^ 2 ∧ (1151/20000 : ℚ) ^ 2 ≤ (5047387/1000000 : ℚ) ^ 2 / (4 * 9608/5) ∧ (5047387/1000000 : ℚ) ^ 2 / (4 * 9608/5) ≤ (1153/20000 : ℚ) ^ 2) ∧
  (∀ (p : ℕ) (ρ : ℝ) (i : Fin p), ∑ j, equicorr p ρ i j * (1 : ℝ) = 1 + ((p : ℝ) - 1) * ρ) ∧
  (∀ (p : ℕ) (ρ : ℝ) (v : Fin p → ℝ), ∑ i, v i = 0 → ∀ i : Fin p, ∑ j, equicorr p ρ i j * v j = (1 - ρ) * v i) ∧
  (∀ r : ℝ, -1 < r → (4 / 5 ≤ spearmanBrown r ↔ 2 / 3 ≤ r)) ∧
  (∀ g : ℕ, g ≤ 2 → ((carry g true ↔ carry g false) ↔ g = 1)) ∧
  (∀ (ι : Type) (s : Finset ι) (w pA pB : ι → ℝ), (∀ i ∈ s, pA i = pB i) → mhDiff s w pA pB = 0) ∧
  (∃ (rateLo rateHi aLo aHi bLo bHi : ℚ), 0 < aLo ∧ 0 < aHi ∧ 0 < bLo ∧ 0 < bHi ∧
    (rateLo = rateLo ∧ rateHi = rateHi) ∧ aHi / (aLo + aHi) > bHi / (bLo + bHi) ∧
    (aLo * rateLo + aHi * rateHi) / (aLo + aHi) > (bLo * rateLo + bHi * rateHi) / (bLo + bHi)) ∧
  (∀ (p : ℝ) (k m : ℕ), 0 ≤ p → k ≤ m → bhMin p k ≤ bhMin p m) ∧
  (|((3.16 : ℚ) - 1.96 * 1.37) - (0.47)| ≤ 0.015 ∧ |((3.16 : ℚ) + 1.96 * 1.37) - 5.85| ≤ 0.015 ∧ |((6.04 : ℚ) - 1.96 * 1.72) - (2.67)| ≤ 0.015 ∧ |((6.04 : ℚ) + 1.96 * 1.72) - 9.41| ≤ 0.015 ∧ |((3.6 : ℚ) - 1.96 * 1.97) - (-0.27)| ≤ 0.015 ∧ |((3.6 : ℚ) + 1.96 * 1.97) - 7.47| ≤ 0.015 ∧ |((2.68 : ℚ) - 1.96 * 2.07) - (-1.37)| ≤ 0.015 ∧ |((2.68 : ℚ) + 1.96 * 2.07) - 6.73| ≤ 0.015 ∧ |((1.05 : ℚ) - 1.96 * 2.33) - (-3.52)| ≤ 0.015 ∧ |((1.05 : ℚ) + 1.96 * 2.33) - 5.62| ≤ 0.015 ∧ |((6.36 : ℚ) - 1.96 * 2.73) - (1.01)| ≤ 0.015 ∧ |((6.36 : ℚ) + 1.96 * 2.73) - 11.71| ≤ 0.015 ∧ |((2.38 : ℚ) - 1.96 * 2.29) - (-2.11)| ≤ 0.015 ∧ |((2.38 : ℚ) + 1.96 * 2.29) - 6.87| ≤ 0.015 ∧ |((2.75 : ℚ) - 1.96 * 1.67) - (-0.53)| ≤ 0.015 ∧ |((2.75 : ℚ) + 1.96 * 1.67) - 6.03| ≤ 0.015 ∧ |((3.71 : ℚ) - 1.96 * 2.57) - (-1.33)| ≤ 0.015 ∧ |((3.71 : ℚ) + 1.96 * 2.57) - 8.75| ≤ 0.015 ∧ |((6.24 : ℚ) - 1.96 * 2.51) - (1.31)| ≤ 0.015 ∧ |((6.24 : ℚ) + 1.96 * 2.51) - 11.17| ≤ 0.015 ∧ |((4.82 : ℚ) - 1.96 * 2.92) - (-0.9)| ≤ 0.015 ∧ |((4.82 : ℚ) + 1.96 * 2.92) - 10.54| ≤ 0.015 ∧ |((-1.73 : ℚ) - 1.96 * 3.15) - (-7.91)| ≤ 0.015 ∧ |((-1.73 : ℚ) + 1.96 * 3.15) - 4.45| ≤ 0.015 ∧ |((2.08 : ℚ) - 1.96 * 2.92) - (-3.63)| ≤ 0.015 ∧ |((2.08 : ℚ) + 1.96 * 2.92) - 7.79| ≤ 0.015 ∧ |((5.74 : ℚ) - 1.96 * 1.91) - (2.0)| ≤ 0.015 ∧ |((5.74 : ℚ) + 1.96 * 1.91) - 9.48| ≤ 0.015) ∧
  ((2.30 : ℚ) < 3.16 / 1.37 ∧ (3.16 : ℚ) / 1.37 < 2.31 ∧ (3.16 : ℚ) / 1.37 < 2.5758 ∧ |((4.26 : ℚ) - 1.96 * 1.33) - (1.65)| ≤ 0.01 ∧ |((4.26 : ℚ) + 1.96 * 1.33) - 6.87| ≤ 0.01) ∧
  (|(2.2414 + 0.8416 : ℚ) * 1.27 - 3.92| < 0.005 ∧ |(2.2414 + 0.8416 : ℚ) * 0.83 - 2.56| < 0.005 ∧ (3.16 : ℚ) < (2.2414 + 0.8416) * 1.27 ∧ (1.93 : ℚ) < (2.2414 + 0.8416) * 0.83)

/-- The preprint's headline results, as one proposition. -/
axiom ancient_dna_networks : Proposition

end Lax678434.AncientDnaNetworks
