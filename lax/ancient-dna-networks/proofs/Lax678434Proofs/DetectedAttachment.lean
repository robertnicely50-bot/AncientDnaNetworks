/-
Copyright (c) 2026 Robert Nicely. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Nicely
-/
import Mathlib

/-!
# Detected attachment: how the detected age network's own genes attach, and the both-ends evaluation (3 December 2026)

Exploratory slices of the one detection (+3.16) by its genes' attachment to the network score: the printed intervals; that every attachment
difference is within noise; the attachment profile and the one co-expression module the core shares with the other genes; the lean toward the
core's score being mostly the label; the counts and approximate power of the core's rule on the new age genes; and the arithmetic of the evaluation
of BOTH-ENDS-SPEC.md. Generated from the result files by `gen_lean_detected.py`, which first asserts every printed figure equals its result file.

**What it does not do.** It does not check the expression scores, the correlations, the frames, clumping, the bootstrap, or normal quantiles and
tails (1.96, 1.959964, 0.841621, 1.880794, 1.281552, 2.241403 and the power percentages are inputs); those are the pipeline's.
-/

-- generated tables: their lines run past the 100-character style limit by construction
set_option linter.style.longLine false

namespace Lax678434Proofs.DetectedAttachment

/-- Every printed interval of the slices (the 11 rows of §2 and the core-lean half), and the two anchors (+3.16 on 1,786; the core's +6.04 on 1,009), is the estimate ± 1.96 × its bootstrap SE, to the rounding of the SE and the ends. -/
theorem da_intervals :
    |((3.16 : ℚ) - 1.96 * 1.37) - (0.47)| ≤ 0.015 ∧ |((3.16 : ℚ) + 1.96 * 1.37) - 5.85| ≤ 0.015 ∧ |((6.04 : ℚ) - 1.96 * 1.72) - (2.67)| ≤ 0.015 ∧ |((6.04 : ℚ) + 1.96 * 1.72) - 9.41| ≤ 0.015 ∧ |((3.6 : ℚ) - 1.96 * 1.97) - (-0.27)| ≤ 0.015 ∧ |((3.6 : ℚ) + 1.96 * 1.97) - 7.47| ≤ 0.015 ∧ |((2.68 : ℚ) - 1.96 * 2.07) - (-1.37)| ≤ 0.015 ∧ |((2.68 : ℚ) + 1.96 * 2.07) - 6.73| ≤ 0.015 ∧ |((1.05 : ℚ) - 1.96 * 2.33) - (-3.52)| ≤ 0.015 ∧ |((1.05 : ℚ) + 1.96 * 2.33) - 5.62| ≤ 0.015 ∧ |((6.36 : ℚ) - 1.96 * 2.73) - (1.01)| ≤ 0.015 ∧ |((6.36 : ℚ) + 1.96 * 2.73) - 11.71| ≤ 0.015 ∧ |((2.38 : ℚ) - 1.96 * 2.29) - (-2.11)| ≤ 0.015 ∧ |((2.38 : ℚ) + 1.96 * 2.29) - 6.87| ≤ 0.015 ∧ |((2.75 : ℚ) - 1.96 * 1.67) - (-0.53)| ≤ 0.015 ∧ |((2.75 : ℚ) + 1.96 * 1.67) - 6.03| ≤ 0.015 ∧ |((3.71 : ℚ) - 1.96 * 2.57) - (-1.33)| ≤ 0.015 ∧ |((3.71 : ℚ) + 1.96 * 2.57) - 8.75| ≤ 0.015 ∧ |((6.24 : ℚ) - 1.96 * 2.51) - (1.31)| ≤ 0.015 ∧ |((6.24 : ℚ) + 1.96 * 2.51) - 11.17| ≤ 0.015 ∧ |((4.82 : ℚ) - 1.96 * 2.92) - (-0.9)| ≤ 0.015 ∧ |((4.82 : ℚ) + 1.96 * 2.92) - 10.54| ≤ 0.015 ∧ |((-1.73 : ℚ) - 1.96 * 3.15) - (-7.91)| ≤ 0.015 ∧ |((-1.73 : ℚ) + 1.96 * 3.15) - 4.45| ≤ 0.015 ∧ |((2.08 : ℚ) - 1.96 * 2.92) - (-3.63)| ≤ 0.015 ∧ |((2.08 : ℚ) + 1.96 * 2.92) - 7.79| ≤ 0.015 ∧ |((5.74 : ℚ) - 1.96 * 1.91) - (2.0)| ≤ 0.015 ∧ |((5.74 : ℚ) + 1.96 * 1.91) - 9.48| ≤ 0.015 := by
  norm_num [abs_le]

/-- Inside the detected network attachment does not separate the signal: each printed difference (strong − weak overall, in the core, in the others; the core-score lean inside the core and inside the others) is the difference of the printed reads, its approximate SE is √(se₁² + se₂²) to rounding, and every |difference| is below 1.96 × that SE; the terciles do not rise (the middle is highest). -/
theorem da_within_noise :
    (3.6 : ℚ) - (2.68) = 0.92 ∧ (2.86 - 0.005 : ℚ) ^ 2 ≤ 1.97 ^ 2 + 2.07 ^ 2 ∧ (1.97 : ℚ) ^ 2 + 2.07 ^ 2 ≤ (2.86 + 0.005) ^ 2 ∧ |(0.92 : ℚ)| < 1.96 * 2.86 ∧ (6.24 : ℚ) - (4.82) = 1.42 ∧ (3.85 - 0.005 : ℚ) ^ 2 ≤ 2.51 ^ 2 + 2.92 ^ 2 ∧ (2.51 : ℚ) ^ 2 + 2.92 ^ 2 ≤ (3.85 + 0.005) ^ 2 ∧ |(1.42 : ℚ)| < 1.96 * 3.85 ∧ (-1.73 : ℚ) - (2.08) = -3.81 ∧ (4.3 - 0.005 : ℚ) ^ 2 ≤ 3.15 ^ 2 + 2.92 ^ 2 ∧ (3.15 : ℚ) ^ 2 + 2.92 ^ 2 ≤ (4.3 + 0.005) ^ 2 ∧ |(-3.81 : ℚ)| < 1.96 * 4.3 ∧ (7.7 : ℚ) - (3.88) = 3.82 ∧ (3.69 - 0.005 : ℚ) ^ 2 ≤ 2.67 ^ 2 + 2.55 ^ 2 ∧ (2.67 : ℚ) ^ 2 + 2.55 ^ 2 ≤ (3.69 + 0.005) ^ 2 ∧ |(3.82 : ℚ)| < 1.96 * 3.69 ∧ (1.11 : ℚ) - (-1.18) = 2.29 ∧ (4.06 - 0.005 : ℚ) ^ 2 ≤ 2.83 ^ 2 + 2.91 ^ 2 ∧ (2.83 : ℚ) ^ 2 + 2.91 ^ 2 ≤ (4.06 + 0.005) ^ 2 ∧ |(2.29 : ℚ)| < 1.96 * 4.06 ∧ (1.05 : ℚ) < 6.36 ∧ (2.38 : ℚ) < 6.36 := by
  norm_num [abs_lt]

/-- The profile and the one module: the printed shares are counts over the scored genes (688/699 core and 557/584 others move with their label; 486/699 and 335/584 are c2-attached); the core's median attachment is above the others'; in every panel the core's genes correlate with each other more than with the others; and in bulk blood and PBMC the core's score and the others' score correlate at ≥ 0.89, and a candidate's r with the two at ≥ 0.868. -/
theorem da_one_module :
    |(688 : ℚ) / 699 - 0.984| ≤ 0.0005 ∧ |(486 : ℚ) / 699 - 0.695| ≤ 0.0005 ∧ |(557 : ℚ) / 584 - 0.954| ≤ 0.0005 ∧ |(335 : ℚ) / 584 - 0.574| ≤ 0.0005 ∧ (0.375 : ℚ) > 0.314 ∧ (0.1174 : ℚ) > 0.086 ∧ (0.89 : ℚ) ≥ 0.89 ∧ (0.868 : ℚ) ≥ 0.868 ∧ (0.1279 : ℚ) > 0.0996 ∧ (0.8994 : ℚ) ≥ 0.89 ∧ (0.9043 : ℚ) ≥ 0.868 ∧ (0.1602 : ℚ) > 0.1483 ∧ (0.9766 : ℚ) ≥ 0.89 ∧ (0.9957 : ℚ) ≥ 0.868 ∧ (0.1486 : ℚ) > 0.1018 ∧ (0.899 : ℚ) ≥ 0.89 ∧ (0.9808 : ℚ) ≥ 0.868 ∧ (0.0154 : ℚ) > 0.0107 := by
  norm_num [abs_le]

/-- Of the 641 genes leaning to the core's score, 398 are core genes (more than half, so most of the +5.74 against +0.49 gap is the label); the two attachment halves hold 829 + 768 of the detection's 1,786 carried sites, leaving 189 on the 152 unscored genes; 1,435 − 1,283 = 152. -/
theorem da_label_and_rows :
    (398 : ℚ) / 641 > 1 / 2 ∧ (1786 : ℤ) - 829 - 768 = 189 ∧ (1435 : ℤ) - 1283 = 152 := by
  norm_num

/-- The core's rule on the new age genes: 3,452 genes with ≥ 2 agreeing networks and 1,300 with one make 4,752; at K = 50.88 the 2,574 carried sites give SE ≈ 1.003 and an 80%-power size (1.959964 + 0.841621) × SE below +3.16; a +3.16 there needs the axis's other 4,296 sites at −0.25 and a +6.04 at −1.97 (from §E's +1.03 on 6,870). -/
theorem da_core_rule :
    (3452 : ℤ) + 1300 = 4752 ∧ |(1.003 : ℚ) ^ 2 * 2574 - 50.88 ^ 2| ≤ 2 * 1.0035 * 0.0005 * 2574 ∧ (1.959964 + 0.841621 : ℚ) * 1.003 < 3.16 ∧ |((1.03 : ℚ) * 6870 - 3.16 * 2574) / (6870 - 2574) - (-0.25)| ≤ 0.005 ∧ |((1.03 : ℚ) * 6870 - 6.04 * 2574) / (6870 - 2574) - (-1.97)| ≤ 0.005 := by
  norm_num [abs_le]

/-- The both-ends evaluation: 970 of the strong end's 1,015 sites (95.6%) and 661 of the weak band's 739 (89.4%) lie in c2_age's read halves, whose upper ends (+0.91, +4.28) are below +6.04; the bars implied by the spec's 97% and 90% slice power are +3.08 and +3.65; clearing them needs the rest of each half at −14.5 and −1.2 (and +6.04 needs −21.7 and −3.4); at Bonferroni z 2.241403 the margins left are above 1.59 and 0.99 (Φ: about 95% and 84%); sites per gene round to 1.06–1.07 in both groups. -/
theorem da_both_ends :
    |(970 : ℚ) / 1015 - 0.956| ≤ 0.0005 ∧ (0.91 : ℚ) < 6.04 ∧ |(1.959964 : ℚ) * (6.04 / (1.959964 + 1.880794)) - 3.08| ≤ 0.005 ∧ |((-2.02 : ℚ) * 1368 - 1.959964 * (6.04 / (1.959964 + 1.880794)) * 970) / (1368 - 970) - (-14.5)| ≤ 0.05 ∧ |((-2.02 : ℚ) * 1368 - 6.04 * 970) / (1368 - 970) - (-21.7)| ≤ 0.05 ∧ |(661 : ℚ) / 739 - 0.894| ≤ 0.0005 ∧ (4.28 : ℚ) < 6.04 ∧ |(1.959964 : ℚ) * (6.04 / (1.959964 + 1.281552)) - 3.65| ≤ 0.005 ∧ |((1.09 : ℚ) * 1386 - 1.959964 * (6.04 / (1.959964 + 1.281552)) * 661) / (1386 - 661) - (-1.2)| ≤ 0.05 ∧ |((1.09 : ℚ) * 1386 - 6.04 * 661) / (1386 - 661) - (-3.4)| ≤ 0.05 ∧ (6.04 : ℚ) / (6.04 / (1.959964 + 1.880794)) - 2.241403 > 1.59 ∧ (6.04 : ℚ) / (6.04 / (1.959964 + 1.281552)) - 2.241403 > 0.99 ∧ (1015 : ℚ) / 958 < 1.075 ∧ (739 : ℚ) / 692 < 1.075 ∧ (1.055 : ℚ) ≤ 1015 / 958 ∧ (1.055 : ℚ) ≤ 739 / 692 := by
  norm_num [abs_le]

end Lax678434Proofs.DetectedAttachment
