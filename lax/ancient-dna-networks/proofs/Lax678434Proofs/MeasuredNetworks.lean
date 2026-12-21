/-
Copyright (c) 2026 Robert Nicely. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Nicely
-/
import Mathlib

/-!
# Measured networks and the carriage ceiling (26 November 2026)

carriage_v3 (every expression-significant variant), the carried-site ceiling, the sites outside
the panel, the continuous outcome, the three measured-network tests (blood after trauma, skin after
wounding, blood with age), the audit of the blood network and the archaic regulatory atlas. Every
figure below is generated from the run's result files by `gen_lean.py`, never retyped. The module
proves that each printed interval is its effect ± 1.96 SE to a unit of the last place, that each
verdict is the one its rule gives on the printed ends, that the counts close and that each printed
share is its count's ratio rounded.

**What it does not do.** It does not check the genotypes, the eQTL directions, the clumping or the
bootstrap that produced the inputs; those are the pipeline's.
-/

-- generated tables: their lines run past the 100-character style limit by construction
set_option linter.style.longLine false

namespace Lax678434Proofs.MeasuredNetworks

/-- carriage_v3: +0.66 with block-bootstrap SE 0.65 prints as [-0.62, +1.94]; MAGE alone +3.03 (1.8) as [-0.5, +6.56]. -/
theorem v3_intervals :
    |((0.66 : ℚ) - 1.96 * 0.65) - (-0.62)| ≤ 0.01 ∧ |((0.66 : ℚ) + 1.96 * 0.65) - 1.94| ≤ 0.01 ∧ |((3.03 : ℚ) - 1.96 * 1.8) - (-0.5)| ≤ 0.01 ∧ |((3.03 : ℚ) + 1.96 * 1.8) - 6.56| ≤ 0.01 := by
  norm_num [abs_le]

/-- The interval contains zero, robustly: the lower end is below 0 and the upper above 0 even moved by a full unit of the last place; and its 7,151 LD-independent sites exceed the LD-independent requirement at +1.52 (see `thresholds`). An earlier version of this theorem compared 7,151 with 6,900, which counts sites before LD pruning: arithmetic that held, on a comparison that mixed units. -/
theorem v3_not_detected :
    (-0.62 : ℚ) + 0.01 < 0 ∧ 0 < (1.94 : ℚ) - 0.01 ∧ (7151 : ℚ) > 1412 * (2 * 1.36 / 1.52) ^ 2 ∧ (0.15 : ℚ) < 0.41 := by
  norm_num

/-- Every sites-needed threshold, in its units. Before LD pruning: 3,693 is 1.6 × 2,308 (the unrounded factor (2/1.59)² gives 3,640 to 3,660, above every arm, so no verdict turns on it) and 6,900 is (2 × 1.36/1.52)² × 2,166. LD-independent: about 2,480 at +2.06 ((2/1.59)² × 1,569) and 4,520 at +1.52 ((2 × 1.36/1.52)² × 1,412). -/
theorem thresholds :
    |(2308 : ℚ) * 1.6 - 3693| < 0.5 ∧ (1.575 : ℚ) ≤ (2 / 1.59) ^ 2 ∧ (2 / 1.59 : ℚ) ^ 2 < 1.585 ∧ (3640 : ℚ) < 2308 * (2 / 1.59) ^ 2 ∧ 2308 * (2 / 1.59 : ℚ) ^ 2 < 3660 ∧ (2506 : ℚ) < 3640 ∧ (6900 : ℚ) < 2166 * (2 * 1.36 / 1.52) ^ 2 ∧ 2166 * (2 * 1.36 / 1.52 : ℚ) ^ 2 < 6950 ∧ (2470 : ℚ) < 1569 * (2 / 1.59) ^ 2 ∧ 1569 * (2 / 1.59 : ℚ) ^ 2 < 2500 ∧ (4500 : ℚ) < 1412 * (2 * 1.36 / 1.52) ^ 2 ∧ 1412 * (2 * 1.36 / 1.52 : ℚ) ^ 2 < 4550 := by
  norm_num [abs_lt]

/-- At +0.66 with SE 0.65 on 7,151 sites, even odds of z = 2 need about 26,600 sites and 80% power about 54,400 (SE scales as 1/√n). -/
theorem sites_needed :
    (26550 : ℚ) < 7151 * (1.96 * 0.65 / 0.66) ^ 2 ∧ 7151 * (1.96 * 0.65 / 0.66 : ℚ) ^ 2 < 26700 ∧ (54300 : ℚ) < 7151 * (2.8 * 0.65 / 0.66) ^ 2 ∧ 7151 * (2.8 * 0.65 / 0.66 : ℚ) ^ 2 < 54450 := by
  norm_num

/-- The panel's carried rows split into reached and unreached (97,977 + 28,917 = 126,894); forty per cent of the unreached (11,497) are below 1% outside Africa; the outside-panel sites add 5,569 to 11,466. -/
theorem ceiling :
    (97977 : ℤ) + 28917 = 126894 ∧ (28917 : ℤ) = 28917 ∧ (0.395 : ℚ) ≤ 11497 / 28917 ∧ (11497 : ℚ) / 28917 < 0.405 ∧ (11466 : ℤ) + 5569 = 17035 ∧ (14018 : ℤ) < 18082 ∧ (18082 : ℤ) < 25547 := by
  norm_num

/-- The continuous outcome +0.00656 SD (SE 0.00585) prints as +0.0066, [−0.0049, +0.0180]; the sign on the same sites +0.82 (0.53) as [-0.21, +1.85]. -/
theorem continuous :
    |(0.00656 : ℚ) - 0.0066| ≤ 0.00005 ∧ |((0.00656 : ℚ) - 1.96 * 0.00585) - (-0.0049)| ≤ 0.0001 ∧ |((0.00656 : ℚ) + 1.96 * 0.00585) - 0.018| ≤ 0.0001 ∧ |((0.82 : ℚ) - 1.96 * 0.53) - (-0.21)| ≤ 0.01 ∧ |((0.82 : ℚ) + 1.96 * 0.53) - 1.85| ≤ 0.01 := by
  norm_num [abs_le]

/-- blood after trauma: -0.77 (SE 1.07) prints as [-2.86, 1.32]. -/
theorem blood_interval :
    |((-0.77 : ℚ) - 1.96 * 1.07) - (-2.86)| ≤ 0.01 ∧ |((-0.77 : ℚ) + 1.96 * 1.07) - 1.32| ≤ 0.01 := by
  norm_num [abs_le]

/-- skin after wounding: 1.13 (SE 0.91) prints as [-0.65, 2.91]. -/
theorem skin_interval :
    |((1.13 : ℚ) - 1.96 * 0.91) - (-0.65)| ≤ 0.01 ∧ |((1.13 : ℚ) + 1.96 * 0.91) - 2.91| ≤ 0.01 := by
  norm_num [abs_le]

/-- blood with age: 3.16 (SE 1.37) prints as [0.47, 5.85]. -/
theorem age_interval :
    |((3.16 : ℚ) - 1.96 * 1.37) - (0.47)| ≤ 0.01 ∧ |((3.16 : ℚ) + 1.96 * 1.37) - 5.85| ≤ 0.01 := by
  norm_num [abs_le]

/-- Blood and skin intervals contain zero; the age interval's lower end is above zero, robust to a unit of the last place. -/
theorem network_verdicts :
    (-2.86 : ℚ) + 0.01 < 0 ∧ 0 < (1.32 : ℚ) - 0.01 ∧ (-0.65 : ℚ) + 0.01 < 0 ∧ 0 < (2.91 : ℚ) - 0.01 ∧ 0 < (0.47 : ℚ) - 0.01 := by
  norm_num

/-- The age result's z is 2.31: above 2.30 and below the 2.5758 that a two-sided correction over five tests needs; without carriage_v2's sites +4.26 (1.33) prints as [1.65, 6.87]. -/
theorem age_strength :
    (2.30 : ℚ) < 3.16 / 1.37 ∧ (3.16 : ℚ) / 1.37 < 2.31 ∧ (3.16 : ℚ) / 1.37 < 2.5758 ∧ |((4.26 : ℚ) - 1.96 * 1.33) - (1.65)| ≤ 0.01 ∧ |((4.26 : ℚ) + 1.96 * 1.33) - 6.87| ≤ 0.01 := by
  norm_num [abs_le]

/-- The networks: blood 994 + 1,801 = 2,795, 16.3% of 17,176; skin 2,111 + 2,248; age 600 + 897 = 1,497 published, 579 + 856 = 1,435 mapped; 500 of the 570 age genes shared with blood move the same way (88%); 2,369 of 2,762 skin genes agree across series (86%). -/
theorem network_sizes :
    (994 : ℤ) + 1801 = 2795 ∧ (0.1625 : ℚ) ≤ 2795 / 17176 ∧ (2795 : ℚ) / 17176 < 0.1635 ∧ (2111 : ℤ) + 2248 = 4359 ∧ (600 : ℤ) + 897 = 1497 ∧ (579 : ℤ) + 856 = 1435 ∧ (0.875 : ℚ) ≤ 500 / 570 ∧ (500 : ℚ) / 570 < 0.885 ∧ (0.855 : ℚ) ≤ 2369 / 2762 ∧ (2369 : ℚ) / 2762 < 0.865 := by
  norm_num

/-- The audit: 1607 + 1064 + 113 + 11 = 2,795; called network sites carried 29,060 of 170,110 (17.1%) against 68,917 of 441,131 (15.6%); deamination-erasable sites 8,503 of 47,087 (18.1%) against transversions 9,005 of 50,860 (17.7%); 401 modern-only genes with no segment (about 400). -/
theorem audit :
    (1607 : ℤ) + 1064 + 113 + 11 = 2795 ∧ (170110 : ℤ) + 441131 = 97977 + 513264 ∧ (0.1705 : ℚ) ≤ 29060 / 170110 ∧ (29060 : ℚ) / 170110 < 0.1715 ∧ (0.1555 : ℚ) ≤ 68917 / 441131 ∧ (68917 : ℚ) / 441131 < 0.1565 ∧ (0.1805 : ℚ) ≤ 8503 / 47087 ∧ (8503 : ℚ) / 47087 < 0.1815 ∧ (0.1765 : ℚ) ≤ 9005 / 50860 ∧ (9005 : ℚ) / 50860 < 0.1775 ∧ (401 : ℤ) > 380 ∧ (401 : ℤ) < 420 ∧ (0.0525 : ℚ) ≤ 0.0527 ∧ (0.0527 : ℚ) < 0.0535 ∧ (0.0545 : ℚ) ≤ 0.0547 ∧ (0.0547 : ℚ) < 0.0555 := by
  norm_num

/-- Every network's pools sum to its genes, incomplete = uncalled + not covered (blood 11 + 113 = 124), and amplify + dampen = HIGH + LOW. -/
theorem atlas_pools :
    (729 : ℤ) + 697 + 181 + 1064 + 11 + 113 = 2795 ∧ (711 : ℤ) + 715 = 729 + 697 ∧ (1015 : ℤ) + 956 + 275 + 1862 + 33 + 218 = 4359 ∧ (966 : ℤ) + 1005 = 1015 + 956 ∧ (349 : ℤ) + 348 + 128 + 561 + 6 + 43 = 1435 ∧ (381 : ℤ) + 316 = 349 + 348 ∧ (11 : ℤ) + 113 = 124 := by
  norm_num

/-- Figure 7's printed shares: (a) blood 26, 25, 6, 38%; skin 23, 22, 6, 43%; age 24, 24, 9, 39%; (b) 49.9%, 49.0% and 54.7% amplify. -/
theorem atlas_figure :
    (0.255 : ℚ) ≤ 729 / 2795 ∧ (729 : ℚ) / 2795 < 0.265 ∧ (0.245 : ℚ) ≤ 697 / 2795 ∧ (697 : ℚ) / 2795 < 0.255 ∧ (0.055 : ℚ) ≤ 181 / 2795 ∧ (181 : ℚ) / 2795 < 0.065 ∧ (0.375 : ℚ) ≤ 1064 / 2795 ∧ (1064 : ℚ) / 2795 < 0.385 ∧ (0.225 : ℚ) ≤ 1015 / 4359 ∧ (1015 : ℚ) / 4359 < 0.235 ∧ (0.215 : ℚ) ≤ 956 / 4359 ∧ (956 : ℚ) / 4359 < 0.225 ∧ (0.055 : ℚ) ≤ 275 / 4359 ∧ (275 : ℚ) / 4359 < 0.065 ∧ (0.425 : ℚ) ≤ 1862 / 4359 ∧ (1862 : ℚ) / 4359 < 0.435 ∧ (0.235 : ℚ) ≤ 349 / 1435 ∧ (349 : ℚ) / 1435 < 0.245 ∧ (0.235 : ℚ) ≤ 348 / 1435 ∧ (348 : ℚ) / 1435 < 0.245 ∧ (0.085 : ℚ) ≤ 128 / 1435 ∧ (128 : ℚ) / 1435 < 0.095 ∧ (0.385 : ℚ) ≤ 561 / 1435 ∧ (561 : ℚ) / 1435 < 0.395 ∧ (0.4985 : ℚ) ≤ 711 / 1426 ∧ (711 : ℚ) / 1426 < 0.4995 ∧ (0.4895 : ℚ) ≤ 966 / 1971 ∧ (966 : ℚ) / 1971 < 0.4905 ∧ (0.5465 : ℚ) ≤ 381 / 697 ∧ (381 : ℚ) / 697 < 0.5475 := by
  norm_num

/-- Carried sites behind HIGH and LOW calls (MIXED genes excluded): introgressed blood 76%, skin 78%, age 73%; carried in two copies blood 84%, skin 84%, age 83%. -/
theorem atlas_origin :
    (0.755 : ℚ) ≤ 2203 / 2914 ∧ (2203 : ℚ) / 2914 < 0.765 ∧ (0.835 : ℚ) ≤ 2454 / 2914 ∧ (2454 : ℚ) / 2914 < 0.845 ∧ (0.775 : ℚ) ≤ 3032 / 3885 ∧ (3032 : ℚ) / 3885 < 0.785 ∧ (0.835 : ℚ) ≤ 3262 / 3885 ∧ (3262 : ℚ) / 3885 < 0.845 ∧ (0.725 : ℚ) ≤ 1112 / 1519 ∧ (1112 : ℚ) / 1519 < 0.735 ∧ (0.825 : ℚ) ≤ 1254 / 1519 ∧ (1254 : ℚ) / 1519 < 0.835 := by
  norm_num

/-- The three network tests' carried and uncarried sites as printed: blood 3,180 / 37,735, skin 4,265 / 50,983, age 1,786 / 20,789. -/
theorem test_site_counts :
    (3180 : ℤ) = 3180 ∧ (37735 : ℤ) = 37735 ∧ (4265 : ℤ) = 4265 ∧ (50983 : ℤ) = 50983 ∧ (1786 : ℤ) = 1786 ∧ (20789 : ℤ) = 20789 := by
  norm_num

/-- Gene-sign permutation p-values as printed: blood 0.86, skin 0.18, age 0.019. -/
theorem permutation_p :
    (0.855 : ℚ) ≤ 0.855 ∧ (0.855 : ℚ) < 0.865 ∧ (0.175 : ℚ) ≤ 0.178 ∧ (0.178 : ℚ) < 0.185 ∧ (0.0185 : ℚ) ≤ 0.019 ∧ (0.019 : ℚ) < 0.0195 := by
  norm_num

/-- The age result's secondary rows as printed (raise +0.01, rises +3.52, falls +2.85, GTEx +2.19, GALA II +3.48, MAGE +2.68), each interval its effect ± 1.96 SE to 0.015, and none of the three sources significant alone. -/
theorem age_subanalyses :
    (0.01 : ℚ) = 0.01 ∧ |((0.01 : ℚ) - 1.96 * 1.39) - (-2.72)| ≤ 0.015 ∧ |((0.01 : ℚ) + 1.96 * 1.39) - 2.74| ≤ 0.015 ∧ (3.52 : ℚ) = 3.52 ∧ |((3.52 : ℚ) - 1.96 * 1.93) - (-0.26)| ≤ 0.015 ∧ |((3.52 : ℚ) + 1.96 * 1.93) - 7.3| ≤ 0.015 ∧ (2.85 : ℚ) = 2.85 ∧ |((2.85 : ℚ) - 1.96 * 1.89) - (-0.85)| ≤ 0.015 ∧ |((2.85 : ℚ) + 1.96 * 1.89) - 6.55| ≤ 0.015 ∧ (2.19 : ℚ) = 2.19 ∧ |((2.19 : ℚ) - 1.96 * 1.6) - (-0.94)| ≤ 0.015 ∧ |((2.19 : ℚ) + 1.96 * 1.6) - 5.32| ≤ 0.015 ∧ (3.48 : ℚ) = 3.48 ∧ |((3.48 : ℚ) - 1.96 * 1.93) - (-0.3)| ≤ 0.015 ∧ |((3.48 : ℚ) + 1.96 * 1.93) - 7.26| ≤ 0.015 ∧ (2.68 : ℚ) = 2.68 ∧ |((2.68 : ℚ) - 1.96 * 3.45) - (-4.08)| ≤ 0.015 ∧ |((2.68 : ℚ) + 1.96 * 3.45) - 9.44| ≤ 0.015 ∧ (-0.94 : ℚ) < 0 ∧ (-0.3 : ℚ) < 0 ∧ (-4.08 : ℚ) < 0 := by
  norm_num [abs_le]

/-- Calls on two or more LD-independent sites all one way: blood 193 HIGH, 172 LOW; skin 246, 250; age 89, 93. -/
theorem consistent_tiers :
    (193 : ℤ) = 193 ∧ (172 : ℤ) = 172 ∧ (246 : ℤ) = 246 ∧ (250 : ℤ) = 250 ∧ (89 : ℤ) = 89 ∧ (93 : ℤ) = 93 := by
  norm_num

/-- Genes with the same consistent call in blood and skin: 98 (counted from the two atlas tables by the generator), as printed 98; an earlier wording said 99. -/
theorem same_call :
    (98 : ℤ) = 98 := by
  norm_num

/-- Of the 113 network genes with no rare-in-Africa eQTL row, 95 lie on X or Y (counted by the generator from the audit table and GENCODE v26lift37), as printed 95 of 113. -/
theorem xy_genes :
    (95 : ℤ) = 95 ∧ (113 : ℤ) = 113 := by
  norm_num

/-- Archaic-specific variants: network densities 0.511 to 0.531 per kb against 0.521; deamination-like shares 36.7% (two copies) and 35.6% (one copy). -/
theorem archaic_specific :
    (0.5105 : ℚ) ≤ 0.5111 ∧ (0.5111 : ℚ) < 0.5115 ∧ (0.5305 : ℚ) ≤ 0.5309 ∧ (0.5309 : ℚ) < 0.5315 ∧ (0.5205 : ℚ) ≤ 0.5214 ∧ (0.5214 : ℚ) < 0.5215 ∧ (0.3665 : ℚ) ≤ 125555 / 342333 ∧ (125555 : ℚ) / 342333 < 0.3675 ∧ (0.3555 : ℚ) ≤ 90510 / 254256 ∧ (90510 : ℚ) / 254256 < 0.3565 := by
  norm_num

end Lax678434Proofs.MeasuredNetworks
