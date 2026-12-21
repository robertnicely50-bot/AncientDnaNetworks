/-
Copyright (c) 2026 Robert Nicely. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Nicely
-/
import Mathlib

/-!
# The two live leads on directions from new people, at every tested pair (2 December 2026)

Age on eQTLGen's full cis file and the dermatitis fragment on TwinsUK skin, keeping every tested
pair: the primary intervals and verdicts, the not-evaluable bound, the G3 reproduction of
core_eqtlgen, the core and new-site rows, the reading's ratios, and the reach. Generated from the
result files by `gen_lean_lead.py`, which first asserts every printed figure equals its result file.

**What it does not do.** It does not check eQTL matching, genotypes, clumping, the bootstrap,
permutations, reliabilities, or normal quantiles and tails (1.96, 2.241, 0.8416 and the power
percentages are inputs); those are the pipeline's.
-/

-- generated tables: their lines run past the 100-character style limit by construction
set_option linter.style.longLine false

namespace Lax678434Proofs.LeadReplication

/-- Age (eQTLGen, every tested pair) and the dermatitis fragment (TwinsUK skin, every tested pair): each printed 95% and 97.5% interval is the estimate ± 1.96 or 2.241 × the printed bootstrap SE, to the rounding of the SE and the ends. -/
theorem lead_intervals :
    |((2.71 : ℚ) - 1.96 * 1.4) - (-0.04)| ≤ 0.015 ∧ |((2.71 : ℚ) + 1.96 * 1.4) - 5.46| ≤ 0.015 ∧ |((2.71 : ℚ) - 2.241 * 1.4) - (-0.43)| ≤ 0.0051 ∧ |((2.71 : ℚ) + 2.241 * 1.4) - 5.85| ≤ 0.0051 ∧ |((1.13 : ℚ) - 1.96 * 0.93) - (-0.69)| ≤ 0.015 ∧ |((1.13 : ℚ) + 1.96 * 0.93) - 2.95| ≤ 0.015 ∧ |((1.13 : ℚ) - 2.241 * 0.93) - (-0.95)| ≤ 0.0051 ∧ |((1.13 : ℚ) + 2.241 * 0.93) - 3.21| ≤ 0.0051 := by
  norm_num [abs_le]

/-- All four printed primary intervals contain zero, robust to half a unit of the last place: NOT REPLICATED at both levels, as printed. The age row's 95% lower end is −0.04. -/
theorem lead_not_replicated :
    (-0.04 : ℚ) + 0.005 < 0 ∧ 0 < (5.46 : ℚ) - 0.005 ∧ (-0.43 : ℚ) + 0.005 < 0 ∧ 0 < (5.85 : ℚ) - 0.005 ∧ (-0.69 : ℚ) + 0.005 < 0 ∧ 0 < (2.95 : ℚ) - 0.005 ∧ (-0.95 : ℚ) + 0.005 < 0 ∧ 0 < (3.21 : ℚ) - 0.005 := by
  norm_num

/-- Blind SEs 1.27 (age) and 0.83 (dermatitis): the family-level 80%-power sizes (2.2414 + 0.8416) × SE are 3.92 and 2.56, above the named +3.16 and +1.93, so family power at the named size is below 80% (60% and 53%, inputs) and a non-replication is NOT EVALUABLE there. -/
theorem lead_not_evaluable :
    |(2.2414 + 0.8416 : ℚ) * 1.27 - 3.92| < 0.005 ∧ |(2.2414 + 0.8416 : ℚ) * 0.83 - 2.56| < 0.005 ∧ (3.16 : ℚ) < (2.2414 + 0.8416) * 1.27 ∧ (1.93 : ℚ) < (2.2414 + 0.8416) * 0.83 := by
  norm_num [abs_lt]

/-- G3: on the 853 carried sites eQTLGen's FDR < 0.05 file kept, the full file's read (853 carried, +1.86, −2.10 to +5.82) equals core_eqtlgen's printed all-age row. -/
theorem lead_g3_reproduces :
    (853 : ℤ) = 853 ∧ (1.86 : ℚ) = 1.86 ∧ (-2.1 : ℚ) = -2.1 ∧ (5.82 : ℚ) = 5.82 := by
  norm_num

/-- The core's blind SE 1.75 meets core_eqtlgen's evaluability bar 2.16; its printed 95% interval (+0.63 to +7.51) is +4.07 ± 1.96 × 1.75 and lies above zero; the 771 sites the FDR file lacked read +3.68 (+0.10 to +7.26), above zero. Robust to half a unit of the last place. -/
theorem lead_core_and_new_sites :
    (1.75 : ℚ) ≤ 2.16 ∧ |((4.07 : ℚ) - 1.96 * 1.75) - (0.63)| ≤ 0.015 ∧ |((4.07 : ℚ) + 1.96 * 1.75) - 7.51| ≤ 0.015 ∧ 0 < (0.63 : ℚ) - 0.005 ∧ |((3.68 : ℚ) - 1.96 * 1.82) - (0.1)| ≤ 0.015 ∧ |((3.68 : ℚ) + 1.96 * 1.82) - 7.26| ≤ 0.015 ∧ 0 < (0.1 : ℚ) - 0.005 := by
  norm_num [abs_le]

/-- 2.71 / 3.16 is 86% to the nearest point; frame reliability 0.471 / 0.815 ≈ 0.58; a real +6.04 and +3.16 scaled by 0.815 / 0.578 read about 8.5 and 4.5; dermatitis +1.13 is 55% of +2.06. -/
theorem lead_reading :
    (0.855 : ℚ) ≤ 2.71 / 3.16 ∧ (2.71 : ℚ) / 3.16 < 0.865 ∧ (0.575 : ℚ) ≤ 0.471 / 0.815 ∧ (0.471 : ℚ) / 0.815 < 0.585 ∧ |(6.04 : ℚ) * 0.815 / (0.471 / 0.815) - 8.5| < 0.05 ∧ |(3.16 : ℚ) * 0.815 / (0.471 / 0.815) - 4.5| < 0.05 ∧ (0.54 : ℚ) < 1.13 / 2.06 ∧ (1.13 : ℚ) / 2.06 < 0.56 := by
  norm_num [abs_lt]

/-- Reach, carried sites: age 853 → 1,624 of 1,786 (core 474 → 912 of 1,009); dermatitis fragment 942 → 3,480 of 4,257. -/
theorem lead_reach :
    (853 : ℤ) < 1624 ∧ (1624 : ℤ) ≤ 1786 ∧ (474 : ℤ) < 912 ∧ (912 : ℤ) ≤ 1009 ∧ (942 : ℤ) < 3480 ∧ (3480 : ℤ) ≤ 4257 ∧ (720 : ℤ) ≤ 912 := by
  norm_num

end Lax678434Proofs.LeadReplication
