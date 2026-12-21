import Lax678434.AncientDnaNetworks
import Lax678434Proofs.CarriageFormula
import Lax678434Proofs.SplitHalf
import Lax678434Proofs.Equicorrelation
import Lax678434Proofs.NullCalibration
import Lax678434Proofs.PermTest
import Lax678434Proofs.Enrichment
import Lax678434Proofs.LeadReplication
import Lax678434Proofs.MeasuredNetworks
import Lax678434Proofs.DetectedAttachment
import Lax678434Proofs.NeffSensitivity
import Lax678434Proofs.DependenceCheck

namespace Lax678434Proofs

/--
---
conclusion: Lax678434.AncientDnaNetworks.ancient_dna_networks
---
Assembled from the theorems of DnaVerify 0.9.45 (`DependenceCheck`, `NeffSensitivity`, `Equicorrelation`, `SplitHalf`,
`CarriageFormula`, `DetectedAttachment`, `MeasuredNetworks`, `LeadReplication`), ported unchanged but for the namespace.
-/
theorem ancient_dna_networks : Lax678434.AncientDnaNetworks.Proposition :=
  ⟨DependenceCheck.partI_contrast_holds, DependenceCheck.partI_modes_apart,
    NeffSensitivity.neff_corrected, NeffSensitivity.neff_folds, NeffSensitivity.neff_detectable_effect,
    fun _ ρ i => equicorr_mulVec_ones ρ i, fun _ ρ v hv i => equicorr_mulVec_of_sum_zero ρ v hv i,
    fun _ hr => spearmanBrown_ge_four_fifths_iff hr,
    fun _ hg => CarriageFormula.carry_orientation_differs hg,
    fun _ s w pA pB h => CarriageFormula.mh_eq_zero_of_within_eq s w pA pB h,
    CarriageFormula.simpson_witness,
    fun _ _ _ hp hkm => CarriageFormula.block_q_le_global_q hp hkm,
    DetectedAttachment.da_intervals, MeasuredNetworks.age_strength, LeadReplication.lead_not_evaluable⟩

end Lax678434Proofs
