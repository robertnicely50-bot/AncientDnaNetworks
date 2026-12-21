# AncientDnaNetworks: Lean 4 checks for "Denisovan Ancestry in Early American Genomes and the Limits of Recovering Gene Networks From Ancient DNA"

Machine-checked proofs of the headline results of the preprint
([doi:10.5281/zenodo.24985960](https://doi.org/10.5281/zenodo.24985960)),
formalized as one proposition in five parts:

1. Denisovan segments form two groups whose separation survives resampling by dependent units.
2. Correlated genomic windows leave about 1,551 to 1,922 independent units, which sets the smallest detectable effect near 0.06.
3. The equicorrelation and Spearman–Brown facts behind why gene-network structure could not be recovered from ancient genomes.
4. The orientation, stratified-pooling and correction-scope rules of the archaic-carriage computation.
5. The age network's +3.16 [0.47, 5.85], which does not survive correction over five tests and which the replication panels lacked the power to decide.

The proofs are those of DnaVerify 0.9.45, the Lean project deposited with the preprint, ported to Lean/Mathlib v4.33.0. The submission package is in `lax/ancient-dna-networks/` (concepts in `concepts/`, proofs in `proofs/`; 100 theorems).

## Build

```
cd lax/ancient-dna-networks/proofs
lake exe cache get      # prebuilt Mathlib
lake build
python3 ../../../Scripts/audit.py   # axiom audit
```

## What Lean certifies, and what it does not

Lean certifies the arithmetic on the printed figures and the stated mathematical facts. Estimated inputs, such as standard errors and normal quantiles, are taken as printed. No part asserts that a scientific conclusion is true.

No theorem uses `sorry` or `native_decide`. Every theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), checked by `Scripts/audit.py` in CI on every push.

Licensed under Apache-2.0. Citation metadata is in `CITATION.cff`; Zenodo release metadata is in `.zenodo.json`.
