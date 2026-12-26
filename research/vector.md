# Packed contraction of equal-anchor groups

The only change to a leaf proof is an import of `VectorFinish` and a call to `Linear.checkedSegment` with the same arguments as `segment`. The result is exactly the existing `Segment`, including the bound on every packed digit and the original ordered-pair sum. The joins and final `GoodSum` theorem are unchanged.

## Arithmetic

A signed integer is encoded either by its magnitude or by its magnitude times 2^128. In a product, two negative factors multiply to include a factor 2^256. Reduction modulo 2^256 − 1 removes that factor exactly. `SignProof` proves the rule for all signs, including zero. At omitted displacements the modulus is 2^128 − 1, so the signed lanes coalesce into the absolute-value guard.

For every incoming record, `VectorData` provides a sparse transposed matrix column. A column contains 832 digits, one for each channel and outgoing ring. A record on side zero contributes to channels zero through six. Other sides contribute to one channel. The kernel compares every one of the 448 proposed columns against the original matrix definition in `VectorCases` and combines those proofs in `VectorLookup`. Run `python3 -B tools/local/generate_vector.py reflection/FastMatrixData.lean reflection/VectorData.lean` to regenerate the proposal.

Each matrix digit is multiplied by the packed coefficient of the incoming record. Their product fits in 320 bits. The digit width is 384 bits. `Wide` proves an upper bound on the low part at each cut, ensuring that the lower digits cannot carry into the digit being read. Up to 448 matrix entries per record and up to 255 records per group fit under the bound.

For a group with a single anchor, the displacement index is six. The evaluator sums the scaled columns once and then reads one or two digits per outgoing record. It applies the outgoing coefficient and scale and reduces the product modulo 2^256 − 1. The proof bounds the sum before reduction by 255 times 2^208, which is strictly below the modulus. This allows reduction after accumulating the entire column. The equal-anchor branch takes linear work in the number of records for the fixed matrix dimension. Every other group uses the scalar proof, including omitted displacements. No group shape assumption is required.

## Checking

The main driver builds the modules in dependency order. The small witness uses the
original evaluator on parts 0 through 3. It uses the packed vector version on parts
15 through 25 and 31 through 40, and the signed scalar evaluator elsewhere. These
ranges retain the exact batches used during the audit. Every mobile segment uses the multiple-anchor proof below.
All three implementations prove the same segment statement.

To regenerate and compare the transposed proposal independently, run the following
from the project root.

```bash
python3 -B tools/local/generate_vector.py reflection/FastMatrixData.lean .lake/recomputed-vector.lean
cmp .lake/recomputed-vector.lean reflection/VectorData.lean
```

## Multiple anchors

`MixedRows` and `Mixed` improve groups containing several anchors. Build them in that order after `VectorFinish`. Import `Mixed` and use `Linear.Mixed.checkedSegment` with the original arguments. The [pilot logs](logs/MixedPilots.log) record the two initial examples.

The proof partitions incoming records by anchor. Every outgoing record is evaluated against every part, so cross-anchor contributions remain present. The projection reads a dynamic displacement digit. The omitted-displacement branch calls the previously verified scalar formula, which keeps the absolute-value guard. Up to eight distinct anchors get a separate projection, and all remaining records are evaluated by the scalar formula. Singleton groups use a direct check, with zero justified by all thirteen matrix diagonals at ring label one.
