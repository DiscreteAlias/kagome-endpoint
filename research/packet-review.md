# Independent review of the two physical packets

**Verdict.** I found no failed identity, missing exterior bond, or unfilled realization hypothesis in the two upper bounds in the public v0.1.0 release. I traced the source and recomputed the contractions from the compressed rows. This review does not itself rebuild the physics extension or independently verify its pinned upstream Lean project. The numerical theorems in the original release depend on compiler evaluation. This review concerns that version, before the separate kernel-only development.

## Triangle first, then mobile

Run `python3 -B tools/check_packet.py` from the repository root. The script uses only the Python standard library. It reads `data/*.txt.gz` and opens `ShiftData.lean` for comparison only after computing each witness. It checks the input ordering, sector, distinctness, basis orthogonality, normalized quotients, all five integer columns at every displacement, and both sides of each crossing. Both witnesses passed.

| Input | Rows | Nonzero shifts | D | H₀ | P | (H₀+P)/(2D) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Triangle | 10,026 | 7 | 1,166,637,505,392 | 294,879,902,976 | 88,979,020,992 | 444281162/2700549781 |
| Mobile | 600,000 | 13 | 46,655,963,626,839,540 | 9,055,099,028,791,680 | 2,839,598,983,287,344 | 36264323207558/284487583090485 |

I grouped rows by the spectator word outside a **12-spin cluster** consisting of a ring and all six surrounding bridges. On this cluster I applied spin raising and pair-occupation projectors to occupation masks and took exact Gram products for every ordered pair in each group. The five other bridges stay in the mask when evaluating any one face. This checks the two directions of hopping, including coincident anchor positions, without creating a reverse term by hand. The crystal ring with all bridges empty is killed face by face. As a separate check, the same script’s `two_rings` function expands a 13-spin, three-particle trial on two rings and one bridge. Direct spin-basis hopping and occupied-bond enumeration agree with both Gram coefficients for all six bridge orientations, with squared norm 4,680.

This calculation shares the input basis and coordinate conventions with the release. It uses neither of the project's algorithms for selecting a single active ring or bridge end and does not verify raw-to-packed byte identity.

| Witness | Bound | Last failing k | First passing k | Released sufficient L |
| --- | ---: | ---: | ---: | ---: |
| Triangle | 1/6 | 387 | 388 | 1,185 |
| Mobile | 3/20 | 34 | 35 | 126 |
| Mobile | 51/400 | 28,207 | 28,208 | 84,645 |

An independent proof of minimality within these square packets is short. Every nonzero displacement has a strictly negative isotropic coefficient, and the relative multiplicity is the nondecreasing product of the two factors max(0, 1−|dᵢ|/k). The unit axis terms make the price strictly decreasing for every positive k. Exact rational arithmetic gives 51/400 minus the mobile price at 28,208 equal to 28472328243101/92809356678444944769446400. The L values round 3k+20 up to multiples of three. They only claim sufficiency.

## Attacks on the physical interpretation

- **Energy convention.** Write Sᶻ = 1/2 − n. The four bonds incident at a site give a diagonal shift −2Δn relative to full polarization. At field 1+2Δ the remaining cost is N plus exchange hopping with coefficient 1/2 and Δ times the occupied-bond count. Twice this cost is the sum over faces of the squared norm of the sum of the three raising maps, plus 2Δ times the occupied-pair forms. Each site occurs twice and each bond once. This matches `RingGeometrySector.twice_sector`, `cost_faces`, `Tile.physical_energy` and the 2D denominator. The negative radial-density entries away from zero are allowed in the signed basis.
- **Geometry and seams.** I enumerated the nearest-neighbor edges geometrically in doubled triangular-lattice coordinates on L = 9, 12, 15, 18, 21, 24. The ring and bridge sites partition all 3L² sites. Their triangles cover all 6L² edges exactly once including the seam. The fine map (x−y, x+2y) has determinant three and colour zero. `RingGeometryFaces.bridge_faces` and `Tile.domain_internal` put both ends of every occupied bridge in the chart. `faces_eq` includes the faces at empty exterior bridges. `WitnessAudit.periodic_box` uses `CellReturn.transfer` through the monochromatic guard and centre injectivity, then restores the unused rings exactly.
- **State and normalization.** `Tile.packet` superposes signed products over the same chart. `wave_sector` and `packet_sector` give exactly |C|+1. Distinct ordered words start at the origin, so translated products have vanishing overlap except at identical anchors and identical rows, as proved by `Tile.gram_parts`. With r changed spectator rings their Gram factor in the integer contraction is 6^(5−r) times their norm product. The same scale 6^|C|/6^6 occurs in `norm_exact` and `energy_exact`. A positive k and D ensure a nonzero state. The plane patch stores an unnormalized wave and its normalized quotient. A state at k = 0 alone would give no trial.
- **Quantifiers.** `Tile.realize` discharges `RowRealization` including both energy coefficients on the same wave. `triangle_upper` and `mobile_upper` instantiate every k. `bulk_le_patch` repeats a fixed trial at positive density before taking the packet limit. `upper_from_packets` proves nonemptiness and a lower bound for the plane infimum. This gives W ≤ ε ≤ U(Δ) for Δ ≥ −1/2 without using the convergence theorem, equating W with ε, or assuming that one finite torus realizes the limiting quotient.

## Trust and simplification

The original release calls `native_decide` once in each of `RowsTriangle`, `PairsTriangle`, `RowsMobile` and `PairsMobile`. The first route supplies canonicality and uniqueness, and the second supplies the three nontrivial displacement columns through `Exterior.sound`. They share the same packed rows and basis. The independent check above strengthens numerical evidence but cannot remove either compiler axiom.

The new proof path separates the original `Closed.table` assertion about the direct executable from the data required for realization. `TilePacket.canonical` and `TileDiag.diag_sum` consume validity and uniqueness. The price arguments require distinct displacement positions and equality of the mathematical columns everywhere, including outside the listed support. The new interface records those requirements in `ExactColumns`. See [the status of each numerical proof](../KERNEL.md).
