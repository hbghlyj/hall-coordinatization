# Hall's coordinatization theorem in Lean 4

Every abstract affine plane is the coordinate plane of a planar ternary ring, and conversely.
The development starts from three incidence axioms and assumes no algebra.

- `Challenge.lean`: the statements to audit, with definitions, and `sorry` for each proof.
- `Solution.lean`: the same statements, proved.
- `HallCoordinatization/`: definitions and the full proof.

## Method

Fix two axes through an origin `O` and a unit point `I`. Coordinates are the points of the line
`OI`; a point is projected onto it parallel to each axis. The line of slope `m` and intercept `k`
is the parallel through `(0, k)` to the line joining `O` to `(1, m)`, and `T x m k` is the
ordinate of its point with abscissa `x`. For uniqueness, an isomorphism of coordinate planes
fixing the standard frame preserves vertical lines, horizontal lines and the diagonal, so it acts
by one bijection on both coordinates, and that bijection preserves `T`.

## Scope

Hall's 1943 paper treats projective planes. This project proves the affine form and does not
formalize projective planes or the passage between the two. Rings from different frames of the
same plane need not be isomorphic; uniqueness is for a fixed frame.

## Verify

Requires Linux with Git, Python 3, [elan](https://github.com/leanprover/elan) and, for the last
command, `bwrap`. Allow about 8 GB of disk for the prebuilt Mathlib cache.

```bash
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

`lake build` prints the axioms of each theorem: only `propext`, `Classical.choice` and
`Quot.sound`. The warnings about `sorry` come from `Challenge.lean` and are intended.

## Provenance

Source: M. Hall, *Projective planes*, Trans. Amer. Math. Soc. 54 (1943), 229-277,
[doi:10.1090/S0002-9947-1943-0008892-4](https://doi.org/10.1090/S0002-9947-1943-0008892-4).
The Lean statements and proofs were written by an AI model (Claude Opus 5.6 in Claude Code).
See `formalization.yaml`. Build scripts are adapted from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate) (Apache-2.0).
