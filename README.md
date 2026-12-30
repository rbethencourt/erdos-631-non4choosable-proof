# Erdős Problem #631 (Part ii) — Lean 4 Formalization

A complete, self-contained, zero-`sorry`, zero-`native_decide` Lean 4 formalization of
`Erdos631.erdos_631.parts.ii` from `google-deepmind/formal-conjectures`
(commit `384a0d0e79b08027ae992a3feda8fa75c794806a`):

```lean
theorem erdos_631.parts.ii :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), HasPlanarDrawing G ∧ G.listChromaticNumber = 5
```

## Proof Overview

We formalize **Maryam Mirzakhani's 1996 63-vertex planar graph** $M$ (following the exposition
in William J. Martin's *On an early paper of Maryam Mirzakhani*, arXiv:1709.07540):

- **Vertices (`Fin 63`):**
  - `0..41`: the 42 vertices of the outer cycle $P$ of $M - \infty$, together with 19 non-crossing
    chords forming an outerplanar graph.
  - `42..61`: 20 hub vertices of degree 4, each joined to 4 consecutive corners of a convex
    quadrilateral face of the outerplanar subgraph.
  - `62`: the universal vertex $\infty$, joined to all 42 vertices `0..41`.

- **Exact Straight-Line Planar Drawing (`Erdos631/Planar.lean`):**
  Place outer vertex $k \in \{0, \dots, 41\}$ on the strictly concave parabola
  $(4k, -4k^2)$, each hub at the exact integer centroid
  $(i_0 + i_1 + i_2 + i_3, -(i_0^2 + i_1^2 + i_2^2 + i_3^2))$ of its four corners, and $\infty$
  at $(80, 4000)$. Planarity is proved purely via affine half-plane separation (zero topology,
  zero Jordan Curve Theorem):
  - tangent lines $t_j(x, y) = 2jx + y - 4j^2$ separate every edge incident to $\infty$ from
    every other edge and vertex;
  - parabola orientation identities prove all outer edges meet only at common endpoints;
  - the four boundary side lines of each hub quadrilateral separate every hub spoke from all
    other outer edges and all other hubs.

- **5-Choosability (`Erdos631/FiveChoosable.lean`):**
  $M$ is **4-degenerate**: ordering vertices as `62`, then `41, 40, ..., 0`, then `42..61`,
  every vertex has at most 4 earlier neighbors. Strong induction along this peeling order gives
  `mirzakhani.IsKChoosable 5` directly without needing Thomassen's general theorem.

- **Non-4-Choosability (`Erdos631/NotFourChoosable.lean`):**
  Assign each vertex the 4-element list $\{0,1,2,3,4\} \setminus \{\mathrm{forbColor}(v)\}$,
  with $\infty$ receiving $\{0,1,2,3\}$. Whichever color $f \in \{0,1,2,3\}$ is assigned to
  $\infty$, the corresponding 17-vertex block of $M - \infty$ yields a contradiction via a
  single reusable diamond-forcing lemma (`diamond_forces` + `block_contra`).

## Layout

- `Challenge.lean` — exact upstream definitions and theorem statement (`sorry`).
- `Erdos631/Defs.lean` — exact definitions matching `Challenge.lean`.
- `Erdos631/Graph.lean` — definition of `Erdos631.mirzakhani : SimpleGraph (Fin 63)`.
- `Erdos631/Planar.lean` — proof of `hasPlanarDrawing_mirzakhani`.
- `Erdos631/FiveChoosable.lean` — proof of `isKChoosable_five`.
- `Erdos631/NotFourChoosable.lean` — proof of `not_isKChoosable_four` and monotonicity.
- `Erdos631.lean` — proof of `Erdos631.erdos_631.parts.ii`.
- `Solution.lean` — exports `Erdos631`.
- `comparator.json`, `formalization.yaml` — verification and metadata manifests.

## Verification

- Lean toolchain: `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`)
- Build: `lake build`
- Computational checks: small finite kernel `decide` checks for adjacency, 4-degeneracy peeling, chord non-crossing, hub-corner non-collinearity, and block-level diamond forcing (zero `native_decide`, zero `decide +kernel`).
- Axioms: `[propext, Classical.choice, Quot.sound]` only
- License: Apache-2.0
