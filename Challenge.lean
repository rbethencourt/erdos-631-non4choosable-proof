module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace SimpleGraph

/--
A graph $G$ is $k$-choosable if for any assignment of a list of $k$ colours to each vertex of $G$
(perhaps different lists for different vertices) a colouring of each vertex by a colour on its list
can be chosen such that adjacent vertices receive distinct colours.
-/
def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

/--
The list chromatic number $\chi_L(G)$, defined to be the minimal $k$ such that $G$ is
$k$-choosable. It is `0` if $G$ is not $k$-choosable for any $k$, which can only happen for an
infinite graph.
-/
noncomputable def listChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKChoosable G k}

end SimpleGraph

open SimpleGraph

namespace Erdos631

/-- A straight-line planar drawing of a graph on `Fin n`: distinct points in the plane, such that
no edge passes through a vertex other than its endpoints, and two distinct edges meet only at a
common endpoint. By Fáry's theorem, a finite simple graph is planar if and only if it has such a
drawing. -/
def HasPlanarDrawing {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → EuclideanSpace ℝ (Fin 2), Function.Injective p ∧
    (∀ a b v, G.Adj a b → p v ∈ segment ℝ (p a) (p b) → v = a ∨ v = b) ∧
    (∀ a b c d, G.Adj a b → G.Adj c d → ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      ∀ x ∈ segment ℝ (p a) (p b), x ∈ segment ℝ (p c) (p d) →
        ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = p v)

/--
Is this best possible?

The answer is yes: Voigt [Vo93] constructed a planar graph with $\chi_L(G)=5$. A simpler
construction was given by Gutner [Gu96].
-/
theorem erdos_631.parts.ii :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), HasPlanarDrawing G ∧ G.listChromaticNumber = 5 := by
  sorry

end Erdos631
