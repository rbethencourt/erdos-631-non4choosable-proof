module

public import Erdos631.Defs
public import Erdos631.Graph
public import Erdos631.Planar
public import Erdos631.FiveChoosable
public import Erdos631.NotFourChoosable

@[expose] public section

open SimpleGraph

namespace Erdos631

/--
Is this best possible?

The answer is yes: Voigt [Vo93] constructed a planar graph with $\chi_L(G)=5$. A simpler
construction was given by Gutner [Gu96].

Here we prove this using Maryam Mirzakhani's 1996 63-vertex planar graph, which is
4-degenerate (hence 5-choosable) and not 4-choosable.
-/
theorem erdos_631.parts.ii :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), HasPlanarDrawing G ∧ G.listChromaticNumber = 5 := by
  refine ⟨63, mirzakhani, hasPlanarDrawing_mirzakhani, ?_⟩
  unfold SimpleGraph.listChromaticNumber
  apply le_antisymm
  · exact Nat.sInf_le isKChoosable_five
  · refine le_csInf ⟨5, isKChoosable_five⟩ ?_
    intro k hk
    by_contra hlt
    push Not at hlt
    exact not_isKChoosable_of_le (by omega) not_isKChoosable_four hk

end Erdos631
