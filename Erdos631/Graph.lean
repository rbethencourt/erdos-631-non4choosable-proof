module

public import Erdos631.Defs

@[expose] public section

namespace Erdos631

/-- The 19 non-cycle chords of the outerplanar subgraph on `0, ..., 41` of Mirzakhani's
63-vertex non-4-choosable planar graph (1996). -/
def chords : List (Nat × Nat) :=
  [(1, 14), (1, 40), (2, 13), (3, 6), (3, 12), (6, 9), (9, 12), (14, 17), (17, 40),
   (18, 39), (19, 22), (19, 38), (22, 35), (23, 34), (24, 27), (24, 33), (27, 30),
   (30, 33), (35, 38)]

/-- Whether two outer vertices `a < b` are adjacent in `M - ∞ - hubs`. -/
def nhAdjOrdered (a b : Nat) : Bool :=
  (b == a + 1 && b < 42) || (a == 0 && b == 41) || chords.contains (a, b)

/-- Symmetric adjacency on the 42 outer-cycle vertices. -/
def nhAdj (a b : Nat) : Bool :=
  if a < b then nhAdjOrdered a b
  else if b < a then nhAdjOrdered b a
  else false

/-- The 4 outer-cycle neighbors `(i0, i1, i2, i3)` (in strictly increasing order) of each of
the 20 hub vertices `42, ..., 61`. -/
def hubQuadData : Fin 20 → Nat × Nat × Nat × Nat
  | ⟨0, _⟩  => (6, 7, 8, 9)
  | ⟨1, _⟩  => (3, 4, 5, 6)
  | ⟨2, _⟩  => (3, 6, 9, 12)
  | ⟨3, _⟩  => (9, 10, 11, 12)
  | ⟨4, _⟩  => (2, 3, 12, 13)
  | ⟨5, _⟩  => (1, 2, 13, 14)
  | ⟨6, _⟩  => (0, 1, 40, 41)
  | ⟨7, _⟩  => (1, 14, 17, 40)
  | ⟨8, _⟩  => (14, 15, 16, 17)
  | ⟨9, _⟩  => (17, 18, 39, 40)
  | ⟨10, _⟩ => (18, 19, 38, 39)
  | ⟨11, _⟩ => (35, 36, 37, 38)
  | ⟨12, _⟩ => (19, 22, 35, 38)
  | ⟨13, _⟩ => (19, 20, 21, 22)
  | ⟨14, _⟩ => (22, 23, 34, 35)
  | ⟨15, _⟩ => (23, 24, 33, 34)
  | ⟨16, _⟩ => (30, 31, 32, 33)
  | ⟨17, _⟩ => (24, 27, 30, 33)
  | ⟨18, _⟩ => (24, 25, 26, 27)
  | ⟨19, _⟩ => (27, 28, 29, 30)
  | ⟨n + 20, h⟩ => absurd h (by omega)

/-- Whether outer vertex `k` is one of the 4 corners of hub `h`. -/
def inHubQuad (h : Fin 20) (k : Nat) : Bool :=
  let (i0, i1, i2, i3) := hubQuadData h
  k == i0 || k == i1 || k == i2 || k == i3

/-- Boolean adjacency of Mirzakhani's 63-vertex graph:
- `0..41`: the 42 vertices of the outer cycle `P`,
- `42..61`: the 20 hubs (each of degree 4, attached to `hubQuadData (u - 42)`),
- `62`: the universal vertex `∞` (adjacent to all 42 vertices `0..41`). -/
def mirzakhaniAdjB (u v : Fin 63) : Bool :=
  if u.val < 42 && v.val < 42 then
    nhAdj u.val v.val
  else if h1 : 42 ≤ u.val ∧ u.val < 62 then
    v.val < 42 && inHubQuad ⟨u.val - 42, by omega⟩ v.val
  else if h2 : 42 ≤ v.val ∧ v.val < 62 then
    u.val < 42 && inHubQuad ⟨v.val - 42, by omega⟩ u.val
  else if u.val == 62 then
    v.val < 42
  else if v.val == 62 then
    u.val < 42
  else
    false

lemma nhAdj_symm (a b : Nat) : nhAdj a b = nhAdj b a := by
  unfold nhAdj
  split_ifs <;> first | rfl | omega

lemma nhAdj_irrefl (a : Nat) : nhAdj a a = false := by
  simp [nhAdj]

lemma mirzakhaniAdjB_symm (u v : Fin 63) : mirzakhaniAdjB u v = mirzakhaniAdjB v u := by
  unfold mirzakhaniAdjB
  by_cases hu : u.val < 42 <;> by_cases hv : v.val < 42
  · simp [hu, hv, nhAdj_symm]
  · by_cases hvh : 42 ≤ v.val ∧ v.val < 62
    · simp [hu, hv, hvh, show ¬(42 ≤ u.val ∧ u.val < 62) by omega]
    · have hv62 : v.val = 62 := by omega
      simp [hu, hv62, show ¬(42 ≤ u.val ∧ u.val < 62) by omega, show u.val ≠ 62 by omega]
  · by_cases huh : 42 ≤ u.val ∧ u.val < 62
    · simp [hu, hv, huh, show ¬(42 ≤ v.val ∧ v.val < 62) by omega]
    · have hu62 : u.val = 62 := by omega
      simp [hv, hu62, show ¬(42 ≤ v.val ∧ v.val < 62) by omega, show v.val ≠ 62 by omega]
  · by_cases huh : 42 ≤ u.val ∧ u.val < 62 <;> by_cases hvh : 42 ≤ v.val ∧ v.val < 62
    · simp [hu, hv, huh, hvh]
    · simp [hu, huh, show v.val = 62 by omega]
    · simp [hv, hvh, show u.val = 62 by omega]
    · simp [show u.val = 62 by omega, show v.val = 62 by omega]

lemma mirzakhaniAdjB_irrefl (u : Fin 63) : mirzakhaniAdjB u u = false := by
  unfold mirzakhaniAdjB
  by_cases hu : u.val < 42
  · simp [hu, nhAdj_irrefl]
  · by_cases huh : 42 ≤ u.val ∧ u.val < 62
    · simp [hu, huh]
    · simp [show u.val = 62 by omega]

/-- Mirzakhani's 1996 63-vertex planar graph `M`. -/
def mirzakhani : SimpleGraph (Fin 63) where
  Adj u v := mirzakhaniAdjB u v = true
  symm := ⟨fun u v h => by rw [mirzakhaniAdjB_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [mirzakhaniAdjB_irrefl] at h; cases h⟩

instance : DecidableRel mirzakhani.Adj := fun u v =>
  inferInstanceAs (Decidable (mirzakhaniAdjB u v = true))

/-- Helper: adjacency between two outer vertices. -/
lemma adj_outer_iff (u v : Fin 63) (hu : u.val < 42) (hv : v.val < 42) :
    mirzakhani.Adj u v ↔ nhAdj u.val v.val = true := by
  simp [mirzakhani, mirzakhaniAdjB, hu, hv]

/-- Helper: adjacency between a hub `42 + h` and an outer vertex `v < 42`. -/
lemma adj_hub_outer_iff (h : Fin 20) (v : Fin 63) (hv : v.val < 42) :
    mirzakhani.Adj ⟨42 + h.val, by omega⟩ v ↔ inHubQuad h v.val = true := by
  have h1 : ¬(42 + h.val < 42) := by omega
  have h2 : 42 ≤ 42 + h.val ∧ 42 + h.val < 62 := by omega
  simp [mirzakhani, mirzakhaniAdjB, h1, h2, hv]

/-- Helper: no two hubs are adjacent. -/
lemma not_adj_hub_hub (u v : Fin 63) (hu : 42 ≤ u.val) (hv : 42 ≤ v.val) :
    ¬ mirzakhani.Adj u v := by
  have hu' : ¬(u.val < 42) := by omega
  have hv' : ¬(v.val < 42) := by omega
  show mirzakhaniAdjB u v ≠ true
  unfold mirzakhaniAdjB
  simp only [hu', hv', decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp

/-- Helper: `∞ = 62` is adjacent to every outer vertex `v < 42`. -/
lemma adj_inf_outer (v : Fin 63) (hv : v.val < 42) :
    mirzakhani.Adj ⟨62, by omega⟩ v := by
  simp [mirzakhani, mirzakhaniAdjB, hv]

/-- Helper: `hubQuadData h` is strictly increasing and bounded by `42`. -/
lemma hubQuadData_sorted (h : Fin 20) :
    (hubQuadData h).1 < (hubQuadData h).2.1 ∧
    (hubQuadData h).2.1 < (hubQuadData h).2.2.1 ∧
    (hubQuadData h).2.2.1 < (hubQuadData h).2.2.2 ∧
    (hubQuadData h).2.2.2 < 42 := by
  fin_cases h <;> decide

/-- Helper: all chords satisfy `a < b ∧ b < 42`. -/
lemma chords_bounds : ∀ e ∈ chords, e.1 < e.2 ∧ e.2 < 42 := by
  decide

end Erdos631
