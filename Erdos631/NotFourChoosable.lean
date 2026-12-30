module

public import Erdos631.Graph

@[expose] public section

namespace Erdos631

/-- Core 5-vertex diamond forcing lemma (Mirzakhani 1996, Fig. 2):
In a 4-cycle `u - t1 - t2 - v` with a central hub `h` adjacent to all four vertices,
suppose every color lies in `{c0, c1, c2, c3}` (pairwise distinct) with forbidden colors
`u ≠ c0`, `v ≠ c1`, `t1 ≠ c2`, `t2 ≠ c3`. Then `u = c3 → v = c0` and `v = c2 → u = c1`. -/
private lemma diamond_forces {c0 c1 c2 c3 u v t1 t2 h : ℕ}
    (hu_mem : u = c0 ∨ u = c1 ∨ u = c2 ∨ u = c3)
    (hv_mem : v = c0 ∨ v = c1 ∨ v = c2 ∨ v = c3)
    (ht1_mem : t1 = c0 ∨ t1 = c1 ∨ t1 = c2 ∨ t1 = c3)
    (ht2_mem : t2 = c0 ∨ t2 = c1 ∨ t2 = c2 ∨ t2 = c3)
    (hh_mem : h = c0 ∨ h = c1 ∨ h = c2 ∨ h = c3)
    (hu_ne : u ≠ c0) (hv_ne : v ≠ c1) (ht1_ne : t1 ≠ c2) (ht2_ne : t2 ≠ c3)
    (hut1 : u ≠ t1) (ht12 : t1 ≠ t2) (ht2v : t2 ≠ v) (huv : u ≠ v)
    (hhu : h ≠ u) (hhv : h ≠ v) (hht1 : h ≠ t1) (hht2 : h ≠ t2) :
    (u = c3 → v = c0) ∧ (v = c2 → u = c1) := by
  constructor
  · intro hu3
    rcases hv_mem with rfl | rfl | hv2 | rfl
    · rfl
    · exact absurd rfl hv_ne
    · exfalso
      -- Now u = c3, v = c2. So t1 ∈ {c0, c1}, t2 ∈ {c0, c1}, and t1 ≠ t2
      -- leaves no color for h from {c0, c1, c2, c3}!
      have ht1_01 : t1 = c0 ∨ t1 = c1 := by
        rcases ht1_mem with h1 | h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
        · exact absurd h1 ht1_ne
        · exact absurd (hu3.trans h1.symm) hut1
      have ht2_01 : t2 = c0 ∨ t2 = c1 := by
        rcases ht2_mem with h2 | h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr h2
        · exact absurd (h2.trans hv2.symm) ht2v
        · exact absurd h2 ht2_ne
      rcases hh_mem with hh | hh | hh | hh
      · rcases ht1_01 with h1 | h1 <;> rcases ht2_01 with h2 | h2
        · exact ht12 (h1.trans h2.symm)
        · exact hht1 (hh.trans h1.symm)
        · exact hht2 (hh.trans h2.symm)
        · exact ht12 (h1.trans h2.symm)
      · rcases ht1_01 with h1 | h1 <;> rcases ht2_01 with h2 | h2
        · exact ht12 (h1.trans h2.symm)
        · exact hht2 (hh.trans h2.symm)
        · exact hht1 (hh.trans h1.symm)
        · exact ht12 (h1.trans h2.symm)
      · exact hhv (hh.trans hv2.symm)
      · exact hhu (hh.trans hu3.symm)
    · exact absurd hu3 huv
  · intro hv2
    rcases hu_mem with rfl | rfl | rfl | hu3
    · exact absurd rfl hu_ne
    · rfl
    · exact absurd hv2 huv.symm
    · exfalso
      have ht1_01 : t1 = c0 ∨ t1 = c1 := by
        rcases ht1_mem with h1 | h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
        · exact absurd h1 ht1_ne
        · exact absurd (hu3.trans h1.symm) hut1
      have ht2_01 : t2 = c0 ∨ t2 = c1 := by
        rcases ht2_mem with h2 | h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr h2
        · exact absurd (h2.trans hv2.symm) ht2v
        · exact absurd h2 ht2_ne
      rcases hh_mem with hh | hh | hh | hh
      · rcases ht1_01 with h1 | h1 <;> rcases ht2_01 with h2 | h2
        · exact ht12 (h1.trans h2.symm)
        · exact hht1 (hh.trans h1.symm)
        · exact hht2 (hh.trans h2.symm)
        · exact ht12 (h1.trans h2.symm)
      · rcases ht1_01 with h1 | h1 <;> rcases ht2_01 with h2 | h2
        · exact ht12 (h1.trans h2.symm)
        · exact hht2 (hh.trans h2.symm)
        · exact hht1 (hh.trans h1.symm)
        · exact ht12 (h1.trans h2.symm)
      · exact hhv (hh.trans hv2.symm)
      · exact hhu (hh.trans hu3.symm)

/-- Single 17-vertex block forcing lemma (Mirzakhani 1996):
If a proper coloring of a block uses colors from `{c0, c1, c2, c3, f}` (pairwise distinct),
avoids `f` on all 12 outer vertices and on all 5 hubs, and omits the designated color at each
of the 12 outer vertices, we obtain a contradiction. -/
private lemma block_contra {c0 c1 c2 c3 f : ℕ}
    (h03 : c0 ≠ c3) (h12 : c1 ≠ c2) (h23 : c2 ≠ c3)
    (C : mirzakhani.Coloring ℕ)
    (ch u v w x hT t1 t2 hR r1 r2 hB b2 b1 hL l2 l1 : Fin 63)
    (e_cu : mirzakhani.Adj ch u) (e_cv : mirzakhani.Adj ch v)
    (e_cw : mirzakhani.Adj ch w) (e_cx : mirzakhani.Adj ch x)
    (e_uv : mirzakhani.Adj u v) (e_vw : mirzakhani.Adj v w)
    (e_wx : mirzakhani.Adj w x) (e_xu : mirzakhani.Adj x u)
    (e_ut1 : mirzakhani.Adj u t1) (e_t12 : mirzakhani.Adj t1 t2) (e_t2v : mirzakhani.Adj t2 v)
    (e_hTu : mirzakhani.Adj hT u) (e_hTv : mirzakhani.Adj hT v)
    (e_hTt1 : mirzakhani.Adj hT t1) (e_hTt2 : mirzakhani.Adj hT t2)
    (e_vr1 : mirzakhani.Adj v r1) (e_r12 : mirzakhani.Adj r1 r2) (e_r2w : mirzakhani.Adj r2 w)
    (e_hRv : mirzakhani.Adj hR v) (e_hRw : mirzakhani.Adj hR w)
    (e_hRr1 : mirzakhani.Adj hR r1) (e_hRr2 : mirzakhani.Adj hR r2)
    (e_wb2 : mirzakhani.Adj w b2) (e_b21 : mirzakhani.Adj b2 b1) (e_b1x : mirzakhani.Adj b1 x)
    (e_hBw : mirzakhani.Adj hB w) (e_hBx : mirzakhani.Adj hB x)
    (e_hBb2 : mirzakhani.Adj hB b2) (e_hBb1 : mirzakhani.Adj hB b1)
    (e_xl2 : mirzakhani.Adj x l2) (e_l21 : mirzakhani.Adj l2 l1) (e_l1u : mirzakhani.Adj l1 u)
    (e_hLx : mirzakhani.Adj hL x) (e_hLu : mirzakhani.Adj hL u)
    (e_hLl2 : mirzakhani.Adj hL l2) (e_hLl1 : mirzakhani.Adj hL l1)
    (all_in : ∀ z, C z = c0 ∨ C z = c1 ∨ C z = c2 ∨ C z = c3 ∨ C z = f)
    (no_f : ∀ z, z = ch ∨ z = u ∨ z = v ∨ z = w ∨ z = x ∨
                 z = hT ∨ z = t1 ∨ z = t2 ∨ z = hR ∨ z = r1 ∨ z = r2 ∨
                 z = hB ∨ z = b2 ∨ z = b1 ∨ z = hL ∨ z = l2 ∨ z = l1 → C z ≠ f)
    (fu : C u ≠ c0) (fv : C v ≠ c1) (fw : C w ≠ c2) (fx : C x ≠ c3)
    (ft1 : C t1 ≠ c2) (ft2 : C t2 ≠ c3)
    (fr1 : C r1 ≠ c3) (fr2 : C r2 ≠ c0)
    (fb2 : C b2 ≠ c0) (fb1 : C b1 ≠ c1)
    (fl2 : C l2 ≠ c1) (fl1 : C l1 ≠ c2) : False := by
  have in4 : ∀ z, (z = ch ∨ z = u ∨ z = v ∨ z = w ∨ z = x ∨
                   z = hT ∨ z = t1 ∨ z = t2 ∨ z = hR ∨ z = r1 ∨ z = r2 ∨
                   z = hB ∨ z = b2 ∨ z = b1 ∨ z = hL ∨ z = l2 ∨ z = l1) →
      C z = c0 ∨ C z = c1 ∨ C z = c2 ∨ C z = c3 := by
    intro z hz
    rcases all_in z with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h (no_f z hz)
  have rot1 : ∀ {a b c d x : ℕ}, (x = a ∨ x = b ∨ x = c ∨ x = d) → (x = b ∨ x = c ∨ x = d ∨ x = a) := by
    intro a b c d x hx; rcases hx with h|h|h|h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have dT := diamond_forces
    (in4 u (by simp)) (in4 v (by simp)) (in4 t1 (by simp)) (in4 t2 (by simp)) (in4 hT (by simp))
    fu fv ft1 ft2 (C.valid e_ut1) (C.valid e_t12) (C.valid e_t2v) (C.valid e_uv)
    (C.valid e_hTu) (C.valid e_hTv) (C.valid e_hTt1) (C.valid e_hTt2)
  have dR := diamond_forces
    (rot1 (in4 v (by simp))) (rot1 (in4 w (by simp))) (rot1 (in4 r1 (by simp)))
    (rot1 (in4 r2 (by simp))) (rot1 (in4 hR (by simp)))
    fv fw fr1 fr2 (C.valid e_vr1) (C.valid e_r12) (C.valid e_r2w) (C.valid e_vw)
    (C.valid e_hRv) (C.valid e_hRw) (C.valid e_hRr1) (C.valid e_hRr2)
  have dB := diamond_forces
    (rot1 (rot1 (in4 w (by simp)))) (rot1 (rot1 (in4 x (by simp)))) (rot1 (rot1 (in4 b2 (by simp))))
    (rot1 (rot1 (in4 b1 (by simp)))) (rot1 (rot1 (in4 hB (by simp))))
    fw fx fb2 fb1 (C.valid e_wb2) (C.valid e_b21) (C.valid e_b1x) (C.valid e_wx)
    (C.valid e_hBw) (C.valid e_hBx) (C.valid e_hBb2) (C.valid e_hBb1)
  have dL := diamond_forces
    (rot1 (rot1 (rot1 (in4 x (by simp))))) (rot1 (rot1 (rot1 (in4 u (by simp)))))
    (rot1 (rot1 (rot1 (in4 l2 (by simp))))) (rot1 (rot1 (rot1 (in4 l1 (by simp)))))
    (rot1 (rot1 (rot1 (in4 hL (by simp)))))
    fx fu fl2 fl1 (C.valid e_xl2) (C.valid e_l21) (C.valid e_l1u) (C.valid e_xu)
    (C.valid e_hLx) (C.valid e_hLu) (C.valid e_hLl2) (C.valid e_hLl1)
  have hch := in4 ch (by simp)
  have hu := in4 u (by simp)
  have hv := in4 v (by simp)
  have hw := in4 w (by simp)
  have hx := in4 x (by simp)
  have e1 := C.valid e_cu
  have e2 := C.valid e_cv
  have e3 := C.valid e_cw
  have e4 := C.valid e_cx
  have no_all4 : ¬((C u = c0 ∨ C v = c0 ∨ C w = c0 ∨ C x = c0) ∧
                    (C u = c1 ∨ C v = c1 ∨ C w = c1 ∨ C x = c1) ∧
                    (C u = c2 ∨ C v = c2 ∨ C w = c2 ∨ C x = c2) ∧
                    (C u = c3 ∨ C v = c3 ∨ C w = c3 ∨ C x = c3)) := by
    rintro ⟨a0, a1, a2, a3⟩
    rcases hch with hc | hc | hc | hc
    · rcases a0 with h | h | h | h
      · exact e1 (hc.trans h.symm)
      · exact e2 (hc.trans h.symm)
      · exact e3 (hc.trans h.symm)
      · exact e4 (hc.trans h.symm)
    · rcases a1 with h | h | h | h
      · exact e1 (hc.trans h.symm)
      · exact e2 (hc.trans h.symm)
      · exact e3 (hc.trans h.symm)
      · exact e4 (hc.trans h.symm)
    · rcases a2 with h | h | h | h
      · exact e1 (hc.trans h.symm)
      · exact e2 (hc.trans h.symm)
      · exact e3 (hc.trans h.symm)
      · exact e4 (hc.trans h.symm)
    · rcases a3 with h | h | h | h
      · exact e1 (hc.trans h.symm)
      · exact e2 (hc.trans h.symm)
      · exact e3 (hc.trans h.symm)
      · exact e4 (hc.trans h.symm)
  apply no_all4
  rcases hu with h|h|h|h
  · exact absurd h fu
  · -- u = c1 -> x = c0 -> w = c3 -> v = c2
    have hx0 := dL.2 h
    have hw3 := dB.2 hx0
    have hv2 := dR.2 hw3
    exact ⟨Or.inr (Or.inr (Or.inr hx0)), Or.inl h, Or.inr (Or.inl hv2), Or.inr (Or.inr (Or.inl hw3))⟩
  · -- u = c2 -> v = c3 -> w = c0 -> x = c1
    have hv_ne2 : C v ≠ c2 := fun h2 => h12 ((dT.2 h2).symm.trans h)
    have hx_ne2 : C x ≠ c2 := fun h2 => h23 (h.symm.trans (dL.1 h2))
    have hv_ne0 : C v ≠ c0 := fun h0 => hx_ne2 (dB.1 (dR.1 h0))
    have hv3 : C v = c3 := by rcases hv with hv'|hv'|hv'|hv' <;> tauto
    have hw_ne3 : C w ≠ c3 := fun h3 => h23 ((dR.2 h3).symm.trans hv3)
    have hw_ne1 : C w ≠ c1 := fun h1 => hx_ne2 (dB.1 h1)
    have hw0 : C w = c0 := by rcases hw with hw'|hw'|hw'|hw' <;> tauto
    have hx_ne0 : C x ≠ c0 := fun h0 => h03 (hw0.symm.trans (dB.2 h0))
    have hx1 : C x = c1 := by rcases hx with hx'|hx'|hx'|hx' <;> tauto
    exact ⟨Or.inr (Or.inr (Or.inl hw0)), Or.inr (Or.inr (Or.inr hx1)), Or.inl h, Or.inr (Or.inl hv3)⟩
  · -- u = c3 -> v = c0 -> w = c1 -> x = c2
    have hv0 := dT.1 h
    have hw1 := dR.1 hv0
    have hx2 := dB.1 hw1
    exact ⟨Or.inr (Or.inl hv0), Or.inr (Or.inr (Or.inl hw1)), Or.inr (Or.inr (Or.inr hx2)), Or.inl h⟩

/-- The forbidden color in `{0, 1, 2, 3, 4}` for each of the 63 vertices of Mirzakhani's graph. -/
def forbColor : Fin 63 → ℕ
  | ⟨0, _⟩  => 2 | ⟨1, _⟩  => 3 | ⟨2, _⟩  => 2 | ⟨3, _⟩  => 3 | ⟨4, _⟩  => 2
  | ⟨5, _⟩  => 1 | ⟨6, _⟩  => 4 | ⟨7, _⟩  => 1 | ⟨8, _⟩  => 3 | ⟨9, _⟩  => 2
  | ⟨10, _⟩ => 3 | ⟨11, _⟩ => 4 | ⟨12, _⟩ => 1 | ⟨13, _⟩ => 4 | ⟨14, _⟩ => 0
  | ⟨15, _⟩ => 4 | ⟨16, _⟩ => 3 | ⟨17, _⟩ => 2 | ⟨18, _⟩ => 3 | ⟨19, _⟩ => 1
  | ⟨20, _⟩ => 3 | ⟨21, _⟩ => 4 | ⟨22, _⟩ => 0 | ⟨23, _⟩ => 4 | ⟨24, _⟩ => 0
  | ⟨25, _⟩ => 4 | ⟨26, _⟩ => 2 | ⟨27, _⟩ => 1 | ⟨28, _⟩ => 2 | ⟨29, _⟩ => 0
  | ⟨30, _⟩ => 4 | ⟨31, _⟩ => 0 | ⟨32, _⟩ => 1 | ⟨33, _⟩ => 2 | ⟨34, _⟩ => 1
  | ⟨35, _⟩ => 3 | ⟨36, _⟩ => 1 | ⟨37, _⟩ => 0 | ⟨38, _⟩ => 4 | ⟨39, _⟩ => 0
  | ⟨40, _⟩ => 4 | ⟨41, _⟩ => 0
  | ⟨42, _⟩ => 0 | ⟨43, _⟩ => 0 | ⟨44, _⟩ => 0 | ⟨45, _⟩ => 0 | ⟨46, _⟩ => 0
  | ⟨47, _⟩ => 1 | ⟨48, _⟩ => 1 | ⟨49, _⟩ => 1 | ⟨50, _⟩ => 1 | ⟨51, _⟩ => 1
  | ⟨52, _⟩ => 2 | ⟨53, _⟩ => 2 | ⟨54, _⟩ => 2 | ⟨55, _⟩ => 2 | ⟨56, _⟩ => 2
  | ⟨57, _⟩ => 3 | ⟨58, _⟩ => 3 | ⟨59, _⟩ => 3 | ⟨60, _⟩ => 3 | ⟨61, _⟩ => 3
  | ⟨62, _⟩ => 4
  | ⟨n + 63, h⟩ => absurd h (by omega)

/-- The explicit 4-list assignment `L(v) = {0, 1, 2, 3, 4} \ {forbColor v}`. -/
def mirzakhaniLists (v : Fin 63) : Finset ℕ :=
  (Finset.range 5).erase (forbColor v)

lemma forbColor_lt (v : Fin 63) : forbColor v < 5 := by
  fin_cases v <;> decide

lemma mirzakhaniLists_card (v : Fin 63) : (mirzakhaniLists v).card = 4 := by
  unfold mirzakhaniLists
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (forbColor_lt v)), Finset.card_range]

/-- Mirzakhani's 63-vertex planar graph is NOT 4-choosable. -/
theorem not_isKChoosable_four : ¬ mirzakhani.IsKChoosable 4 := by
  intro h4
  obtain ⟨C, hC⟩ := h4 mirzakhaniLists mirzakhaniLists_card
  have hmem : ∀ v, C v < 5 ∧ C v ≠ forbColor v := by
    intro v
    have hv := hC v
    unfold mirzakhaniLists at hv
    exact ⟨Finset.mem_range.mp (Finset.mem_of_mem_erase hv), Finset.ne_of_mem_erase hv⟩
  have h_inf := hmem (62 : Fin 63)
  have h62 : forbColor (62 : Fin 63) = 4 := rfl
  rw [h62] at h_inf
  have h_inf_cases : C (62 : Fin 63) = 0 ∨ C (62 : Fin 63) = 1 ∨
                     C (62 : Fin 63) = 2 ∨ C (62 : Fin 63) = 3 := by omega
  rcases h_inf_cases with hc0 | hc1 | hc2 | hc3
  · exact block_contra (c0 := 2) (c1 := 1) (c2 := 3) (c3 := 4) (f := 0)
      (by omega) (by omega) (by omega) C
      44 9 12 3 6 45 10 11 46 13 2 43 4 5 42 7 8
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun z => by have := (hmem z).1; omega)
      (fun z hz => by
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        all_goals first
          | (exact (hmem _).2)
          | (intro h; exact C.valid (by decide : mirzakhani.Adj 62 _) (hc0.trans h.symm)))
      (hmem 9).2 (hmem 12).2 (hmem 3).2 (hmem 6).2
      (hmem 10).2 (hmem 11).2 (hmem 13).2 (hmem 2).2
      (hmem 4).2 (hmem 5).2 (hmem 7).2 (hmem 8).2
  · exact block_contra (c0 := 0) (c1 := 2) (c2 := 4) (c3 := 3) (f := 1)
      (by omega) (by omega) (by omega) C
      49 14 17 40 1 50 15 16 51 18 39 48 41 0 47 2 13
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun z => by have := (hmem z).1; omega)
      (fun z hz => by
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        all_goals first
          | (exact (hmem _).2)
          | (intro h; exact C.valid (by decide : mirzakhani.Adj 62 _) (hc1.trans h.symm)))
      (hmem 14).2 (hmem 17).2 (hmem 40).2 (hmem 1).2
      (hmem 15).2 (hmem 16).2 (hmem 18).2 (hmem 39).2
      (hmem 41).2 (hmem 0).2 (hmem 2).2 (hmem 13).2
  · exact block_contra (c0 := 1) (c1 := 0) (c2 := 3) (c3 := 4) (f := 2)
      (by omega) (by omega) (by omega) C
      54 19 22 35 38 55 20 21 56 23 34 53 36 37 52 39 18
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun z => by have := (hmem z).1; omega)
      (fun z hz => by
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        all_goals first
          | (exact (hmem _).2)
          | (intro h; exact C.valid (by decide : mirzakhani.Adj 62 _) (hc2.trans h.symm)))
      (hmem 19).2 (hmem 22).2 (hmem 35).2 (hmem 38).2
      (hmem 20).2 (hmem 21).2 (hmem 23).2 (hmem 34).2
      (hmem 36).2 (hmem 37).2 (hmem 39).2 (hmem 18).2
  · exact block_contra (c0 := 0) (c1 := 1) (c2 := 4) (c3 := 2) (f := 3)
      (by omega) (by omega) (by omega) C
      59 24 27 30 33 60 25 26 61 28 29 58 31 32 57 34 23
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun z => by have := (hmem z).1; omega)
      (fun z hz => by
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        all_goals first
          | (exact (hmem _).2)
          | (intro h; exact C.valid (by decide : mirzakhani.Adj 62 _) (hc3.trans h.symm)))
      (hmem 24).2 (hmem 27).2 (hmem 30).2 (hmem 33).2
      (hmem 25).2 (hmem 26).2 (hmem 28).2 (hmem 29).2
      (hmem 31).2 (hmem 32).2 (hmem 34).2 (hmem 23).2

/-- Monotonicity of `IsKChoosable`: if `G` is not `m`-choosable and `k ≤ m`, then `G` is
not `k`-choosable. -/
lemma not_isKChoosable_of_le {V : Type*} {G : SimpleGraph V} {k m : ℕ}
    (hkm : k ≤ m) (hm : ¬ G.IsKChoosable m) : ¬ G.IsKChoosable k := by
  intro hk
  apply hm
  intro L hL
  have hex : ∀ v, ∃ S : Finset ℕ, S ⊆ L v ∧ S.card = k := fun v =>
    Finset.exists_subset_card_eq (hkm.trans_eq (hL v).symm)
  choose S hS_sub hS_card using hex
  obtain ⟨C, hC⟩ := hk S hS_card
  exact ⟨C, fun v => hS_sub v (hC v)⟩

end Erdos631
