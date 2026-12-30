module

public import Erdos631.Graph

@[expose] public section

namespace Erdos631

/-- Peeling rank: we color `62` first (rank 0), then `41, 40, ..., 0` (ranks 1..42),
then the 20 hubs `42..61` (ranks 43..62). Every vertex has at most 4 earlier neighbors! -/
private def peelRank (u : Fin 63) : Nat :=
  if u.val = 62 then 0
  else if u.val < 42 then 42 - u.val
  else u.val + 1

private lemma peelRank_inj : Function.Injective peelRank := by
  intro u v h
  unfold peelRank at h
  ext
  split_ifs at h <;> omega

/-- Every outer vertex `v < 42` has at most 3 neighbors in `{u < 42 | v < u}`. -/
private lemma outer_later_deg_le_three :
    ∀ v : Fin 42,
      ((Finset.univ : Finset (Fin 42)).filter (fun u => v.val < u.val ∧ nhAdjOrdered v.val u.val)).card ≤ 3 := by
  decide

/-- Every vertex of `mirzakhani` has at most 4 neighbors of strictly smaller `peelRank`. -/
private lemma earlier_nbrs_card_le_four (u : Fin 63) :
    ((Finset.univ : Finset (Fin 63)).filter
      (fun v => peelRank v < peelRank u ∧ mirzakhani.Adj u v)).card ≤ 4 := by
  by_cases h62 : u.val = 62
  · have : peelRank u = 0 := by simp [peelRank, h62]
    have hemp : (Finset.univ.filter fun v : Fin 63 => peelRank v < peelRank u ∧ mirzakhani.Adj u v) = ∅ := by
      ext v; simp [this]
    simp [hemp]
  · by_cases hu : u.val < 42
    · -- Earlier neighbors of outer vertex `u` are a subset of `{62} ∪ {v < 42 | u < v ∧ nhAdjOrdered u v}`
      let S : Finset (Fin 63) :=
        insert (62 : Fin 63)
          (((Finset.univ : Finset (Fin 42)).filter
              (fun v => u.val < v.val ∧ nhAdjOrdered u.val v.val)).map
            ⟨fun v : Fin 42 => (⟨v.val, by omega⟩ : Fin 63),
              fun _ _ h => Fin.ext (congrArg (fun x : Fin 63 => x.val) h)⟩)
      have hsub : (Finset.univ.filter fun v : Fin 63 => peelRank v < peelRank u ∧ mirzakhani.Adj u v) ⊆ S := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hv with ⟨hr, hadj⟩
        · by_cases hv62 : v.val = 62
          · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hv62))
          · have hv42 : v.val < 42 := by
              unfold peelRank at hr
              split_ifs at hr <;> omega
            have huv : u.val < v.val := by
              unfold peelRank at hr
              simp [h62, hu, hv62, hv42] at hr
              omega
            have hnh : nhAdjOrdered u.val v.val = true := by
              have := (adj_outer_iff u v hu hv42).mp hadj
              unfold nhAdj at this
              simpa [huv] using this
            refine Finset.mem_insert.mpr (Or.inr ?_)
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨v.val, hv42⟩, ⟨huv, hnh⟩, Fin.ext rfl⟩
      calc _ ≤ S.card := Finset.card_le_card hsub
        _ ≤ (((Finset.univ : Finset (Fin 42)).filter
              (fun v => u.val < v.val ∧ nhAdjOrdered u.val v.val)).map _).card + 1 :=
            Finset.card_insert_le _ _
        _ = ((Finset.univ : Finset (Fin 42)).filter
              (fun v => u.val < v.val ∧ nhAdjOrdered u.val v.val)).card + 1 := by
            rw [Finset.card_map]
        _ ≤ 3 + 1 := Nat.add_le_add_right (outer_later_deg_le_three ⟨u.val, hu⟩) 1
        _ = 4 := rfl
    · -- Hub vertex `u = 42 + h`: all neighbors lie in its 4-element `hubQuadData h`
      let h : Fin 20 := ⟨u.val - 42, by omega⟩
      have hsort : (hubQuadData h).1 < (hubQuadData h).2.1 ∧
          (hubQuadData h).2.1 < (hubQuadData h).2.2.1 ∧
          (hubQuadData h).2.2.1 < (hubQuadData h).2.2.2 ∧
          (hubQuadData h).2.2.2 < 42 := hubQuadData_sorted h
      let v0 : Fin 63 := ⟨(hubQuadData h).1, by omega⟩
      let v1 : Fin 63 := ⟨(hubQuadData h).2.1, by omega⟩
      let v2 : Fin 63 := ⟨(hubQuadData h).2.2.1, by omega⟩
      let v3 : Fin 63 := ⟨(hubQuadData h).2.2.2, by omega⟩
      let S : Finset (Fin 63) := {v0, v1, v2, v3}
      have hsub : (Finset.univ.filter fun v : Fin 63 => peelRank v < peelRank u ∧ mirzakhani.Adj u v) ⊆ S := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hv42 : v.val < 42 := by
          by_contra hge
          push Not at hge
          exact not_adj_hub_hub u v (by omega) hge hv.2
        have hu_eq : u = ⟨42 + h.val, by omega⟩ := Fin.ext (by dsimp [h]; omega)
        rw [hu_eq] at hv
        have hq := (adj_hub_outer_iff h v hv42).mp hv.2
        unfold inHubQuad at hq
        simp only [Bool.or_eq_true, beq_iff_eq] at hq
        simp only [S, v0, v1, v2, v3, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        tauto
      calc _ ≤ S.card := Finset.card_le_card hsub
        _ ≤ ({v1, v2, v3} : Finset (Fin 63)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({v2, v3} : Finset (Fin 63)).card + 1) + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ((({v3} : Finset (Fin 63)).card + 1) + 1) + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = 4 := by simp

/-- Mirzakhani's 63-vertex planar graph is 5-choosable (in fact 4-degenerate!). -/
theorem isKChoosable_five : mirzakhani.IsKChoosable 5 := by
  intro L hL
  -- Strong induction on `r : ℕ` constructing a valid partial coloring of `{u | peelRank u < r}`
  have hbuild : ∀ r : ℕ, ∃ f : Fin 63 → ℕ,
      (∀ u, peelRank u < r → f u ∈ L u) ∧
      (∀ u v, peelRank u < r → peelRank v < r → mirzakhani.Adj u v → f u ≠ f v) := by
    intro r
    induction r with
    | zero => exact ⟨fun _ => 0, fun _ h => by omega, fun _ _ h => by omega⟩
    | succ r ih =>
      obtain ⟨f, hf_mem, hf_prop⟩ := ih
      by_cases hex : ∃ u : Fin 63, peelRank u = r
      · obtain ⟨u, hu⟩ := hex
        let earlier := (Finset.univ : Finset (Fin 63)).filter
          (fun v => peelRank v < peelRank u ∧ mirzakhani.Adj u v)
        let used := earlier.image f
        have hused_le : used.card ≤ 4 :=
          (Finset.card_image_le).trans (earlier_nbrs_card_le_four u)
        have havail : (L u \ used).Nonempty := by
          apply Finset.card_pos.mp
          have := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := L u) (s₂ := used))
          have h1 : (L u \ used).card + used.card ≥ (L u).card := by
            have := Finset.le_card_sdiff used (L u)
            omega
          have h2 := hL u
          omega
        obtain ⟨c, hc⟩ := havail
        rw [Finset.mem_sdiff] at hc
        refine ⟨Function.update f u c, ?_, ?_⟩
        · intro w hw
          by_cases hwu : w = u
          · subst hwu; simpa using hc.1
          · rw [Function.update_of_ne hwu]
            have hlt : peelRank w < r := by
              have hne : peelRank w ≠ r := fun h => hwu (peelRank_inj (h.trans hu.symm))
              omega
            exact hf_mem w hlt
        · intro a b ha hb hab
          by_cases hau : a = u
          · subst hau
            have hbu : b ≠ a := hab.ne'
            have hlt : peelRank b < r := by
              have hne : peelRank b ≠ r := fun h => hbu (peelRank_inj (h.trans hu.symm))
              omega
            rw [Function.update_self, Function.update_of_ne hbu]
            intro hEq
            apply hc.2
            exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hab⟩, hEq.symm⟩
          · by_cases hbu : b = u
            · subst hbu
              have hlt : peelRank a < r := by
                have hne : peelRank a ≠ r := fun h => hau (peelRank_inj (h.trans hu.symm))
                omega
              rw [Function.update_of_ne hau, Function.update_self]
              intro hEq
              apply hc.2
              exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hab.symm⟩, hEq⟩
            · rw [Function.update_of_ne hau, Function.update_of_ne hbu]
              have hla : peelRank a < r := by
                have hne : peelRank a ≠ r := fun h => hau (peelRank_inj (h.trans hu.symm))
                omega
              have hlb : peelRank b < r := by
                have hne : peelRank b ≠ r := fun h => hbu (peelRank_inj (h.trans hu.symm))
                omega
              exact hf_prop a b hla hlb hab
      · refine ⟨f, ?_, ?_⟩
        · intro w hw
          have hne : peelRank w ≠ r := fun h => hex ⟨w, h⟩
          exact hf_mem w (by omega)
        · intro a b ha hb hab
          have hna : peelRank a ≠ r := fun h => hex ⟨a, h⟩
          have hnb : peelRank b ≠ r := fun h => hex ⟨b, h⟩
          exact hf_prop a b (by omega) (by omega) hab
  obtain ⟨f, hf_mem, hf_prop⟩ := hbuild 63
  have hr_lt : ∀ u : Fin 63, peelRank u < 63 := by
    intro u; unfold peelRank; split_ifs <;> omega
  exact ⟨SimpleGraph.Coloring.mk f (fun hab => hf_prop _ _ (hr_lt _) (hr_lt _) hab),
    fun u => hf_mem u (hr_lt u)⟩

end Erdos631
