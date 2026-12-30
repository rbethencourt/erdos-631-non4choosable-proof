module

public import Erdos631.Graph

@[expose] public section

namespace Erdos631

/-! ## Elementary affine separation in `ℝ²` (zero topology) -/

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Map integer coordinates `(x, y)` to `EuclideanSpace ℝ (Fin 2)`. -/
private def mkPt (p : Int × Int) : R2 :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

@[simp] private lemma mkPt_zero (p : Int × Int) : mkPt p 0 = (p.1 : ℝ) := rfl
@[simp] private lemma mkPt_one (p : Int × Int) : mkPt p 1 = (p.2 : ℝ) := rfl

/-- Integer 2D cross product / orientation test. -/
private def orientZ (a b c : Int × Int) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Evaluate an integer affine functional `α * x + β * y + γ` on `R2`. -/
private def evalAff (α β γ : Int) (p : R2) : ℝ :=
  (α : ℝ) * p 0 + (β : ℝ) * p 1 + (γ : ℝ)

private lemma evalAff_mkPt (α β γ : Int) (p : Int × Int) :
    evalAff α β γ (mkPt p) = ((α * p.1 + β * p.2 + γ : Int) : ℝ) := by
  simp [evalAff]

private lemma evalAff_comb (α β γ : Int) {s t : ℝ} (hst : s + t = 1) (a b : R2) :
    evalAff α β γ (s • a + t • b) = s * evalAff α β γ a + t * evalAff α β γ b := by
  simp only [evalAff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination -(γ : ℝ) * hst

private lemma orient_as_aff (a b : Int × Int) :
    ∃ α β γ : Int, ∀ c : Int × Int, α * c.1 + β * c.2 + γ = orientZ a b c :=
  ⟨-(b.2 - a.2), b.1 - a.1, (b.2 - a.2) * a.1 - (b.1 - a.1) * a.2, fun c => by
    unfold orientZ; ring⟩

private lemma mem_seg_eq_of_nonpos {α β γ : Int} {a b x : R2}
    (hx : x ∈ segment ℝ a b)
    (ha : evalAff α β γ a ≤ 0) (hb : evalAff α β γ b ≤ 0)
    (hneg : evalAff α β γ a < 0 ∨ evalAff α β γ b < 0)
    (hx0 : evalAff α β γ x = 0) :
    (evalAff α β γ a = 0 ∧ x = a) ∨ (evalAff α β γ b = 0 ∧ x = b) := by
  rcases hx with ⟨s, t, hs, ht, hst, rfl⟩
  rw [evalAff_comb α β γ hst] at hx0
  rcases hneg with hlt | hlt
  · have hsa : s = 0 := by nlinarith
    have ht1 : t = 1 := by linarith
    right; exact ⟨by nlinarith, by simp [hsa, ht1]⟩
  · have htb : t = 0 := by nlinarith
    have hs1 : s = 1 := by linarith
    left; exact ⟨by nlinarith, by simp [hs1, htb]⟩

private lemma mem_seg_eq_of_nonneg {α β γ : Int} {a b x : R2}
    (hx : x ∈ segment ℝ a b)
    (ha : 0 ≤ evalAff α β γ a) (hb : 0 ≤ evalAff α β γ b)
    (hpos : 0 < evalAff α β γ a ∨ 0 < evalAff α β γ b)
    (hx0 : evalAff α β γ x = 0) :
    (evalAff α β γ a = 0 ∧ x = a) ∨ (evalAff α β γ b = 0 ∧ x = b) := by
  rcases hx with ⟨s, t, hs, ht, hst, rfl⟩
  rw [evalAff_comb α β γ hst] at hx0
  rcases hpos with hgt | hgt
  · have hsa : s = 0 := by nlinarith
    have ht1 : t = 1 := by linarith
    right; exact ⟨by nlinarith, by simp [hsa, ht1]⟩
  · have htb : t = 0 := by nlinarith
    have hs1 : s = 1 := by linarith
    left; exact ⟨by nlinarith, by simp [hs1, htb]⟩

private lemma evalAff_nonpos_of_mem_seg {α β γ : Int} {a b x : R2}
    (hx : x ∈ segment ℝ a b) (ha : evalAff α β γ a ≤ 0) (hb : evalAff α β γ b ≤ 0) :
    evalAff α β γ x ≤ 0 := by
  rcases hx with ⟨s, t, hs, ht, hst, rfl⟩
  rw [evalAff_comb α β γ hst]
  nlinarith

private lemma evalAff_nonneg_of_mem_seg {α β γ : Int} {a b x : R2}
    (hx : x ∈ segment ℝ a b) (ha : 0 ≤ evalAff α β γ a) (hb : 0 ≤ evalAff α β γ b) :
    0 ≤ evalAff α β γ x := by
  rcases hx with ⟨s, t, hs, ht, hst, rfl⟩
  rw [evalAff_comb α β γ hst]
  nlinarith

/-! ## Explicit integer parabola embedding of Mirzakhani's graph -/

/-- Exact integer coordinates:
- outer vertex `k < 42`: `(4*k, -4*k^2)` (strictly concave parabola),
- hub `42 + h`: exact centroid `(i0+i1+i2+i3, -(i0^2+i1^2+i2^2+i3^2))` of its 4 corners,
- universal vertex `62`: `(80, 4000)`. -/
private def mCoord (u : Fin 63) : Int × Int :=
  if u.val < 42 then
    (4 * (u.val : Int), -4 * (u.val : Int) * (u.val : Int))
  else if h : 42 ≤ u.val ∧ u.val < 62 then
    let q := hubQuadData ⟨u.val - 42, by omega⟩
    ((q.1 : Int) + q.2.1 + q.2.2.1 + q.2.2.2,
     -((q.1 : Int) * q.1 + (q.2.1 : Int) * q.2.1 + (q.2.2.1 : Int) * q.2.2.1 + (q.2.2.2 : Int) * q.2.2.2))
  else
    (80, 4000)

private def mPt (u : Fin 63) : R2 := mkPt (mCoord u)

private lemma mCoord_of_lt42 (u : Fin 63) (hu : u.val < 42) :
    mCoord u = (4 * (u.val : Int), -4 * (u.val : Int) * (u.val : Int)) := by
  simp [mCoord, hu]

private lemma mCoord_of_hub (h : Fin 20) :
    let q := hubQuadData h
    mCoord ⟨42 + h.val, by omega⟩ =
      ((q.1 : Int) + q.2.1 + q.2.2.1 + q.2.2.2,
       -((q.1 : Int) * q.1 + (q.2.1 : Int) * q.2.1 + (q.2.2.1 : Int) * q.2.2.1 + (q.2.2.2 : Int) * q.2.2.2)) := by
  simp [mCoord, show ¬(42 + h.val < 42) by omega, show 42 ≤ 42 + h.val ∧ 42 + h.val < 62 by omega]

private lemma mCoord_of_inf (u : Fin 63) (hu : u.val = 62) : mCoord u = (80, 4000) := by
  simp [mCoord, hu]

/-- Helper: integer parabola orientation for any three outer vertices `a, b, c`. -/
private lemma orientZ_parabola (a b c : Fin 63) (ha : a.val < 42) (hb : b.val < 42) (hc : c.val < 42) :
    orientZ (mCoord a) (mCoord b) (mCoord c) =
      -16 * ((b.val : Int) - a.val) * ((c.val : Int) - b.val) * ((c.val : Int) - a.val) := by
  rw [mCoord_of_lt42 a ha, mCoord_of_lt42 b hb, mCoord_of_lt42 c hc]
  unfold orientZ; ring

/-- Tangent functional at outer vertex `j`: `t_j(x, y) = 2j*x + y - 4*j^2`. -/
private def tangVal (j : Nat) (p : Int × Int) : Int :=
  2 * (j : Int) * p.1 + 1 * p.2 + (-4 * (j : Int) * j)

private lemma tangVal_outer (j : Nat) (u : Fin 63) (hu : u.val < 42) :
    tangVal j (mCoord u) = -4 * ((u.val : Int) - j) ^ 2 := by
  unfold tangVal
  rw [mCoord_of_lt42 u hu]; ring

private lemma tangVal_inf_pos (j : Nat) (hj : j < 42) (u : Fin 63) (hu : u.val = 62) :
    0 < tangVal j (mCoord u) := by
  unfold tangVal
  rw [mCoord_of_inf u hu]
  have h0 : (0 : Int) ≤ j := by omega
  have h1 : (j : Int) < 42 := by omega
  nlinarith

private lemma tangVal_hub_neg (j : Nat) (h : Fin 20) :
    tangVal j (mCoord ⟨42 + h.val, by omega⟩) < 0 := by
  unfold tangVal
  rw [mCoord_of_hub h]
  have hs := hubQuadData_sorted h
  have hEq : 2 * (j : Int) * ((hubQuadData h).1 + (hubQuadData h).2.1 + (hubQuadData h).2.2.1 + (hubQuadData h).2.2.2) +
      1 * (-(((hubQuadData h).1 : Int) * (hubQuadData h).1 + ((hubQuadData h).2.1 : Int) * (hubQuadData h).2.1 +
             ((hubQuadData h).2.2.1 : Int) * (hubQuadData h).2.2.1 + ((hubQuadData h).2.2.2 : Int) * (hubQuadData h).2.2.2)) +
      (-4 * (j : Int) * j) =
      -((((hubQuadData h).1 : Int) - j) ^ 2 + (((hubQuadData h).2.1 : Int) - j) ^ 2 +
        (((hubQuadData h).2.2.1 : Int) - j) ^ 2 + (((hubQuadData h).2.2.2 : Int) - j) ^ 2) := by
    ring
  rw [hEq]
  have h01 : (hubQuadData h).1 ≠ (hubQuadData h).2.1 := by omega
  by_cases hj0 : (hubQuadData h).1 = j
  · have : ((hubQuadData h).2.1 : Int) - j ≠ 0 := by omega
    have hpos : 0 < (((hubQuadData h).2.1 : Int) - j) ^ 2 := by positivity
    nlinarith [sq_nonneg (((hubQuadData h).1 : Int) - j),
               sq_nonneg (((hubQuadData h).2.2.1 : Int) - j),
               sq_nonneg (((hubQuadData h).2.2.2 : Int) - j)]
  · have : ((hubQuadData h).1 : Int) - j ≠ 0 := by omega
    have hpos : 0 < (((hubQuadData h).1 : Int) - j) ^ 2 := by positivity
    nlinarith [sq_nonneg (((hubQuadData h).2.1 : Int) - j),
               sq_nonneg (((hubQuadData h).2.2.1 : Int) - j),
               sq_nonneg (((hubQuadData h).2.2.2 : Int) - j)]

private lemma tangVal_other_neg (j : Nat) (v : Fin 63) (hvj : v.val ≠ j) (hv62 : v.val ≠ 62) :
    tangVal j (mCoord v) < 0 := by
  by_cases hv42 : v.val < 42
  · rw [tangVal_outer j v hv42]
    have : (v.val : Int) - j ≠ 0 := by omega
    have hpos : 0 < ((v.val : Int) - j) ^ 2 := by positivity
    linarith
  · have hv_eq : v = ⟨42 + (v.val - 42), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hv_eq]
    exact tangVal_hub_neg j ⟨v.val - 42, by omega⟩

private lemma hubCoord_inj :
    ∀ a b : Fin 20, mCoord ⟨42 + a.val, by omega⟩ = mCoord ⟨42 + b.val, by omega⟩ → a = b := by
  decide

/-- Injectivity of `mCoord` (and hence `mPt`). -/
private lemma mCoord_inj : Function.Injective mCoord := by
  intro u v h
  by_cases hu : u.val < 42
  · by_cases hv : v.val < 42
    · have hfst := congrArg Prod.fst h
      rw [mCoord_of_lt42 u hu, mCoord_of_lt42 v hv] at hfst
      exact Fin.ext (by omega)
    · exfalso
      have h0 : tangVal u.val (mCoord u) = 0 := by rw [tangVal_outer u.val u hu]; ring
      rw [h] at h0
      by_cases hv62 : v.val = 62
      · have := tangVal_inf_pos u.val hu v hv62; omega
      · have := tangVal_other_neg u.val v (by omega) hv62; omega
  · by_cases hv : v.val < 42
    · exfalso
      have h0 : tangVal v.val (mCoord v) = 0 := by rw [tangVal_outer v.val v hv]; ring
      rw [← h] at h0
      by_cases hu62 : u.val = 62
      · have := tangVal_inf_pos v.val hv u hu62; omega
      · have := tangVal_other_neg v.val u (by omega) hu62; omega
    · by_cases hu62 : u.val = 62
      · by_cases hv62 : v.val = 62
        · exact Fin.ext (by omega)
        · exfalso
          have h1 := tangVal_inf_pos 0 (by omega) u hu62
          have h2 := tangVal_other_neg 0 v (by omega) hv62
          rw [h] at h1; omega
      · by_cases hv62 : v.val = 62
        · exfalso
          have h1 := tangVal_inf_pos 0 (by omega) v hv62
          have h2 := tangVal_other_neg 0 u (by omega) hu62
          rw [← h] at h1; omega
        · have hu_eq : u = ⟨42 + (u.val - 42), by omega⟩ := Fin.ext (by dsimp; omega)
          have hv_eq : v = ⟨42 + (v.val - 42), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hu_eq, hv_eq] at h
          have heq := congrArg Fin.val (hubCoord_inj ⟨u.val - 42, by omega⟩ ⟨v.val - 42, by omega⟩ h)
          dsimp at heq
          exact Fin.ext (by omega)

private lemma mPt_inj : Function.Injective mPt := by
  intro u v h
  apply mCoord_inj
  have h0 := congrArg (fun p : R2 => p 0) h
  have h1 := congrArg (fun p : R2 => p 1) h
  simp only [mPt, mkPt_zero, mkPt_one, Int.cast_inj] at h0 h1
  exact Prod.ext h0 h1

/-- Reusable clean affine separation lemma. -/
private lemma mSeg_inter_of_sep {α β γ : Int} {a b c d : Fin 63} {x : R2}
    (hx1 : x ∈ segment ℝ (mPt a) (mPt b))
    (hx2 : x ∈ segment ℝ (mPt c) (mPt d))
    (ha : α * (mCoord a).1 + β * (mCoord a).2 + γ ≤ 0)
    (hb : α * (mCoord b).1 + β * (mCoord b).2 + γ ≤ 0)
    (hneg : α * (mCoord a).1 + β * (mCoord a).2 + γ < 0 ∨ α * (mCoord b).1 + β * (mCoord b).2 + γ < 0)
    (hc : 0 ≤ α * (mCoord c).1 + β * (mCoord c).2 + γ)
    (hd : 0 ≤ α * (mCoord d).1 + β * (mCoord d).2 + γ)
    (hpos : 0 < α * (mCoord c).1 + β * (mCoord c).2 + γ ∨ 0 < α * (mCoord d).1 + β * (mCoord d).2 + γ) :
    ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = mPt v := by
  have ha' : evalAff α β γ (mPt a) ≤ 0 := by unfold mPt; rw [evalAff_mkPt]; exact_mod_cast ha
  have hb' : evalAff α β γ (mPt b) ≤ 0 := by unfold mPt; rw [evalAff_mkPt]; exact_mod_cast hb
  have hc' : 0 ≤ evalAff α β γ (mPt c) := by unfold mPt; rw [evalAff_mkPt]; exact_mod_cast hc
  have hd' : 0 ≤ evalAff α β γ (mPt d) := by unfold mPt; rw [evalAff_mkPt]; exact_mod_cast hd
  have hneg' : evalAff α β γ (mPt a) < 0 ∨ evalAff α β γ (mPt b) < 0 := by
    rcases hneg with h|h <;> [left; right] <;> unfold mPt <;> rw [evalAff_mkPt] <;> exact_mod_cast h
  have hpos' : 0 < evalAff α β γ (mPt c) ∨ 0 < evalAff α β γ (mPt d) := by
    rcases hpos with h|h <;> [left; right] <;> unfold mPt <;> rw [evalAff_mkPt] <;> exact_mod_cast h
  have hx0 : evalAff α β γ x = 0 :=
    le_antisymm (evalAff_nonpos_of_mem_seg hx1 ha' hb') (evalAff_nonneg_of_mem_seg hx2 hc' hd')
  rcases mem_seg_eq_of_nonpos hx1 ha' hb' hneg' hx0 with ⟨_, hxa⟩ | ⟨_, hxb⟩ <;>
  rcases mem_seg_eq_of_nonneg hx2 hc' hd' hpos' hx0 with ⟨_, hxc⟩ | ⟨_, hxd⟩
  · exact ⟨a, Or.inl rfl, Or.inl (mPt_inj (hxa.symm.trans hxc)), hxa⟩
  · exact ⟨a, Or.inl rfl, Or.inr (mPt_inj (hxa.symm.trans hxd)), hxa⟩
  · exact ⟨b, Or.inr rfl, Or.inl (mPt_inj (hxb.symm.trans hxc)), hxb⟩
  · exact ⟨b, Or.inr rfl, Or.inr (mPt_inj (hxb.symm.trans hxd)), hxb⟩

/-- Helper: if `x ∈ [a, b] ∩ [c, d]` with `a, b` on the zero line of `orientZ a b`,
and `c` strictly nonzero while `d = a` (shared endpoint `a = d`), then `x = a`. -/
private lemma mSeg_inter_incident_of_orient {a b c : Fin 63} {x : R2}
    (hx1 : x ∈ segment ℝ (mPt a) (mPt b))
    (hx2 : x ∈ segment ℝ (mPt a) (mPt c))
    (hne : orientZ (mCoord a) (mCoord b) (mCoord c) ≠ 0) :
    x = mPt a := by
  obtain ⟨α, β, γ, hf⟩ := orient_as_aff (mCoord a) (mCoord b)
  have ha0 : evalAff α β γ (mPt a) = 0 := by unfold mPt; rw [evalAff_mkPt, hf]; unfold orientZ; norm_cast; ring
  have hb0 : evalAff α β γ (mPt b) = 0 := by unfold mPt; rw [evalAff_mkPt, hf]; unfold orientZ; norm_cast; ring
  have hx0 : evalAff α β γ x = 0 :=
    le_antisymm (evalAff_nonpos_of_mem_seg hx1 ha0.le hb0.le) (evalAff_nonneg_of_mem_seg hx1 ha0.ge hb0.ge)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc' : evalAff α β γ (mPt c) < 0 := by unfold mPt; rw [evalAff_mkPt, hf]; exact_mod_cast hlt
    rcases mem_seg_eq_of_nonpos hx2 ha0.le hc'.le (Or.inr hc') hx0 with ⟨_, hxa⟩ | ⟨hfc, _⟩
    · exact hxa
    · exact absurd hfc (ne_of_lt hc')
  · have hc' : 0 < evalAff α β γ (mPt c) := by unfold mPt; rw [evalAff_mkPt, hf]; exact_mod_cast hgt
    rcases mem_seg_eq_of_nonneg hx2 ha0.ge hc'.le (Or.inr hc') hx0 with ⟨_, hxa⟩ | ⟨hfc, _⟩
    · exact hxa
    · exact absurd hfc (ne_of_gt hc')

/-! ## Finite combinatorics certificates (all tiny `decide` proofs!) -/

private lemma chords_nonCross :
    ∀ e1 ∈ chords, ∀ e2 ∈ chords, ¬(e1.1 < e2.1 ∧ e2.1 < e1.2 ∧ e1.2 < e2.2) := by
  decide

private lemma nhAdjOrdered_nonCross (a b c d : Nat)
    (h1 : nhAdjOrdered a b = true) (h2 : nhAdjOrdered c d = true) :
    ¬(a < c ∧ c < b ∧ b < d) := by
  unfold nhAdjOrdered at h1 h2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.contains_iff_mem] at h1 h2
  rcases h1 with (⟨rfl, _⟩ | ⟨rfl, rfl⟩) | hm1
  · omega
  · rcases h2 with (⟨rfl, _⟩ | ⟨rfl, rfl⟩) | hm2
    · omega
    · omega
    · have := chords_bounds (c, d) hm2; omega
  · rcases h2 with (⟨rfl, _⟩ | ⟨rfl, rfl⟩) | hm2
    · omega
    · omega
    · exact chords_nonCross (a, b) hm1 (c, d) hm2

private def inArcB (q : Nat × Nat × Nat × Nat) (k : Nat) (arc : Fin 4) : Bool :=
  match arc with
  | 0 => q.1 ≤ k && k ≤ q.2.1
  | 1 => q.2.1 ≤ k && k ≤ q.2.2.1
  | 2 => q.2.2.1 ≤ k && k ≤ q.2.2.2
  | 3 => k ≤ q.1 || q.2.2.2 ≤ k

private def chordInSameArcB (q : Nat × Nat × Nat × Nat) (a b : Nat) : Bool :=
  inArcB q a 0 && inArcB q b 0 || inArcB q a 1 && inArcB q b 1 ||
  inArcB q a 2 && inArcB q b 2 || inArcB q a 3 && inArcB q b 3

private lemma chords_in_same_arc :
    ∀ h : Fin 20, ∀ e ∈ chords, chordInSameArcB (hubQuadData h) e.1 e.2 = true := by
  decide

private lemma nhAdjOrdered_in_same_arc (h : Fin 20) (a b : Nat)
    (hab : nhAdjOrdered a b = true) :
    ∃ arc : Fin 4, inArcB (hubQuadData h) a arc = true ∧ inArcB (hubQuadData h) b arc = true := by
  have hs := hubQuadData_sorted h
  unfold nhAdjOrdered at hab
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.contains_iff_mem] at hab
  rcases hab with (⟨rfl, _⟩ | ⟨rfl, rfl⟩) | hm
  · by_cases h0 : a + 1 ≤ (hubQuadData h).1
    · exact ⟨3, by simp [inArcB]; omega, by simp [inArcB]; omega⟩
    · by_cases h1 : a + 1 ≤ (hubQuadData h).2.1
      · exact ⟨0, by simp [inArcB]; omega, by simp [inArcB]; omega⟩
      · by_cases h2 : a + 1 ≤ (hubQuadData h).2.2.1
        · exact ⟨1, by simp [inArcB]; omega, by simp [inArcB]; omega⟩
        · by_cases h3 : a + 1 ≤ (hubQuadData h).2.2.2
          · exact ⟨2, by simp [inArcB]; omega, by simp [inArcB]; omega⟩
          · exact ⟨3, by simp [inArcB]; omega, by simp [inArcB]; omega⟩
  · exact ⟨3, by simp [inArcB], by simp [inArcB]; omega⟩
  · have hc := chords_in_same_arc h (a, b) hm
    unfold chordInSameArcB at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with ((hc0 | hc1) | hc2) | hc3
    · exact ⟨0, hc0⟩
    · exact ⟨1, hc1⟩
    · exact ⟨2, hc2⟩
    · exact ⟨3, hc3⟩

private def quadInSameArcB (q1 q2 : Nat × Nat × Nat × Nat) : Bool :=
  (inArcB q1 q2.1 0 && inArcB q1 q2.2.1 0 && inArcB q1 q2.2.2.1 0 && inArcB q1 q2.2.2.2 0) ||
  (inArcB q1 q2.1 1 && inArcB q1 q2.2.1 1 && inArcB q1 q2.2.2.1 1 && inArcB q1 q2.2.2.2 1) ||
  (inArcB q1 q2.1 2 && inArcB q1 q2.2.1 2 && inArcB q1 q2.2.2.1 2 && inArcB q1 q2.2.2.2 2) ||
  (inArcB q1 q2.1 3 && inArcB q1 q2.2.1 3 && inArcB q1 q2.2.2.1 3 && inArcB q1 q2.2.2.2 3)

private lemma hubs_in_same_arc :
    ∀ h1 h2 : Fin 20, h1 ≠ h2 → quadInSameArcB (hubQuadData h1) (hubQuadData h2) = true := by
  decide

private def quadSide1 (q : Nat × Nat × Nat × Nat) (arc : Fin 4) : Nat :=
  match arc with | 0 => q.1 | 1 => q.2.1 | 2 => q.2.2.1 | 3 => q.2.2.2

private def quadSide2 (q : Nat × Nat × Nat × Nat) (arc : Fin 4) : Nat :=
  match arc with | 0 => q.2.1 | 1 => q.2.2.1 | 2 => q.2.2.2 | 3 => q.1

private lemma quadSide_lt (h : Fin 20) (arc : Fin 4) :
    quadSide1 (hubQuadData h) arc < 42 ∧ quadSide2 (hubQuadData h) arc < 42 := by
  have hs := hubQuadData_sorted h
  fin_cases arc <;> dsimp [quadSide1, quadSide2] <;> omega

/-- First endpoint of side `arc` of hub `h` as a `Fin 63`. -/
private def sPt1 (h : Fin 20) (arc : Fin 4) : Fin 63 :=
  ⟨quadSide1 (hubQuadData h) arc, by have := quadSide_lt h arc; omega⟩

/-- Second endpoint of side `arc` of hub `h` as a `Fin 63`. -/
private def sPt2 (h : Fin 20) (arc : Fin 4) : Fin 63 :=
  ⟨quadSide2 (hubQuadData h) arc, by have := quadSide_lt h arc; omega⟩

private lemma sPt_lt42 (h : Fin 20) (arc : Fin 4) :
    (sPt1 h arc).val < 42 ∧ (sPt2 h arc).val < 42 :=
  quadSide_lt h arc

private lemma parab_pos_between {a b c : Nat} (h1 : a < c) (h2 : c < b) :
    0 < -16 * ((b : Int) - a) * ((c : Int) - b) * ((c : Int) - a) := by
  have ha : (0 : Int) < (b : Int) - a := by omega
  have hb : (0 : Int) < (b : Int) - c := by omega
  have hc : (0 : Int) < (c : Int) - a := by omega
  have hmul : 0 < ((b : Int) - a) * ((b : Int) - c) * ((c : Int) - a) := by positivity
  linarith

private lemma parab_neg_left {a b c : Nat} (h1 : c < a) (h2 : a < b) :
    -16 * ((b : Int) - a) * ((c : Int) - b) * ((c : Int) - a) < 0 := by
  have ha : (0 : Int) < (b : Int) - a := by omega
  have hb : (0 : Int) < (b : Int) - c := by omega
  have hc : (0 : Int) < (a : Int) - c := by omega
  have hmul : 0 < ((b : Int) - a) * ((b : Int) - c) * ((a : Int) - c) := by positivity
  linarith

private lemma parab_neg_right {a b c : Nat} (h1 : a < b) (h2 : b < c) :
    -16 * ((b : Int) - a) * ((c : Int) - b) * ((c : Int) - a) < 0 := by
  have ha : (0 : Int) < (b : Int) - a := by omega
  have hb : (0 : Int) < (c : Int) - b := by omega
  have hc : (0 : Int) < (c : Int) - a := by omega
  have hmul : 0 < ((b : Int) - a) * ((c : Int) - b) * ((c : Int) - a) := by positivity
  linarith

/-- Orientation sign of side `arc` of hub `h` on any outer vertex `u` in closed arc `arc`. -/
private lemma side_orient_arc (h : Fin 20) (arc : Fin 4) (u : Fin 63) (hu : u.val < 42)
    (harc : inArcB (hubQuadData h) u.val arc = true) :
    0 ≤ orientZ (mCoord (sPt1 h arc)) (mCoord (sPt2 h arc)) (mCoord u) ∧
    (u.val ≠ (sPt1 h arc).val → u.val ≠ (sPt2 h arc).val →
      0 < orientZ (mCoord (sPt1 h arc)) (mCoord (sPt2 h arc)) (mCoord u)) := by
  have hs := hubQuadData_sorted h
  have hlt := sPt_lt42 h arc
  rw [orientZ_parabola (sPt1 h arc) (sPt2 h arc) u hlt.1 hlt.2 hu]
  have hpos_of_ne : u.val ≠ (sPt1 h arc).val → u.val ≠ (sPt2 h arc).val →
      0 < -16 * (((sPt2 h arc).val : Int) - (sPt1 h arc).val) *
        ((u.val : Int) - (sPt2 h arc).val) * ((u.val : Int) - (sPt1 h arc).val) := by
    intro hne1 hne2
    fin_cases arc
    · simp only [inArcB, Bool.and_eq_true, decide_eq_true_eq] at harc
      dsimp [sPt1, sPt2, quadSide1, quadSide2] at hne1 hne2 ⊢
      exact parab_pos_between (by omega) (by omega)
    · simp only [inArcB, Bool.and_eq_true, decide_eq_true_eq] at harc
      dsimp [sPt1, sPt2, quadSide1, quadSide2] at hne1 hne2 ⊢
      exact parab_pos_between (by omega) (by omega)
    · simp only [inArcB, Bool.and_eq_true, decide_eq_true_eq] at harc
      dsimp [sPt1, sPt2, quadSide1, quadSide2] at hne1 hne2 ⊢
      exact parab_pos_between (by omega) (by omega)
    · simp only [inArcB, Bool.or_eq_true, decide_eq_true_eq] at harc
      dsimp [sPt1, sPt2, quadSide1, quadSide2] at hne1 hne2 ⊢
      have hswap : -16 * (((hubQuadData h).1 : Int) - (hubQuadData h).2.2.2) *
          ((u.val : Int) - (hubQuadData h).1) * ((u.val : Int) - (hubQuadData h).2.2.2) =
          -(-16 * (((hubQuadData h).2.2.2 : Int) - (hubQuadData h).1) *
            ((u.val : Int) - (hubQuadData h).2.2.2) * ((u.val : Int) - (hubQuadData h).1)) := by ring
      rw [hswap]
      rcases harc with hle | hge
      · linarith [parab_neg_left (a := (hubQuadData h).1) (b := (hubQuadData h).2.2.2) (c := u.val) (by omega) (by omega)]
      · linarith [parab_neg_right (a := (hubQuadData h).1) (b := (hubQuadData h).2.2.2) (c := u.val) (by omega) (by omega)]
  refine ⟨?_, hpos_of_ne⟩
  by_cases h1 : u.val = (sPt1 h arc).val
  · rw [h1]; simp
  · by_cases h2 : u.val = (sPt2 h arc).val
    · rw [h2]; simp
    · exact (hpos_of_ne h1 h2).le

/-- Average of `orientZ p q` over the 4 corners of hub `h2` equals `4 * orientZ p q (hub h2)`. -/
private lemma orientZ_hub_avg (p q : Int × Int) (h2 : Fin 20) :
    4 * orientZ p q (mCoord ⟨42 + h2.val, by omega⟩) =
      orientZ p q (mCoord ⟨(hubQuadData h2).1, by have := hubQuadData_sorted h2; omega⟩) +
      orientZ p q (mCoord ⟨(hubQuadData h2).2.1, by have := hubQuadData_sorted h2; omega⟩) +
      orientZ p q (mCoord ⟨(hubQuadData h2).2.2.1, by have := hubQuadData_sorted h2; omega⟩) +
      orientZ p q (mCoord ⟨(hubQuadData h2).2.2.2, by have := hubQuadData_sorted h2; omega⟩) := by
  have hs := hubQuadData_sorted h2
  rw [mCoord_of_hub h2,
      mCoord_of_lt42 ⟨(hubQuadData h2).1, by omega⟩ (by dsimp; omega),
      mCoord_of_lt42 ⟨(hubQuadData h2).2.1, by omega⟩ (by dsimp; omega),
      mCoord_of_lt42 ⟨(hubQuadData h2).2.2.1, by omega⟩ (by dsimp; omega),
      mCoord_of_lt42 ⟨(hubQuadData h2).2.2.2, by omega⟩ (by dsimp; omega)]
  unfold orientZ; ring

/-- Every corner of hub `h` lies on the `≤ 0` side of every side of `h`. -/
private lemma corner_orient_side_nonpos (h : Fin 20) (arc : Fin 4) (u : Fin 63) (hu : u.val < 42)
    (hin : inHubQuad h u.val = true) :
    orientZ (mCoord (sPt1 h arc)) (mCoord (sPt2 h arc)) (mCoord u) ≤ 0 := by
  have hs := hubQuadData_sorted h
  have hlt := sPt_lt42 h arc
  rw [orientZ_parabola (sPt1 h arc) (sPt2 h arc) u hlt.1 hlt.2 hu]
  unfold inHubQuad at hin
  simp only [Bool.or_eq_true, beq_iff_eq] at hin
  fin_cases arc <;> dsimp [sPt1, sPt2, quadSide1, quadSide2]
  · rcases hin with ((h'|h')|h')|h' <;> rw [h']
    · simp
    · simp
    · exact (parab_neg_right hs.1 hs.2.1).le
    · exact (parab_neg_right hs.1 (hs.2.1.trans hs.2.2.1)).le
  · rcases hin with ((h'|h')|h')|h' <;> rw [h']
    · exact (parab_neg_left hs.1 hs.2.1).le
    · simp
    · simp
    · exact (parab_neg_right hs.2.1 hs.2.2.1).le
  · rcases hin with ((h'|h')|h')|h' <;> rw [h']
    · exact (parab_neg_left (hs.1.trans hs.2.1) hs.2.2.1).le
    · exact (parab_neg_left hs.2.1 hs.2.2.1).le
    · simp
    · simp
  · have hswap : ∀ x : Nat, -16 * (((hubQuadData h).1 : Int) - (hubQuadData h).2.2.2) *
        ((x : Int) - (hubQuadData h).1) * ((x : Int) - (hubQuadData h).2.2.2) =
        -(-16 * (((hubQuadData h).2.2.2 : Int) - (hubQuadData h).1) *
          ((x : Int) - (hubQuadData h).2.2.2) * ((x : Int) - (hubQuadData h).1)) := fun x => by ring
    rw [hswap]
    rcases hin with ((h'|h')|h')|h' <;> rw [h']
    · simp
    · linarith [parab_pos_between hs.1 (hs.2.1.trans hs.2.2.1)]
    · linarith [parab_pos_between (hs.1.trans hs.2.1) hs.2.2.1]
    · simp

/-- Every hub lies strictly on the `< 0` side of each of its 4 sides. -/
private lemma side_orient_hub_neg (h : Fin 20) (arc : Fin 4) :
    orientZ (mCoord (sPt1 h arc)) (mCoord (sPt2 h arc)) (mCoord ⟨42 + h.val, by omega⟩) < 0 := by
  have hs := hubQuadData_sorted h
  have hlt := sPt_lt42 h arc
  have havg := orientZ_hub_avg (mCoord (sPt1 h arc)) (mCoord (sPt2 h arc)) h
  have c0 := corner_orient_side_nonpos h arc ⟨(hubQuadData h).1, by omega⟩ (by dsimp; omega)
    (by simp [inHubQuad])
  have c1 := corner_orient_side_nonpos h arc ⟨(hubQuadData h).2.1, by omega⟩ (by dsimp; omega)
    (by simp [inHubQuad])
  have c2 := corner_orient_side_nonpos h arc ⟨(hubQuadData h).2.2.1, by omega⟩ (by dsimp; omega)
    (by simp [inHubQuad])
  have c3 := corner_orient_side_nonpos h arc ⟨(hubQuadData h).2.2.2, by omega⟩ (by dsimp; omega)
    (by simp [inHubQuad])
  have hneg : orientZ (mCoord (sPt1 h arc)) (mCoord (sPt2 h arc)) (mCoord ⟨(hubQuadData h).1, by omega⟩) < 0 ∨
              orientZ (mCoord (sPt1 h arc)) (mCoord (sPt2 h arc)) (mCoord ⟨(hubQuadData h).2.1, by omega⟩) < 0 ∨
              orientZ (mCoord (sPt1 h arc)) (mCoord (sPt2 h arc)) (mCoord ⟨(hubQuadData h).2.2.1, by omega⟩) < 0 := by
    fin_cases arc
    · right; right
      rw [orientZ_parabola _ _ _ hlt.1 hlt.2 (by dsimp; omega)]
      dsimp [sPt1, sPt2, quadSide1, quadSide2]
      exact parab_neg_right hs.1 hs.2.1
    · left
      rw [orientZ_parabola _ _ _ hlt.1 hlt.2 (by dsimp; omega)]
      dsimp [sPt1, sPt2, quadSide1, quadSide2]
      exact parab_neg_left hs.1 hs.2.1
    · left
      rw [orientZ_parabola _ _ _ hlt.1 hlt.2 (by dsimp; omega)]
      dsimp [sPt1, sPt2, quadSide1, quadSide2]
      exact parab_neg_left (hs.1.trans hs.2.1) hs.2.2.1
    · right; left
      rw [orientZ_parabola _ _ _ hlt.1 hlt.2 (by dsimp; omega)]
      dsimp [sPt1, sPt2, quadSide1, quadSide2]
      have hswap : -16 * (((hubQuadData h).1 : Int) - (hubQuadData h).2.2.2) *
          (((hubQuadData h).2.1 : Int) - (hubQuadData h).1) * (((hubQuadData h).2.1 : Int) - (hubQuadData h).2.2.2) =
          -(-16 * (((hubQuadData h).2.2.2 : Int) - (hubQuadData h).1) *
            (((hubQuadData h).2.1 : Int) - (hubQuadData h).2.2.2) * (((hubQuadData h).2.1 : Int) - (hubQuadData h).1)) := by ring
      rw [hswap]
      linarith [parab_pos_between hs.1 (hs.2.1.trans hs.2.2.1)]
  omega

/-- For distinct hubs `h1 ≠ h2`, some side of `h1` puts all 4 corners of `h2` at `≥ 0` and
`hub h2` strictly at `> 0`. -/
private lemma other_hub_side_pos (h1 h2 : Fin 20) (hne : h1 ≠ h2) :
    ∃ arc : Fin 4,
      (∀ u : Fin 63, u.val < 42 → inHubQuad h2 u.val = true →
        0 ≤ orientZ (mCoord (sPt1 h1 arc)) (mCoord (sPt2 h1 arc)) (mCoord u)) ∧
      0 < orientZ (mCoord (sPt1 h1 arc)) (mCoord (sPt2 h1 arc)) (mCoord ⟨42 + h2.val, by omega⟩) := by
  have hq := hubs_in_same_arc h1 h2 hne
  unfold quadInSameArcB at hq
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hq
  have hs2 := hubQuadData_sorted h2
  have hstep : ∀ arc : Fin 4,
      inArcB (hubQuadData h1) (hubQuadData h2).1 arc = true →
      inArcB (hubQuadData h1) (hubQuadData h2).2.1 arc = true →
      inArcB (hubQuadData h1) (hubQuadData h2).2.2.1 arc = true →
      inArcB (hubQuadData h1) (hubQuadData h2).2.2.2 arc = true →
      (∀ u : Fin 63, u.val < 42 → inHubQuad h2 u.val = true →
        0 ≤ orientZ (mCoord (sPt1 h1 arc)) (mCoord (sPt2 h1 arc)) (mCoord u)) ∧
      0 < orientZ (mCoord (sPt1 h1 arc)) (mCoord (sPt2 h1 arc)) (mCoord ⟨42 + h2.val, by omega⟩) := by
    intro arc ha0 ha1 ha2 ha3
    constructor
    · intro u hu hin
      unfold inHubQuad at hin
      simp only [Bool.or_eq_true, beq_iff_eq] at hin
      rcases hin with ((h'|h')|h')|h'
      · exact (side_orient_arc h1 arc u hu (by rwa [h'])).1
      · exact (side_orient_arc h1 arc u hu (by rwa [h'])).1
      · exact (side_orient_arc h1 arc u hu (by rwa [h'])).1
      · exact (side_orient_arc h1 arc u hu (by rwa [h'])).1
    · have havg := orientZ_hub_avg (mCoord (sPt1 h1 arc)) (mCoord (sPt2 h1 arc)) h2
      have o0 := side_orient_arc h1 arc ⟨(hubQuadData h2).1, by omega⟩ (by dsimp; omega) ha0
      have o1 := side_orient_arc h1 arc ⟨(hubQuadData h2).2.1, by omega⟩ (by dsimp; omega) ha1
      have o2 := side_orient_arc h1 arc ⟨(hubQuadData h2).2.2.1, by omega⟩ (by dsimp; omega) ha2
      have o3 := side_orient_arc h1 arc ⟨(hubQuadData h2).2.2.2, by omega⟩ (by dsimp; omega) ha3
      have hpos :
          0 < orientZ (mCoord (sPt1 h1 arc)) (mCoord (sPt2 h1 arc)) (mCoord ⟨(hubQuadData h2).1, by omega⟩) ∨
          0 < orientZ (mCoord (sPt1 h1 arc)) (mCoord (sPt2 h1 arc)) (mCoord ⟨(hubQuadData h2).2.1, by omega⟩) ∨
          0 < orientZ (mCoord (sPt1 h1 arc)) (mCoord (sPt2 h1 arc)) (mCoord ⟨(hubQuadData h2).2.2.1, by omega⟩) := by
        by_cases c0 : (hubQuadData h2).1 ≠ (sPt1 h1 arc).val ∧ (hubQuadData h2).1 ≠ (sPt2 h1 arc).val
        · exact Or.inl (o0.2 c0.1 c0.2)
        · by_cases c1 : (hubQuadData h2).2.1 ≠ (sPt1 h1 arc).val ∧ (hubQuadData h2).2.1 ≠ (sPt2 h1 arc).val
          · exact Or.inr (Or.inl (o1.2 c1.1 c1.2))
          · exact Or.inr (Or.inr (o2.2 (by dsimp; omega) (by dsimp; omega)))
      omega
  rcases hq with (((⟨⟨⟨a0,a1⟩,a2⟩,a3⟩)|(⟨⟨⟨a0,a1⟩,a2⟩,a3⟩))|(⟨⟨⟨a0,a1⟩,a2⟩,a3⟩))|(⟨⟨⟨a0,a1⟩,a2⟩,a3⟩)
  · exact ⟨0, hstep 0 a0 a1 a2 a3⟩
  · exact ⟨1, hstep 1 a0 a1 a2 a3⟩
  · exact ⟨2, hstep 2 a0 a1 a2 a3⟩
  · exact ⟨3, hstep 3 a0 a1 a2 a3⟩

/-- Any two distinct corners of hub `h` are not collinear with `hub h`. -/
private def hubCornersNonColB (h : Fin 20) (r s : Fin 4) : Bool :=
  let q := hubQuadData h
  let c (t : Fin 4) : Nat := match t with | 0 => q.1 | 1 => q.2.1 | 2 => q.2.2.1 | 3 => q.2.2.2
  let hp : Int × Int :=
    ((q.1 : Int) + q.2.1 + q.2.2.1 + q.2.2.2,
     -((q.1 : Int) * q.1 + (q.2.1 : Int) * q.2.1 + (q.2.2.1 : Int) * q.2.2.1 + (q.2.2.2 : Int) * q.2.2.2))
  let p (k : Nat) : Int × Int := (4 * (k : Int), -4 * (k : Int) * (k : Int))
  !(r.val < s.val) || decide (orientZ hp (p (c r)) (p (c s)) ≠ 0)

private lemma hubCornersNonCol : ∀ h : Fin 20, ∀ r s : Fin 4, hubCornersNonColB h r s = true := by
  decide

private def hubCornerVal (h : Fin 20) (r : Fin 4) : Nat :=
  match r with
  | 0 => (hubQuadData h).1
  | 1 => (hubQuadData h).2.1
  | 2 => (hubQuadData h).2.2.1
  | 3 => (hubQuadData h).2.2.2

private lemma hubCornerVal_lt (h : Fin 20) (r : Fin 4) : hubCornerVal h r < 42 := by
  have hs := hubQuadData_sorted h
  fin_cases r <;> dsimp [hubCornerVal] <;> omega

private def hubCornerPt (h : Fin 20) (r : Fin 4) : Fin 63 :=
  ⟨hubCornerVal h r, by have := hubCornerVal_lt h r; omega⟩

private lemma corner_orient_ne_zero (h : Fin 20) (a b : Fin 63) (ha : a.val < 42) (hb : b.val < 42)
    (hinA : inHubQuad h a.val = true) (hinB : inHubQuad h b.val = true) (hne : a.val ≠ b.val) :
    orientZ (mCoord ⟨42 + h.val, by omega⟩) (mCoord a) (mCoord b) ≠ 0 := by
  have hk : ∀ r s : Fin 4, r.val < s.val →
      orientZ (mCoord ⟨42 + h.val, by omega⟩) (mCoord (hubCornerPt h r)) (mCoord (hubCornerPt h s)) ≠ 0 := by
    intro r s hrs
    have hc := hubCornersNonCol h r s
    unfold hubCornersNonColB at hc
    simp only [hrs, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
    rw [mCoord_of_hub h, mCoord_of_lt42 (hubCornerPt h r) (hubCornerVal_lt h r),
        mCoord_of_lt42 (hubCornerPt h s) (hubCornerVal_lt h s)]
    fin_cases r <;> fin_cases s <;> exact hc
  have hanti : ∀ p q r : Int × Int, orientZ p q r = -orientZ p r q := by
    intro p q r; unfold orientZ; ring
  unfold inHubQuad at hinA hinB
  simp only [Bool.or_eq_true, beq_iff_eq] at hinA hinB
  have hidx : ∀ u : Fin 63,
      ((u.val = (hubQuadData h).1 ∨ u.val = (hubQuadData h).2.1) ∨ u.val = (hubQuadData h).2.2.1) ∨
        u.val = (hubQuadData h).2.2.2 →
      ∃ r : Fin 4, u = hubCornerPt h r := by
    intro u hmem
    rcases hmem with ((h'|h')|h')|h'
    · exact ⟨0, Fin.ext h'⟩
    · exact ⟨1, Fin.ext h'⟩
    · exact ⟨2, Fin.ext h'⟩
    · exact ⟨3, Fin.ext h'⟩
  obtain ⟨r, rfl⟩ := hidx a hinA
  obtain ⟨s, rfl⟩ := hidx b hinB
  have hrs_ne : r.val ≠ s.val := fun heq => hne (by rw [show r = s from Fin.ext heq])
  rcases lt_or_gt_of_ne hrs_ne with hlt | hgt
  · exact hk r s hlt
  · rw [hanti]; exact neg_ne_zero.mpr (hk s r hgt)

/-! ## Helper: extract ordered adjacency and hub index -/

private lemma adj_inf_lt42 (u v : Fin 63) (hu : u.val = 62) (hadj : mirzakhani.Adj u v) :
    v.val < 42 := by
  by_contra hge; push Not at hge
  exact not_adj_hub_hub u v (by omega) hge hadj

private lemma nhAdj_ordered_of_lt (a b : Fin 63) (ha : a.val < 42) (hb : b.val < 42)
    (hlt : a.val < b.val) (hadj : mirzakhani.Adj a b) : nhAdjOrdered a.val b.val = true := by
  have hnh := (adj_outer_iff a b ha hb).mp hadj
  unfold nhAdj at hnh
  simpa [hlt] using hnh

private lemma nhAdj_exists_ordered (a b : Fin 63) (ha : a.val < 42) (hb : b.val < 42)
    (hadj : mirzakhani.Adj a b) :
    ∃ p q, (p = a.val ∧ q = b.val ∨ p = b.val ∧ q = a.val) ∧ nhAdjOrdered p q = true := by
  have hnh := (adj_outer_iff a b ha hb).mp hadj
  unfold nhAdj at hnh
  split_ifs at hnh with h1 h2
  · exact ⟨a.val, b.val, Or.inl ⟨rfl, rfl⟩, hnh⟩
  · exact ⟨b.val, a.val, Or.inr ⟨rfl, rfl⟩, hnh⟩

/-! ## Vertex-not-on-edge proof -/

private lemma vertex_not_on_edge (a b v : Fin 63)
    (hab : mirzakhani.Adj a b) (hv : mPt v ∈ segment ℝ (mPt a) (mPt b)) :
    v = a ∨ v = b := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨hva, hvb⟩
  have no_orient : orientZ (mCoord a) (mCoord b) (mCoord v) ≠ 0 → False := by
    intro hne0
    obtain ⟨α, β, γ, hf⟩ := orient_as_aff (mCoord a) (mCoord b)
    have ha0 : evalAff α β γ (mPt a) = 0 := by unfold mPt; rw [evalAff_mkPt, hf]; unfold orientZ; norm_cast; ring
    have hb0 : evalAff α β γ (mPt b) = 0 := by unfold mPt; rw [evalAff_mkPt, hf]; unfold orientZ; norm_cast; ring
    have hv0 : evalAff α β γ (mPt v) = 0 :=
      le_antisymm (evalAff_nonpos_of_mem_seg hv ha0.le hb0.le) (evalAff_nonneg_of_mem_seg hv ha0.ge hb0.ge)
    unfold mPt at hv0; rw [evalAff_mkPt, hf] at hv0
    exact hne0 (by exact_mod_cast hv0)
  have no_sep : ∀ α β γ : Int,
      α * (mCoord a).1 + β * (mCoord a).2 + γ ≤ 0 →
      α * (mCoord b).1 + β * (mCoord b).2 + γ ≤ 0 →
      0 < α * (mCoord v).1 + β * (mCoord v).2 + γ → False := by
    intro α β γ ha hb hvpos
    have ha' : evalAff α β γ (mPt a) ≤ 0 := by unfold mPt; rw [evalAff_mkPt]; exact_mod_cast ha
    have hb' : evalAff α β γ (mPt b) ≤ 0 := by unfold mPt; rw [evalAff_mkPt]; exact_mod_cast hb
    have hvn := evalAff_nonpos_of_mem_seg hv ha' hb'
    unfold mPt at hvn; rw [evalAff_mkPt] at hvn
    have hvpos' : (0 : ℝ) < ((α * (mCoord v).1 + β * (mCoord v).2 + γ : Int) : ℝ) := by exact_mod_cast hvpos
    linarith
  -- Case 1: edge incident to `∞ = 62`
  have inf_case : ∀ (x y : Fin 63), x.val = 62 → mirzakhani.Adj x y →
      mPt v ∈ segment ℝ (mPt x) (mPt y) → v ≠ x → v ≠ y → False := by
    intro x y hx62 hxy hvxy hvx hvy
    have hy42 := adj_inf_lt42 x y hx62 hxy
    have hti := tangVal_inf_pos y.val hy42 x hx62
    have hty : tangVal y.val (mCoord y) = 0 := by rw [tangVal_outer y.val y hy42]; ring
    have htv := tangVal_other_neg y.val v (fun h => hvy (Fin.ext h)) (fun h => hvx (Fin.ext (by omega)))
    have h1 : -(2 * (y.val : Int)) * (mCoord x).1 + (-1) * (mCoord x).2 + 4 * (y.val : Int) * y.val ≤ 0 := by
      unfold tangVal at hti; linarith
    have h2 : -(2 * (y.val : Int)) * (mCoord y).1 + (-1) * (mCoord y).2 + 4 * (y.val : Int) * y.val ≤ 0 := by
      unfold tangVal at hty; linarith
    have h3 : 0 < -(2 * (y.val : Int)) * (mCoord v).1 + (-1) * (mCoord v).2 + 4 * (y.val : Int) * y.val := by
      unfold tangVal at htv; linarith
    have ha' : evalAff (-(2 * (y.val : Int))) (-1) (4 * (y.val : Int) * y.val) (mPt x) ≤ 0 := by
      unfold mPt; rw [evalAff_mkPt]; exact_mod_cast h1
    have hb' : evalAff (-(2 * (y.val : Int))) (-1) (4 * (y.val : Int) * y.val) (mPt y) ≤ 0 := by
      unfold mPt; rw [evalAff_mkPt]; exact_mod_cast h2
    have hvn := evalAff_nonpos_of_mem_seg hvxy ha' hb'
    unfold mPt at hvn; rw [evalAff_mkPt] at hvn
    have hvpos' : (0 : ℝ) < ((-(2 * (y.val : Int)) * (mCoord v).1 + (-1) * (mCoord v).2 + 4 * (y.val : Int) * y.val : Int) : ℝ) := by
      exact_mod_cast h3
    linarith
  by_cases ha62 : a.val = 62
  · exact inf_case a b ha62 hab hv hva hvb
  by_cases hb62 : b.val = 62
  · exact inf_case b a hb62 hab.symm (by rwa [segment_symm]) hvb hva
  -- Case 2: edge between two outer vertices (or helper for hub-outer)
  have hub_outer_case : ∀ (hx hy : Fin 63), 42 ≤ hx.val → hx.val < 62 → mirzakhani.Adj hx hy →
      mPt v ∈ segment ℝ (mPt hx) (mPt hy) → v ≠ hx → v ≠ hy → False := by
    intro hx hy hxlo hxhi hxy hvxy hvx hvy
    have hy42 : hy.val < 42 := by
      by_contra hge; push Not at hge
      exact not_adj_hub_hub hx hy hxlo hge hxy
    let hx_idx : Fin 20 := ⟨hx.val - 42, by omega⟩
    have hx_eq : hx = ⟨42 + hx_idx.val, by omega⟩ := Fin.ext (by dsimp [hx_idx]; omega)
    have hin_y : inHubQuad hx_idx hy.val = true := (adj_hub_outer_iff hx_idx hy hy42).mp (hx_eq ▸ hxy)
    have no_sep' : ∀ α β γ : Int,
        α * (mCoord hx).1 + β * (mCoord hx).2 + γ ≤ 0 →
        α * (mCoord hy).1 + β * (mCoord hy).2 + γ ≤ 0 →
        0 < α * (mCoord v).1 + β * (mCoord v).2 + γ → False := by
      intro α β γ h1 h2 h3
      have ha' : evalAff α β γ (mPt hx) ≤ 0 := by unfold mPt; rw [evalAff_mkPt]; exact_mod_cast h1
      have hb' : evalAff α β γ (mPt hy) ≤ 0 := by unfold mPt; rw [evalAff_mkPt]; exact_mod_cast h2
      have hvn := evalAff_nonpos_of_mem_seg hvxy ha' hb'
      unfold mPt at hvn; rw [evalAff_mkPt] at hvn
      have h3' : (0 : ℝ) < ((α * (mCoord v).1 + β * (mCoord v).2 + γ : Int) : ℝ) := by exact_mod_cast h3
      linarith
    by_cases hv62 : v.val = 62
    · have hta := tangVal_hub_neg hy.val hx_idx
      have htb : tangVal hy.val (mCoord hy) = 0 := by rw [tangVal_outer hy.val hy hy42]; ring
      have htv := tangVal_inf_pos hy.val hy42 v hv62
      apply no_sep' (2 * (hy.val : Int)) 1 (-4 * (hy.val : Int) * hy.val)
      · rw [hx_eq]; unfold tangVal at hta; linarith
      · unfold tangVal at htb; linarith
      · unfold tangVal at htv; linarith
    · by_cases hv42 : v.val < 42
      · by_cases hin_v : inHubQuad hx_idx v.val = true
        · have hne0 : orientZ (mCoord hx) (mCoord hy) (mCoord v) ≠ 0 := by
            rw [hx_eq]
            exact corner_orient_ne_zero hx_idx hy v hy42 hv42 hin_y hin_v (fun h => hvy (Fin.ext h.symm))
          obtain ⟨α, β, γ, hf⟩ := orient_as_aff (mCoord hx) (mCoord hy)
          have h1 : evalAff α β γ (mPt hx) = 0 := by unfold mPt; rw [evalAff_mkPt, hf]; unfold orientZ; norm_cast; ring
          have h2 : evalAff α β γ (mPt hy) = 0 := by unfold mPt; rw [evalAff_mkPt, hf]; unfold orientZ; norm_cast; ring
          have hvn : evalAff α β γ (mPt v) = 0 :=
            le_antisymm (evalAff_nonpos_of_mem_seg hvxy h1.le h2.le) (evalAff_nonneg_of_mem_seg hvxy h1.ge h2.ge)
          unfold mPt at hvn; rw [evalAff_mkPt, hf] at hvn
          exact hne0 (by exact_mod_cast hvn)
        · have hss := hubQuadData_sorted hx_idx
          have hex_arc : ∃ arc : Fin 4, inArcB (hubQuadData hx_idx) v.val arc = true ∧
              v.val ≠ (sPt1 hx_idx arc).val ∧ v.val ≠ (sPt2 hx_idx arc).val := by
            unfold inHubQuad at hin_v
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hin_v
            rcases hin_v with ⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩
            by_cases c0 : v.val < (hubQuadData hx_idx).1
            · exact ⟨3, by simp [inArcB]; omega, by dsimp [sPt1, quadSide1]; omega, by dsimp [sPt2, quadSide2]; omega⟩
            · by_cases c1 : v.val < (hubQuadData hx_idx).2.1
              · exact ⟨0, by simp [inArcB]; omega, by dsimp [sPt1, quadSide1]; omega, by dsimp [sPt2, quadSide2]; omega⟩
              · by_cases c2 : v.val < (hubQuadData hx_idx).2.2.1
                · exact ⟨1, by simp [inArcB]; omega, by dsimp [sPt1, quadSide1]; omega, by dsimp [sPt2, quadSide2]; omega⟩
                · by_cases c3 : v.val < (hubQuadData hx_idx).2.2.2
                  · exact ⟨2, by simp [inArcB]; omega, by dsimp [sPt1, quadSide1]; omega, by dsimp [sPt2, quadSide2]; omega⟩
                  · exact ⟨3, by simp [inArcB]; omega, by dsimp [sPt1, quadSide1]; omega, by dsimp [sPt2, quadSide2]; omega⟩
          obtain ⟨arc, harc, hne1, hne2⟩ := hex_arc
          obtain ⟨α, β, γ, hf⟩ := orient_as_aff (mCoord (sPt1 hx_idx arc)) (mCoord (sPt2 hx_idx arc))
          apply no_sep' α β γ
          · rw [hx_eq, hf]; exact (side_orient_hub_neg hx_idx arc).le
          · rw [hf]; exact corner_orient_side_nonpos hx_idx arc hy hy42 hin_y
          · rw [hf]; exact (side_orient_arc hx_idx arc v hv42 harc).2 hne1 hne2
      · let hv_idx : Fin 20 := ⟨v.val - 42, by omega⟩
        have hv_eq : v = ⟨42 + hv_idx.val, by omega⟩ := Fin.ext (by dsimp [hv_idx]; omega)
        have hne_h : hx_idx ≠ hv_idx := fun h => by
          have hv' : hx_idx.val = hv_idx.val := congrArg Fin.val h
          exact hvx (Fin.ext (by dsimp [hx_idx, hv_idx] at hv'; omega))
        obtain ⟨arc, _, hvpos⟩ := other_hub_side_pos hx_idx hv_idx hne_h
        obtain ⟨α, β, γ, hf⟩ := orient_as_aff (mCoord (sPt1 hx_idx arc)) (mCoord (sPt2 hx_idx arc))
        apply no_sep' α β γ
        · rw [hx_eq, hf]; exact (side_orient_hub_neg hx_idx arc).le
        · rw [hf]; exact corner_orient_side_nonpos hx_idx arc hy hy42 hin_y
        · rw [hv_eq, hf]; exact hvpos
  by_cases ha42 : a.val < 42
  · by_cases hb42 : b.val < 42
    · by_cases hv62 : v.val = 62
      · have hta : tangVal a.val (mCoord a) = 0 := by rw [tangVal_outer a.val a ha42]; ring
        have htb : tangVal a.val (mCoord b) ≤ 0 := by rw [tangVal_outer a.val b hb42]; nlinarith [sq_nonneg ((b.val : Int) - a.val)]
        have htv := tangVal_inf_pos a.val ha42 v hv62
        apply no_sep (2 * (a.val : Int)) 1 (-4 * (a.val : Int) * a.val)
        · unfold tangVal at hta; linarith
        · unfold tangVal at htb; linarith
        · unfold tangVal at htv; linarith
      · by_cases hv42 : v.val < 42
        · apply no_orient
          rw [orientZ_parabola a b v ha42 hb42 hv42]
          have h1 : (b.val : Int) - a.val ≠ 0 := by intro h; exact hab.ne (Fin.ext (by omega))
          have h2 : (v.val : Int) - b.val ≠ 0 := by intro h; exact hvb (Fin.ext (by omega))
          have h3 : (v.val : Int) - a.val ≠ 0 := by intro h; exact hva (Fin.ext (by omega))
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) h1) h2) h3
        · let hv_idx : Fin 20 := ⟨v.val - 42, by omega⟩
          have hv_eq : v = ⟨42 + hv_idx.val, by omega⟩ := Fin.ext (by dsimp [hv_idx]; omega)
          obtain ⟨p, q, hpq, hnh_ord⟩ := nhAdj_exists_ordered a b ha42 hb42 hab
          obtain ⟨arc, hap, haq⟩ := nhAdjOrdered_in_same_arc hv_idx p q hnh_ord
          obtain ⟨α, β, γ, hf⟩ := orient_as_aff (mCoord (sPt1 hv_idx arc)) (mCoord (sPt2 hv_idx arc))
          apply no_sep (-α) (-β) (-γ)
          · have h' := hf (mCoord a)
            rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have := (side_orient_arc hv_idx arc a ha42 hap).1; linarith
            · have := (side_orient_arc hv_idx arc a ha42 haq).1; linarith
          · have h' := hf (mCoord b)
            rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have := (side_orient_arc hv_idx arc b hb42 haq).1; linarith
            · have := (side_orient_arc hv_idx arc b hb42 hap).1; linarith
          · rw [hv_eq]
            have h' := hf (mCoord ⟨42 + hv_idx.val, by omega⟩)
            have := side_orient_hub_neg hv_idx arc; linarith
    · exact hub_outer_case b a (by omega) (by omega) hab.symm (by rwa [segment_symm]) hvb hva
  · exact hub_outer_case a b (by omega) (by omega) hab hv hva hvb

/-! ## Edge-edge intersection proof -/

/-- Non-recursive core: assumes `a < b`, `c < d`, and `a ≤ c`. -/
private lemma edge_inter_norm (a b c d : Fin 63)
    (hab : mirzakhani.Adj a b) (hcd : mirzakhani.Adj c d)
    (hab_lt : a.val < b.val) (hcd_lt : c.val < d.val) (hac_le : a.val ≤ c.val)
    (hdist : ¬((a = c ∧ b = d) ∨ (a = d ∧ b = c)))
    (x : R2)
    (hx1 : x ∈ segment ℝ (mPt a) (mPt b))
    (hx2 : x ∈ segment ℝ (mPt c) (mPt d)) :
    ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = mPt v := by
  have swap_edge : (∃ v, (v = c ∨ v = d) ∧ (v = a ∨ v = b) ∧ x = mPt v) →
      ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = mPt v :=
    fun ⟨v, h1, h2, hv⟩ => ⟨v, h2, h1, hv⟩
  have hub_vs_outer : ∀ (p u w : Fin 63) (hp : Fin 20),
      p.val < 42 → inHubQuad hp p.val = true → u.val < 42 → w.val < 42 →
      u.val < w.val → nhAdjOrdered u.val w.val = true →
      x ∈ segment ℝ (mPt p) (mPt ⟨42 + hp.val, by omega⟩) →
      x ∈ segment ℝ (mPt u) (mPt w) →
      ∃ v, (v = p ∨ v = ⟨42 + hp.val, by omega⟩) ∧ (v = u ∨ v = w) ∧ x = mPt v := by
    intro p u w hp hp42 hin_p hu42 hw42 huw hnh hxp hxu
    obtain ⟨arc, hou, how⟩ := nhAdjOrdered_in_same_arc hp u.val w.val hnh
    obtain ⟨α, β, γ, hf⟩ := orient_as_aff (mCoord (sPt1 hp arc)) (mCoord (sPt2 hp arc))
    have h_or : (u.val ≠ (sPt1 hp arc).val ∧ u.val ≠ (sPt2 hp arc).val) ∨
                (w.val ≠ (sPt1 hp arc).val ∧ w.val ≠ (sPt2 hp arc).val) ∨
                ((u.val = (sPt1 hp arc).val ∧ w.val = (sPt2 hp arc).val) ∨
                 (u.val = (sPt2 hp arc).val ∧ w.val = (sPt1 hp arc).val)) := by
      have hne_uw : u.val ≠ w.val := by omega
      by_cases u1 : u.val = (sPt1 hp arc).val
      · by_cases w2 : w.val = (sPt2 hp arc).val
        · exact Or.inr (Or.inr (Or.inl ⟨u1, w2⟩))
        · exact Or.inr (Or.inl ⟨by omega, w2⟩)
      · by_cases u2 : u.val = (sPt2 hp arc).val
        · by_cases w1 : w.val = (sPt1 hp arc).val
          · exact Or.inr (Or.inr (Or.inr ⟨u2, w1⟩))
          · exact Or.inr (Or.inl ⟨w1, by omega⟩)
        · exact Or.inl ⟨u1, u2⟩
    rcases h_or with c1 | c2 | cside
    · exact mSeg_inter_of_sep (α := α) (β := β) (γ := γ) hxp hxu
        (by rw [hf]; exact corner_orient_side_nonpos hp arc p hp42 hin_p)
        (by rw [hf]; exact (side_orient_hub_neg hp arc).le)
        (Or.inr (by rw [hf]; exact side_orient_hub_neg hp arc))
        (by rw [hf]; exact (side_orient_arc hp arc u hu42 hou).1)
        (by rw [hf]; exact (side_orient_arc hp arc w hw42 how).1)
        (Or.inl (by rw [hf]; exact (side_orient_arc hp arc u hu42 hou).2 c1.1 c1.2))
    · exact mSeg_inter_of_sep (α := α) (β := β) (γ := γ) hxp hxu
        (by rw [hf]; exact corner_orient_side_nonpos hp arc p hp42 hin_p)
        (by rw [hf]; exact (side_orient_hub_neg hp arc).le)
        (Or.inr (by rw [hf]; exact side_orient_hub_neg hp arc))
        (by rw [hf]; exact (side_orient_arc hp arc u hu42 hou).1)
        (by rw [hf]; exact (side_orient_arc hp arc w hw42 how).1)
        (Or.inr (by rw [hf]; exact (side_orient_arc hp arc w hw42 how).2 c2.1 c2.2))
    · -- `(u, w)` IS the side `(sPt1, sPt2)` of `hp`!
      have hu0 : evalAff α β γ (mPt u) = 0 := by
        unfold mPt; rw [evalAff_mkPt, hf]
        rcases cside with ⟨hu1, _⟩ | ⟨hu2, _⟩
        · rw [show u = sPt1 hp arc from Fin.ext hu1]; unfold orientZ; norm_cast; ring
        · rw [show u = sPt2 hp arc from Fin.ext hu2]; unfold orientZ; norm_cast; ring
      have hw0 : evalAff α β γ (mPt w) = 0 := by
        unfold mPt; rw [evalAff_mkPt, hf]
        rcases cside with ⟨_, hw2⟩ | ⟨_, hw1⟩
        · rw [show w = sPt2 hp arc from Fin.ext hw2]; unfold orientZ; norm_cast; ring
        · rw [show w = sPt1 hp arc from Fin.ext hw1]; unfold orientZ; norm_cast; ring
      have hx0 : evalAff α β γ x = 0 :=
        le_antisymm (evalAff_nonpos_of_mem_seg hxu hu0.le hw0.le) (evalAff_nonneg_of_mem_seg hxu hu0.ge hw0.ge)
      have hp_np : evalAff α β γ (mPt p) ≤ 0 := by
        unfold mPt; rw [evalAff_mkPt, hf]; exact_mod_cast corner_orient_side_nonpos hp arc p hp42 hin_p
      have hh_neg : evalAff α β γ (mPt ⟨42 + hp.val, by omega⟩) < 0 := by
        unfold mPt; rw [evalAff_mkPt, hf]; exact_mod_cast side_orient_hub_neg hp arc
      rcases mem_seg_eq_of_nonpos hxp hp_np hh_neg.le (Or.inr hh_neg) hx0 with ⟨hfp, hxp'⟩ | ⟨hfh, _⟩
      · have hpo : orientZ (mCoord (sPt1 hp arc)) (mCoord (sPt2 hp arc)) (mCoord p) = 0 := by
          unfold mPt at hfp; rw [evalAff_mkPt, hf] at hfp; exact_mod_cast hfp
        have hlt := sPt_lt42 hp arc
        rw [orientZ_parabola _ _ _ hlt.1 hlt.2 hp42] at hpo
        have hne_s : ((sPt2 hp arc).val : Int) - (sPt1 hp arc).val ≠ 0 := by
          have hs := hubQuadData_sorted hp; fin_cases arc <;> dsimp [sPt1, sPt2, quadSide1, quadSide2] <;> omega
        have hp_eq : p.val = (sPt1 hp arc).val ∨ p.val = (sPt2 hp arc).val := by
          rcases mul_eq_zero.mp hpo with h1 | h2
          · rcases mul_eq_zero.mp h1 with h11 | h12
            · rcases mul_eq_zero.mp h11 with h0 | h12'
              · exact absurd h0 (by decide)
              · exact absurd h12' hne_s
            · exact Or.inr (by omega)
          · exact Or.inl (by omega)
        have hpuw : p = u ∨ p = w := by
          rcases cside with ⟨hu1, hw2⟩ | ⟨hu2, hw1⟩ <;> rcases hp_eq with h1 | h2
          · exact Or.inl (Fin.ext (h1.trans hu1.symm))
          · exact Or.inr (Fin.ext (h2.trans hw2.symm))
          · exact Or.inr (Fin.ext (h1.trans hw1.symm))
          · exact Or.inl (Fin.ext (h2.trans hu2.symm))
        exact ⟨p, Or.inl rfl, hpuw, hxp'⟩
      · exact absurd hfh (ne_of_lt hh_neg)
  -- Case 1: `b = 62` or `d = 62`
  by_cases hb62 : b.val = 62
  · have ha42 := adj_inf_lt42 b a hb62 hab.symm
    by_cases hd62 : d.val = 62
    · have hc42 := adj_inf_lt42 d c hd62 hcd.symm
      have hac_lt : a.val < c.val := by
        have hne_ac : a.val ≠ c.val := fun h => hdist (Or.inl ⟨Fin.ext h, Fin.ext (by omega)⟩)
        omega
      have hbd : d = b := Fin.ext (by omega)
      rw [hbd] at hx2 ⊢
      have ho_ne : orientZ (mCoord b) (mCoord a) (mCoord c) ≠ 0 := by
        rw [mCoord_of_inf b hb62, mCoord_of_lt42 a ha42, mCoord_of_lt42 c hc42]
        unfold orientZ
        have ha0 : (0 : Int) ≤ a.val := by omega
        have hc0 : (0 : Int) ≤ c.val := by omega
        have ha1 : (a.val : Int) < 42 := by omega
        have hc1 : (c.val : Int) < 42 := by omega
        have hlt' : (a.val : Int) < c.val := by omega
        have hfac : (4 * (a.val : Int) - 80) * (-4 * (c.val : Int) * c.val - 4000) -
            (-4 * (a.val : Int) * a.val - 4000) * (4 * (c.val : Int) - 80) =
            16 * ((c.val : Int) - a.val) * (1400 - ((a.val : Int) - 20) * ((c.val : Int) - 20)) := by
          ring
        have hpos : 0 < 1400 - ((a.val : Int) - 20) * ((c.val : Int) - 20) := by nlinarith
        have hmul : 0 < 16 * ((c.val : Int) - a.val) * (1400 - ((a.val : Int) - 20) * ((c.val : Int) - 20)) := by
          positivity
        linarith
      have hx_eq := mSeg_inter_incident_of_orient (by rwa [segment_symm]) (by rwa [segment_symm]) ho_ne
      exact ⟨b, Or.inr rfl, Or.inr rfl, hx_eq⟩
    · have ht_a := tangVal_inf_pos a.val ha42 b hb62
      have ht_aa : tangVal a.val (mCoord a) = 0 := by rw [tangVal_outer a.val a ha42]; ring
      have ht_c : tangVal a.val (mCoord c) ≤ 0 := by
        by_cases hca' : c.val = a.val
        · rw [show c = a from Fin.ext hca']; linarith
        · exact (tangVal_other_neg a.val c hca' (by omega)).le
      have ht_d := tangVal_other_neg a.val d (by omega) hd62
      exact swap_edge (mSeg_inter_of_sep
        (α := 2 * (a.val : Int)) (β := 1) (γ := -4 * (a.val : Int) * a.val)
        hx2 hx1 ht_c ht_d.le (Or.inr ht_d) ht_aa.ge ht_a.le (Or.inr ht_a))
  by_cases hd62 : d.val = 62
  · have hc42 := adj_inf_lt42 d c hd62 hcd.symm
    have ht_d := tangVal_inf_pos c.val hc42 d hd62
    have ht_cc : tangVal c.val (mCoord c) = 0 := by rw [tangVal_outer c.val c hc42]; ring
    have ht_a : tangVal c.val (mCoord a) ≤ 0 := by
      by_cases hac' : a.val = c.val
      · rw [show a = c from Fin.ext hac']; linarith
      · exact (tangVal_other_neg c.val a hac' (by omega)).le
    have ht_b : tangVal c.val (mCoord b) ≤ 0 := by
      by_cases hbc' : b.val = c.val
      · rw [show b = c from Fin.ext hbc']; linarith
      · exact (tangVal_other_neg c.val b hbc' hb62).le
    have hneg_ab : tangVal c.val (mCoord a) < 0 ∨ tangVal c.val (mCoord b) < 0 := by
      by_cases hac' : a.val = c.val
      · right; exact tangVal_other_neg c.val b (by omega) hb62
      · left; exact tangVal_other_neg c.val a hac' (by omega)
    exact mSeg_inter_of_sep
      (α := 2 * (c.val : Int)) (β := 1) (γ := -4 * (c.val : Int) * c.val)
      hx1 hx2 ht_a ht_b hneg_ab ht_cc.ge ht_d.le (Or.inr ht_d)
  -- Case 2: `a, b < 42`
  by_cases hb42 : b.val < 42
  · have ha42 : a.val < 42 := by omega
    have hnh1 := nhAdj_ordered_of_lt a b ha42 hb42 hab_lt hab
    by_cases hd42 : d.val < 42
    · have hc42 : c.val < 42 := by omega
      have hnh2 := nhAdj_ordered_of_lt c d hc42 hd42 hcd_lt hcd
      by_cases hac : a.val = c.val
      · have hbd : b.val ≠ d.val := fun h => hdist (Or.inl ⟨Fin.ext hac, Fin.ext h⟩)
        have hc_eq : c = a := Fin.ext hac.symm
        rw [hc_eq] at hx2 ⊢
        have ho_ne : orientZ (mCoord a) (mCoord b) (mCoord d) ≠ 0 := by
          rw [orientZ_parabola a b d ha42 hb42 hd42]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)) (by omega)
        exact ⟨a, Or.inl rfl, Or.inl rfl, mSeg_inter_incident_of_orient hx1 hx2 ho_ne⟩
      · have hac_lt : a.val < c.val := by omega
        by_cases hbc : b.val ≤ c.val
        · exact mSeg_inter_of_sep (α := 1) (β := 0) (γ := -4 * (b.val : Int)) hx1 hx2
            (by rw [mCoord_of_lt42 a ha42]; omega)
            (by rw [mCoord_of_lt42 b hb42]; omega)
            (Or.inl (by rw [mCoord_of_lt42 a ha42]; omega))
            (by rw [mCoord_of_lt42 c hc42]; omega)
            (by rw [mCoord_of_lt42 d hd42]; omega)
            (Or.inr (by rw [mCoord_of_lt42 d hd42]; omega))
        · have hdb : d.val ≤ b.val := by
            by_contra hbd; push Not at hbd
            exact nhAdjOrdered_nonCross a.val b.val c.val d.val hnh1 hnh2 ⟨hac_lt, by omega, hbd⟩
          obtain ⟨α, β, γ, hf⟩ := orient_as_aff (mCoord c) (mCoord d)
          have ha_neg : orientZ (mCoord c) (mCoord d) (mCoord a) < 0 := by
            rw [orientZ_parabola c d a hc42 hd42 ha42]
            exact parab_neg_left hac_lt hcd_lt
          have hb_nonpos : orientZ (mCoord c) (mCoord d) (mCoord b) ≤ 0 := by
            rw [orientZ_parabola c d b hc42 hd42 hb42]
            by_cases hbd : d.val = b.val
            · rw [hbd]; simp
            · exact (parab_neg_right hcd_lt (by omega)).le
          have hc0 : evalAff α β γ (mPt c) = 0 := by unfold mPt; rw [evalAff_mkPt, hf]; unfold orientZ; norm_cast; ring
          have hd0 : evalAff α β γ (mPt d) = 0 := by unfold mPt; rw [evalAff_mkPt, hf]; unfold orientZ; norm_cast; ring
          have hx0 : evalAff α β γ x = 0 :=
            le_antisymm (evalAff_nonpos_of_mem_seg hx2 hc0.le hd0.le) (evalAff_nonneg_of_mem_seg hx2 hc0.ge hd0.ge)
          have ha' : evalAff α β γ (mPt a) < 0 := by unfold mPt; rw [evalAff_mkPt, hf]; exact_mod_cast ha_neg
          have hb' : evalAff α β γ (mPt b) ≤ 0 := by unfold mPt; rw [evalAff_mkPt, hf]; exact_mod_cast hb_nonpos
          rcases mem_seg_eq_of_nonpos hx1 ha'.le hb' (Or.inl ha') hx0 with ⟨hfa, _⟩ | ⟨hfb, hxb⟩
          · exact absurd hfa (ne_of_lt ha')
          · have hbd_eq : b = d := by
              have hbo : orientZ (mCoord c) (mCoord d) (mCoord b) = 0 := by
                unfold mPt at hfb; rw [evalAff_mkPt, hf] at hfb; exact_mod_cast hfb
              rw [orientZ_parabola c d b hc42 hd42 hb42] at hbo
              have hne1 : (d.val : Int) - c.val ≠ 0 := by omega
              have hne2 : (b.val : Int) - c.val ≠ 0 := by omega
              rcases mul_eq_zero.mp hbo with h1 | h2
              · rcases mul_eq_zero.mp h1 with h11 | h12
                · rcases mul_eq_zero.mp h11 with h0 | hdc
                  · exact absurd h0 (by decide)
                  · exact absurd hdc hne1
                · exact Fin.ext (by omega)
              · exact absurd h2 hne2
            exact ⟨b, Or.inr rfl, Or.inr hbd_eq, hxb⟩
    · have hc42 : c.val < 42 := by
        by_contra hge; push Not at hge
        exact not_adj_hub_hub c d hge (by omega) hcd
      let hd_idx : Fin 20 := ⟨d.val - 42, by omega⟩
      have hd_eq : d = ⟨42 + hd_idx.val, by omega⟩ := Fin.ext (by dsimp [hd_idx]; omega)
      have hin_c : inHubQuad hd_idx c.val = true := (adj_hub_outer_iff hd_idx c hc42).mp (hd_eq ▸ hcd.symm)
      have hres := hub_vs_outer c a b hd_idx hc42 hin_c ha42 hb42 hab_lt hnh1 (hd_eq ▸ hx2) hx1
      rw [← hd_eq] at hres
      exact swap_edge hres
  -- Case 3: `(a, b)` outer-hub (`a < 42 ≤ b < 62`)
  have ha42 : a.val < 42 := by
    by_contra hge; push Not at hge
    exact not_adj_hub_hub a b hge (by omega) hab
  let hb_idx : Fin 20 := ⟨b.val - 42, by omega⟩
  have hb_eq : b = ⟨42 + hb_idx.val, by omega⟩ := Fin.ext (by dsimp [hb_idx]; omega)
  have hin_a : inHubQuad hb_idx a.val = true := (adj_hub_outer_iff hb_idx a ha42).mp (hb_eq ▸ hab.symm)
  by_cases hd42 : d.val < 42
  · have hc42 : c.val < 42 := by omega
    have hnh2 := nhAdj_ordered_of_lt c d hc42 hd42 hcd_lt hcd
    have hres := hub_vs_outer a c d hb_idx ha42 hin_a hc42 hd42 hcd_lt hnh2 (hb_eq ▸ hx1) hx2
    rw [← hb_eq] at hres
    exact hres
  -- Both edges are outer-hub
  have hc42 : c.val < 42 := by
    by_contra hge; push Not at hge
    exact not_adj_hub_hub c d hge (by omega) hcd
  let hd_idx : Fin 20 := ⟨d.val - 42, by omega⟩
  have hd_eq : d = ⟨42 + hd_idx.val, by omega⟩ := Fin.ext (by dsimp [hd_idx]; omega)
  have hin_c : inHubQuad hd_idx c.val = true := (adj_hub_outer_iff hd_idx c hc42).mp (hd_eq ▸ hcd.symm)
  by_cases hsame : hb_idx = hd_idx
  · have hbd_eq : d = b := by
      have hv : hb_idx.val = hd_idx.val := congrArg Fin.val hsame
      exact Fin.ext (by dsimp [hb_idx, hd_idx] at hv; omega)
    have hne_ac : a.val ≠ c.val := fun h => hdist (Or.inl ⟨Fin.ext h, hbd_eq.symm⟩)
    rw [hbd_eq] at hx2 ⊢
    have ho_ne : orientZ (mCoord b) (mCoord a) (mCoord c) ≠ 0 := by
      rw [hb_eq]
      exact corner_orient_ne_zero hb_idx a c ha42 hc42 hin_a (hsame ▸ hin_c) hne_ac
    exact ⟨b, Or.inr rfl, Or.inr rfl, mSeg_inter_incident_of_orient (by rwa [segment_symm]) (by rwa [segment_symm]) ho_ne⟩
  · obtain ⟨arc, hc_nn, hd_pos⟩ := other_hub_side_pos hb_idx hd_idx hsame
    obtain ⟨α, β, γ, hf⟩ := orient_as_aff (mCoord (sPt1 hb_idx arc)) (mCoord (sPt2 hb_idx arc))
    exact mSeg_inter_of_sep (α := α) (β := β) (γ := γ) hx1 hx2
      (by rw [hf]; exact corner_orient_side_nonpos hb_idx arc a ha42 hin_a)
      (by rw [hb_eq, hf]; exact (side_orient_hub_neg hb_idx arc).le)
      (Or.inr (by rw [hb_eq, hf]; exact side_orient_hub_neg hb_idx arc))
      (by rw [hf]; exact hc_nn c hc42 hin_c)
      (by rw [hd_eq, hf]; exact hd_pos.le)
      (Or.inr (by rw [hd_eq, hf]; exact hd_pos))

private lemma edge_inter_helper (a b c d : Fin 63)
    (hab : mirzakhani.Adj a b) (hcd : mirzakhani.Adj c d)
    (hdist : ¬((a = c ∧ b = d) ∨ (a = d ∧ b = c)))
    (x : R2)
    (hx1 : x ∈ segment ℝ (mPt a) (mPt b))
    (hx2 : x ∈ segment ℝ (mPt c) (mPt d)) :
    ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = mPt v := by
  have h1 : ∃ a' b', (a' = a ∧ b' = b ∨ a' = b ∧ b' = a) ∧ a'.val < b'.val ∧
      mirzakhani.Adj a' b' ∧ x ∈ segment ℝ (mPt a') (mPt b') := by
    by_cases h : a.val < b.val
    · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, h, hab, hx1⟩
    · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, by have := hab.ne; omega, hab.symm, by rwa [segment_symm]⟩
  have h2 : ∃ c' d', (c' = c ∧ d' = d ∨ c' = d ∧ d' = c) ∧ c'.val < d'.val ∧
      mirzakhani.Adj c' d' ∧ x ∈ segment ℝ (mPt c') (mPt d') := by
    by_cases h : c.val < d.val
    · exact ⟨c, d, Or.inl ⟨rfl, rfl⟩, h, hcd, hx2⟩
    · exact ⟨d, c, Or.inr ⟨rfl, rfl⟩, by have := hcd.ne; omega, hcd.symm, by rwa [segment_symm]⟩
  obtain ⟨a', b', hab_eq, hab_lt, hab', hx1'⟩ := h1
  obtain ⟨c', d', hcd_eq, hcd_lt, hcd', hx2'⟩ := h2
  have hdist' : ¬((a' = c' ∧ b' = d') ∨ (a' = d' ∧ b' = c')) := by
    intro h; apply hdist
    rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcd_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hwrap : ∀ {v}, (v = a' ∨ v = b') → (v = c' ∨ v = d') →
      (v = a ∨ v = b) ∧ (v = c ∨ v = d) := by
    intro v hv1 hv2
    constructor
    · rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hv1; exact hv1.symm]
    · rcases hcd_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hv2; exact hv2.symm]
  by_cases hac : a'.val ≤ c'.val
  · obtain ⟨v, hv1, hv2, hvx⟩ := edge_inter_norm a' b' c' d' hab' hcd' hab_lt hcd_lt hac hdist' x hx1' hx2'
    exact ⟨v, (hwrap hv1 hv2).1, (hwrap hv1 hv2).2, hvx⟩
  · obtain ⟨v, hv1, hv2, hvx⟩ := edge_inter_norm c' d' a' b' hcd' hab' hcd_lt hab_lt (by omega)
      (by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hdist' (Or.inl ⟨h1.symm, h2.symm⟩)
        · exact hdist' (Or.inr ⟨h2.symm, h1.symm⟩)) x hx2' hx1'
    exact ⟨v, (hwrap hv2 hv1).1, (hwrap hv2 hv1).2, hvx⟩

/-- Mirzakhani's 63-vertex graph admits an exact integer straight-line planar drawing. -/
theorem hasPlanarDrawing_mirzakhani : HasPlanarDrawing mirzakhani :=
  ⟨mPt, mPt_inj, vertex_not_on_edge, edge_inter_helper⟩

end Erdos631
