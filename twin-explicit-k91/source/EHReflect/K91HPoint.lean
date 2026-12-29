import EHReflect.K91HLimited
import EHReflect.ReferenceSquare
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Finset Limit Moments Set
def hRaw91 (F : ℝ→ℝ) (w : Pair) : ℝ :=
  if (first w).length=1 ∧ hRho91≤least (last w) then rankSq F (last w) else 0

theorem rough_rank_small91 {l : Parts} (h : hRho91≤least l) (hs : l.sum≤1001/1000) : l.length≤hRanks91 := by
  have hlist := (least_ge (by norm_num [hRho91])).mp h
  have hm : (l.length:ℝ)*hRho91≤l.sum := by
    clear h hs
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.forall_mem_cons] at hlist
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.sum_cons]
      linarith only [hlist.1,ih hlist.2]
  have hb : (l.length:ℝ)≤1085 := by
    norm_num [hRho91] at hm
    linarith only [hm,hs]
  exact_mod_cast hb

theorem hraw_dominates91 {F : ℝ→ℝ} (w : Pair)
    (hx : |(first w).sum-1|≤1/2) (hy : |(last w).sum-1|≤1/1000) :
    hRaw91 F w ≤ hRoughAll91 last first hWidth91 (hRho91/2) hRanks91 (rankSq F) w := by
  have hG : ∀ l,0≤rankSq F l := fun l=>sq_nonneg _
  by_cases h : (first w).length=1 ∧ hRho91≤least (last w)
  · obtain ⟨x,hx'⟩ := List.length_eq_one.mp h.1
    have hmin : hWidth91≤least (first w) := by
      rw [hx'] at hx ⊢
      simp only [List.sum_singleton] at hx
      simp only [least]
      apply le_min
      · have hhalf : hWidth91≤1/2 := by norm_num [hWidth91,hRho91]
        exact hhalf.trans (show (1/2:ℝ)≤x by linarith only [(abs_le.mp hx).1])
      · norm_num [hWidth91,hRho91]
    have hn : (last w).length≤hRanks91 := rough_rank_small91 h.2 (by linarith only [(abs_le.mp hy).2])
    have hpos : 0<(last w).length := by
      by_contra! hh
      have hnil : (last w)=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hh)
      rw [hnil,List.sum_nil] at hy
      norm_num at hy
    let n := (last w).length-1
    have hlen : (last w).length=n+1 := by dsimp [n];omega
    have hmem : n∈range hRanks91 := mem_range.mpr (by omega)
    rw [hRaw91,if_pos h]
    have he : hRoughRank91 last first hWidth91 (hRho91/2) n (rankSq F) w=rankSq F (last w) := by
      rw [hRoughRank91,if_pos ⟨hlen,by rw [show 2*(hRho91/2)=hRho91 by ring]; exact h.2,hmin⟩]
    unfold hRoughAll91
    rw [←he]
    exact single_le_sum (f:=fun k=>hRoughRank91 last first hWidth91 (hRho91/2) k (rankSq F) w)
      (fun k _=>hRoughRank_nn91 hG _ _ _ _ _ _) hmem
  · rw [hRaw91,if_neg h]
    unfold hRoughAll91
    exact sum_nonneg fun k _=>hRoughRank_nn91 hG _ _ _ _ _ _


#print axioms hraw_dominates91
end EHReflect.Arithmetic.Frozen91
