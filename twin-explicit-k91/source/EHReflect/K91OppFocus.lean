import EHReflect.K91FlipRank
import EHReflect.OppWindow
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set
open Resolution.Alternate
abbrev rho91 : ℝ := (Resolution.K91.rho:ℝ)
abbrev alpha91 : ℝ := 1/2^25

def oppMassGate91 (w : Pair) : ℝ :=
  if (first w).length=2 ∧ firstVal (first w)∈Ioc d (2*d) ∧ rho91≤least (last w) then 1 else 0
def oppFrontAbs91 (w : Pair) : ℝ :=
  if (first w).length=2 ∧ firstVal (first w)∈Ioc d (2*d) ∧ rho91≤least (last w) ∧
      decide ((last w).length%2=1)=true then |Q (exp91 65) (last w)| else 0
def oppSwitchAbs91 (w : Pair) : ℝ :=
  if (first w).length=1 ∧ rho91≤least (last w) ∧ decide ((last w).length%2=1)=true then
    |Q (exp91 65) (last w)| else 0

theorem oppFrontAbs_nn91 (w : Pair) : 0≤oppFrontAbs91 w := by
  unfold oppFrontAbs91
  split <;> positivity

theorem opp_switch_compare91 (D : Board) (hS : Real.log 3/D.L≤1/2) :
    (D.switched d).eval oppSwitchAbs91≤32*(D.front false).eval oppFrontAbs91 := by
  have hd : 0<d := by norm_num [d,Resolution.K91.d]
  have hd' : d≤1/12 := by norm_num [d,Resolution.K91.d]
  unfold Row.eval
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  have hp := D.switch_pos hd hd' z hz
  have hq := D.front_pos false z hz
  have hnn : 0≤32*((D.front false).w z*oppFrontAbs91 ((D.front false).point z)) :=
    mul_nonneg (by norm_num) (mul_nonneg hq (oppFrontAbs_nn91 _))
  by_cases hw : (D.switched d).w z=0
  · rw [hw,zero_mul]
    exact hnn
  let w := (D.switched d).point z
  let y := (D.front false).point z
  change _*oppSwitchAbs91 w≤32*(_*oppFrontAbs91 y)
  by_cases h : (first w).length=1 ∧ rho91≤least (last w) ∧ decide ((last w).length%2=1)=true
  · have hy : (D.Y false z).length=1 := h.1
    have hB : (D.B z).length=2 := by
      by_contra hh
      exact hw (by simp [Board.switched,Board.switchPay,hh])
    have hpay : payment d (D.B z)≠0 := by
      intro hh
      exact hw (by simp [Board.switched,Board.switchPay,hh])
    have hband : firstVal (D.B z)∈Ioc d (2*d) := by
      by_contra hh
      rw [payment_eq hd hd',indicator_of_not_mem hh] at hpay
      exact hpay rfl
    have hbr := bridge hd hd' hz hS hw hy
    have hgate : (first y).length=2 ∧ firstVal (first y)∈Ioc d (2*d) ∧ rho91≤least (last y) ∧
         decide ((last y).length%2=1)=true := ⟨hB,hband,h.2.1,h.2.2⟩
    rw [oppSwitchAbs91,if_pos h,oppFrontAbs91,if_pos hgate]
    have he : last w=last y := rfl
    rw [he]
    exact (mul_le_mul_of_nonneg_right hbr.2 (abs_nonneg _)).trans_eq (by ring)
  · rw [oppSwitchAbs91,if_neg h,mul_zero]
    exact hnn

theorem rough_rank_bound91 {l : Parts} (h : rho91≤least l) (hs : l.sum≤2) : l.length≤2167 := by
  have hlist := (least_ge (by norm_num [rho91,Resolution.K91.rho])).mp h
  have hm : (l.length:ℝ)*rho91≤l.sum := by
    clear h hs
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.forall_mem_cons] at hlist
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.sum_cons]
      linarith only [hlist.1,ih hlist.2]
  have hb : (l.length:ℝ)≤2167 := by
    norm_num [rho91,Resolution.K91.rho] at hm
    linarith only [hm,hs]
  exact_mod_cast hb

theorem front_gate_dominance91 (D : Board) (hS : Real.log 3/D.L≤1/2) {z : Label} (hz : z∈D.table) :
    oppFrontAbs91 ((D.front false).point z)≤
      alpha91*oppMassGate91 ((D.front false).point z)+
      (1/(4*alpha91)) * parityRank91 last first flipB91 (rho91/2) 2167 true
        (rankSq (exp91 65)) ((D.front false).point z) := by
  let w := (D.front false).point z
  have ha : 0<alpha91 := by norm_num [alpha91]
  have hnn : 0≤parityRank91 last first flipB91 (rho91/2) 2167 true (rankSq (exp91 65)) w :=
    parityRank_nn91 expRank_nn91 _ _ _ _ _ _ _
  by_cases h : (first w).length=2 ∧ firstVal (first w)∈Ioc d (2*d) ∧ rho91≤least (last w) ∧
      decide ((last w).length%2=1)=true
  · have hd : 0<d := by norm_num [d,Resolution.K91.d]
    have hd' : d≤1/12 := by norm_num [d,Resolution.K91.d]
    have hpay : payment d (first w)≠0 := by
      rw [payment_eq hd hd',indicator_of_mem h.2.1]
      have hupper := h.2.1.2
      linarith only [hupper,hd']
    have hmiddle : d≤least (first w) :=
      (window hd hd' h.1 ((Board.B_near hz).trans hS) hpay).1
    have hflip : flipB91≤least (first w) :=
      (by norm_num [flipB91,Path.rad,d,Resolution.K91.d] : flipB91≤d).trans hmiddle
    have hsum : (last w).sum≤2 := by
      have hh := (Board.Y_near hz true).trans hS
      change |(last w).sum-1|≤1/2 at hh
      linarith only [(abs_le.mp hh).2]
    have hn : (last w).length≤2167 := rough_rank_bound91 h.2.2.1 hsum
    have hpos : 0<(last w).length := by
      by_contra! hh
      have he : (last w).length=0 := by omega
      rw [he] at h
      simp at h
    have hp := parityRank_dominates91 expRank_nn91 last first flipB91 (rho91/2) 2167 true w
      hpos hn h.2.2.2 (by linarith only [h.2.2.1]) hflip
    change oppFrontAbs91 w≤alpha91*oppMassGate91 w+_
    rw [oppFrontAbs91,if_pos h,oppMassGate91,if_pos ⟨h.1,h.2.1,h.2.2.1⟩,mul_one]
    have H : |Q (exp91 65) (last w)|≤alpha91+(1/(4*alpha91))*rankSq (exp91 65) (last w) := by
      have hs := sq_nonneg (|Q (exp91 65) (last w)|-2*alpha91)
      have hp : 0<4*alpha91 := by positivity
      have hs' : (|Q (exp91 65) (last w)|-alpha91)*(4*alpha91)≤|Q (exp91 65) (last w)|^2 := by nlinarith only [hs]
      have hh := (le_div_iff₀ hp).2 hs'
      rw [sq_abs] at hh
      unfold rankSq
      rw [one_div_mul_eq_div]
      linarith only [hh]
    exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_left hp (by positivity)) _)
  · change oppFrontAbs91 w≤alpha91*oppMassGate91 w+_
    rw [oppFrontAbs91,if_neg h]
    have hg : 0≤oppMassGate91 w := by unfold oppMassGate91;split <;> norm_num
    exact add_nonneg (mul_nonneg ha.le hg) (mul_nonneg (by positivity) hnn)

#print axioms opp_switch_compare91
#print axioms front_gate_dominance91
end EHReflect.Arithmetic.Frozen91
