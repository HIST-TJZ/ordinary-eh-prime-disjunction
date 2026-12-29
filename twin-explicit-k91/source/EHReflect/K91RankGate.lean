import EHReflect.K91RankParity
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set

theorem roughRank_nn91 {G : Parts→ℝ} (hG : ∀ l,0≤G l)
    (x y : Pair→Parts) (b v : ℝ) (n : ℕ) (w : Pair) :
    0≤roughRank91 x y b v n G w := by
  unfold roughRank91
  split <;> first | exact hG _ | exact le_rfl

theorem parityRank_nn91 {G : Parts→ℝ} (hG : ∀ l,0≤G l)
    (x y : Pair→Parts) (b v : ℝ) (N : ℕ) (p : Bool) (w : Pair) :
    0≤parityRank91 x y b v N p G w := by
  unfold parityRank91
  apply sum_nonneg
  intro n hn
  split <;> first | exact roughRank_nn91 hG _ _ _ _ _ _ | exact le_rfl

theorem parityRank_dominates91 {G : Parts→ℝ} (hG : ∀ l,0≤G l)
    (x y : Pair→Parts) (b v : ℝ) (N : ℕ) (p : Bool) (w : Pair)
    (hlen : 0<(x w).length) (hN : (x w).length≤N)
    (hpar : decide ((x w).length%2=1)=p)
    (hx : 2*v≤least (x w)) (hy : b≤least (y w)) :
    G (x w)≤parityRank91 x y b v N p G w := by
  let n := (x w).length-1
  have hlen' : (x w).length=n+1 := by dsimp [n];omega
  have hn : n∈range N := mem_range.mpr (by omega)
  have hpar' : decide ((n+1)%2=1)=p := by simpa only [←hlen'] using hpar
  have he : (if decide ((n+1)%2=1)=p then roughRank91 x y b v n G w else 0)=G (x w) := by
    rw [if_pos hpar',roughRank91,if_pos ⟨hlen',hx,hy⟩]
  unfold parityRank91
  rw [←he]
  apply single_le_sum (f:=fun k=>if decide ((k+1)%2=1)=p then roughRank91 x y b v k G w else 0) _ hn
  intro k hk
  by_cases H : decide ((k+1)%2=1)=p
  · simpa only [if_pos H] using roughRank_nn91 hG x y b v k w
  · simp [H]
#print axioms parityRank_dominates91
end EHReflect.Arithmetic.Frozen91
