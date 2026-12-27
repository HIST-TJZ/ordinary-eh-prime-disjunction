import EHReflect.K91ThirdDepth
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset
set_option maxHeartbeats 0

theorem depthPrice_bound (c B : ℝ) (hB : 0≤B) (r a b : ℕ) :
    depthPrice c B r a b ≤
      B*((r:ℝ)^2+3*r+2+(2*r+3)*jointMean a b+(jointMean a b+1)^2+c*(r+1+jointMean a b)) := by
  unfold depthPrice
  apply mul_le_mul_of_nonneg_left _ hB
  linarith only [jointSqPrice_bound a b]

theorem third_span_depth {F : Word→ℝ} {N : ℕ} {c B : ℝ} (hB : 0≤B)
    (h : ∀ l r a b, grade (node l r (a+b+1))≤N →
      |jump F l (b::r) a + jump F (l++[a]) r b - jump F l r (a+b+1)| ≤
      B*((node l r (a+b+1)).length+1)*((node l r (a+b+1)).length+2+c))
    (l r : Word) (a b : ℕ) (hg : grade (node l r (a+b+1))≤N) :
    |span F l r a b| ≤
      B*(((node l r (a+b+1)).length:ℝ)^2+3*(node l r (a+b+1)).length+2+
        (2*(node l r (a+b+1)).length+3)*jointMean a b+(jointMean a b+1)^2+
        c*((node l r (a+b+1)).length+1+jointMean a b)) := by
  refine (compare_third_potential (V:=depthPrice c B)
    (J:=fun r _ _=>B*((r:ℝ)+1)*(r+2+c)) h (depthPrice_step c B hB) l r a b hg).trans ?_
  exact depthPrice_bound c B hB _ _ _

#print axioms third_span_depth
end EHReflect.Moments.Coupled
