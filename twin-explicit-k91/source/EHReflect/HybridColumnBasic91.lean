import EHReflect.HybridColumnDef91
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit Filter Topology MeasureTheory Set
theorem column_evalGeneric {β : Type*} (a c : Pair→Parts) (F : ℝ→ℝ) (b τ : ℝ) (k : ℕ) (r : Row β Pair) (f : Parts→ℝ) :
    (columnGeneric a c F b τ k r).eval f=r.eval (markedGeneric a c F b k (fun l=>Limit.cap τ l*f l)) := by
  apply sum_congr rfl
  intro j _
  simp only [columnGeneric,markedGeneric,selectRank]
  split <;> ring

theorem full_evalGeneric {β : Type*} (a c : Pair→Parts) (F : ℝ→ℝ) (b : ℝ) (k : ℕ) (r : Row β Pair) (f : Parts→ℝ) :
    (columnFullGeneric a c F b k r).eval f=r.eval (markedGeneric a c F b k f) := by
  apply sum_congr rfl
  intro j _
  simp only [columnFullGeneric,markedGeneric,selectRank]
  split <;> ring

theorem column_fullGeneric {β : Type*} (a c : Pair→Parts) (F : ℝ→ℝ) (b τ : ℝ) (k : ℕ) (r : Row β Pair)
    (ha : Holds r (fun p=>|(a p).sum-1|≤1/2)) (hτ : 0<τ) (hd : 50*τ*Four.rankFactor k≤1) (f : Parts→ℝ) :
    (columnGeneric a c F b τ k r).eval f=(columnFullGeneric a c F b k r).eval f := by
  rw [column_evalGeneric,full_evalGeneric]
  apply sum_congr rfl
  intro j hj
  by_cases hw : r.w j=0
  · rw [hw,zero_mul,zero_mul]
  have hs : 1/2≤(a (r.point j)).sum := by linarith only [(abs_le.mp (ha j hj hw)).1]
  unfold markedGeneric selectRank
  split
  · next hl => simp only [cap_full hτ hd hl hs,one_mul]
  · rfl

theorem back_rowGeneric {β : Type*} {a c : Pair→Parts} {r : Row β Pair} {k i : ℕ}
    (hr : Ordered r a c) (hi : i≤k) (F : ℝ→ℝ) (b : ℝ) (f : Parts→ℝ) :
    r.eval (markedGeneric a c F b k (f∘back i))=r.eval (markedGeneric a c F b k f) := by
  let G := fun l t : Parts=>((k+1).factorial:ℝ)*l.prod*f l*(Q (rescale b F) t)^2
  refine Eq.trans ?_ (hr k i hi G)
  congr 1
  funext w
  unfold markedGeneric selectRank
  split
  · next hl =>
      have he := back_perm (show i<(a w).length by omega)
      simp only [G,he.prod_eq,Function.comp_apply]
  · rfl


#print axioms column_fullGeneric
end EHReflect.Arithmetic
