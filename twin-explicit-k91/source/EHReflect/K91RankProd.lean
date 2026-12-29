import EHReflect.K91RankTransfer
import EHReflect.ProductMom
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set
open Lower91

def rankProd91 (x y : Pair→Parts) (b : ℝ) (n : ℕ) (w : Pair) : ℝ :=
  if (x w).length=n+1 ∧ b≤least (y w) then (x w).prod^2 else 0

theorem rankProd_point91 {F : ℝ→ℝ} (hF : GenericShield224.Profile F)
    {b : ℝ} (hb : 0<b) (hb' : b≤1) (n : ℕ) (x y : Pair→Parts)
    (w : Pair) :
    rankProd91 x y b n w≤(1/((n+1).factorial:ℝ))*markedGeneric x y F b n List.prod w := by
  have hfac : (0:ℝ)<(n+1).factorial := by positivity
  by_cases h : (x w).length=n+1 ∧ b≤least (y w)
  · rw [rankProd91,if_pos h,markedGeneric,selectRank,if_pos h.1,
      profile_rough91 hF hb hb' h.2,one_pow,mul_one]
    apply le_of_eq
    field_simp [hfac.ne']
    ring
  · rw [rankProd91,if_neg h,markedGeneric,selectRank]
    apply mul_nonneg (by positivity)
    split
    · have hsq := sq_nonneg ((x w).prod)
      rw [show ((n+1).factorial:ℝ)*(x w).prod*(x w).prod=((n+1).factorial:ℝ)*(x w).prod^2 by ring]
      exact mul_nonneg (mul_nonneg hfac.le hsq) (sq_nonneg _)
    · exact le_rfl

theorem rankProd_limit91 {a : Parts→ℝ} (n : ℕ) :
    (1/((n+1).factorial:ℝ))*dual n a List.prod =
      integralMom a (ones (n+1)) / (((n+1).factorial:ℝ)*weight (ones (n+1))) := by
  rw [product_moment]
  have hF : (0:ℝ)<(n+1).factorial := by positivity
  have hW : 0<weight (ones (n+1)) := weight_pos _
  have hdual : dual n a List.prod=productMass a n := by
    unfold dual productMass
    congr 1
    funext l;ring
  rw [hdual]
  field_simp [hF.ne',hW.ne'] <;> ring

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
theorem rankProd_event91 {F : ℝ→ℝ} (hF : GenericShield224.Profile F)
    {a : Parts→ℝ} {x y : Pair→Parts} {b δ C : ℝ}
    (hf : Family u (samplesGeneric R x y F b δ) C a)
    (hs : unitRows u R x) (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos)
    (hb : 0<b) (hb' : b≤1) (hδ : 0<δ)
    (n : ℕ) (hr : 50*δ*Four.rankFactor n≤1)
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),(R i).eval (rankProd91 x y b n)≤
      integralMom a (ones (n+1)) / (((n+1).factorial:ℝ)*weight (ones (n+1)))+eps := by
  have ht := (exact_rank hf hs hδ hr List.continuous_prod).const_mul (1/((n+1).factorial:ℝ))
  rw [rankProd_limit91] at ht
  have hh := ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ heps))
  filter_upwards [hp,hh] with i hi hi'
  have H := Row.mono hi (f:=rankProd91 x y b n)
    (g:=(1/((n+1).factorial:ℝ)) • markedGeneric x y F b n List.prod) (fun j _=>rankProd_point91 hF hb hb' n x y ((R i).point j))
  rw [Row.smul] at H
  exact H.trans hi'.le
#print axioms rankProd_point91
#print axioms rankProd_event91
end EHReflect.Arithmetic.Frozen91
