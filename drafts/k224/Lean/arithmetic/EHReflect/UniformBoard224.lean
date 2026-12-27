import EHReflect.UniformMark224
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Finset Limit Filter Topology MeasureTheory

def rateEps (w l0 l1 E1 E2 eps : ℝ) :=
  (E1+eps)/(2*l0)+l0/2*((101/100)/w)+
  ((E2+eps)/(2*l1)+(101/100)*l1/2)*(2*Real.sqrt w+eps)
def costM (w l0 l1 B : ℝ) :=
  1/(2*l0)*B^2+l0/2+Real.sqrt w/(2*l1)*B^2+w*l1*Real.sqrt w/2

theorem board_uniform {o : Mode} {δ b B r w l0 l1 E1 E2 eps D : ℝ}
    {k : ℕ} {f : Parts→ℝ} (he : EHAt (stride224 δ)) (ho : o.Allowed) (hδ : 0<δ)
    (hB : 0≤B) (hr : 0<r) (hw : 0<w) (hw1 : w≤r) (hw2 : w≤1)
    (hb : 0<b) (hb' : b≤1) (hl0 : 0<l0) (hl1 : 0<l1) (heps : 0<eps)
    (hf : PrefixBound f k D)
    (hroom : ∀ x : Parts,x.length=k → inBox x → f x≠0 →
      x.sum+(w+2*r)+2*b≤1-o.loss-δ) :
    ∀ᶠ X : ℕ in atTop, GoodBase X →
      ∀ H,SmoothCost 7 B H → Ends H → (∀ x,r<x → H x=0) →
        energy497 H≤E1 → cumulative (deriv (deriv H)) 1≤E2 →
      o.charge X k (fun x T Z=>f x*(|sieve (Real.log X) H T| * shieldAt224 X b Z))≤
        o.ratio X*(rateEps w l0 l1 E1 E2 eps*((27/20)/b*probe X k f))+
          D*costM w l0 l1 B*Test.totalError224 δ k X := by
  filter_upwards [ho.stage224 hδ,ready_uniform he hB hr hw hw1 hw2 hl0 hl1 heps,shield224_fixed hb hb']
    with X hX hU hG
  intro hgood H hc hends hs hE1 hE2
  have hstage := hX hgood
  obtain ⟨h0,h1,h2,h3⟩ := hU H hc hends hs hE1 hE2
  have hnn : 0≤Test.norm X (shield224 b) := by
    rw [shield224_norm]
    exact mul_nonneg (factor_pos hstage.toStage.base.window).le (Short.square_nn (prime_large _ _) _ _)
  exact (board hstage hw hl0 hl1 hb hnn hG hf hroom h0 h1 h2 h3).trans_eq (by unfold costM rateEps; ring)

#print axioms board_uniform
end EHReflect.Arithmetic.DirectMark224
