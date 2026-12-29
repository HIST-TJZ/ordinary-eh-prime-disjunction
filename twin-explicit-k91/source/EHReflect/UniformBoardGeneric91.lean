import EHReflect.UniformMark224
import EHReflect.UniformBoard224
import EHReflect.DirectBoardGeneric91
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Finset Limit Filter Topology MeasureTheory

theorem board_uniform_generic {o : Mode} {δ b B r w l0 l1 E1 E2 eps D C : ℝ} {F : ℝ→ℝ}
    {k : ℕ} {f : Parts→ℝ} (he : EHAt (stride224 δ)) (ho : o.Allowed) (hδ : 0<δ)
    (hF : GenericShield224.Profile F) (hC : energy497 F<C) (hB : 0≤B) (hr : 0<r) (hw : 0<w) (hw1 : w≤r) (hw2 : w≤1)
    (hb : 0<b) (hb' : b≤1) (hl0 : 0<l0) (hl1 : 0<l1) (heps : 0<eps)
    (hf : PrefixBound f k D)
    (hroom : ∀ x : Parts,x.length=k → inBox x → f x≠0 →
      x.sum+(w+2*r)+2*b≤1-o.loss-δ) :
    ∀ᶠ X : ℕ in atTop, GoodBase X →
      ∀ H,SmoothCost 7 B H → Ends H → (∀ x,r<x → H x=0) →
        energy497 H≤E1 → cumulative (deriv (deriv H)) 1≤E2 →
      o.charge X k (fun x T Z=>f x*(|sieve (Real.log X) H T| * GenericShield224.shieldAt F X b Z))≤
        o.ratio X*(rateEps w l0 l1 E1 E2 eps*(C/b*probe X k f))+
          D*costM w l0 l1 B*Test.totalError224 δ k X := by
  filter_upwards [ho.stage224 hδ,ready_uniform he hB hr hw hw1 hw2 hl0 hl1 heps,GenericShield224.norm_fixed hF hb hb' (le_refl (energy497 F)) (sub_pos.mpr hC)]
    with X hX hU hG
  intro hgood H hc hends hs hE1 hE2
  have hstage := hX hgood
  obtain ⟨h0,h1,h2,h3⟩ := hU H hc hends hs hE1 hE2
  have hg : Test.norm X (GenericShield224.shield F b)≤C/b := by
    have hh := hG.2
    rw [add_sub_cancel] at hh
    exact hh
  exact (board_generic hstage hF hw hl0 hl1 hb hG.1 hg hf hroom h0 h1 h2 h3).trans_eq (by unfold costM rateEps; ring)

#print axioms board_uniform_generic
end EHReflect.Arithmetic.DirectMark224
