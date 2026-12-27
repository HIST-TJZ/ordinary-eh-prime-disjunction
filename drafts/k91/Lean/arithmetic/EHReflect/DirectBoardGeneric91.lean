import EHReflect.DirectMarkPoint224
import EHReflect.BatchGeneric91
import EHReflect.MovedAbsolute
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Finset Limit
open Resolution.Aux224

theorem board_generic {X k : ℕ} {o : Mode} {δ b C D w l0 l1 W : ℝ} {f : Parts→ℝ}
    {H F : ℝ→ℝ} {M0 M1 M2 M3 E0 E1 E2 E3 : ℝ}
    (hr : Stage224 o X δ) (hF : GenericShield224.Profile F) (hw : 0<w) (hl0 : 0<l0) (hl1 : 0<l1)
    (hb : 0<b) (hc0 : 0≤Test.norm X (GenericShield224.shield F b)) (hc1 : Test.norm X (GenericShield224.shield F b)≤C/b)
    (hf : PrefixBound f k D)
    (hroom : ∀ x : Parts,x.length=k → inBox x → f x≠0 →
      x.sum+W+2*b≤1-o.loss-δ)
    (h0 : (singletonBatch (1/(2*l0)) H).Ready X M0 W E0)
    (h1 : (singletonBatch (l0/2) (rescale w aux)).Ready X M1 W E1)
    (h2 : (markedQ X w l1 H).Ready X M2 W E2)
    (h3 : (markedR X w l1).Ready X M3 W E3) :
    o.charge X k (fun x T Z=>f x*(|sieve (Real.log X) H T| *GenericShield224.shieldAt F X b Z)) ≤
      o.ratio X*((E0+E1+E2+E3)*(C/b*probe X k f))+
      D*(M0+M1+M2+M3)*Test.totalError224 δ k X := by
  have h_le := hr.toStage.allowed.charge_mono (k:=k)
    (F:=fun x T Z=>f x*(|sieve (Real.log X) H T| *GenericShield224.shieldAt F X b Z))
    (G:=fun x T Z=>f x*(major X w l0 l1 H T*GenericShield224.shieldAt F X b Z))
    (fun x T Z _ ht _=>mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (point hw hl0 hl1 hr.toStage.base.window.log_pos ht H)
        (GenericShield224.nn F b _ _)) (hf.nonneg x))
  refine h_le.trans ?_
  have hA := h0.income_leGeneric hr hF hc0 hc1 hb hf hroom true
  have hB := h1.income_leGeneric hr hF hc0 hc1 hb hf hroom true
  have hC := h2.income_leGeneric hr hF hc0 hc1 hb hf hroom true
  have hD := h3.income_leGeneric hr hF hc0 hc1 hb hf hroom true
  simp only [Batch.weighted_firstGeneric] at hA hB hC hD
  have he := add_le_add (add_le_add (add_le_add hA hB) hC) hD
  simp only [major,add_mul,mul_add,Mode.charge_add]
  exact he.trans_eq (by ring)

#print axioms board_generic
end EHReflect.Arithmetic.DirectMark224
