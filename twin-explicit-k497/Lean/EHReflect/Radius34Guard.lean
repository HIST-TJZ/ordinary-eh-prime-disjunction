import EHReflect.Radius34Partner
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Four
theorem layer_cost34 {L : ℕ} (hL : 10≤L) (hU : L≤61) :
    Four.dy L * unitPriceTightDirect L +
      ∑ i ∈ Finset.Ico 1 (L+1), Four.dy i * unitPriceTightDirect i ≤ 358000 := by
  have htail := dy_suffix (show 1≤L by omega)
  rw [show 2*Four.dy 1=(1:ℝ) by norm_num [Four.dy]] at htail
  have hcast : (↑(Finset.Ico 1 (L+1)).card:ℝ)≤61 := by
    rw [Nat.card_Ico];exact_mod_cast (show L+1-1≤61 by omega)
  have ha := guard_costTightDirect L
  have hb := sum_le_sum (s:=Finset.Ico 1 (L+1)) (fun i _ => guard_costTightDirect i)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hb
  linarith only [ha,hb,hcast,htail]
#print axioms layer_cost34
end EHReflect.Resolution.Radius
