import EHReflect.Radius35Partner
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Four
theorem layer_cost35 {L : ℕ} (hL : 10≤L) (hU : L≤61) :
    Four.dy L * unitPriceTightWide L +
      ∑ i ∈ Finset.Ico 1 (L+1), Four.dy i * unitPriceTightWide i ≤ 680000 := by
  have htail := dy_suffix (show 1≤L by omega)
  have hcast : (↑(Finset.Ico 1 (L+1)).card:ℝ)≤61 := by
    rw [Nat.card_Ico];exact_mod_cast (show L+1-1≤61 by omega)
  have hs : (∑ i ∈ Finset.Ico 1 (L+1), Four.dy i) ≤ 1 := by
    rw [show 2*Four.dy 1=(1:ℝ) by norm_num [Four.dy]] at htail
    linarith only [htail,Four.dy_pos L]
  have hl : Four.dy L ≤ 1/70 := (dy_antitone hL).trans (by norm_num [Four.dy])
  have ha := guard_costTightWide L
  have hb := sum_le_sum (s:=Finset.Ico 1 (L+1)) (fun i _ => guard_costTightWide i)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hb
  linarith only [ha,hb,hl,hcast,hs]
#print axioms layer_cost35
end EHReflect.Resolution.Radius
