import EHReflect.Radius39Partner
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Four
theorem layer_cost39 {L : ℕ} (hL : 10≤L) (hU : L≤63) :
    Four.dy L * unitPriceTight L +
      ∑ i ∈ Finset.Ico 1 (L+1), Four.dy i * unitPriceTight i ≤ 5560000 := by
  have htail := dy_suffix (show 1≤L by omega)
  have hcast : (↑(Finset.Ico 1 (L+1)).card:ℝ)≤63 := by
    rw [Nat.card_Ico];exact_mod_cast (show L+1-1≤63 by omega)
  have hs : (∑ i ∈ Finset.Ico 1 (L+1), Four.dy i) ≤ 1 := by
    rw [show 2*Four.dy 1=(1:ℝ) by norm_num [Four.dy]] at htail
    linarith only [htail,Four.dy_pos L]
  have hl : Four.dy L ≤ 1/1024 := (dy_antitone hL).trans_eq (by norm_num [Four.dy])
  have ha := guard_costTight L
  have hb := sum_le_sum (s:=Finset.Ico 1 (L+1)) (fun i _ => guard_costTight i)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hb
  linarith only [ha,hb,hl,hcast,hs]
#print axioms layer_cost39
end EHReflect.Resolution.Radius
