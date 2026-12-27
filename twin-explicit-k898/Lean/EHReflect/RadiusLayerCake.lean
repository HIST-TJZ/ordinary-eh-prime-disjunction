import EHReflect.Radius42Fee
import EHReflect.RadiusTightReference

noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff
open Weighted Separate

variable {β : Type*} {x y : Pair → Parts} {ρ : ℝ} {L r : ℕ} {F : ℝ → ℝ}

theorem dy_antitone {i j : ℕ} (h : i≤j) : Four.dy j ≤ Four.dy i := by
  unfold Four.dy
  exact pow_right_anti₀ (by norm_num) (by norm_num) h

theorem dy_suffix {i L : ℕ} (hi : i≤L) :
    (∑ k ∈ Finset.Ico i (L+1), Four.dy k) + Four.dy L = 2*Four.dy i := by
  have h := sum_range_add_sum_Ico Four.dy (show i≤L+1 by omega)
  rw [dy_series,dy_series,Four.dy_succ,Four.low] at h
  linarith only [h]

theorem layer_partner_point (ha : Facing x y) (hρ : Down 2 ρ (-L)) (hL : 1≤L)
    (r : ℕ) (F : ℝ → ℝ) (z : Pair) :
    partner ρ r x y F z ≤
      Four.dy L * localGain ρ (guard L) r x y (rankSq F) z +
      ∑ i ∈ Finset.Ico 1 (L+1), Four.dy i * localGain ρ (guard i) r x y (rankSq F) z := by
  have hn (i : ℕ) : 0 ≤ Four.dy i * localGain ρ (guard i) r x y (rankSq F) z :=
    mul_nonneg (Four.dy_pos i).le (indicator_nonneg (fun _ _ => sq_nonneg _) _)
  by_cases hz : z ∈ {z | ρ ≤ Limit.inner z ∧ (x z).length ≤ r}
  · obtain ⟨i,hi,h₁,h₂⟩ := bandIndex (((upDy L).le hρ le_rfl).trans
      (hz.1.trans (ha z).2.2)) (least_one _)
    let k := max 1 i
    have hk : k≤L := max_le hL hi
    have hk' : 1≤k := le_max_left _ _
    have hki : i≤k := le_max_right _ _
    have hk₁ : Four.dy k ≤ least (y z) := (dy_antitone hki).trans h₁
    have hk₂ : least (y z) ≤ 2*Four.dy k := by
      by_cases h : i=0
      · have : k=1 := by simp [k,h]
        rw [this]
        norm_num [Four.dy]
        exact least_one _
      · have : k=i := max_eq_right (by omega)
        rwa [this]
    have hgain (b : ℕ) (hb : k≤b) : localGain ρ (guard b) r x y (rankSq F) z = rankSq F (x z) := by
      have hh : z ∈ {w | (x w).length ≤ r ∧ ρ ≤ least (x w) ∧ guard b ≤ least (y w)} :=
        ⟨hz.2,hz.1.trans (ha z).2.1,(guard_dy b).trans ((dy_antitone hb).trans hk₁)⟩
      exact indicator_of_mem hh _
    have hs : Finset.Ico k (L+1) ⊆ Finset.Ico 1 (L+1) := by
      intro b hb
      exact Finset.mem_Ico.mpr ⟨hk'.trans (Finset.mem_Ico.mp hb).1,(Finset.mem_Ico.mp hb).2⟩
    rw [partner,indicator_of_mem hz,hgain L hk]
    refine le_trans ?_ (add_le_add_left (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hn i)) _)
    rw [show (∑ b ∈ Finset.Ico k (L+1), Four.dy b*localGain ρ (guard b) r x y (rankSq F) z)
        = (∑ b ∈ Finset.Ico k (L+1), Four.dy b)*rankSq F (x z) from by
          rw [sum_mul]
          exact sum_congr rfl fun b hb => by rw [hgain b (Finset.mem_Ico.mp hb).1]]
    rw [← add_mul,add_comm (Four.dy L),dy_suffix hk]
    exact mul_le_mul_of_nonneg_right hk₂ (sq_nonneg _)
  rw [partner,indicator_of_not_mem hz]
  exact add_nonneg (hn L) (sum_nonneg fun i _ => hn i)

theorem layer_partner_row {S : Row β Pair} (hp : S.Pos) (ha : Facing x y)
    (hρ : Down 2 ρ (-L)) (hL : 1≤L) (r : ℕ) (F : ℝ → ℝ) :
    S.eval (partner ρ r x y F) ≤
      Four.dy L * S.eval (localGain ρ (guard L) r x y (rankSq F)) +
      ∑ i ∈ Finset.Ico 1 (L+1), Four.dy i * S.eval (localGain ρ (guard i) r x y (rankSq F)) := by
  unfold Row.eval
  simp_rw [mul_sum]
  rw [sum_comm (s:=Finset.Ico 1 (L+1)),← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  simp_rw [mul_left_comm (Four.dy _) (S.w k),← mul_sum,← mul_add]
  exact mul_le_mul_of_nonneg_left (layer_partner_point ha hρ hL r F (S.point k)) (hp k hk)

#print axioms layer_partner_point
#print axioms layer_partner_row
end EHReflect.Resolution.Radius
