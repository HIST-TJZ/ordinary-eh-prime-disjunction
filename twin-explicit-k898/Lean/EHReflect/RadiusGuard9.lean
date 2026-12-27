import EHReflect.RadiusLayerCake
import EHReflect.ABudgetNatInterface

/-! Use the rank cutoff to choose a local switch scale. Every projection will come from the original prime boards. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate

def guard9 (i : ℕ) := min (Four.dy i) (1/512) / 400

variable {L i r n : ℕ} {τ : ℝ}

theorem guard9_pos (i : ℕ) : 0 < guard9 i := by
  have := Four.dy_pos i
  unfold guard9
  positivity

theorem guard9_le (i : ℕ) : guard9 i ≤ 1/512/400 :=
  div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)

theorem guard9_dy (i : ℕ) : guard9 i ≤ Four.dy i := by
  have := min_le_left (Four.dy i) (1/512)
  unfold guard9
  linarith only [this,Four.dy_pos i]

theorem guard9_lower (hL : 10 ≤ L) (hi : i ≤ L) :
    Four.dy L/400 ≤ guard9 i := by
  have hh := (upDy L).le (downDy i) (by omega)
  have hu := (upDy L).le (downDy 9) (by omega)
  exact div_le_div_of_nonneg_right (le_min hh (hu.trans_eq (by norm_num [Four.dy])))
    (by norm_num)

theorem guard9_width (ht : τ ≤ guard9 i) (ht' : 0 < τ) (hr : r ≤ 512) (hn : n < r) :
    50*(guard9 i+τ)*Four.rankFactor n ≤ 1 := by
  have hg := guard9_le i
  have hw : Four.rankFactor n ≤ 512 := by
    rw [Four.rankFactor]
    exact_mod_cast (by omega : n+1 ≤ 512)
  exact (mul_le_mul_of_nonneg_left hw
    (by have := guard9_pos i;positivity : 0 ≤ 50*(guard9 i+τ))).trans (by linarith)


variable {β : Type*} {x y : Pair → Parts} {ρ : ℝ} {F : ℝ → ℝ}
theorem layer_partner_point9 (ha : Facing x y) (hρ : Down 2 ρ (-L)) (hL : 1≤L)
    (r : ℕ) (F : ℝ → ℝ) (z : Pair) :
    partner ρ r x y F z ≤
      Four.dy L * localGain ρ (guard9 L) r x y (rankSq F) z +
      ∑ i ∈ Finset.Ico 1 (L+1), Four.dy i * localGain ρ (guard9 i) r x y (rankSq F) z := by
  have hn (i : ℕ) : 0 ≤ Four.dy i * localGain ρ (guard9 i) r x y (rankSq F) z :=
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
    have hgain (b : ℕ) (hb : k≤b) : localGain ρ (guard9 b) r x y (rankSq F) z = rankSq F (x z) := by
      have hh : z ∈ {w | (x w).length ≤ r ∧ ρ ≤ least (x w) ∧ guard9 b ≤ least (y w)} :=
        ⟨hz.2,hz.1.trans (ha z).2.1,(guard9_dy b).trans ((dy_antitone hb).trans hk₁)⟩
      exact indicator_of_mem hh _
    have hs : Finset.Ico k (L+1) ⊆ Finset.Ico 1 (L+1) := by
      intro b hb
      exact Finset.mem_Ico.mpr ⟨hk'.trans (Finset.mem_Ico.mp hb).1,(Finset.mem_Ico.mp hb).2⟩
    rw [partner,indicator_of_mem hz,hgain L hk]
    refine le_trans ?_ (add_le_add_left (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hn i)) _)
    rw [show (∑ b ∈ Finset.Ico k (L+1), Four.dy b*localGain ρ (guard9 b) r x y (rankSq F) z)
        = (∑ b ∈ Finset.Ico k (L+1), Four.dy b)*rankSq F (x z) from by
          rw [sum_mul]
          exact sum_congr rfl fun b hb => by rw [hgain b (Finset.mem_Ico.mp hb).1]]
    rw [← add_mul,add_comm (Four.dy L),dy_suffix hk]
    exact mul_le_mul_of_nonneg_right hk₂ (sq_nonneg _)
  rw [partner,indicator_of_not_mem hz]
  exact add_nonneg (hn L) (sum_nonneg fun i _ => hn i)

theorem layer_partner_row9 {S : Row β Pair} (hp : S.Pos) (ha : Facing x y)
    (hρ : Down 2 ρ (-L)) (hL : 1≤L) (r : ℕ) (F : ℝ → ℝ) :
    S.eval (partner ρ r x y F) ≤
      Four.dy L * S.eval (localGain ρ (guard9 L) r x y (rankSq F)) +
      ∑ i ∈ Finset.Ico 1 (L+1), Four.dy i * S.eval (localGain ρ (guard9 i) r x y (rankSq F)) := by
  unfold Row.eval
  simp_rw [mul_sum]
  rw [sum_comm (s:=Finset.Ico 1 (L+1)),← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  simp_rw [mul_left_comm (Four.dy _) (S.w k),← mul_sum,← mul_add]
  exact mul_le_mul_of_nonneg_left (layer_partner_point9 ha hρ hL r F (S.point k)) (hp k hk)

end EHReflect.Resolution.Radius

namespace EHReflect.Resolution.ABudgetNat
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open Weighted Opposite Separate Alternate Radius Mirror Geo StandardProblem SizedLimit
def RetainGate9 (m z G q a L j k J : ℕ) : Prop :=
  ∀ {p : ℕ} {β : Type*} {v : Ultrafilter ℕ} {T : Tables β},
    Evidence v numericRates (rad (posIndex p)) T →
    Together v T m z G q a →
    Bend (sym j) 8192 →
    Bend (Four.approximant k) 8192 →
    k ≤ j →
    Down 2 (gap j k J) (-L) →
    (∀ s, UpperRanks v (T.switched z) (choice s) (choice (!s))
      (gap j k J/400) (2*band z) Sharp.allowance) →
    (∀ s, ∀ i ∈ range (L+1), UpperRanks v (T.switched z) (choice s) (choice (!s))
      (guard9 i) (2*band z) Sharp.allowance) →
    Tendsto (fun i => (T.switched z i).eval (blend j k)) v (𝓝 1) →
    (∀ᶠ i in (v : Filter ℕ), (T.switched z i).eval (Mirror.small j k J) ≤ 3/16) →
    ∀ᶠ i in (v : Filter ℕ), 5/16 ≤ (trim (gap j k J) (T.switched z i)).eval (blend j k)


end EHReflect.Resolution.ABudgetNat

#print axioms EHReflect.Resolution.Radius.layer_partner_row9
