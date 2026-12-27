import EHReflect.RadiusGuardDirect
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open Weighted Separate Opposite Speed

def guard51 (i n : ℕ) : ℝ := min (Four.dy i) (1/(51*((n:ℝ)+1)))

theorem guard51_pos (i n : ℕ) : 0<guard51 i n := by
  unfold guard51;have := Four.dy_pos i;positivity
theorem guard51_dy (i n : ℕ) : guard51 i n≤Four.dy i := min_le_left _ _
theorem guard51_le (i n : ℕ) : guard51 i n≤1 := (guard51_dy _ _).trans (Four.dy_le _)
theorem guard51_lower {L i n : ℕ} (hL : 12≤L) (hi : i≤L) (hn : n<512) :
    Four.dy L/400≤guard51 i n := by
  have hh := (upDy L).le (downDy i) (by omega)
  have hu := (upDy L).le (downDy 12) (by omega)
  have hn' : (n:ℝ)+1≤512 := by exact_mod_cast (show n+1≤512 by omega)
  apply le_min
  · linarith only [Four.dy_pos L,hh]
  · refine (div_le_div_of_nonneg_right hu (by norm_num)).trans ?_
    have hp := one_div_le_one_div_of_le (by positivity : 0<51*((n:ℝ)+1))
      (mul_le_mul_of_nonneg_left hn' (by norm_num : (0:ℝ)≤51))
    exact (show Four.dy 12/400≤1/(51*512:ℝ) by norm_num [Four.dy]).trans hp

theorem guard51_width {i n : ℕ} {τ : ℝ} (hn : n<512) (hτ : 0<τ) (hs : τ≤Four.dy 12/400) :
    50*(guard51 i n+τ)*Four.rankFactor n≤1 := by
  have hp : (0:ℝ)<(n:ℝ)+1 := by positivity
  have hcap := min_le_right (Four.dy i) (1/(51*((n:ℝ)+1)))
  have hn' : (n:ℝ)+1≤512 := by exact_mod_cast (show n+1≤512 by omega)
  have h1 := mul_le_mul_of_nonneg_right hcap hp.le
  have he : (1/(51*((n:ℝ)+1)))*((n:ℝ)+1)=1/51 := by field_simp [hp.ne'];ring
  rw [he] at h1
  have h2 := mul_le_mul_of_nonneg_left hn' hτ.le
  have h3 := mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ)≤512)
  norm_num [Four.dy] at h3
  rw [Four.rankFactor]
  change guard51 i n*((n:ℝ)+1)≤1/51 at h1
  linarith only [h1,h2,h3]

variable {β : Type*} {x y : Pair→Parts} {ρ : ℝ} {L r i n : ℕ} {F : ℝ→ℝ}
def rankPieceSum51 (ρ : ℝ) (r i : ℕ) (x y : Pair→Parts) (F : ℝ→ℝ) (z : Pair) : ℝ :=
  ∑ n ∈ range r, Speed.piece ρ (guard51 i n) x y (rankSq F) n z

theorem rankPieceSum51_nn (ha : Facing x y) (hρ : 0<ρ) (r i : ℕ) (F : ℝ→ℝ) (w : Pair) :
    0≤rankPieceSum51 ρ r i x y F w := sum_nonneg fun n _ =>
      Speed.piece_nn hρ ha (fun _=>sq_nonneg _) n w

theorem rankPieceSum51_cover (ha : Facing x y) (hρ : 0<ρ) (hρ' : ρ≤1)
    {w : Pair} (h1 : ρ≤least (x w)) (hlen : (x w).length=n+1) (hn : n<r)
    (h2 : guard51 i n≤least (y w)) :
    rankSq F (x w)≤rankPieceSum51 ρ r i x y F w := by
  unfold rankPieceSum51
  refine le_trans ?_ (single_le_sum (fun k _=>Speed.piece_nn hρ ha (fun _=>sq_nonneg _) k w) (mem_range.mpr hn))
  have h₂ : 2*(ρ/2)≤least (x w) := by linarith
  rw [Speed.piece,marked,if_pos hlen,square_rough (guard51_pos i n) (guard51_le i n) h2,
    mul_one,recover (half_pos hρ) (by linarith only [hρ']) h₂ hlen]
  rfl

theorem layer_rank_point51 (ha : Facing x y) (hρ : Down 2 ρ (-L)) (hρ' : ρ≤1)
    (hL : 1≤L) (r : ℕ) (F : ℝ→ℝ) (z : Pair) (hs : |(x z).sum-1|≤1/2) :
    partner ρ r x y F z ≤
      Four.dy L*rankPieceSum51 ρ r L x y F z +
      ∑ i∈Finset.Ico 1 (L+1), Four.dy i*rankPieceSum51 ρ r i x y F z := by
  have hn (i : ℕ) : 0≤Four.dy i*rankPieceSum51 ρ r i x y F z :=
    mul_nonneg (Four.dy_pos i).le (rankPieceSum51_nn ha hρ.pos r i F z)
  by_cases hz : z∈{z | ρ≤Limit.inner z ∧ (x z).length≤r}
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
    have hlen : (x z).length≠0 := by
      intro he
      rw [List.length_eq_zero_iff.mp he,List.sum_nil] at hs;norm_num at hs
    obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hlen
    have hnr : n<r := by have hh:=hz.2;omega
    have hgain (b : ℕ) (hb : k≤b) : rankSq F (x z)≤rankPieceSum51 ρ r b x y F z :=
      rankPieceSum51_cover ha hρ.pos hρ' (hz.1.trans (ha z).2.1) he hnr
        ((guard51_dy b n).trans ((dy_antitone hb).trans hk₁))
    have hsub : Finset.Ico k (L+1)⊆Finset.Ico 1 (L+1) := by
      intro b hb
      exact Finset.mem_Ico.mpr ⟨hk'.trans (Finset.mem_Ico.mp hb).1,(Finset.mem_Ico.mp hb).2⟩
    rw [partner,indicator_of_mem hz]
    calc
      _ ≤ (2*Four.dy k)*rankSq F (x z) := mul_le_mul_of_nonneg_right hk₂ (sq_nonneg _)
      _ = Four.dy L*rankSq F (x z)+∑ b∈Finset.Ico k (L+1),Four.dy b*rankSq F (x z) := by
        rw [← sum_mul,← add_mul,add_comm (Four.dy L),dy_suffix hk]
      _ ≤ Four.dy L*rankPieceSum51 ρ r L x y F z+∑ b∈Finset.Ico k (L+1),Four.dy b*rankPieceSum51 ρ r b x y F z :=
        add_le_add (mul_le_mul_of_nonneg_left (hgain L hk) (Four.dy_pos L).le)
          (sum_le_sum fun b hb=>mul_le_mul_of_nonneg_left (hgain b (Finset.mem_Ico.mp hb).1) (Four.dy_pos b).le)
      _ ≤ _ := add_le_add_left (sum_le_sum_of_subset_of_nonneg hsub fun i _ _=>hn i) _
  rw [partner,indicator_of_not_mem hz]
  exact add_nonneg (hn L) (sum_nonneg fun i _=>hn i)

theorem layer_rank_row51 {S : Row β Pair} (hp : S.Pos) (ha : Facing x y)
    (hρ : Down 2 ρ (-L)) (hρ' : ρ≤1) (hL : 1≤L) (r : ℕ) (F : ℝ→ℝ)
    (hs : Holds S (fun w => |(x w).sum-1|≤1/2)) :
    S.eval (partner ρ r x y F) ≤
      Four.dy L* (∑ n∈range r,S.eval (Speed.piece ρ (guard51 L n) x y (rankSq F) n)) +
      ∑ i∈Finset.Ico 1 (L+1), Four.dy i*(∑ n∈range r,S.eval (Speed.piece ρ (guard51 i n) x y (rankSq F) n)) := by
  have hh : ∀ i, (∑ n∈range r,S.eval (Speed.piece ρ (guard51 i n) x y (rankSq F) n))=
      S.eval (rankPieceSum51 ρ r i x y F) := by
    intro i
    unfold Row.eval rankPieceSum51
    rw [sum_comm]
    simp_rw [mul_sum]
  rw [hh]
  simp_rw [hh,Row.eval,mul_sum]
  rw [sum_comm (s:=Finset.Ico 1 (L+1)),← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  by_cases hw : S.w k=0
  · simp [hw]
  simp_rw [mul_left_comm (Four.dy _) (S.w k),← mul_sum,← mul_add]
  exact mul_le_mul_of_nonneg_left (layer_rank_point51 ha hρ hρ' hL r F (S.point k) (hs k hk hw)) (hp k hk)
#print axioms layer_rank_row51
end EHReflect.Resolution.Radius
