import EHReflect.ABudgetRate15Core
noncomputable section
namespace EHReflect.Resolution.K497Integration.Rate
open Finset

def scale : ℝ := 39
def shieldRate : ℝ := 101/50
def pulseRate : ℝ := (151/100)*8330
def lead : ℝ := shieldRate*(pulseRate/scale+scale*(4*shieldRate))

theorem rate_strict : lead/2+1 < 650 := by norm_num [lead,shieldRate,pulseRate,scale]
theorem rank_strict : 4*shieldRate^2 < 650 := by norm_num [shieldRate]

theorem amgm {x a P : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ P)
    (hx : x^2 ≤ a^4*P) : |x| ≤ a*(scale⁻¹*P+scale*a^2)/2 := by
  have h : 0 < scale := by norm_num [scale]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  have ht : (scale⁻¹*P)*(scale*a^2)=P*a^2 := by field_simp; ring
  have hu : 4*(scale⁻¹*P)*(scale*a^2) ≤ (scale⁻¹*P+scale*a^2)^2 := by nlinarith [sq_nonneg (scale⁻¹*P-scale*a^2)]
  apply hx.trans
  have hk := mul_le_mul_of_nonneg_left hu (sq_nonneg a)
  rw [mul_assoc (4:ℝ) _ _,ht] at hk
  nlinarith only [hk]


open Filter Topology MeasureTheory Limit Arithmetic Short Set Four
open scoped ContDiff
open Moments SizedLimit

variable {o : Mode} {X k N i : ℕ} {δ b r D B C L K : ℝ} {f : Parts → ℝ} {F : ℝ → ℝ}

def pair (X : ℕ) (r b : ℝ) (f : Parts → ℝ) (F : ℝ → ℝ) (i : ℕ) : Payoff :=
  fun x T Z => scale⁻¹ * (f x * (energyAt X r r F i T * shieldAt X b Z)) +
    scale * ((dy i)^2 * (f x * (roughAt X r i T * shieldAt X b Z)))

theorem single_point (h : AbsRoom o X k δ b r D f)
    (hc : ∀ T, ResidualInt X T → ∃ i ∈ range N, InScale X r T i)
    (F : ℝ → ℝ) (x : Parts) (T Z : ℕ) (ht : ResidualInt X T) :
    absolutePay X r b f F x T Z ≤
      ∑ i ∈ range N, dy i * pair X r b f F i x T Z / 2 := by
  obtain ⟨j,hj,hi⟩ := hc _ ht
  have hz : 0 ≤ shieldAt X b Z := shield_nn _ _ _
  have hn := h.prefix_ok.nonneg x
  have hs0 : 0 < scale := by norm_num [scale]
  have hh (i : ℕ) (_ : i ∈ range N) : 0 ≤ dy i * pair X r b f F i x T Z / 2 := by
    have he := energy_nn X r r F i T
    have hu := rough_nn X r i T
    have hd := dy_pos i
    unfold pair
    positivity
  apply le_trans _ (single_le_sum hh hj)
  have hs := amgm (dy_pos j).le (energy_nn X r r F j T)
    (hi.square h.bands ht le_rfl F)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hz) hn).trans_eq ?_
  simp only [pair,roughAt,hi.rough h.bands ht]
  ring

-- Interface is explicit: a uniform (in band) charge estimate must separately be proved.
theorem fixed_profile_of_band (h : AbsRoom o X k δ b r D f)
    {S : ℝ} (hS : 0 ≤ S)
    (hband : ∀ i, o.charge X k (pair X r b f F i) ≤ S) :
    o.charge X k (absolutePay X r b f F) ≤ S := by
  obtain ⟨N,hn⟩ := h.bands.cover
  let G := fun i x T Z => (dy i/2) * pair X r b f F i x T Z
  have he : o.charge X k (absolutePay X r b f F) ≤
      o.charge X k (fun x T Z => ∑ i ∈ range N, G i x T Z) :=
    h.stage.allowed.charge_mono fun x T Z _ ht _ => by
      refine (single_point h hn F x T Z ht).trans_eq ?_
      apply sum_congr rfl
      intro i _
      unfold G
      ring
  rw [Mode.charge_sum] at he
  apply he.trans
  have hs : ∑ i ∈ range N, dy i / 2 ≤ 1 := by
    simp only [div_eq_mul_inv,← sum_mul]
    linarith only [dy_total N]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hs hS).trans_eq (one_mul _))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  unfold G
  rw [Mode.charge_mul]
  exact mul_le_mul_of_nonneg_left (hband i) (div_nonneg (dy_pos _).le (by norm_num))

#print axioms rate_strict
#print axioms rank_strict
#print axioms amgm
#print axioms single_point
#print axioms fixed_profile_of_band
end EHReflect.Resolution.K497Integration.Rate
