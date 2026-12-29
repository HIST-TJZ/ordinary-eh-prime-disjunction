import EHReflect.DirectMarkRate224
import EHReflect.QuotientNorm224
import EHReflect.BoostRead
import EHReflect.LevelPrimeQuadrature
noncomputable section
namespace EHReflect.Arithmetic.Tiny91
open Short Finset Limit Filter Topology MeasureTheory Set
open DirectMark224
open scoped Interval
open intervalIntegral

def markedBatch (X : ℕ) (a b : ℝ) (F : ℝ→ℝ) : Batch where
  K := upto X a
  pay := pulse X a
  slot := fun p=>Lane.squared (rescale b (tilted X b F p))

theorem single {X p Y : ℕ} {a b : ℝ} (hp : p∈upto X a) (hd : p∣Y) (F : ℝ→ℝ) :
    pulse X a p*(weightAt X b (tilted X b F p) (Y/p))^2≤
      (markedBatch X a b F).read (Real.log X) Y := by
  unfold Batch.read
  have hh (q : ℕ) (_ : q∈(markedBatch X a b F).K) :
      0 ≤ (if q ∣ Y then (markedBatch X a b F).pay q*((markedBatch X a b F).slot q).actual (Real.log X) (Y/q) else 0) := by
    split
    · exact mul_nonneg (pulse_nn _ _ _) (sq_nonneg _)
    · exact le_rfl
  have he := single_le_sum hh (show p∈(markedBatch X a b F).K from hp)
  rw [if_pos hd] at he
  exact he

theorem gain {X Y : ℕ} {a b : ℝ} (hl : 0<Real.log X) (hb : 0<b) (ha : 0<a) (ha' : a<1)
    (hY : ResidualInt X Y) (hy : bottom X Y≤a) (F : ℝ→ℝ) :
    (weightAt X b F Y)^2≤(a/b)^2*(markedBatch X a b F).read (Real.log X) Y := by
  obtain ⟨p,hp,hc⟩ := bottom_witness ha' hy
  have hm : p∈upto X a := upto_mem.mpr ⟨hY.primes_mem hp,hc⟩
  have hh := single (b:=b) hm (Nat.dvd_of_mem_primeFactors hp) F
  simp only [pulse,tilted,if_neg (Nat.prime_of_mem_primeFactors hp).ne_one] at hh
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (sq_nonneg (a/b)))
  rw [weightAt,scaled_remove hb hY.sq hp hl,mul_pow,← mul_assoc,← mul_pow (a/b) (coord X p/a)]
  rw [show a/b*(coord X p/a)=coord X p/b by field_simp;ring]
  rfl

theorem read_nonneg (X Y : ℕ) (a b : ℝ) (F : ℝ→ℝ) :
    0≤(markedBatch X a b F).read (Real.log X) Y := by
  unfold Batch.read
  apply sum_nonneg
  intro p hp
  split
  · exact mul_nonneg (pulse_nn _ _ _) (sq_nonneg _)
  · exact le_rfl

theorem pulse_limit {L : ℕ} (he : EHAt L) {a : ℝ} (ha : 0<a) (ha' : a≤1) :
    Tendsto (fun X=>∑ p∈upto X a,(1/(p:ℝ))*pulse X a p) atTop (𝓝 (1/2)) := by
  let g := fun x : ℝ=>x/a^2
  have hl := PrimeBand.limit_at_level he (show Continuous g from continuous_id.div_const _) (le_refl (0:ℝ)) ha' ha.le
  have hi : (∫ x in (0:ℝ)..a,g x)=1/2 := by
    unfold g
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const,integral_id]
    field_simp [ha.ne'] <;> ring
  rw [hi] at hl
  apply hl.congr'
  filter_upwards [window_eventual] with X hw
  have hcut : PrimeBand.cut X 0 a=upto X a := by
    ext p
    rw [PrimeBand.cut,mem_filter,upto_mem]
    exact ⟨fun hp=>⟨hp.1,hp.2.2⟩,fun hp=>⟨hp.1,(coord_range hw.log_pos hp.1).1,hp.2⟩⟩
  rw [PrimeBand.integral,hcut]
  apply sum_congr rfl
  intro p hp
  have hn := (prime_large X (pre X) p (upto_mem.mp hp).1).ne_one
  rw [primeWt,pulse,if_neg hn]
  unfold g
  ring

theorem ready_eventual {L : ℕ} (he : EHAt L) {a b B E eps : ℝ} {F : ℝ→ℝ}
    (ha : 0<a) (ha' : a≤1) (hb : 0<b) (hb' : b≤1)
    (hc : SmoothCost 7 B F) (hends : Ends F)
    (hE : cumulative (deriv (deriv F)) 1≤E) (heps : 0<eps) :
    ∀ᶠ X in atTop,(markedBatch X a b F).Ready X (B^2) (a+2*b) ((51/100)*(E+eps)/b) := by
  have hprofile : ShortProfile B b b F :=
    ⟨hb,hends,hc.shorten.shorten,fun x hx=>hends _ ((one_le_div hb).mpr hx.le)⟩
  filter_upwards [window_eventual,paired_eventual497 hb hb' hc.nn heps,
    (pulse_limit he ha ha').eventually (gt_mem_nhds (by norm_num : (1/2:ℝ)<51/100))] with X hw hnorm hpulse
  have hn (p : ℕ) (hp : p∈upto X a) :
      0≤Test.norm X ((markedBatch X a b F).slot p) ∧
      Test.norm X ((markedBatch X a b F).slot p)≤(E+eps)/b := by
    have hp' := (upto_mem.mp hp).1
    have hz := div_pos (coord_range hw.log_pos hp').1 hb
    have he' := hprofile.step_end hz
    have hq := quotient_energy hc hends hz
    have hpair := hnorm _ he' (hc.quotient hz)
    simp only [markedBatch,tilted,if_neg (prime_large X (pre X) p hp').ne_one]
    rw [show Test.norm X (Lane.squared (rescale b (quotientStep F (coord X p/b))))=
      paired X b (quotientStep F (coord X p/b)) from Lane.squared_scaled X b _]
    refine ⟨mul_nonneg (factor_pos hw).le (Short.square_nn (prime_large _ _) _ _),?_⟩
    apply (le_div_iff₀ hb).mpr
    linarith only [hpair,hq,hE]
  have hEn : 0≤(E+eps)/b := by
    have h0 : 0≤cumulative (deriv (deriv F)) 1 := by
      unfold cumulative
      exact intervalIntegral.integral_nonneg zero_le_one (fun _ _=>sq_nonneg _)
    exact div_nonneg (add_nonneg (h0.trans hE) heps.le) hb.le
  refine ⟨(filter_subset _ _).trans (subset_insert _ _),sq_nonneg _,?_,?_,?_⟩
  · intro p hp
    have hp' := (upto_mem.mp hp).1
    have hz := div_pos (coord_range hw.log_pos hp').1 hb
    obtain ⟨h1,h2⟩ := pulse_coords hw.log_pos ha (mem_insert_of_mem hp)
    refine ⟨B^2,2*b,?_,?_,add_le_add_right h2 _⟩
    · simpa only [markedBatch,tilted,if_neg (prime_large X (pre X) p hp').ne_one] using hprofile.step_ctrl hz
    · change |pulse X a p| * B^2 ≤ B^2
      rw [abs_of_nonneg (pulse_nn _ _ _)]
      exact mul_le_of_le_one_left (sq_nonneg _) h1
  · unfold Batch.amount
    apply sum_nonneg
    intro p hp
    exact mul_nonneg (mul_nonneg (by positivity) (pulse_nn _ _ _)) (hn p hp).1
  · calc
      _ ≤ (∑ p∈upto X a,(1/(p:ℝ))*pulse X a p)*((E+eps)/b) := by
        unfold Batch.amount
        change (∑ p∈upto X a,(1/(p:ℝ))*pulse X a p*Test.norm X ((markedBatch X a b F).slot p))≤_
        rw [sum_mul]
        exact sum_le_sum fun p hp=>mul_le_mul_of_nonneg_left (hn p hp).2 (mul_nonneg (by positivity) (pulse_nn _ _ _))
      _ ≤ (51/100)*((E+eps)/b) := mul_le_mul_of_nonneg_right hpulse.le hEn
      _ = _ := by ring

#print axioms gain
#print axioms pulse_limit
#print axioms ready_eventual
end EHReflect.Arithmetic.Tiny91
