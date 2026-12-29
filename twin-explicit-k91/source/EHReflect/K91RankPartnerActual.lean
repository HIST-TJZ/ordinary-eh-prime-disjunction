import EHReflect.K91RankPartnerPoint
import EHReflect.MaskMertens224
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Set Moments Filter Topology
open DirectMark224 Resolution.Aux224
open Resolution.Sharp (aux_guard224)

theorem list_prod_lower91 {rho : ℝ} (hrho : 0<rho) {x : Parts}
    (h : ∀ t∈x,rho≤t) : rho^x.length≤x.prod := by
  induction x with
  | nil => simp
  | cons t x ih =>
    rw [List.length_cons,pow_succ',List.prod_cons]
    obtain ⟨ht,hx⟩ := List.forall_mem_cons.mp h
    exact mul_le_mul ht (ih hx) (pow_nonneg hrho.le _) (hrho.le.trans ht)

theorem partnerPay_bound91 {rho T : ℝ} (hrho : 0<rho) (hrho' : rho≤1) {x : Parts} {k : ℕ}
    (hk : x.length=k) : |partnerPay91 rho T x|≤1/rho^k := by
  unfold partnerPay91
  split
  · have H : rho≤least x := ‹rho≤least x ∧ x.sum≤T›.1
    have h := list_prod_lower91 hrho ((least_ge hrho').mp H)
    rw [hk] at h
    rw [abs_of_nonneg (div_nonneg (by norm_num) ((pow_pos hrho k).le.trans h))]
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hrho _) h
  · rw [abs_zero];positivity

theorem partnerShort91 {X r : ℕ} {rho w s T δ B : ℝ} {o : Mode} {G : ℝ→ℝ}
    (hrho : 0<rho) (hrho' : rho≤1) (hw : 0<w) (hG : SmoothCost 7 B G) (hs : ∀ x,s<x→G x=0)
    (hroom : T+2*w+2*s≤1-o.loss-δ) (hX : 0<Real.log X) :
    (partnerTest91 rho T w G).ShortTest o X (r-1) {1} δ (1/rho^(r-1)*B^2) := by
  apply Test.Local.short _ hX (singleton_subset_iff.mpr (mem_insert_self _ _)) (by positivity)
  intro x hx hx' p hp hpay
  have hp' := mem_singleton.mp hp
  subst p
  have H : rho≤least x ∧ x.sum≤T := by
    by_contra H
    apply hpay
    change partnerPay91 rho T x=0
    rw [partnerPay91,if_neg H]
  refine ⟨1,B^2,2*w,2*s,aux_ctrl hw,profile_ctrl hG hs,?_,?_⟩
  · simp only [partnerTest91,Test.plain,one_mul]
    exact mul_le_mul_of_nonneg_right (partnerPay_bound91 hrho hrho' hx) (sq_nonneg B)
  · simp only [coord,part,Nat.cast_one,Real.log_one,zero_div,add_zero]
    linarith only [H.2,hroom]

theorem word_roughMass91 (X : ℕ) (k : ℕ) (rho : ℝ) :
    (∑ l∈(words (primes X) k).filter (fun l=>∀ p∈l,rho≤coord X p),Pack.seqWt l)=
      (∑ p∈(primes X).filter (fun p=>rho≤coord X p),1/(p:ℝ))^k := by
  have he : (words (primes X) k).filter (fun l=>∀ p∈l,rho≤coord X p)=
      words ((primes X).filter (fun p=>rho≤coord X p)) k := by
    ext l;simp only [mem_filter,words_mem]
    constructor
    · rintro ⟨⟨hl,hp⟩,hq⟩
      exact ⟨hl,fun p he=>⟨hp p he,hq p he⟩⟩
    · rintro ⟨hl,hp⟩
      exact ⟨⟨hl,fun p he=>(hp p he).1⟩,fun p he=>(hp p he).2⟩
  rw [he]
  clear he
  induction k with
  | zero=>simp [words,Pack.seqWt]
  | succ k ih=>
    rw [words_sum,pow_succ',←ih,mul_sum]
    simp only [seqWt_cons,←mul_sum]
    rw [sum_mul]

theorem partnerProbe91 {X k : ℕ} {rho T : ℝ} (hrho : 0<rho) (hrho' : rho≤1)
    (hX : 0<Real.log X) :
    probe X k (partnerPay91 rho T)≤
      (∑ p∈(primes X).filter (fun p=>rho≤coord X p),1/(p:ℝ))^k := by
  rw [←word_roughMass91,probe,sum_filter]
  apply sum_le_sum
  intro l hl
  have hbox := digit_box hX hl
  have hpos := digits_prod (Real.log X) l
  unfold probeWt partnerPay91
  by_cases H : rho≤least (digits (Real.log X) l) ∧ (digits (Real.log X) l).sum≤T
  · rw [if_pos H]
    have HH : ∀ p∈l,rho≤coord X p := by
      intro p hp
      have hp' := (words_mem.mp hl).2 p hp
      have he := (least_ge hrho').mp H.1 _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
      simpa [coord,digit_eq hX (prime_large _ _ _ hp')] using he
    rw [if_pos HH,mul_assoc,mul_one_div_cancel hpos.ne',mul_one]
  · rw [if_neg H,mul_zero]
    split
    · clear * - l
      induction l with
      | nil=>rw [seqWt_nil];norm_num
      | cons p l ih=>rw [seqWt_cons];exact mul_nonneg (by positivity) ih
    · exact le_rfl

theorem rough15_mass91 {L : ℕ} (he : EHAt L) :
    ∀ᶠ X in atTop,(∑ p∈(primes X).filter (fun p=>1/(2:ℝ)^15≤coord X p),1/(p:ℝ))≤21/2 := by
  let a : ℝ := (999/1000)/2^15
  have ha : 0<a := by norm_num [a]
  have ha1 : a≤1 := by norm_num [a]
  have hlim := Resolution.Triangle224.reciprocal_cut_limit he ha le_rfl ha1
  have hl : Real.log (1/a)<21/2 := by
    rw [show 1/a=(2:ℝ)^15*(1000/999) by norm_num [a],Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<1000/999 by norm_num)
    linarith only [H,Real.log_two_lt_d9]
  filter_upwards [hlim.eventually (gt_mem_nhds hl),window_eventual] with X hX hw
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=>by positivity)).trans hX.le
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  exact PrimeBand.cut_mem.mpr ⟨hp,by unfold a; nlinarith only [hp'],(coord_range hw.log_pos hp).2⟩

#print axioms partnerProbe91
#print axioms rough15_mass91
end EHReflect.Arithmetic
