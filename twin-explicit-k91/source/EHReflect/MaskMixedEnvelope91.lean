import EHReflect.H4Pending91
import EHReflect.MaskInvRenew91
noncomputable section
namespace EHReflect.H4Color91
open MeasureTheory Set Filter Finset
open EHReflect.MaskRenewal91
set_option maxHeartbeats 250000

/-- Large-sector row comparison. Coordinates with zero large density are
    discarded exactly, so the condition need only hold on genuinely large lists. -/
theorem natInt_large_mono91 {n : ℕ} {b s : ℝ} (hb : 0<b) (hs : s≤1)
    {f g : Parts→ℝ} (hf : STest (n+1) f) (hg : STest (n+1) g)
    (h : ∀ t : Parts,t.length=n+1 → posList t → t.sum=s → (∀ x∈t,b<x) → f t≤g t) :
    natInt n b s f≤natInt n b s g := by
  unfold natInt
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply integral_mono_ae (((density_test hb _).mul hf).integrable hs) (((density_test hb _).mul hg).integrable hs)
  filter_upwards [simplex_ae n s] with t ht
  by_cases hlarge : ∀ x∈t,b<x
  · exact mul_le_mul_of_nonneg_left (h t ht.1 ht.2.1 ht.2.2 hlarge) (density_nonneg hb t)
  · have hsmall : t∈small b := by
      simp only [small,Set.mem_setOf_eq,not_forall] at hlarge ⊢
      obtain ⟨x,hx⟩:=hlarge
      exact ⟨x,hx.1,le_of_not_gt hx.2⟩
    have hcnt : countSmall b t≠0 := by
      have hh := (wordSum_below b t).2 hsmall
      unfold countSmall
      linarith
    simp only [density_small_zero b t hcnt,zero_mul,le_refl]

theorem maxInv_test91 {b : ℝ} (hb : 0<b) (n : ℕ) : STest n (maxInv b) := by
  refine ⟨(continuous_const.div (continuous_const.max greatest_cont) (fun _=>(hb.trans_le (le_max_left _ _)).ne')).measurable,1/b,by positivity,?_⟩
  intro l _ _
  rw [maxInv,abs_of_nonneg (by positivity : 0≤1/max b (greatest l))]
  exact one_div_le_one_div_of_le hb (le_max_left _ _)

def envelope (b v : ℝ) : ℝ := (12/5)/b+(24/5)/b*v+4/(b^2)*v^2

theorem invRenew_envelope91 {N : ℕ} {b v : ℝ} (hb : 0<b) (hv : 0≤v) :
    invRenew N b (1-v)≤envelope b v := by
  have hnn : 0≤envelope b v := by unfold envelope;positivity
  by_cases h : 0<1-v
  · by_cases hvh : v≤1/2
    · have h1:=inv_renew_bound (m:=N) hb h (by linarith)
      refine h1.trans ?_
      have hpos : 0<b*(1-v):=mul_pos hb h
      apply (div_le_iff₀ hpos).mpr
      have hx : 0≤v*(1-2*v):=mul_nonneg hv (by linarith)
      have he : 0≤(4/(b^2)*v^2)*(b*(1-v)) :=by positivity
      unfold envelope
      calc
        (12/5:ℝ) ≤ (12/5:ℝ)+(12/5)*(v*(1-2*v)) :=by linarith
        _ = ((12/5)/b+(24/5)/b*v)*(b*(1-v)) :=by field_simp [hb.ne'];ring
        _ ≤ _ :=by rw [add_mul];linarith only [he]
    · have h1:=inv_renew_simple (m:=N) hb h (by linarith)
      refine h1.trans ?_
      have hh : 1≤4*v^2 := by nlinarith [sq_nonneg v,not_le.mp hvh]
      have he := div_le_div_of_nonneg_right hh (show 0≤b^2 by positivity)
      unfold envelope
      calc
        _≤4*v^2/b^2 :=he
        _=4/b^2*v^2:=by ring
        _≤_:=by
          have hh1 : 0≤(12/5:ℝ)/b := by positivity
          have hh2 : 0≤(24/5:ℝ)/b*v := by positivity
          linarith only [hh1,hh2]
  · have hm : invRenew N b (1-v)=0 := by
      unfold invRenew
      apply sum_eq_zero
      intro k _
      exact natInt_void (le_of_not_gt h) _
    rw [hm]
    exact hnn

theorem mixed_envelope_nonempty91 {N : ℕ} {u b : ℝ} (hu : 0<u) (hub : u≤b)
    {f q : Parts→ℝ} (hf : ∀ n,STest n f) (hy : SymmetricTest f) (hfn : ∀ l,0≤f l)
    (hq : ∀ n,STest n q) (hqn : ∀ l,0≤q l)
    (hcomp : ∀ l t : Parts,(∀ x∈l,x≤b) → (∀ x∈t,b<x) → t≠[] → f (l++t)≤q l*maxInv b t) :
    (∑ n∈range N,natInt n u 1 f) ≤
      (∑ n∈range N,natInt n u 1 (restrictCount b (n+1) f))+
      ∑ m∈range N,(∫ l,smallProd u b l*q l*envelope b l.sum ∂cube m)/(m.factorial:ℝ) := by
  have hb : 0<b:=hu.trans_le hub
  refine (mixed_sum_bound (N:=N) hu hub zero_le_one le_rfl hf hy hfn).trans ?_
  apply add_le_add_left
  apply sum_le_sum
  intro m hm
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hI : Integrable (fun l=>smallProd u b l*(∑ k∈range N,natInt k b (1-l.sum) (fun t=>f (l++t)))) (cube m) := by
    have hsum := integrable_finset_sum (s:=range N) (f:=fun k l=>colorCell k u b 1 f l)
      (fun k _=>(colorCell_test hu hb le_rfl (hf (k+m+1))).cube_integrable)
    convert hsum using 1
    funext l
    simp [colorCell,mul_sum]
  have hsumtest : STest m (fun l=>l.sum) := by
    have hid : OneTest (id : ℝ→ℝ) := ⟨measurable_id,1,zero_le_one,fun x hx=>by simpa [abs_of_nonneg hx.1] using hx.2⟩
    have he : wordSum (id : ℝ→ℝ) = (fun l : Parts => l.sum) := by
      funext l
      unfold wordSum
      simp
    rw [←he]
    exact hid.sum m
  have heT : STest m (fun l=>envelope b l.sum) := by
    unfold envelope
    exact ((STest.const _ _).add ((STest.const _ _).mul hsumtest)).add ((STest.const _ _).mul (hsumtest.pow 2))
  have hJ := (((smallProd_test hu b m).mul (hq m)).mul heT).cube_integrable
  apply integral_mono_ae hI hJ
  filter_upwards [cube_box m] with l hl
  by_cases hsmall : ∀ x∈l,x≤b
  · have hsum : ∑ k∈range N,natInt k b (1-l.sum) (fun t=>f (l++t))≤q l*invRenew N b (1-l.sum) := by
      unfold invRenew
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      have htest : STest (k+1) (fun t=>f (l++t)) := by
        obtain ⟨C,hC,hh⟩:=(hf (k+m+1)).bd
        refine ⟨(hf 0).meas.comp (mappend measurable_const measurable_id),C,hC,?_⟩
        intro t ht htb
        apply hh
        · rw [List.length_append,hl.1,ht];omega
        · intro x hx;rcases List.mem_append.mp hx with h|h;exact hl.2 x h;exact htb x h
      rw [←natInt_const_mul]
      have hsum0 : 0≤l.sum:=List.sum_nonneg fun x hx=>(hl.2 x hx).1
      exact natInt_large_mono91 hb (by linarith) htest ((STest.const _ _).mul (maxInv_test91 hb _))
        (fun t ht _ _ hlarge=>hcomp l t hsmall hlarge (by intro hn;rw [hn,List.length_nil] at ht;omega))
    have henv:=invRenew_envelope91 (N:=N) hb (List.sum_nonneg (fun x hx=>(hl.2 x hx).1))
    exact (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left henv (hqn l))) (smallProd_nn hu b l)).trans_eq (by ring)
  · rw [smallProd_eq,if_neg hsmall]
    simp


theorem mixed_general_envelope91 {N : ℕ} {u b : ℝ} (hu : 0<u) (hub : u≤b)
    {f q g : Parts→ℝ} {env : ℝ→ℝ} (hf : ∀ n,STest n f) (hy : SymmetricTest f) (hfn : ∀ l,0≤f l)
    (hq : ∀ n,STest n q) (hqn : ∀ l,0≤q l)
    (hg : ∀ n,STest n g) (henT : ∀ n,STest n (fun l=>env l.sum))
    (hen : ∀ v≥0,(∑ k∈range N,natInt k b (1-v) g)≤env v)
    (hcomp : ∀ l t : Parts,(∀ x∈l,x≤b) → (∀ x∈t,b<x) → t≠[] → f (l++t)≤q l*g t) :
    (∑ n∈range N,natInt n u 1 f) ≤
      (∑ n∈range N,natInt n u 1 (restrictCount b (n+1) f))+
      ∑ m∈range N,(∫ l,smallProd u b l*q l*env l.sum ∂cube m)/(m.factorial:ℝ) := by
  have hb : 0<b:=hu.trans_le hub
  refine (mixed_sum_bound (N:=N) hu hub zero_le_one le_rfl hf hy hfn).trans ?_
  apply add_le_add_left
  apply sum_le_sum
  intro m hm
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hI : Integrable (fun l=>smallProd u b l*(∑ k∈range N,natInt k b (1-l.sum) (fun t=>f (l++t)))) (cube m) := by
    have hsum := integrable_finset_sum (s:=range N) (f:=fun k l=>colorCell k u b 1 f l)
      (fun k _=>(colorCell_test hu hb le_rfl (hf (k+m+1))).cube_integrable)
    convert hsum using 1
    funext l
    simp [colorCell,mul_sum]
  have heT := henT m
  have hJ := (((smallProd_test hu b m).mul (hq m)).mul heT).cube_integrable
  apply integral_mono_ae hI hJ
  filter_upwards [cube_box m] with l hl
  by_cases hsmall : ∀ x∈l,x≤b
  · have hsum : ∑ k∈range N,natInt k b (1-l.sum) (fun t=>f (l++t))≤q l*(∑ k∈range N,natInt k b (1-l.sum) g) := by
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      have htest : STest (k+1) (fun t=>f (l++t)) := by
        obtain ⟨C,hC,hh⟩:=(hf (k+m+1)).bd
        refine ⟨(hf 0).meas.comp (mappend measurable_const measurable_id),C,hC,?_⟩
        intro t ht htb
        apply hh
        · rw [List.length_append,hl.1,ht];omega
        · intro x hx;rcases List.mem_append.mp hx with h|h;exact hl.2 x h;exact htb x h
      rw [←natInt_const_mul]
      have hsum0 : 0≤l.sum:=List.sum_nonneg fun x hx=>(hl.2 x hx).1
      exact natInt_large_mono91 hb (by linarith) htest ((STest.const _ _).mul (hg _))
        (fun t ht _ _ hlarge=>hcomp l t hsmall hlarge (by intro hn;rw [hn,List.length_nil] at ht;omega))
    have henv:=hen l.sum (List.sum_nonneg (fun x hx=>(hl.2 x hx).1))
    exact (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left henv (hqn l))) (smallProd_nn hu b l)).trans_eq (by ring)
  · rw [smallProd_eq,if_neg hsmall]
    simp

#print axioms mixed_envelope_nonempty91
#print axioms mixed_general_envelope91
end EHReflect.H4Color91
