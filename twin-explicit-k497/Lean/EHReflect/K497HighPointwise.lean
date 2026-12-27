import EHReflect.K497FinalAt
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option exponentiation.threshold 3000
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

theorem diff_bound_pos {F : ℝ→ℝ} {B : ℝ} (h : ∀ x,0≤x→|F x|≤B)
    {l : Parts} (hl : posList l) {x : ℝ} (hx : 0≤x) : |diff l F x|≤2^l.length*B := by
  induction l generalizing x with
  | nil => simpa using h x hx
  | cons a l ih =>
    obtain ⟨ha,hl'⟩ := List.forall_mem_cons.mp hl
    rw [diff_cons,List.length_cons,pow_succ']
    exact (abs_sub _ _).trans (by linarith only [ih hl' hx,ih hl' (add_nonneg hx ha.le)])

theorem prefix_bound {F : ℝ→ℝ} {B : ℝ} {l t : Parts}
    (h : SmoothCost l.length B F) (hl : posList l) (ht : posList t)
    (hsmall : ∀ x∈l,x≤bigCut) :
    |Q F (l++t)|≤(2:ℝ)^t.length*B*bigCut^l.length := by
  induction l generalizing F with
  | nil => simpa [Q] using diff_bound_pos h.bound ht (x:=0) le_rfl
  | cons a l ih =>
    obtain ⟨ha,hl'⟩:=List.forall_mem_cons.mp hl
    have hs := hsmall a (List.mem_cons_self)
    have hq := h.quotient ha
    have h' := ih hq hl' (fun x hx => hsmall x (List.mem_cons_of_mem _ hx))
    rw [List.cons_append,Q_quotient _ ha,abs_mul,abs_of_pos ha,List.length_cons,pow_succ]
    have hnn : 0≤(2:ℝ)^t.length*B*bigCut^l.length := by
      have := h.nn
      have : 0<bigCut := by norm_num [bigCut,smallCut]
      positivity
    exact (mul_le_mul hs h' (abs_nonneg _) (by norm_num [bigCut,smallCut])).trans_eq (by ring)
-- Explicit numerical derivative inequalities; analytic producers are separate.
def cap (j : ℕ) : ℝ :=
  if j≤9 then 1/2^(10*j) else if j≤38 then 1/2^(12+6*j) else 1/2^243
structure HighJets (F : ℝ→ℝ) : Prop where
  bound : ∀ j≤39,∃ B, SmoothCost j B F ∧ B*(bigCut/2)^j≤cap j

def picked (l : Parts) : Parts := l.filter (fun x=>decide (x≤bigCut))
def countSmall (l : Parts) : ℕ := (picked l).length

theorem selected_bound {F : ℝ→ℝ} (hF : HighJets F) {l : Parts} (hl : posList l) :
    |Q F l|≤(2:ℝ)^l.length*cap (min (countSmall l) 39) := by
  classical
  let j := min (countSmall l) 39
  let p := (picked l).take j
  let t := (picked l).drop j ++ l.filter (fun x=>!decide (x≤bigCut))
  have hp : p.length=j := by simp [p,j,countSmall,List.length_take]
  have hperm : l.Perm (p++t) := by
    have hh := List.filter_append_perm (fun x : ℝ=>decide (x≤bigCut)) l
    unfold p t
    rw [← List.append_assoc,List.take_append_drop]
    exact hh.symm
  have ht : posList (p++t) := fun x hx=>hl x (hperm.mem_iff.mpr hx)
  have hleft : posList p := fun x hx=>ht x (List.mem_append.mpr (Or.inl hx))
  have hright : posList t := fun x hx=>ht x (List.mem_append.mpr (Or.inr hx))
  have hsmall : ∀ x∈p,x≤bigCut := by
    intro x hx
    have hm := List.mem_of_mem_take hx
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  obtain ⟨B,hB,hcap⟩:= hF.bound j (min_le_right _ _)
  have hh := prefix_bound (hp.symm ▸ hB) hleft hright hsmall
  rw [Q_perm hperm F]
  have he : l.length=j+t.length := by simpa only [List.length_append,hp] using hperm.length_eq
  rw [hp] at hh
  refine hh.trans ?_
  have hx := mul_le_mul_of_nonneg_left hcap (show 0≤(2:ℝ)^l.length by positivity)
  rw [he,pow_add] at hx
  change _≤(2:ℝ)^l.length*cap j
  rw [he,pow_add]
  refine le_trans (le_of_eq ?_) hx
  rw [div_pow]
  field_simp
  ring

theorem omega_above {β x : ℝ} (hx : bigCut<x) : omegaWeight β x=1 := by
  have hs : 0<bigCut-smallCut := by norm_num [bigCut,smallCut]
  have h : 1≤(x-smallCut)/(bigCut-smallCut) := (le_div_iff₀ hs).mpr (by linarith)
  unfold omegaWeight
  rw [min_eq_left h,max_eq_right (by norm_num : (0:ℝ)≤1)]
  ring
theorem prod_count {β : ℝ} (hβ : 0≤β) (hβ' : β≤1) (l : Parts) :
    β^countSmall l≤weightProd β l := by
  induction l with
  | nil => simp [countSmall,picked,weightProd]
  | cons x l ih =>
    by_cases h : x≤bigCut
    · have he : countSmall (x::l)=countSmall l+1 := by simp [countSmall,picked,h]
      rw [he,pow_succ',weightProd,List.map_cons,List.prod_cons]
      exact mul_le_mul (omega_range hβ hβ' x).1 ih (pow_nonneg hβ _) ((omega_range hβ hβ' x).1.trans' hβ)
    · have he : countSmall (x::l)=countSmall l := by simp [countSmall,picked,h]
      rw [he,weightProd,List.map_cons,List.prod_cons,omega_above (lt_of_not_ge h),one_mul]
      exact ih

theorem cap_paid (l : Parts) :
    cap (min (countSmall l) 39) ≤ weightProd (1/(2:ℝ)^10) l +
      (1/(2:ℝ)^12)*weightProd (1/(2:ℝ)^6) l + (1/(2:ℝ)^243)*weightProd 1 l := by
  have h1 := prod_count (β:=1/(2:ℝ)^10) (by norm_num) (by norm_num) l
  have h2 := prod_count (β:=1/(2:ℝ)^6) (by norm_num) (by norm_num) l
  have h3 := prod_count (β:=1) (by norm_num) (by norm_num) l
  have hn1 := (prod_range (β:=1/(2:ℝ)^10) (by norm_num) (by norm_num) l).1
  have hn2 := (prod_range (β:=1/(2:ℝ)^6) (by norm_num) (by norm_num) l).1
  have hn3 := (prod_range (β:=1) (by norm_num) (by norm_num) l).1
  unfold cap
  by_cases h : countSmall l≤9
  · rw [min_eq_left (show countSmall l≤39 by omega),if_pos h]
    have he : (1/(2:ℝ)^(10*countSmall l))=(1/2^10)^countSmall l := by rw [pow_mul,div_pow,one_pow]
    rw [he]
    linarith only [h1,hn2,hn3]
  · rw [if_neg (by omega : ¬min (countSmall l) 39≤9)]
    by_cases hh : countSmall l≤38
    · rw [min_eq_left (show countSmall l≤39 by omega),if_pos hh]
      have he : (1/(2:ℝ)^(12+6*countSmall l))=(1/2^12)*(1/2^6)^countSmall l := by rw [pow_add,pow_mul,div_pow,one_pow];ring
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left h2 (by norm_num : 0≤1/(2:ℝ)^12),hn1,hn3]
    · rw [if_neg (by omega : ¬min (countSmall l) 39≤38)]
      rw [one_pow] at h3
      linarith only [mul_le_mul_of_nonneg_left h3 (by norm_num : 0≤1/(2:ℝ)^243),hn1,hn2]

theorem high_product {F G : ℝ→ℝ} (hF : HighJets F)
    (hG : ∀ x,0≤x→|G x|≤1) {l t : Parts}
    (hl : posList l) (ht : posList t) (hbig : 168≤l.length) (hle : t.length≤l.length) :
    |Q F l*Q G t|≤highG l := by
  have hb := selected_bound hF hl
  have hg := diff_bound_pos hG ht (x:=0) le_rfl
  have hp := mul_le_mul hb hg (abs_nonneg _) (le_trans (abs_nonneg _) hb)
  rw [abs_mul]
  refine hp.trans ?_
  have hn : 0≤cap (min (countSmall l) 39) := by unfold cap; split <;> (try split) <;> positivity
  have hpow : (2:ℝ)^t.length≤(2:ℝ)^l.length := pow_le_pow_right₀ (by norm_num) hle
  rw [mul_one]
  refine (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by positivity : (0:ℝ)≤2^l.length) hn)).trans ?_
  rw [show (2:ℝ)^l.length*cap (min (countSmall l) 39)*(2:ℝ)^l.length=(4:ℝ)^l.length*cap (min (countSmall l) 39) by
    rw [mul_right_comm,← mul_pow];norm_num]
  unfold highG rankWeight
  simp only [if_pos hbig]
  exact (mul_le_mul_of_nonneg_left (cap_paid l) (by positivity : 0≤(4:ℝ)^l.length)).trans_eq (by ring)

#print axioms selected_bound
#print axioms cap_paid
#print axioms high_product
end EHReflect.Resolution.K497
namespace EHReflect.Resolution.K497Integration
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open K497 (HighJets high_product broadBound reflectBound highEnvelope highG highEnvelope_nn)
theorem high_from_jets (hR : HighJets K497.reflect) (hB : HighJets K497.broad) : HighCertificate := by
  constructor
  intro w hw hbig
  have hw₁ : K497.gap≤least (first w) := hw.trans (min_le_left _ _)
  have hw₂ : K497.gap≤least (last w) := hw.trans (min_le_right _ _)
  have hrough : K497.gap/400≤K497.gap := by linarith [K497.gap_pos]
  rcases le_total (last w).length (first w).length with hle|hle
  · have hb : 168≤(first w).length := by omega
    have hp := high_product hR (fun _ hx=>broadBound hx) w.1.2 w.2.2 hb hle
    have he : highEnvelope K497.gap first last w = highG (first w) := by
      unfold highEnvelope Speed.gain
      exact indicator_of_mem (show w∈{w | K497.gap≤least (first w) ∧ K497.gap/400≤least (last w)} from ⟨hw₁,hrough.trans hw₂⟩) _
    rw [hi,he]
    exact hp.trans (le_add_of_nonneg_right (highEnvelope_nn _ _ _ _))
  · have hb : 168≤(last w).length := by omega
    have hp := high_product hB (fun _ hx=>reflectBound hx) w.2.2 w.1.2 hb hle
    have he : highEnvelope K497.gap last first w = highG (last w) := by
      unfold highEnvelope Speed.gain
      exact indicator_of_mem (show w∈{w | K497.gap≤least (last w) ∧ K497.gap/400≤least (first w)} from ⟨hw₂,hrough.trans hw₁⟩) _
    rw [hi,he,K497.blend,mul_comm]
    exact hp.trans (le_add_of_nonneg_left (highEnvelope_nn _ _ _ _))
#print axioms high_from_jets
end EHReflect.Resolution.K497Integration
