import EHReflect.MaskH4Point91
import EHReflect.MaskH4Assembly91
import EHReflect.MaskW4Cap91
import EHReflect.H4Pending91
import EHReflect.MaskMixedEnvelope91
noncomputable section
namespace EHReflect.MaskFourier91
open EHReflect.H4Color91 EHReflect.MaskRenewal91 EHReflect.Arithmetic.Hybrid91
open MeasureTheory Filter Set Finset
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 20000

def smallH (b : ℝ) (l : Parts) := (Q (Hscaled b) l)^4
def smallE (b : ℝ) (l : Parts) := (expoQ b l)^4
def mixedH (u b : ℝ) (l : Parts) := smallH b (EHReflect.H4Color91.smallList b l)*maxInv u l
def mixedE (u b : ℝ) (l : Parts) := smallE b (EHReflect.H4Color91.smallList b l)*(Wbig b (largeList b l))^4*maxInv u l

theorem smallH_test (b : ℝ) (n : ℕ) : STest n (smallH b) :=
  EHReflect.Limit.continuous_STest ((Q_cont (Heven_smooth.continuous.comp (continuous_id.div_const b))).pow 4) n

theorem smallE_test {b : ℝ} (hb : 0<b) (n : ℕ) : STest n (smallE b) := by
  have hc : Continuous (fun x:ℝ=>1-Real.exp (-(40*x/b))) := by fun_prop
  have ht : OneTest (fun x:ℝ=>1-Real.exp (-(40*x/b))) := by
    refine ⟨hc.measurable,1,by norm_num,?_⟩
    intro x hx
    have he : 0≤1-Real.exp (-(40*x/b)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg (by norm_num) hx.1) hb.le)))
    rw [abs_of_nonneg he]
    linarith [Real.exp_nonneg (-(40*x/b))]
  exact (prodG_test ht n).pow 4

theorem largeFilter_test {f : Parts→ℝ} (hf : ∀ n,STest n f) (b : ℝ) (n : ℕ) : STest n (fun l=>f (largeList b l)) := by
  classical
  let B : ℕ→ℝ := fun k=>Classical.choose (hf k).bd
  have hB (k : ℕ) := Classical.choose_spec (hf k).bd
  refine ⟨(hf 0).meas.comp (largeList_meas b),∑ k∈range (n+1), B k,sum_nonneg (fun k _=>(hB k).1),?_⟩
  intro l hl hbox
  let k:=(largeList b l).length
  have hk : k∈range (n+1) := by unfold k largeList;rw [Finset.mem_range];have h:=List.length_filter_le (p:=fun x : ℝ=>decide (b<x)) l;omega
  have hb' : inBox (largeList b l) := fun x hx=>hbox x (List.mem_of_mem_filter hx)
  exact ((hB k).2 _ rfl hb').trans (single_le_sum (fun k _=>(hB k).1) hk)

theorem Wbig_eq (b : ℝ) (l : Parts) : Wbig b l=wordSum (markG b 20 1) l := by
  unfold Wbig wordSum markG
  congr 1
  apply List.map_congr_left
  intro x hx
  congr 1
  push_cast
  ring

theorem Wbig_test {b : ℝ} (hb : 0<b) (n : ℕ) : STest n (Wbig b) := by
  rw [show Wbig b = wordSum (markG b 20 1) from funext (Wbig_eq b)]
  exact (markG_test hb (by norm_num : (0:ℝ)<20) 1).sum n

theorem mixedH_test {u : ℝ} (hu : 0<u) (b : ℝ) (n : ℕ) : STest n (mixedH u b) :=
  (filterTest (smallH_test b) b n).mul (preInv_test hu [] n)

theorem mixedE_test {u b : ℝ} (hu : 0<u) (hb : 0<b) (n : ℕ) : STest n (mixedE u b) :=
  ((filterTest (smallE_test hb) b n).mul ((largeFilter_test (Wbig_test hb) b n).pow 4)).mul (preInv_test hu [] n)

private theorem greatest_perm91 {l k : Parts} (h : l.Perm k) : greatest l=greatest k := by
  have hn (l : Parts) : 0 ≤ greatest l := by
    induction l with
    | nil => exact le_rfl
    | cons x l ih => exact ih.trans (le_max_right _ _)
  have he {l k : Parts} (h : l.Perm k) : greatest l ≤ greatest k := by
    rw [greatest_le (hn k)]
    intro x hx
    exact (greatest_le (hn k)).mp le_rfl _ (h.mem_iff.mp hx)
  exact le_antisymm (he h) (he h.symm)

theorem mixedH_symm (u b : ℝ) : SymmetricTest (mixedH u b) := by
  intro l r hp
  unfold mixedH smallH maxInv
  rw [Q_perm (smallList_perm b hp),greatest_perm91 hp]

theorem mixedE_symm (u b : ℝ) : SymmetricTest (mixedE u b) := by
  intro l r hp
  unfold mixedE smallE expoQ Wbig maxInv
  rw [((smallList_perm b hp).map _).prod_eq,((largeList_perm b hp).map _).sum_eq,greatest_perm91 hp]

theorem mixedH_nn {u : ℝ} (hu : 0<u) (b : ℝ) (l : Parts) : 0≤ mixedH u b l := by unfold mixedH smallH maxInv;positivity

theorem mixedE_nn {u : ℝ} (hu : 0<u) (b : ℝ) (l : Parts) : 0≤ mixedE u b l := by unfold mixedE smallE maxInv;positivity

theorem full_color_perm (b : ℝ) (l : Parts) : l.Perm (EHReflect.H4Color91.smallList b l++largeList b l) := by
  induction l with
  | nil=>simp [EHReflect.H4Color91.smallList,largeList]
  | cons x l ih=>
    rw [smallList_cons,largeList_cons]
    by_cases hx : x≤b
    · simp only [if_pos hx,if_neg (not_lt.mpr hx),List.cons_append];exact ih.cons x
    · simp only [if_neg hx,if_pos (lt_of_not_ge hx)]
      exact (ih.cons x).trans List.perm_middle.symm

theorem color_all_iff {b : ℝ} {l : Parts} : countSmall b l=l.length ↔ ∀ x∈l,x≤b := by
  rw [countSmall_length]
  constructor
  · intro h
    have he : (EHReflect.H4Color91.smallList b l).length=l.length := by exact_mod_cast h
    unfold EHReflect.H4Color91.smallList at he
    have hh := List.length_filter_eq_length_iff.mp he
    intro x hx
    exact of_decide_eq_true (hh x hx)
  · intro h
    rw [smallList_all h]

theorem smallProd_gate {u b : ℝ} (hb : 0<b) (l : Parts) : smallProd u b l=density u l*smallGate b l := by
  rw [smallProd_eq]
  unfold smallGate
  by_cases h : ∀ x∈l,x≤b
  · rw [if_pos h,if_pos ((greatest_le hb.le).mpr h)]
    ring
  · rw [if_neg h,if_neg (fun hh=>h ((greatest_le hb.le).mp hh))]
    ring

theorem H4_split_full {u b : ℝ} (hu : 0<u) (hub : u≤b) {l : Parts} (hl : posList l) :
    (Q (Hresidual b) l)^4/max u (greatest l)≤8*mixedH u b l+648*mixedE u b l := by
  have hb:=hu.trans_le hub
  have h1 : ∀ x∈EHReflect.H4Color91.smallList b l,0≤x := fun x hx=>(hl x (List.mem_of_mem_filter hx)).le
  have h2 : ∀ x∈largeList b l,b<x := fun x hx=>of_decide_eq_true (List.mem_filter.mp hx).2
  have h := H4_split hb h1 h2
  rw [←Q_perm (full_color_perm b l) (Hresidual b)] at h
  unfold mixedH mixedE smallH smallE maxInv
  refine (div_le_div_of_nonneg_right h (hu.trans_le (le_max_left _ _)).le).trans_eq ?_
  ring

theorem inv_full_to_large {u b : ℝ} (hu : 0<u) (hub : u≤b) (l t : Parts)
    (ht : ∀ x∈t,b<x) (htn : t≠[]) : maxInv u (l++t)≤ maxInv b t := by
  have hb:=hu.trans_le hub
  obtain ⟨x,l',rfl⟩:=List.exists_cons_of_ne_nil htn
  have hx := ht x (by simp)
  have hM : b≤greatest (x::l') := hx.le.trans (le_max_left _ _)
  unfold maxInv
  rw [greatest_append91]
  have hmax : max b (greatest (x::l'))=greatest (x::l') := max_eq_right hM
  rw [hmax]
  exact one_div_le_one_div_of_le (hb.trans_le hM) ((le_max_right _ _).trans (le_max_right _ _))

theorem mixedH_comp {u b : ℝ} (hu : 0<u) (hub : u≤b) (l t : Parts)
    (hl : ∀ x∈l,x≤b) (ht : ∀ x∈t,b<x) (htn : t≠[]) : mixedH u b (l++t)≤smallH b l*maxInv b t := by
  unfold mixedH
  rw [smallList_append_eq hl ht]
  exact mul_le_mul_of_nonneg_left (inv_full_to_large hu hub l t ht htn) (by unfold smallH;positivity)

theorem mixedE_comp {u b : ℝ} (hu : 0<u) (hub : u≤b) (l t : Parts)
    (hl : ∀ x∈l,x≤b) (ht : ∀ x∈t,b<x) (htn : t≠[]) : mixedE u b (l++t)≤smallE b l*W4 b 20 t := by
  unfold mixedE W4
  rw [smallList_append_eq hl ht,largeList_append_eq hl ht,Wbig_eq]
  exact (mul_le_mul_of_nonneg_left (inv_full_to_large hu hub l t ht htn) (by unfold smallE;positivity)).trans_eq (by ring)


#print axioms H4_split_full
#print axioms mixedH_comp
end EHReflect.MaskFourier91
