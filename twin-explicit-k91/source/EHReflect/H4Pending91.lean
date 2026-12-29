import EHReflect.H4Color91
import EHReflect.H4ColorCube91
import EHReflect.H4Patterns91
import EHReflect.H4DecoratedNatural91

-- Third handoff block H4RankSplit91 (unverified original split source retained)
noncomputable section
namespace EHReflect.H4Color91
open MeasureTheory Set Filter Finset
set_option maxHeartbeats 50000

set_option synthInstance.maxHeartbeats 10000
theorem natInt_sum91 {α : Type*} [DecidableEq α] {n : ℕ} {u s : ℝ}
    (hu : 0<u) (hs : s≤1) (A : Finset α) (F : α→Parts→ℝ) (hF : ∀ i∈A, STest (n+1) (F i)) :
    natInt n u s (fun l=>∑ i∈A,F i l) = ∑ i∈A,natInt n u s (F i) := by
  classical
  have hTest : ∀ A' : Finset α, (∀ i∈A', STest (n+1) (F i)) → STest (n+1) (fun l=>∑ i∈A',F i l) := by
    intro A' h'
    induction A' using Finset.induction_on with
    | empty=>simpa using STest.const (n+1) 0
    | @insert i B hi ih=>
      have hI := h' i (mem_insert_self _ _)
      have hB := ih (fun j hj=>h' j (mem_insert_of_mem hj))
      simpa only [sum_insert hi] using hI.add hB
  induction A using Finset.induction_on with
  | empty=>simp [natInt]
  | @insert i B hi ih=>
    have hI := hF i (mem_insert_self _ _)
    have hB := fun j hj=>hF j (mem_insert_of_mem hj)
    simp only [sum_insert hi,natInt_add hu hs hI (hTest B hB),ih hB]

theorem count_exists91 (b : ℝ) (l : Parts) : ∃ m : ℕ,m≤l.length ∧ countSmall b l=(m:ℝ) := by
  induction l with
  | nil=>exact ⟨0,le_rfl,by simp [countSmall,wordSum]⟩
  | cons x l ih=>
    obtain ⟨m,hm,he⟩:=ih
    rw [count_cons,he]
    by_cases hx : x≤b
    · exact ⟨m+1,by simp only [List.length_cons];omega,by rw [below,if_pos hx,Nat.cast_succ,add_comm]⟩
    · exact ⟨m,by simp only [List.length_cons];omega,by rw [below,if_neg hx,zero_add]⟩

theorem rankColorSplit {n : ℕ} {u b s : ℝ} (hu : 0<u) (hs : s≤1)
    {f : Parts→ℝ} (hf : STest (n+1) f) :
    natInt n u s f=∑ m∈range (n+2),natInt n u s (restrictCount b m f) := by
  rw [←natInt_sum91 (n:=n) hu hs (range (n+2)) (fun m=>restrictCount b m f) (fun m _=>restrict_test hf b m)]
  apply natInt_congr
  intro l hl _ _
  obtain ⟨m,hm0,he⟩:=count_exists91 b l
  have hm : m∈range (n+2) :=by simp only [Finset.mem_range];omega
  simp only [restrictCount,he,Nat.cast_inj]
  rw [Finset.sum_ite_eq,if_pos hm]


#print axioms rankColorSplit
end EHReflect.H4Color91

-- Third handoff block H4Triangle91 (unverified original split source retained)
noncomputable section
namespace EHReflect.H4Color91
open MeasureTheory Set Filter Finset
set_option maxHeartbeats 50000

set_option synthInstance.maxHeartbeats 10000
theorem triangle_to_rectangle (N : ℕ) (F : ℕ→ℕ→ℝ) (hF : ∀ k m,0≤F k m) :
    (∑ n∈range N,∑ m∈range (n+1),F (n-m) m)≤∑ m∈range N,∑ k∈range N,F k m := by
  classical
  have he : ∀ n∈range N, (∑ m∈range (n+1),F (n-m) m)=
      ∑ m∈range N,if m≤n then F (n-m) m else 0 := by
    intro n hn
    rw [←sum_filter]
    congr 1
    ext m
    simp only [mem_filter,Finset.mem_range]
    have hn' := Finset.mem_range.mp hn
    omega
  rw [sum_congr rfl he,sum_comm]
  apply sum_le_sum
  intro m hm
  rw [←sum_filter]
  have he' : (∑ n∈(range N).filter (fun n=>m≤n),F (n-m) m)=∑ k∈range (N-m),F k m := by
    apply sum_bij (fun n _=>n-m)
    · intro n hn
      simp only [mem_filter,Finset.mem_range] at hn ⊢
      omega
    · intro n hn t ht he
      simp only [mem_filter,Finset.mem_range] at hn ht
      omega
    · intro k hk
      refine ⟨k+m,?_,by omega⟩
      simp only [Finset.mem_range] at hk
      simp only [mem_filter,Finset.mem_range]
      omega
    · intro n hn;rfl
  rw [he']
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _)) (fun k _ _=>hF k m)


#print axioms triangle_to_rectangle
end EHReflect.H4Color91

-- Third handoff block H4MixedSum91 (unverified original split source retained)
noncomputable section
namespace EHReflect.H4Color91
open MeasureTheory Set Filter Finset
set_option maxHeartbeats 50000

set_option synthInstance.maxHeartbeats 10000
theorem smallProd_nn {u : ℝ} (hu : 0<u) (b : ℝ) (l : Parts) : 0≤smallProd u b l := by
  rw [smallProd_eq]
  split
  · exact density_nonneg hu _
  · rfl

theorem colorCell_nn {k : ℕ} {u b s : ℝ} (hu : 0<u) (hb : 0<b) {f : Parts→ℝ} (hf : ∀ l,0≤f l) (l : Parts) :
    0≤colorCell k u b s f l := mul_nonneg (smallProd_nn hu b l) (natInt_pos hb _ _ (fun t=>hf _))

theorem mixed_sum_bound {N : ℕ} {u b s : ℝ} (hu : 0<u) (hub : u≤b) (hs : 0≤s) (hs' : s≤1)
    {f : Parts→ℝ} (hf : ∀ n,STest n f) (hy : SymmetricTest f) (hfn : ∀ l,0≤f l) :
    (∑ n∈range N,natInt n u s f) ≤
      (∑ n∈range N,natInt n u s (restrictCount b (n+1) f))+
      ∑ m∈range N,(∫ l,smallProd u b l*(∑ k∈range N,natInt k b (s-l.sum) (fun t=>f (l++t))) ∂cube m)/(m.factorial:ℝ) := by
  classical
  let F := fun k m=> (∫ l,colorCell k u b s f l ∂cube m)/(m.factorial:ℝ)
  have hF : ∀ k m,0≤F k m := fun k m=>div_nonneg (integral_nonneg (colorCell_nn hu (hu.trans_le hub) hfn)) (by positivity)
  have hrow : ∀ n∈range N,natInt n u s f=natInt n u s (restrictCount b (n+1) f)+∑ m∈range (n+1),F (n-m) m := by
    intro n hn
    rw [rankColorSplit hu hs' (hf _),sum_range_succ,add_comm]
    congr 1
    apply sum_congr rfl
    intro m hm
    have hnm : n-m+m=n:=by have hm' := Finset.mem_range.mp hm; omega
    have H:=colorCube (k:=n-m) (m:=m) hu hub hs hs' (hf _) hy
    rw [hnm] at H
    exact H
  rw [sum_congr rfl hrow,sum_add_distrib]
  apply add_le_add_left
  refine (triangle_to_rectangle N F hF).trans_eq ?_
  apply sum_congr rfl
  intro m hm
  unfold F
  rw [←sum_div,←integral_finset_sum (s:=range N) (f:=fun k l=>colorCell k u b s f l)
    (fun k _=>(colorCell_test hu (hu.trans_le hub) hs' (hf (k+m+1))).cube_integrable)]
  congr 1
  apply integral_congr_ae
  filter_upwards with l
  simp [colorCell,mul_sum]


#print axioms mixed_sum_bound
end EHReflect.H4Color91

-- Third handoff block H4Filter91 (unverified original split source retained)
noncomputable section
namespace EHReflect.H4Color91
open MeasureTheory Set Filter
set_option maxHeartbeats 40000
set_option synthInstance.maxHeartbeats 12000

def smallList (b : ℝ) (l : Parts) : Parts := l.filter (fun x=>decide (x≤b))
def largeList (b : ℝ) (l : Parts) : Parts := l.filter (fun x=>decide (b<x))

theorem smallList_cons (b x : ℝ) (l : Parts) :
    smallList b (x::l)=if x≤b then x::smallList b l else smallList b l := by
  unfold smallList
  simp only [List.filter_cons,decide_eq_true_eq]

theorem largeList_cons (b x : ℝ) (l : Parts) :
    largeList b (x::l)=if b<x then x::largeList b l else largeList b l := by
  unfold largeList
  simp only [List.filter_cons,decide_eq_true_eq]

theorem smallList_meas (b : ℝ) : Measurable (smallList b) := by
  apply parts_by_chart
  intro a ha
  induction a with
  | nil=>exact measurable_const
  | cons x l ih=>
    rw [List.forall_mem_cons] at ha
    have he : (fun y => smallList b ((x::l).map fun g=>g y)) =
        (fun y=>if x y≤b then x y::smallList b (l.map fun g=>g y) else smallList b (l.map fun g=>g y)) := by
      funext y
      exact smallList_cons b _ _
    rw [he]
    exact Measurable.ite (measurableSet_le ha.1 measurable_const) (mcons ha.1 (ih ha.2)) (ih ha.2)

theorem largeList_meas (b : ℝ) : Measurable (largeList b) := by
  apply parts_by_chart
  intro a ha
  induction a with
  | nil=>exact measurable_const
  | cons x l ih=>
    rw [List.forall_mem_cons] at ha
    have he : (fun y => largeList b ((x::l).map fun g=>g y)) =
        (fun y=>if b<x y then x y::largeList b (l.map fun g=>g y) else largeList b (l.map fun g=>g y)) := by
      funext y
      exact largeList_cons b _ _
    rw [he]
    exact Measurable.ite (measurableSet_lt measurable_const ha.1) (mcons ha.1 (ih ha.2)) (ih ha.2)

theorem smallList_perm (b : ℝ) {l t : Parts} (h : l.Perm t) : (smallList b l).Perm (smallList b t) := h.filter _
theorem largeList_perm (b : ℝ) {l t : Parts} (h : l.Perm t) : (largeList b l).Perm (largeList b t) := h.filter _

theorem smallList_all {b : ℝ} {l : Parts} (h : ∀ x∈l,x≤b) : smallList b l=l := by
  induction l with
  | nil=>rfl
  | cons x l ih=>
    have hh:=List.forall_mem_cons.mp h
    rw [smallList_cons,if_pos hh.1,ih hh.2]

theorem smallList_none {b : ℝ} {l : Parts} (h : ∀ x∈l,b<x) : smallList b l=[] := by
  induction l with
  | nil=>rfl
  | cons x l ih=>
    have hh:=List.forall_mem_cons.mp h
    rw [smallList_cons,if_neg (not_le.mpr hh.1),ih hh.2]

theorem largeList_all {b : ℝ} {l : Parts} (h : ∀ x∈l,b<x) : largeList b l=l := by
  induction l with
  | nil=>rfl
  | cons x l ih=>
    have hh:=List.forall_mem_cons.mp h
    rw [largeList_cons,if_pos hh.1,ih hh.2]

theorem largeList_none {b : ℝ} {l : Parts} (h : ∀ x∈l,x≤b) : largeList b l=[] := by
  induction l with
  | nil=>rfl
  | cons x l ih=>
    have hh:=List.forall_mem_cons.mp h
    rw [largeList_cons,if_neg (not_lt.mpr hh.1),ih hh.2]

theorem smallList_append_eq {b : ℝ} {l t : Parts} (hl : ∀ x∈l,x≤b) (ht : ∀ x∈t,b<x) : smallList b (l++t)=l := by
  unfold smallList
  rw [List.filter_append]
  exact congrArg₂ List.append (smallList_all hl) (smallList_none ht) |>.trans (List.append_nil l)

theorem largeList_append_eq {b : ℝ} {l t : Parts} (hl : ∀ x∈l,x≤b) (ht : ∀ x∈t,b<x) : largeList b (l++t)=t := by
  unfold largeList
  rw [List.filter_append]
  exact congrArg₂ List.append (largeList_none hl) (largeList_all ht) |>.trans (List.nil_append t)

theorem countSmall_length (b : ℝ) (l : Parts) : countSmall b l=(smallList b l).length := by
  induction l with
  | nil=>simp [countSmall,wordSum,smallList]
  | cons x l ih=>
    rw [count_cons,ih]
    rw [smallList_cons]
    by_cases h : x≤b <;> simp only [below,h,if_true,if_false,List.length_cons,Nat.cast_succ,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,add_comm]

theorem filterSym {f : Parts→ℝ} (h : SymmetricTest f) (b : ℝ) :
    SymmetricTest (fun l=>f (smallList b l)) := fun l t hp=>h _ _ (smallList_perm b hp)

theorem filterTest {f : Parts→ℝ} (hf : ∀ n,STest n f) (b : ℝ) (n : ℕ) : STest n (fun l=>f (smallList b l)) := by
  classical
  let B : ℕ→ℝ := fun k=>Classical.choose (hf k).bd
  have hB (k : ℕ) := Classical.choose_spec (hf k).bd
  refine ⟨(hf 0).meas.comp (smallList_meas b),∑ k∈Finset.range (n+1), B k,Finset.sum_nonneg (fun k _=>(hB k).1),?_⟩
  intro l hl hb
  let k:=(smallList b l).length
  have hk : k∈Finset.range (n+1) := by unfold k smallList; rw [Finset.mem_range];have h:=List.length_filter_le (p:=fun x : ℝ=>decide (x≤b)) l;omega
  have hbox : inBox (smallList b l) := fun x hx=>hb x (List.mem_of_mem_filter hx)
  exact ((hB k).2 _ rfl hbox).trans (Finset.single_le_sum (fun k _=>(hB k).1) hk)

#print axioms countSmall_length
#print axioms filterTest
end EHReflect.H4Color91

-- Third handoff block H4DecoratedEval91 (unverified original split source retained)
noncomputable section
namespace EHReflect.H4Color91
open MeasureTheory Set Filter Finset
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 15000

theorem pick_factor91 {F : Parts→ℝ} (hF : SymmetricTest F) (G : ℝ→Parts→ℝ) (l : Parts) :
    pick (fun x t=>G x t*F (x::t)) l=pick G l*F l := by
  induction l generalizing G F with
  | nil=>simp [pick]
  | cons x l ih=>
    simp only [pick]
    have he : (fun y t=>G y (x::t)*F (y::x::t))=(fun y t=>G y (x::t)*F (x::y::t)) := by
      funext y t
      rw [hF _ _ (List.Perm.swap _ _ _)]
    rw [he,ih (hF.cons x)]
    ring

/-- Ordered decorated disjoint marked points. The final F sees the complete
    list in some order; its symmetry removes that order. -/
def decorated : List (ℝ→ℝ)→(Parts→ℝ)→Parts→ℝ
  | [],F,l=>F l
  | g::gs,F,l=>pick (fun x t=>g x*decorated gs (fun r=>F (x::r)) t) l

theorem decorated_eq {F : Parts→ℝ} (hF : SymmetricTest F) (gs : List (ℝ→ℝ)) (l : Parts) :
    decorated gs F l=markedProd gs l*F l := by
  induction gs generalizing l F with
  | nil=>simp [decorated,markedProd]
  | cons g gs ih=>
    change pick (fun x t=>g x*decorated gs (fun r=>F (x::r)) t) l=pick (fun x t=>g x*markedProd gs t) l*F l
    rw [show (fun x t=>g x*decorated gs (fun r=>F (x::r)) t)=
      (fun x t=>(g x*markedProd gs t)*F (x::t)) from by funext x t;rw [ih (hF.cons x) t];ring]
    exact pick_factor91 hF _ _

theorem markedProd_nn {gs : List (ℝ→ℝ)} (hg : ∀ g∈gs,∀ x,0≤g x) (l : Parts) : 0≤markedProd gs l := by
  have hp : ∀ (G : ℝ→Parts→ℝ), (∀ x t,0≤G x t) → ∀ l : Parts,0≤pick G l := by
    intro G hG l
    induction l generalizing G with
    | nil=>exact le_rfl
    | cons x l ih=>exact add_nonneg (hG x l) (ih (fun y t=>G y (x::t)) (fun y t=>hG y (x::t)))
  induction gs generalizing l with
  | nil=>norm_num [markedProd]
  | cons g gs ih=>
    apply hp
    intro x t
    exact mul_nonneg (hg g (by simp) x) (ih (fun j hj=>hg j (by simp [hj])) t)

theorem markedProd_test {gs : List (ℝ→ℝ)} (hg : ∀ g∈gs,OneTest g) (n : ℕ) : STest n (markedProd gs) := by
  induction gs generalizing n with
  | nil=>exact STest.const n 1
  | cons g gs ih=>
    have Hg:=hg g (by simp)
    have Hs : ∀ j∈gs,OneTest j :=fun j hj=>hg j (by simp [hj])
    have hp (k : ℕ) : PickTest k (fun x t=>g x*markedProd gs t) := by
      obtain ⟨A,hA,hbound⟩:=Hg.bd
      obtain ⟨B,hB,hinner⟩:=(ih Hs k).bd
      refine ⟨(Hg.meas.comp measurable_fst).mul ((ih Hs k).meas.comp measurable_snd),A*B,by positivity,?_⟩
      intro x hx l hl hb
      rw [abs_mul]
      exact mul_le_mul (hbound x hx) (hinner l hl hb) (abs_nonneg _) hA
    cases n with
    | zero=>
      refine ⟨pick_meas (hp 0).meas,0,le_rfl,?_⟩
      intro l hl _
      have h : l=[]:=List.length_eq_zero_iff.mp hl
      simp [h,markedProd_zero]
    | succ n=>exact pick_test (hp n)

theorem decorated_cons_natInt91 {n : ℕ} {b s : ℝ} (hb : 0<b) (hs : 0≤s) (hs' : s≤1)
    {F : Parts→ℝ} (hf : STest (n+2) F) (hF : SymmetricTest F)
    {g : ℝ→ℝ} (hg : OneTest g) {gs : List (ℝ→ℝ)} (hgs : ∀ j∈gs,OneTest j) :
    natInt (n+1) b s (decorated (g::gs) F) =
      ∫ x in (0:ℝ)..s, densityAtom b x*g x*natInt n b (s-x) (decorated gs (fun t=>F (x::t))) := by
  have hT : PickTest (n+1) (fun x t=>g x*decorated gs (fun r=>F (x::r)) t) := by
    obtain ⟨A,hA,hA'⟩:=hg.bd
    obtain ⟨B,hB,hB'⟩:=(markedProd_test hgs (n+1)).bd
    obtain ⟨C,hC,hC'⟩:=hf.bd
    rw [show (fun x t=>g x*decorated gs (fun r=>F (x::r)) t)=
      (fun x t=>g x*(markedProd gs t*F (x::t))) from by funext x t;rw [decorated_eq (hF.cons x)]]
    refine ⟨(hg.meas.comp measurable_fst).mul (((markedProd_test hgs (n+1)).meas.comp measurable_snd).mul
      (hf.meas.comp (mcons measurable_fst measurable_snd))),A*(B*C),by positivity,?_⟩
    intro x hx l hl hlbox
    simp only [abs_mul]
    exact mul_le_mul (hA' x hx) (mul_le_mul (hB' l hl hlbox) (hC' _ (by simp [hl]) (hlbox.cons hx)) (abs_nonneg _) hB) (by positivity) hA
  rw [show decorated (g::gs) F=pick (fun x t=>g x*decorated gs (fun r=>F (x::r)) t) from rfl,
    natInt_pick91 hb hs hs' hT]
  simp_rw [natInt_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  ring

theorem decorated_atom91 {b s : ℝ} (hs : 0<s) (g : ℝ→ℝ) (gs : List (ℝ→ℝ)) (F : Parts→ℝ) :
    natInt 0 b s (decorated (g::gs) F)=densityAtom b s*g s*decorated gs (fun t=>F (s::t)) [] := by
  rw [show decorated (g::gs) F=pick (fun x t=>g x*decorated gs (fun r=>F (x::r)) t) from rfl,natInt_pick_atom91 hs]
  ring

theorem decorated_atom_zero91 {b s : ℝ} (hs : 0<s) (g h : ℝ→ℝ) (gs : List (ℝ→ℝ)) (F : Parts→ℝ) :
    natInt 0 b s (decorated (g::h::gs) F)=0 := by
  rw [decorated_atom91 hs]
  simp [decorated,pick]

#print axioms decorated_eq
#print axioms decorated_cons_natInt91
#print axioms decorated_atom91
end EHReflect.H4Color91
