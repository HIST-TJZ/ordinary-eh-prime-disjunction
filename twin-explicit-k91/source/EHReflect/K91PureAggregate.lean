import EHReflect.Quartic224
import EHReflect.OpenPowers
import EHReflect.LowerCore91
import EHReflect.Cubic
import EHReflect.TriInside
import EHReflect.Completion
import EHReflect.Frozen91

/- source QuarticRows91 -/
noncomputable section
namespace EHReflect.Arithmetic
open Finset Limit Moments

def quarticPair (f : Parts→ℝ) (l : Parts) :=
  (2*firstVal (fuse l)^2-(l.getD 0 0)*(l.getD 1 0))*f (anchor (fuse l))
def quarticCollapsed (f : Parts→ℝ) (x z : Parts) :=
  (2*z.sum^2-z.prod)*f (topUp x)

theorem merge_four (x z : Parts) (h : z.length=4) :
    (fuse ∘ fuse ∘ fuse) (z++x)=z.sum::x := by
  rcases z with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,t⟩⟩⟩⟩⟩ <;> simp [add_assoc] at h ⊢

theorem ranked_quartic_pair {Y : ℕ} {L : ℝ} (hY : Squarefree Y) (hL : 0<L) (k : ℕ) (f : Parts→ℝ) :
    ranked L (k+2) Y (quarticPair f)=
      prefixSum L k Y fun x T=>slice 2 (quarticCollapsed f) x (parts L T) := by
  apply ranked_slice hY hL
  · intro x z hz
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hz
    simp [quarticPair,quarticCollapsed,firstVal,anchor_cons,fuse_cons,topUp]
  · intro x z w h
    rw [quarticCollapsed,quarticCollapsed,h.sum_eq,h.prod_eq]

theorem slices_quartic (f : Parts→ℝ) (x z : Parts) :
    slice 1 (collapsed (fun t=>firstVal t^3) f) x z+
    slice 2 (quarticCollapsed f) x z+
    slice 3 (collapsed (fun t=>2*firstVal t) f) x z+
    slice 4 (collapsed (fun _=>1) f) x z =
      f (topUp x)*Q (complete 4 z.sum) z := by
  rw [Q_quartic]
  rcases z with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,t⟩⟩⟩⟩⟩ <;>
    simp [slice,collapsed,quarticCollapsed,firstVal,Nat.factorial] <;> ring

theorem ranked_quartic {Y : ℕ} {L : ℝ} (hY : Squarefree Y) (hL : 0<L) (k : ℕ) (f : Parts→ℝ) :
    ranked L (k+1) Y (Lift id (fun t=>firstVal t^3) f)+
    ranked L (k+2) Y (quarticPair f)+
    ranked L (k+3) Y (Lift (fuse∘fuse) (fun t=>2*firstVal t) f)+
    ranked L (k+4) Y (Lift (fuse∘fuse∘fuse) (fun _=>1) f)=
      prefixSum L k Y fun x T=>f (topUp x)*completed L 4 T := by
  rw [ranked_lift hY hL k 1 id merge_one,ranked_quartic_pair hY hL,
    ranked_lift hY hL k 3 _ merge_three,ranked_lift hY hL k 4 _ merge_four,
    ← prefix_add,← prefix_add,← prefix_add]
  apply prefix_congr
  intro m hm _ _ _
  have hT := hY.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hm).1)
  rw [slices_quartic,parts_sum L hT]
  rfl

#print axioms ranked_quartic
end EHReflect.Arithmetic

/- source LowerQuartic91 -/
noncomputable section
namespace EHReflect.Arithmetic.Lower91
open Short Finset Limit Moments Filter Topology MeasureTheory

def quarticRowGeneric (a c : Pair→Parts) (F : ℝ→ℝ) (b : ℝ) (n : ℕ) (f : Parts→ℝ) : Pair→ℝ :=
  markedGeneric a c F b n (Lift id (fun t=>firstVal t^3) f)+
  markedGeneric a c F b (n+1) (quarticPair f)+
  markedGeneric a c F b (n+2) (Lift (fuse∘fuse) (fun t=>2*firstVal t) f)+
  markedGeneric a c F b (n+3) (Lift (fuse∘fuse∘fuse) (fun _=>1) f)

theorem count_quarticGeneric {o : Mode} (ho : o.Allowed) (D : Board) (F : ℝ→ℝ) (b : ℝ) (k : ℕ) (f : Parts→ℝ) :
    (o.row D).eval (quarticRowGeneric o.a o.c F b k f)=o.momentGeneric D F b k 4 f := by
  rw [quarticRowGeneric,Row.add,Row.add,Row.add,
    Mode.count_markedGeneric ho,Mode.count_markedGeneric ho,Mode.count_markedGeneric ho,Mode.count_markedGeneric ho,
    ← Mode.count_add,← Mode.count_add,← Mode.count_add,Mode.momentGeneric]
  apply Mode.count_congr
  intro Y Z hY _ hL
  rw [← add_mul,← add_mul,← add_mul,ranked_quartic hY hL k f]

def pairWeight (l : Parts) := (l.getD 0 0)*(l.getD 1 0)
def quarticDensity (d : Parts→ℝ) (t : Parts) :=
  firstVal t^3*d t+2*firstVal t^2*branch 0 d t
    -branch 0 (fun l=>pairWeight l*d l) t+
    2*firstVal t*branch 0 (branch 0 d) t+branch 0 (branch 0 (branch 0 d)) t

theorem pair_cont : Continuous pairWeight :=
  (parts_coord 0).mul (parts_coord 1)
theorem quarticPair_cont {f : Parts→ℝ} (hf : Continuous f) : Continuous (quarticPair f) := by
  unfold quarticPair
  exact ((continuous_const.mul ((firstVal_cont.comp fuse_cont).pow 2)).sub pair_cont).mul
    (hf.comp (anchor_cont.comp fuse_cont))

theorem dual_quartic_pair {n : ℕ} {d f : Parts→ℝ} (hd : STest (n+2) d) (hf : Continuous f) :
    dual (n+1) d (quarticPair f)=
      dual n (fun t=>2*firstVal t^2*branch 0 d t) f-
      dual n (branch 0 (fun l=>pairWeight l*d l)) f := by
  have he := dual_two ((continuous_STest pair_cont _).mul hd) (continuous_const (y:=(1:ℝ))) hf
  simp only [one_mul] at he
  rw [← dual_two hd (continuous_const.mul (firstVal_cont.pow 2)) hf,←he]
  simp only [dual,quarticPair,Lift,one_mul,pairWeight,sub_mul,mul_sub]
  rw [← integral_sub]
  · apply integral_congr_ae
    filter_upwards with t
    ring
  · exact (hd.mul (continuous_STest
      ((continuous_const.mul ((firstVal_cont.comp fuse_cont).pow 2)).mul
        (hf.comp (anchor_cont.comp fuse_cont))) _)).integrable le_rfl
  · exact (((continuous_STest pair_cont _).mul hd).mul
      (continuous_STest (hf.comp (anchor_cont.comp fuse_cont)) _)).integrable le_rfl

theorem fuse_thrice {n : ℕ} {d f : Parts→ℝ} (hd : STest (n+4) d) (hf : Continuous f) :
    (∫ t,d t*f (fuse (fuse (fuse t))) ∂simplex (n+3) 1)=
      ∫ t,branch 0 (branch 0 (branch 0 d)) t*f t ∂simplex n 1 :=
  (fuse_branch (n:=n+2) hd (hf.comp (fuse_cont.comp fuse_cont))).trans
    (fuse_twice (hd.branch_test (by omega)) hf)

theorem dual_quartic_three {n : ℕ} {d f : Parts→ℝ} (hd : STest (n+3) d) (hf : Continuous f) :
    dual (n+2) d (Lift (fuse∘fuse) (fun t=>2*firstVal t) f)=
      dual n (fun t=>2*firstVal t*branch 0 (branch 0 d) t) f := by
  unfold dual Lift
  simp only [Function.comp_apply]
  refine (fuse_twice hd ((continuous_const.mul firstVal_cont).mul (hf.comp anchor_cont))).trans ?_
  apply integral_congr_ae
  filter_upwards [anchor_simplex n] with t ht
  simp only [Function.comp_apply,ht]
  ring

theorem dual_quartic_four {n : ℕ} {d f : Parts→ℝ} (hd : STest (n+4) d) (hf : Continuous f) :
    dual (n+3) d (Lift (fuse∘fuse∘fuse) (fun _=>1) f)=
      dual n (branch 0 (branch 0 (branch 0 d))) f := by
  simp only [dual,Lift,Function.comp_apply,one_mul]
  exact (fuse_thrice hd (hf.comp anchor_cont)).trans (anchor_int _ _ _)

theorem quartic_limit_guard {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
    {a c : Pair→Parts} {F : ℝ→ℝ} {b δ C : ℝ} {d f : Parts→ℝ}
    (h : Family u (samplesGeneric R a c F b δ) C d) (hs : unitRows u R a)
    (hδ : 0<δ) (n : ℕ) (hn : 50*δ*Four.rankFactor (n+3)≤1) (hf : Continuous f) :
    Tendsto (fun i=>(R i).eval (quarticRowGeneric a c F b n f)) u
      (𝓝 (dual n (quarticDensity d) f)) := by
  have hg (k : ℕ) (hk : k≤n+3) : 50*δ*Four.rankFactor k≤1 := by
    unfold Four.rankFactor at hn ⊢
    have hk' : (k:ℝ)≤(n+3:ℕ) := by exact_mod_cast hk
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hk' 1) (by positivity)).trans hn
  have hc1 : Continuous (Lift id (fun t=>firstVal t^3) f) :=
    (firstVal_cont.pow 3).mul (hf.comp anchor_cont)
  have hc3 : Continuous (Lift (fuse∘fuse) (fun t=>2*firstVal t) f) :=
    ((continuous_const.mul firstVal_cont).comp (fuse_cont.comp fuse_cont)).mul
      (hf.comp (anchor_cont.comp (fuse_cont.comp fuse_cont)))
  have hc4 : Continuous (Lift (fuse∘fuse∘fuse) (fun _=>1) f) :=
    continuous_const.mul (hf.comp (anchor_cont.comp (fuse_cont.comp (fuse_cont.comp fuse_cont))))
  have h1 := exact_rank h hs hδ (hg n (by omega)) hc1
  have h2 := exact_rank h hs hδ (hg (n+1) (by omega)) (quarticPair_cont hf)
  have h3 := exact_rank h hs hδ (hg (n+2) (by omega)) hc3
  have h4 := exact_rank h hs hδ hn hc4
  rw [dual_id] at h1
  rw [dual_quartic_pair (h.tests _) hf] at h2
  rw [dual_quartic_three (h.tests _) hf] at h3
  rw [dual_quartic_four (h.tests _) hf] at h4
  have hv : STest (n+1) firstVal := STest.coord _ _
  have hb := (h.tests _).branch_test (Nat.succ_pos n)
  have hbb := ((h.tests _).branch_test (Nat.succ_pos (n+1))).branch_test (Nat.succ_pos n)
  have hbbb := (((h.tests _).branch_test (Nat.succ_pos (n+2))).branch_test (Nat.succ_pos (n+1))).branch_test (Nat.succ_pos n)
  have hw := ((continuous_STest pair_cont (n+2)).mul (h.tests _)).branch_test (Nat.succ_pos n)
  have hA := (hv.pow 3).mul (h.tests _)
  have hB := ((STest.const _ 2).mul (hv.pow 2)).mul hb
  have hC := ((STest.const _ 2).mul hv).mul hbb
  unfold quarticDensity
  rw [dual_add (((hA.add hB).sub hw).add hC) hbbb hf,
    dual_add ((hA.add hB).sub hw) hC hf,dual_sub (hA.add hB) hw hf,dual_add hA hB hf]
  simp only [quarticRowGeneric,Row.add]
  convert (((h1.add h2).add h3).add h4) using 1
  ring

#print axioms quartic_limit_guard
#print axioms count_quarticGeneric
#print axioms dual_quartic_pair
#print axioms dual_quartic_four
end EHReflect.Arithmetic.Lower91

/- source K91QuarticLarge -/
noncomputable section
namespace EHReflect.Arithmetic.Lower91
open Short Finset Limit Moments Filter Topology MeasureTheory

structure HeadMap4 (m : ℕ) (s : Parts→Parts) : Prop where
  cont : Continuous s
  support : ∀ t, t.length=m+1 → 1≤(s t).length ∧ (s t).sum=t.sum ∧ firstVal (s t)≤4*greatest t

theorem HeadMap.toFour {m : ℕ} {s : Parts→Parts} (h : HeadMap m s) : HeadMap4 m s :=
  ⟨h.cont,fun t ht=>by
    obtain ⟨h1,h2,h3⟩ := h.support t ht
    exact ⟨h1,h2,by linarith [greatest_nn t]⟩⟩

theorem head_four91 (n : ℕ) : HeadMap4 (n+3) (fuse∘fuse∘fuse) := by
  refine ⟨fuse_cont.comp (fuse_cont.comp fuse_cont),fun t ht=>?_⟩
  rcases t with _|⟨w,_|⟨x,_|⟨y,_|⟨z,t⟩⟩⟩⟩ <;> try simp at ht
  have h := (greatest_le (greatest_nn (w::x::y::z::t))).mp le_rfl
  refine ⟨by simp,by simp [add_assoc],?_⟩
  simp only [Function.comp_apply,fuse_cons,firstVal,List.getD_cons_zero]
  linarith [h w (by simp),h x (by simp),h y (by simp),h z (by simp)]

theorem cap_head_value91 {m : ℕ} {s : Parts→Parts} (hmap : HeadMap4 m s) {δ : ℝ}
    (hd : 0<δ) {f : Parts→ℝ} (hf : ∀ t,firstVal t≤26*δ → f t=0)
    {t : Parts} (ht : t.length=m+1) (hs : |t.sum-1|≤δ) :
    cap δ t=1 ∨ f (anchor (s t))=0 := by
  by_cases hm : (42/10)*δ≤greatest t
  · exact Or.inl (cap_eq hd hm)
  · right
    obtain ⟨hl,he,hmax⟩ := hmap.support t ht
    have h0 := anchor_le hl (by rw [he];exact hs : |(s t).sum-1|≤δ) hmax
    apply hf
    linarith

theorem quartic_marked_limit91 {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
    {a c : Pair→Parts} {F : ℝ→ℝ} {b δ C : ℝ} {d f : Parts→ℝ}
    (h : Family u (samplesGeneric R a c F b δ) C d) (hs : unitRows u R a)
    (hδ : 0<δ) {m : ℕ} {s : Parts→Parts} (hmap : HeadMap4 m s)
    {g : Parts→ℝ} (hg : Continuous g) (hf : Continuous f)
    (hf26 : ∀ t,firstVal t≤26*δ → f t=0) :
    Tendsto (fun i=>(R i).eval (markedGeneric a c F b m (fun t=>g t*f (anchor (s t))))) u
      (𝓝 (dual m d (fun t=>g t*f (anchor (s t))))) := by
  have ht : Continuous (fun t=>g t*f (anchor (s t))) := hg.mul (hf.comp (anchor_cont.comp hmap.cont))
  apply (h.realizes m _ ht).congr'
  filter_upwards [hs δ hδ] with i hi
  unfold samplesGeneric
  rw [column_evalGeneric]
  apply sum_congr rfl
  intro j hj
  by_cases hw : (R i).w j=0
  · rw [hw,zero_mul,zero_mul]
  unfold markedGeneric selectRank
  split
  · next hl =>
    obtain hc|hc := cap_head_value91 hmap hδ hf26 hl (hi j hj hw)
    · simp [hc]
    · simp [hc]
  · rfl

theorem quartic_limit_large91 {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
    {a c : Pair→Parts} {F : ℝ→ℝ} {b δ C : ℝ} {d f : Parts→ℝ}
    (h : Family u (samplesGeneric R a c F b δ) C d) (hs : unitRows u R a)
    (hδ : 0<δ) (n : ℕ) (hf : Continuous f) (hf26 : ∀ t,firstVal t≤26*δ → f t=0) :
    Tendsto (fun i=>(R i).eval (quarticRowGeneric a c F b n f)) u
      (𝓝 (dual n (quarticDensity d) f)) := by
  have h1 := quartic_marked_limit91 h hs hδ (HeadMap.toFour (head_one n))
    (firstVal_cont.pow 3) hf hf26
  change Tendsto (fun i=>(R i).eval (markedGeneric a c F b n (Lift id (fun t=>firstVal t^3) f))) u (𝓝 (dual n d (Lift id (fun t=>firstVal t^3) f))) at h1
  have h2 := quartic_marked_limit91 h hs hδ (HeadMap.toFour (head_two n))
    (g:=fun t=>2*firstVal (fuse t)^2-pairWeight t)
    ((continuous_const.mul ((firstVal_cont.comp fuse_cont).pow 2)).sub pair_cont) hf hf26
  change Tendsto (fun i=>(R i).eval (markedGeneric a c F b (n+1) (quarticPair f))) u (𝓝 (dual (n+1) d (quarticPair f))) at h2
  have h3 := quartic_marked_limit91 h hs hδ (HeadMap.toFour (head_three n))
    (g:=fun t=>2*firstVal (fuse (fuse t)))
    ((continuous_const.mul firstVal_cont).comp (fuse_cont.comp fuse_cont)) hf hf26
  change Tendsto (fun i=>(R i).eval (markedGeneric a c F b (n+2) (Lift (fuse∘fuse) (fun t=>2*firstVal t) f))) u (𝓝 (dual (n+2) d (Lift (fuse∘fuse) (fun t=>2*firstVal t) f))) at h3
  have h4 := quartic_marked_limit91 h hs hδ (head_four91 n) (g:=fun _=>1) continuous_const hf hf26
  change Tendsto (fun i=>(R i).eval (markedGeneric a c F b (n+3) (Lift (fuse∘fuse∘fuse) (fun _=>1) f))) u (𝓝 (dual (n+3) d (Lift (fuse∘fuse∘fuse) (fun _=>1) f))) at h4
  rw [dual_id] at h1
  rw [dual_quartic_pair (h.tests _) hf] at h2
  rw [dual_quartic_three (h.tests _) hf] at h3
  rw [dual_quartic_four (h.tests _) hf] at h4
  have hv : STest (n+1) firstVal := STest.coord _ _
  have hb := (h.tests _).branch_test (Nat.succ_pos n)
  have hbb := ((h.tests _).branch_test (Nat.succ_pos (n+1))).branch_test (Nat.succ_pos n)
  have hbbb := (((h.tests _).branch_test (Nat.succ_pos (n+2))).branch_test (Nat.succ_pos (n+1))).branch_test (Nat.succ_pos n)
  have hw := ((continuous_STest pair_cont (n+2)).mul (h.tests _)).branch_test (Nat.succ_pos n)
  have hA := (hv.pow 3).mul (h.tests _)
  have hB := ((STest.const _ 2).mul (hv.pow 2)).mul hb
  have hC := ((STest.const _ 2).mul hv).mul hbb
  unfold quarticDensity
  rw [dual_add (((hA.add hB).sub hw).add hC) hbbb hf,
    dual_add ((hA.add hB).sub hw) hC hf,dual_sub (hA.add hB) hw hf,dual_add hA hB hf]
  simp only [quarticRowGeneric,Row.add]
  convert (((h1.add h2).add h3).add h4) using 1
  ring

#print axioms quartic_limit_large91
end EHReflect.Arithmetic.Lower91

/- source K91PureQuarticAlgebra -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set
set_option maxHeartbeats 500000

def pairWeight91 (l : Parts) := l.getD 0 0*l.getD 1 0

def quarticRaw91 (M : ℝ) (a : Parts→ℝ) (t : Parts) :=
  firstVal t^3*a t+2*firstVal t^2*branch 0 a t-
    branch 0 (fun l=>pairWeight91 l*a l) t+
    2*firstVal t*branch 0 (branch 0 a) t+
    branch 0 (branch 0 (branch 0 a)) t-4*firstVal t^3*M

theorem symmetric_slice_sq91 {a : Parts→ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    {y : ℝ} {l : Parts} (hy : y∈Icc (0:ℝ) 1) (hl : inBox l) :
    (∫ u in (0:ℝ)..y, u^2*a (u::(y-u)::l))=
      y^2/2*branch 0 a (y::l)-branch 0 (fun t=>pairWeight91 t*a t) (y::l) := by
  have h₁ := (((ha (l.length+2)).mark_test 0).mark_test 0).fork_int
    (Nat.zero_le l.length) (t:=y::l) rfl (hl.cons hy)
  have h₂ := (((ha (l.length+2)).mark_test 0).mark_test 1).fork_int
    (Nat.zero_le l.length) (t:=y::l) rfl (hl.cons hy)
  simp only [mark,List.getD_cons_zero,List.getD_cons_succ,fork_zero] at h₁ h₂
  have h : (∫ u in (0:ℝ)..y, u^2*a (u::(y-u)::l))+
      (∫ u in (0:ℝ)..y,u*(y-u)*a (u::(y-u)::l))=
      y*(∫ u in (0:ℝ)..y,u*a (u::(y-u)::l)) := by
    have h₁' : IntervalIntegrable (fun u : ℝ=>u^2*a (u::(y-u)::l)) volume 0 y := by
      convert h₁ using 1
      funext u
      ring
    have h₂' : IntervalIntegrable (fun u : ℝ=>u*(y-u)*a (u::(y-u)::l)) volume 0 y := by
      convert h₂ using 1
      funext u
      ring
    rw [←intervalIntegral.integral_add h₁' h₂',←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    ring
  rw [symmetric_slice ha hs hy hl] at h
  simp only [branch_zero,pairWeight91,List.getD_cons_zero,List.getD_cons_succ]
  rw [branch_zero] at h
  linarith

theorem symmetric_double_slice91 {a : Parts→ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    {y : ℝ} {l : Parts} (hy : y∈Icc (0:ℝ) 1) (hl : inBox l) :
    (∫ u in (0:ℝ)..y,u*branch 0 a (u::(y-u)::l))=
      (2:ℝ)/3*y*branch 0 (branch 0 a) (y::l) := by
  let F := fun x v : ℝ=>a (v::(y-x-v)::x::l)
  let H := fun x : ℝ=>∫ v in (0:ℝ)..y-x,F x v
  have hm : Measurable (Function.uncurry F) := by
    apply (ha (l.length+3)).meas.comp
    exact mcons measurable_snd (mcons ((measurable_const.sub measurable_fst).sub measurable_snd)
      (mcons measurable_fst measurable_const))
  obtain ⟨B,hB,hBd⟩ := (ha (l.length+3)).bd
  have hcoord (x : ℝ) (hx : x∈Icc (0:ℝ) y) (v : ℝ) (hv : v∈Icc (0:ℝ) (y-x)) :
      |F x v|≤B := by
    apply hBd
    · simp
    · apply inBox.cons (inBox.cons (inBox.cons hl ⟨hx.1,hx.2.trans hy.2⟩)
        ⟨sub_nonneg.mpr hv.2,by linarith [hx.1,hv.1,hy.2]⟩)
        ⟨hv.1,by linarith [hv.2,hx.1,hy.2]⟩
  have hu := tri_inside hy.1 hm hcoord
  have hx := tri_inside (g:=fun x v=>x*F x v) hy.1 (measurable_fst.mul hm) (C:=B)
    (fun x hx v hv=>by
      rw [abs_mul,abs_of_nonneg hx.1]
      exact ((mul_le_mul_of_nonneg_left (hcoord x hx v hv) hx.1).trans
        (mul_le_of_le_one_left hB (hx.2.trans hy.2))))
  have hv := tri_inside (g:=fun x v=>v*F x v) hy.1 (measurable_snd.mul hm) (C:=B)
    (fun x hx v hv=>by
      rw [abs_mul,abs_of_nonneg hv.1]
      exact ((mul_le_mul_of_nonneg_left (hcoord x hx v hv) hv.1).trans
        (mul_le_of_le_one_left hB (by linarith [hv.2,hx.1,hy.2]))))
  have hz := tri_inside (g:=fun x v=>(y-x-v)*F x v) hy.1 (((measurable_const.sub measurable_fst).sub measurable_snd).mul hm) (C:=B)
    (fun x hx v hv=>by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hv.2)]
      exact ((mul_le_mul_of_nonneg_left (hcoord x hx v hv) (sub_nonneg.mpr hv.2)).trans
        (mul_le_of_le_one_left hB (by linarith [hx.1,hv.1,hy.2]))))
  have hXV : (∫ x in (0:ℝ)..y,∫ v in (0:ℝ)..y-x,x*F x v)=
      ∫ x in (0:ℝ)..y,∫ v in (0:ℝ)..y-x,v*F x v := by
    rw [hx.2.2]
    apply intervalIntegral.integral_congr
    intro x _
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only [F]
    rw [show y-v-x=y-x-v by ring]
    congr 1
    exact hs _ _ ((List.Perm.swap (y-x-v) x (v::l)).trans
      (((List.Perm.swap v x l).cons (y-x-v)).trans (List.Perm.swap v (y-x-v) (x::l))))
  have hVZ : (∫ x in (0:ℝ)..y,∫ v in (0:ℝ)..y-x,v*F x v)=
      ∫ x in (0:ℝ)..y,∫ v in (0:ℝ)..y-x,(y-x-v)*F x v := by
    apply intervalIntegral.integral_congr
    intro x _
    change (∫ v in (0:ℝ)..y-x,v*F x v)=∫ v in (0:ℝ)..y-x,(y-x-v)*F x v
    rw [←reflect_int (g:=fun v=>(y-x-v)*F x v)]
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only [F]
    rw [sub_sub_cancel]
    congr 1
    exact hs _ _ (List.Perm.swap (y-x-v) v (x::l))
  have hSum : (∫ x in (0:ℝ)..y,∫ v in (0:ℝ)..y-x,x*F x v)+
      (∫ x in (0:ℝ)..y,∫ v in (0:ℝ)..y-x,v*F x v)+
      (∫ x in (0:ℝ)..y,∫ v in (0:ℝ)..y-x,(y-x-v)*F x v)=
      y*(∫ x in (0:ℝ)..y,H x) := by
    rw [←intervalIntegral.integral_add hx.1 hv.1,←intervalIntegral.integral_add (hx.1.add hv.1) hz.1,
      ←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hxmem
    rw [uIcc_of_le hy.1] at hxmem
    have hF : IntervalIntegrable (F x) volume 0 (y-x) := by
      apply interval_bd (C:=B) (hm.comp (measurable_const.prodMk measurable_id)) (hcoord x hxmem)
        (sub_nonneg.mpr hxmem.2)
    have hV : IntervalIntegrable (fun v=>v*F x v) volume 0 (y-x) := hF.continuousOn_mul continuous_id.continuousOn
    have hZ : IntervalIntegrable (fun v=>(y-x-v)*F x v) volume 0 (y-x) :=
      hF.continuousOn_mul (continuous_const.sub continuous_id).continuousOn
    change (∫ v in (0:ℝ)..y-x,x*F x v)+(∫ v in (0:ℝ)..y-x,v*F x v)+
      (∫ v in (0:ℝ)..y-x,(y-x-v)*F x v)=y*H x
    rw [←intervalIntegral.integral_add (hF.const_mul x) hV,
      ←intervalIntegral.integral_add ((hF.const_mul x).add hV) hZ]
    unfold H
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v _
    ring
  have hX : (∫ x in (0:ℝ)..y, x*H x) =
      ∫ x in (0:ℝ)..y,∫ v in (0:ℝ)..y-x,x*F x v := by
    apply intervalIntegral.integral_congr
    intro x _
    change x*(∫ v in (0:ℝ)..y-x,F x v)=∫ v in (0:ℝ)..y-x,x*F x v
    rw [intervalIntegral.integral_const_mul]
  have hW : (∫ u in (0:ℝ)..y,u*branch 0 a (u::(y-u)::l))=
      ∫ x in (0:ℝ)..y,(y-x)*H x := by
    rw [←reflect_int (g:=fun u=>u*branch 0 a (u::(y-u)::l))]
    apply intervalIntegral.integral_congr
    intro x _
    simp [branch_zero,H,F,sub_sub_cancel]
  have hD : branch 0 (branch 0 a) (y::l)=∫ x in (0:ℝ)..y,H x := by
    rw [branch_zero,←reflect_int (g:=fun u=>branch 0 a (u::(y-u)::l))]
    apply intervalIntegral.integral_congr
    intro x _
    simp [branch_zero,H,F,sub_sub_cancel]
  rw [←hVZ,←hXV] at hSum
  rw [←hX] at hSum
  have hH : IntervalIntegrable H volume 0 y := hu.1
  have hXH : IntervalIntegrable (fun x=>x*H x) volume 0 y :=
      hH.continuousOn_mul continuous_id.continuousOn
  rw [hW,hD]
  rw [show (fun x=>(y-x)*H x)=(fun x=>y*H x-x*H x) by funext x;ring,
    intervalIntegral.integral_sub (hH.const_mul y) hXH,intervalIntegral.integral_const_mul]
  linarith

theorem cubic_branch91 {a : Parts→ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    (M : ℝ) {y : ℝ} {l : Parts} (hy : y∈Icc (0:ℝ) 1) (hl : inBox l) :
    branch 0 (cubic M a) (y::l)+y*cubic M a (y::l)=quarticRaw91 M a (y::l) := by
  have hA := (((ha (l.length+2)).mark_test 0).mark_test 0).fork_int
    (Nat.zero_le l.length) (t:=y::l) rfl (hl.cons hy)
  have hB := (((ha (l.length+3)).branch_test (show 0 < l.length+2 by omega)).mark_test 0).fork_int
    (Nat.zero_le l.length) (t:=y::l) rfl (hl.cons hy)
  have hC := (((ha (l.length+4)).branch_test (show 0 < l.length+3 by omega)).branch_test
    (show 0 < l.length+2 by omega)).fork_int (Nat.zero_le l.length) (t:=y::l) rfl (hl.cons hy)
  simp only [mark,List.getD_cons_zero,fork_zero] at hA hB hC
  have hA' : IntervalIntegrable (fun u:ℝ=>u^2*a (u::(y-u)::l)) volume 0 y := by
    convert hA using 1
    funext u
    ring
  have hB' := hB.const_mul (3/2:ℝ)
  have hM : IntervalIntegrable (fun u:ℝ=>3*u^2*M) volume 0 y := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [branch_zero]
  simp only [cubic,firstVal,List.getD_cons_zero]
  have he : (fun u:ℝ=>u^2*a (u::(y-u)::l)+3/2*u*branch 0 a (u::(y-u)::l)+
      branch 0 (branch 0 a) (u::(y-u)::l)-3*u^2*M)=
      (fun u=>u^2*a (u::(y-u)::l)+(3/2:ℝ)*(u*branch 0 a (u::(y-u)::l))+
      branch 0 (branch 0 a) (u::(y-u)::l)-3*u^2*M) := by funext u;ring
  rw [he,intervalIntegral.integral_sub ((hA'.add hB').add hC) hM,
    intervalIntegral.integral_add (hA'.add hB') hC,intervalIntegral.integral_add hA' hB',
    intervalIntegral.integral_const_mul,symmetric_slice_sq91 ha hs hy hl,
    symmetric_double_slice91 ha hs hy hl]
  have hC' : (∫ u in (0:ℝ)..y,branch 0 (branch 0 a) (u::(y-u)::l))=
      branch 0 (branch 0 (branch 0 a)) (y::l) := (branch_zero _ _ _).symm
  have hM' : (∫ u in (0:ℝ)..y,3*u^2*M)=y^3*M := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_pow]
    ring
  rw [hC',hM']
  simp only [quarticRaw91,firstVal,List.getD_cons_zero]
  ring

theorem error_thrice91 {a : Parts→ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    (M : ℝ) {y : ℝ} {l : Parts} (hy : y∈Icc (0:ℝ) 1) (hl : inBox l) :
    error (error (error (signed M a))) (y::l)= -(-1:ℝ)^(y::l).length*quarticRaw91 M a (y::l) := by
  have he : branch 0 (error (error (signed M a))) (y::l)=
      -(-1:ℝ)^(y::l).length*branch 0 (cubic M a) (y::l) := by
    rw [branch_zero,branch_zero,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hy.1] at hu
    have h₁ : u∈Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans hy.2⟩
    have h₂ : y-u∈Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hu.2,(sub_le_self _ hu.1).trans hy.2⟩
    dsimp only
    rw [error_twice ha hs M h₁ (hl.cons h₂)]
    simp only [List.length_cons,pow_succ]
    ring
  change branch 0 (error (error (signed M a))) (y::l) -
    mark 0 (error (error (signed M a))) (y::l)=_
  rw [he,mark,List.getD_cons_zero,error_twice ha hs M hy hl,←cubic_branch91 ha hs M hy hl]
  ring

#print axioms symmetric_slice_sq91
#print axioms symmetric_double_slice91
#print axioms error_thrice91
end EHReflect.Moments

/- source K91PureSmall -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Set Filter
set_option maxHeartbeats 250000

theorem error_power_bound91 {f : Parts→ℝ} (hf : AllTests f) {C : ℝ} (hC : 0≤C) (j : ℕ)
    (h : Almost (fun t=>|f t|≤C*firstVal t^j)) :
    Almost (fun t=>|error f t|≤(C/(j+1)+C)*firstVal t^(j+1)) := by
  intro n
  filter_upwards [h n,simplex_box n (s:=1) le_rfl,
    ae_fork (Nat.zero_le n) zero_le_one le_rfl (h (n+1))] with t ht hb ha
  cases t with
  | nil => simp at hb
  | cons y l =>
    have hy := hb.2.coord 0
    have hy0 : 0≤y := hy.1
    have hI := (hf (n+2)).fork_int (Nat.zero_le n) hb.1 hb.2
    simp only [List.getD_cons_zero] at hI ha
    have ha' : ∀ᵐ x ∂volume.restrict (Ioc 0 y), |f (fork 0 x (y::l))|≤C*x^j := by
      filter_upwards [ha] with x hx
      simpa [firstVal,fork_zero] using hx
    have hb' : |branch 0 f (y::l)|≤C/(j+1)*y^(j+1) := by
      rw [branch,List.getD_cons_zero,intervalIntegral.integral_of_le hy0]
      have hI' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hy0).mp hI
      have hJ : IntervalIntegrable (fun x:ℝ=>C*x^j) volume 0 y := Continuous.intervalIntegrable (by fun_prop) _ _
      rw [←Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm (fun x:ℝ=>f (fork 0 x (y::l)))).trans ?_
      simp only [Real.norm_eq_abs]
      have hh := integral_mono_ae hI'.abs ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy0).mp hJ) ha'
      refine hh.trans_eq ?_
      rw [←intervalIntegral.integral_of_le hy0,intervalIntegral.integral_const_mul,integral_pow]
      simp only [zero_pow (show j+1≠0 by omega),sub_zero]
      push_cast
      ring
    have hm : |mark 0 f (y::l)|≤C*y^(j+1) := by
      rw [mark,List.getD_cons_zero,abs_mul,abs_of_nonneg hy0]
      have h' := mul_le_mul_of_nonneg_left ht hy0
      simpa [firstVal,pow_succ,mul_comm,mul_left_comm,mul_assoc] using h'
    change |branch 0 f (y::l)-mark 0 f (y::l)|≤_
    exact ((abs_sub _ _).trans (add_le_add hb' hm)).trans_eq (by simp only [firstVal,List.getD_cons_zero];ring)

theorem error_third_small91 {f : Parts→ℝ} (hf : AllTests f) {M : ℝ} (hM : 0≤M)
    (h : Almost (fun t=>|f t|≤M)) :
    Almost (fun t=>|error (error (error f)) t|≤4*M*firstVal t^3) := by
  have h0 : Almost (fun t=>|f t|≤M*firstVal t^0) := by simpa using h
  have h1 := error_power_bound91 hf hM 0 h0
  have h1' : Almost (fun t=>|error f t|≤2*M*firstVal t^1) := by
    intro n
    filter_upwards [h1 n] with t ht
    norm_num at ht ⊢
    linarith [show M*firstVal t + M*firstVal t=2*M*firstVal t by ring]
  have h2 := error_power_bound91 hf.error_all (show 0≤2*M by positivity) 1 h1'
  have h2' : Almost (fun t=>|error (error f) t|≤3*M*firstVal t^2) := by
    intro n
    filter_upwards [h2 n] with t ht
    norm_num at ht ⊢
    linarith [show (2*M/2+2*M)*firstVal t^2=3*M*firstVal t^2 by ring]
  have h3 := error_power_bound91 hf.error_all.error_all (show 0≤3*M by positivity) 2 h2'
  intro n
  filter_upwards [h3 n] with t ht
  norm_num at ht ⊢
  linarith [show (3*M/3+3*M)*firstVal t^3=4*M*firstVal t^3 by ring]

#print axioms error_third_small91
end EHReflect.Moments

/- source K91PureQuarticFamily -/
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Finset Limit Moments MeasureTheory Filter Topology
open Lower91
set_option maxHeartbeats 500000

theorem quarticRaw_test91 (hd : AllTests a) (M : ℝ) (n : ℕ) :
    STest (n+1) (quarticRaw91 M a) := by
  have hv := STest.coord (n+1) 0
  have hb := (hd _).branch_test (Nat.succ_pos n)
  have hbb := ((hd _).branch_test (Nat.succ_pos (n+1))).branch_test (Nat.succ_pos n)
  have hbbb := (((hd _).branch_test (Nat.succ_pos (n+2))).branch_test
    (Nat.succ_pos (n+1))).branch_test (Nat.succ_pos n)
  have hp : STest (n+2) pairWeight91 := (STest.coord _ 0).mul (STest.coord _ 1)
  have hw := (hp.mul (hd _)).branch_test (Nat.succ_pos n)
  exact (((((hv.pow 3).mul (hd _)).add (((STest.const _ 2).mul (hv.pow 2)).mul hb)).sub hw).add
    (((STest.const _ 2).mul hv).mul hbb)).add hbbb |>.sub
    (((STest.const _ 4).mul (hv.pow 3)).mul (STest.const _ M))

theorem quartic_limit_raw91 {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
    {a c : Pair→Parts} {F : ℝ→ℝ} {b δ C M : ℝ} {d g : Parts→ℝ}
    (h : Family u (samplesGeneric R a c F b δ) C d) (n : ℕ) (hg : Continuous g)
    (hl : Tendsto (fun i=>(R i).eval (quarticRowGeneric a c F b n g)) u
      (𝓝 (dual n (quarticDensity d) g))) :
    Tendsto (fun i=>(R i).eval (quarticRowGeneric a c F b n g)-dual n (mainPower 4 M) g) u
      (𝓝 (dual n (quarticRaw91 M d) g)) := by
  have hv := STest.coord (n+1) 0
  have hb := (h.tests _).branch_test (Nat.succ_pos n)
  have hbb := ((h.tests _).branch_test (Nat.succ_pos (n+1))).branch_test (Nat.succ_pos n)
  have hbbb := (((h.tests _).branch_test (Nat.succ_pos (n+2))).branch_test
    (Nat.succ_pos (n+1))).branch_test (Nat.succ_pos n)
  have hp : STest (n+2) pairWeight91 := (STest.coord _ 0).mul (STest.coord _ 1)
  have hw := (hp.mul (h.tests _)).branch_test (Nat.succ_pos n)
  have hs : STest (n+1) (quarticDensity d) := (((((hv.pow 3).mul (h.tests _)).add
    (((STest.const _ 2).mul (hv.pow 2)).mul hb)).sub hw).add
    (((STest.const _ 2).mul hv).mul hbb)).add hbbb
  have hm : STest (n+1) (mainPower 4 M) := by
    simpa [mainPower,powerSlope] using (((STest.const (n+1) 4).mul (hv.pow 3)).mul (STest.const _ M))
  have he : quarticRaw91 M d=fun t=>quarticDensity d t-mainPower 4 M t := by
    funext t
    simp [quarticRaw91,quarticDensity,pairWeight91,pairWeight,mainPower,powerSlope]
  rw [he,dual_sub hs hm hg]
  exact hl.sub_const _

variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
variable (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i))
include he hS hX

theorem fine_quartic_bound91 (s : Bool) {a : Parts→ℝ}
    (hready : Ready u S (.direct s) fine f (27/2) (3*f) (26*f) a) (n : ℕ)
    {H : ℝ} (hH : (92/10)*f≤H)
    (hcap : 50*f*Four.rankFactor (n+3)≤1 ∨ 26*f≤H) :
    ∀ᵐ t ∂simplex n 1,H<firstVal t→|quarticRaw91 (M u S fine f) a t|≤1510*(3*f)^3/f := by
  have F : Family u (samplesGeneric (fun i=>(Mode.direct s).row (board (S i))) first last fine f f) ((27/2)/f) a := by
    simpa [Mode.loss,Mode.a,Mode.c] using hready.1
  have hf : 0<f := by norm_num [f,Resolution.K91.f]
  have hf' : f≤1/4 := by norm_num [f,Resolution.K91.f]
  have eh := eh_at_frozen (δ:=f) he le_rfl
  have hB : Basic u (fun i=>(board (S i)).front s) first last :=
    Board.front_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) s
  apply abs_local (quarticRaw_test91 F.tests (M u S fine f) n) firstVal_cont H
  intro g hg hn hz
  have hrow : Tendsto (fun i=>((Mode.direct s).row (board (S i))).eval
      (quarticRowGeneric (Mode.direct s).a (Mode.direct s).c fine f n g)) u
      (𝓝 (dual n (quarticDensity a) g)) := by
    rcases hcap with hc|hc
    · exact quartic_limit_guard F hB.unit hf n hc hg
    · exact quartic_limit_large91 F hB.unit hf n hg (fun t ht=>hz t (ht.trans hc))
  apply tendsto_upper (quartic_limit_raw91 F n hg hrow).abs
  intro ε heps
  have hm := Quartic91.margin eh hf hf' s n hg hn (fun t ht=>hz t (ht.trans hH)) hS hX heps
  filter_upwards [hm] with i hi
  change |((Mode.direct s).row (board (S i))).eval
    (quarticRowGeneric (Mode.direct s).a (Mode.direct s).c fine f n g)-
    dual n (mainPower 4 (M u S fine f)) g|≤_
  rw [count_quarticGeneric (o:=Mode.direct s) trivial,Mode.moment_trueGeneric]
  simpa [Quartic91.truePay,M,GenericShield224.common,common224,GenericShield224.shieldAt,
    shieldAt224,GenericShield224.shield,shield224,sieveProfile224,rescale] using hi

theorem fine_pure_third_global91 (s : Bool) {a : Parts→ℝ}
    (hready : Ready u S (.direct s) fine f (27/2) (3*f) (26*f) a) :
    Almost (fun t=>|error (error (error (signed (M u S fine f) a))) t|≤949104*f^2) := by
  let C := hready.2.1
  have hf : 0<f := by norm_num [f,Resolution.K91.f]
  have hsmall := error_third_small91 (signed_all C.basic _) (show 0≤(27/2)/f by positivity) C.signed_size
  intro n
  filter_upwards [hsmall n,fine_quartic_bound91 he hS hX s hready n
      (H:=26*f) (by linarith) (Or.inr le_rfl),simplex_box n (s:=1) le_rfl] with t h1 h2 hb
  by_cases hhead : firstVal t≤26*f
  · have ht := pow_le_pow_left₀ (hb.2.coord 0).1 hhead 3
    refine h1.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_)
    field_simp [hf.ne']
    ring
  · cases t with
    | nil => simp at hb
    | cons y l =>
      obtain ⟨hy,hl⟩ := List.forall_mem_cons.mp hb.2
      rw [error_thrice91 C.basic C.symm _ hy hl,abs_mul,abs_neg,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      refine (h2 (lt_of_not_ge hhead)).trans ?_
      calc
        _ = 40770*f^2 := by field_simp [hf.ne'];ring
        _ ≤ _ := by nlinarith [sq_nonneg f]

theorem fine_pure_third_local91 (s : Bool) {a : Parts→ℝ}
    (hready : Ready u S (.direct s) fine f (27/2) (3*f) (26*f) a) (n : ℕ)
    (hn : 50*f*Four.rankFactor (n+3)≤1) :
    ∀ᵐ t ∂simplex n 1, |error (error (error (signed (M u S fine f) a))) t|≤42100*f^2 := by
  let C := hready.2.1
  have hf : 0<f := by norm_num [f,Resolution.K91.f]
  have hsmall := error_third_small91 (signed_all C.basic _) (show 0≤(27/2)/f by positivity) C.signed_size
  filter_upwards [hsmall n,fine_quartic_bound91 he hS hX s hready n
      (H:=(92/10)*f) le_rfl (Or.inl hn),simplex_box n (s:=1) le_rfl] with t h1 h2 hb
  by_cases hhead : firstVal t≤(92/10)*f
  · have ht := pow_le_pow_left₀ (hb.2.coord 0).1 hhead 3
    refine h1.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_)
    calc
      _ = (5256144/125:ℝ)*f^2 := by field_simp [hf.ne'];ring
      _ ≤ _ := by nlinarith [sq_nonneg f]
  · cases t with
    | nil => simp at hb
    | cons y l =>
      obtain ⟨hy,hl⟩ := List.forall_mem_cons.mp hb.2
      rw [error_thrice91 C.basic C.symm _ hy hl,abs_mul,abs_neg,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      refine (h2 (lt_of_not_ge hhead)).trans ?_
      calc
        _ = 40770*f^2 := by field_simp [hf.ne'];ring
        _ ≤ _ := by nlinarith [sq_nonneg f]

#print axioms fine_quartic_bound91
#print axioms fine_pure_third_global91
#print axioms fine_pure_third_local91
end EHReflect.Arithmetic.Frozen91
