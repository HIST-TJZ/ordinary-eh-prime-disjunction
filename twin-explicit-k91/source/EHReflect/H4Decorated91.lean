import EHReflect.H4Color91
noncomputable section
namespace EHReflect.H4Color91
open MeasureTheory Set Filter
set_option maxHeartbeats 500000

/-- Sum over all possible selected coordinate positions, with the selected
    value removed from the rest. This is the ordered marked-point operation,
    giving factorial cancellation without identifying equal numeric values. -/
def pick : (ℝ→Parts→ℝ) → Parts → ℝ
  | _, [] => 0
  | G, x::l => G x l + pick (fun y t=>G y (x::t)) l

def pickMeas (G : ℝ→Parts→ℝ) : Prop := Measurable (Function.uncurry G)

structure PickTest (n : ℕ) (G : ℝ→Parts→ℝ) : Prop where
  meas : pickMeas G
  bd : ∃ C : ℝ, 0≤C ∧ ∀ x∈Icc (0:ℝ) 1, ∀ l : Parts, l.length=n → inBox l → |G x l|≤C

theorem pick_param_meas {α : Type*} [MeasurableSpace α] {G : α→ℝ→Parts→ℝ}
    (hG : Measurable (fun p : α×ℝ×Parts => G p.1 p.2.1 p.2.2))
    {l : α→Parts} (hl : Measurable l) : Measurable (fun x=>pick (G x) (l x)) := by
  apply parts_by_length hl (fun x l=>pick (G x) l)
  intro a ha
  induction a generalizing G with
  | nil=>simp [pick]
  | cons x a ih=>
    rw [List.forall_mem_cons] at ha
    simp only [List.map_cons,pick]
    have chart_m : ∀ a : List (α→ℝ), (∀ g∈a, Measurable g) → Measurable (fun y=>a.map fun g=>g y) := by
      intro a' h'
      induction a' with
      | nil=>exact measurable_const
      | cons z t ih'=>exact mcons ((List.forall_mem_cons.mp h').1) (ih' (List.forall_mem_cons.mp h').2)
    have hm := chart_m a ha.2
    have h1 : Measurable (fun y=>G y (x y) (a.map fun g=>g y)) :=
      hG.comp (measurable_id.prodMk (ha.1.prodMk hm))
    have h2 : Measurable (fun y=>pick (fun z t=>G y z (x y::t)) (a.map fun g=>g y)) :=
      ih (G:=fun y z t=>G y z (x y::t))
        (hG.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          (mcons (ha.1.comp measurable_fst) (measurable_snd.comp measurable_snd))))) ha.2
    exact h1.add h2

theorem pick_meas {G : ℝ→Parts→ℝ} (hG : pickMeas G) : Measurable (pick G) :=
  pick_param_meas (G:=fun _ : Parts=>G) (hG.comp measurable_snd) measurable_id

theorem pick_bound {G : ℝ→Parts→ℝ} {C : ℝ} (hC : 0≤C) (l : Parts) (hl : inBox l)
    (hG : ∀ x∈Icc (0:ℝ) 1, ∀ t : Parts, t.length+1=l.length → inBox t → |G x t|≤C) :
    |pick G l|≤(l.length:ℝ)*C := by
  induction l generalizing G with
  | nil=>simp [pick]
  | cons x l ih=>
    have hL:=List.forall_mem_cons.mp hl
    rw [pick,List.length_cons,Nat.cast_succ]
    have h1 := hG x hL.1 l (by simp) hL.2
    have h2 := ih (G:=fun y t=>G y (x::t)) hL.2 (fun y hy t ht htbox=>
      hG y hy (x::t) (by simp only [List.length_cons] at ht ⊢; omega) (htbox.cons hL.1))
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem pick_test {n : ℕ} {G : ℝ→Parts→ℝ} (hG : PickTest n G) : STest (n+1) (pick G) := by
  obtain ⟨C,hC,hbound⟩:=hG.bd
  refine ⟨pick_meas hG.meas,((n:ℝ)+1)*C,by positivity,?_⟩
  intro l hl hb
  have h := pick_bound hC l hb (fun x hx t ht htbox=>hbound x hx t (by omega) htbox)
  simpa only [hl,Nat.cast_succ] using h

theorem pickShift {n : ℕ} {G : ℝ→Parts→ℝ} (hG : PickTest (n+1) G) {x : ℝ}
    (hx : x∈Icc (0:ℝ) 1) : PickTest n (fun y t=>G y (x::t)) := by
  obtain ⟨C,hC,hbound⟩:=hG.bd
  refine ⟨hG.meas.comp (measurable_fst.prodMk (mcons measurable_const measurable_snd)),C,hC,?_⟩
  intro y hy l hl hb
  exact hbound y hy _ (by simp [hl]) (hb.cons hx)

def headMark (G : ℝ→Parts→ℝ) (l : Parts) : ℝ := G (l.getD 0 0) l.tail

def secondMark (G : ℝ→Parts→ℝ) (l : Parts) : ℝ := G (l.getD 1 0) ((l.getD 0 0)::l.tail.tail)

theorem tail_meas91 : Measurable (List.tail : Parts→Parts) := by
  apply parts_meas
  · simp only [List.length_tail]
    exact length_meas.sub_const 1
  · intro i
    have he : (fun l : Parts=>l.tail.getD i 0)=(fun l=>l.getD (i+1) 0) := by funext l;cases l <;> rfl
    rw [he]
    exact coord_meas _

theorem headMark_test {n : ℕ} {G : ℝ→Parts→ℝ} (hG : PickTest n G) : STest (n+1) (headMark G) := by
  obtain ⟨C,hC,hbound⟩:=hG.bd
  refine ⟨hG.meas.comp ((coord_meas 0).prodMk tail_meas91),C,hC,?_⟩
  intro l hl hb
  apply hbound _ (hb.coord 0) _
  · simp only [List.length_tail,hl,Nat.add_sub_cancel]
  · intro x hx
    exact hb x (List.mem_of_mem_tail hx)

theorem secondMark_test {n : ℕ} {G : ℝ→Parts→ℝ} (hG : PickTest (n+1) G) : STest (n+2) (secondMark G) := by
  obtain ⟨C,hC,hbound⟩:=hG.bd
  refine ⟨hG.meas.comp ((coord_meas 1).prodMk (mcons (coord_meas 0) (tail_meas91.comp tail_meas91))),C,hC,?_⟩
  intro l hl hb
  apply hbound _ (hb.coord 1) _
  · simp only [List.length_cons,List.length_tail,hl];omega
  · exact inBox.cons (fun x hx=>hb x (List.mem_of_mem_tail (List.mem_of_mem_tail hx))) (hb.coord 0)

theorem pick_integral {n : ℕ} {G : ℝ→Parts→ℝ} (hG : PickTest n G) {s : ℝ}
    (hs : 0≤s) (hs' : s≤1) :
    (∫ l,pick G l ∂simplex n s)=((n:ℝ)+1)*(∫ l,headMark G l ∂simplex n s) := by
  induction n generalizing G s with
  | zero=>
    rcases hs.eq_or_lt with hz|hp
    · simp [simplex_void 0 hz.ge]
    · simp [simplex_atom hp,pick,headMark]
  | succ n ih=>
    have h0:=headMark_test hG
    have h1:=secondMark_test hG
    have hex : (∫ l,secondMark G l ∂simplex (n+1) s) =∫ l,headMark G l ∂simplex (n+1) s := by
      apply h1.exchange h0 _ hs hs'
      intro x y l
      simp [secondMark,headMark]
    have hP:=pick_test hG
    rw [hP.split hs hs',h0.split hs hs']
    have eh : (∫ x in (0:ℝ)..s,residual n s (pick G) x)=
        (∫ l,headMark G l ∂simplex (n+1) s)+((n:ℝ)+1)*(∫ l,secondMark G l ∂simplex (n+1) s) := by
      rw [h0.split hs hs',h1.split hs hs',←intervalIntegral.integral_const_mul,
        ←intervalIntegral.integral_add (h0.split_int hs hs') ((h1.split_int hs hs').const_mul _)]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hs] at hx
      have hshift:=pickShift hG ⟨hx.1,hx.2.trans hs'⟩
      have hI:=ih hshift (sub_nonneg.mpr hx.2) (by linarith [hx.1])
      have hheadI : Integrable (G x) (simplex n (s-x)) := by
        simpa [headMark] using (((headMark_test hG).cons ⟨hx.1,hx.2.trans hs'⟩).integrable
          (s:=s-x) (by linarith [hx.1]))
      have hpI := (pick_test hshift).integrable (by linarith [hx.1] : s-x≤1)
      unfold residual
      simp only [pick,headMark,List.getD_cons_zero,List.tail_cons,secondMark,List.getD_cons_succ]
      rw [integral_add hheadI hpI,hI]
      congr 1
    rw [eh,hex,h0.split hs hs',Nat.cast_succ]
    ring

#print axioms pick_integral
end EHReflect.H4Color91
