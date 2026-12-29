import EHReflect.MaskDecoratedBridge91
noncomputable section
namespace EHReflect.MaskFourier91
open EHReflect.H4Color91 EHReflect.MaskRenewal91
open MeasureTheory Set Filter Finset
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 15000

def markG (b lam : ℝ) (j : ℕ) (x : ℝ) := Real.exp (-(j*lam/b)*x)
def marks (b lam : ℝ) (js : List ℕ) := js.map (markG b lam)
def markMass (lam : ℝ) (js : List ℕ) := Real.exp (-(js.sum*lam))/lam^js.length
def markAtom (b lam A : ℝ) (js : List ℕ) := if js=[] then 0 else A/b*Real.exp (-(js.sum*lam))
def preInv (b : ℝ) (p : Parts) (l : Parts) := maxInv b (p++l)

theorem markG_test {b lam : ℝ} (hb : 0<b) (hlam : 0<lam) (j : ℕ) : OneTest (markG b lam j) := by
  have hc : Continuous (markG b lam j) := by unfold markG;fun_prop
  refine ⟨hc.measurable,1,by norm_num,?_⟩
  intro x hx
  rw [markG,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hx.1)

theorem mark_list_test {b lam : ℝ} (hb : 0<b) (hlam : 0<lam) (js : List ℕ) :
    ∀ g∈marks b lam js,OneTest g := by
  intro g hg
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hg
  exact markG_test hb hlam j

theorem preInv_symm (b : ℝ) (p : Parts) : SymmetricTest (preInv b p) := by
  intro l k h
  unfold preInv maxInv
  have hn (l : Parts) : 0 ≤ greatest l := by
    induction l with
    | nil => exact le_rfl
    | cons x l ih => exact ih.trans (le_max_right _ _)
  have he {l k : Parts} (h : l.Perm k) : greatest l ≤ greatest k := by
    rw [greatest_le (hn k)]
    intro x hx
    exact (greatest_le (hn k)).mp le_rfl _ (h.mem_iff.mp hx)
  rw [le_antisymm (he (h.append_left p)) (he (h.append_left p).symm)]

theorem preInv_test {b : ℝ} (hb : 0<b) (p : Parts) (n : ℕ) : STest n (preInv b p) := by
  refine ⟨((continuous_const.div (continuous_const.max greatest_cont) (fun _=>(hb.trans_le (le_max_left _ _)).ne')).measurable.comp (mappend measurable_const measurable_id)),1/b,by positivity,?_⟩
  intro l _ _
  unfold preInv maxInv
  rw [abs_of_nonneg (by positivity : 0≤1/max b (greatest (p++l)))]
  exact one_div_le_one_div_of_le hb (le_max_left _ _)

theorem preInv_nn {b : ℝ} (hb : 0<b) (p l : Parts) : 0≤preInv b p l := by unfold preInv maxInv;positivity

theorem mark_density (b lam : ℝ) (j : ℕ) (x : ℝ) : densityAtom b x*markG b lam j x=Iatom b lam j x := by
  unfold densityAtom sieveGate markG Iatom
  split <;> simp_all <;> ring

theorem markMass_cons {lam : ℝ} (hlam : 1≤lam) (j : ℕ) (js : List ℕ) :
    markMass lam (j::js)=(Real.exp (-(j*lam))/lam)*markMass lam js := by
  unfold markMass
  simp only [List.sum_cons,List.length_cons,Nat.cast_add,pow_succ]
  rw [show -(((j:ℝ)+(js.sum:ℝ))*lam)=-(j*lam)-js.sum*lam by ring,sub_eq_add_neg,Real.exp_add]
  field_simp [show lam≠0 by linarith]
  ring

theorem markAtom_cons_le {b lam A : ℝ} (hb : 0<b) (hlam : 1≤lam) (hA : 0≤A) (j k : ℕ) (js : List ℕ) :
    (Real.exp (-(j*lam))/lam)*markAtom b lam A (k::js)≤markAtom b lam A (j::k::js) := by
  simp only [markAtom,List.cons_ne_nil,if_false,List.sum_cons,Nat.cast_add]
  rw [show -(((j:ℝ)+(k+js.sum))*lam)=-(j*lam)-((k:ℝ)+js.sum)*lam by ring,sub_eq_add_neg,Real.exp_add]
  have h : 1/lam≤1 := (div_le_iff₀ (by linarith : 0<lam)).mpr (by simpa using hlam)
  calc
    _ = (1/lam)*(A/b*Real.exp (-(j*lam))*Real.exp (-((k:ℝ)+js.sum)*lam)) := by ring
    _ ≤ 1*(A/b*Real.exp (-(j*lam))*Real.exp (-((k:ℝ)+js.sum)*lam)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring


/-- Decorated finite rank sum bound via homogeneous recursion on selected marks.
    hbase and hatom will be instantiated with actual renewal and prefix-max bounds. -/
theorem decorated_uniform91 {b lam C A S : ℝ} (hb : 0<b) (hlam : 1≤lam) (hC : 0≤C) (hA : 0≤A)
    (hS : 0<S) (hS' : S≤1)
    (hbase : ∀ (p : Parts) (s : ℝ) (N : ℕ), (∀ x∈p,b<x) → p.length≤4 → 0≤s → p.sum+s=S →
      Dsum N b s [] (preInv b p)≤C)
    (hatom : ∀ p : Parts,(∀ x∈p,b<x) → p.length≤4 → p.sum=S → preInv b p []≤A)
    (js : List ℕ) (hjs : ∀ j∈js,0<j) (p : Parts) (hp : ∀ x∈p,b<x)
    (hcap : p.length+js.length≤4) (s : ℝ) (hs : 0≤s) (hsum : p.sum+s=S) (N : ℕ) :
    Dsum N b s (marks b lam js) (preInv b p)≤C*markMass lam js+markAtom b lam A js := by
  induction js generalizing p s N with
  | nil =>
    simpa [marks,markMass,markAtom] using hbase p s N hp (by simpa using hcap) hs hsum
  | cons j js ih =>
    have hj := hjs j (by simp)
    have hjs' : ∀ k∈js,0<k := fun k hk=>hjs k (by simp [hk])
    have hp0 : 0≤p.sum := List.sum_nonneg (fun x hx=>(hb.trans (hp x hx)).le)
    have hs' : s≤1 := by linarith
    have hlp : 0<lam := by linarith
    have hM : 0≤markMass lam js := by unfold markMass;positivity
    have hMA : 0≤markAtom b lam A js := by unfold markAtom;split <;> positivity
    have hTarget : 0≤C*markMass lam (j::js)+markAtom b lam A (j::js) := by unfold markMass markAtom;split <;> positivity
    by_cases hz : s=0
    · subst s
      unfold Dsum
      have he : (∑ n∈range N,natInt n b 0 (decorated (marks b lam (j::js)) (preInv b p)))=0 :=
        sum_eq_zero fun n _=>natInt_void le_rfl _
      rw [he]
      exact hTarget
    cases N with
    | zero => simpa [Dsum] using hTarget
    | succ N =>
      change Dsum (N+1) b s (markG b lam j::marks b lam js) (preInv b p)≤_
      rw [Dsum_cons91 hb hs hs' (preInv_test hb p) (preInv_symm b p) (markG_test hb hlp j) (mark_list_test hb hlp js)]
      have hI := Dsum_cons_int91 (N:=N) hb hs hs' (preInv_test hb p) (preInv_symm b p) (markG_test hb hlp j) (mark_list_test hb hlp js)
      let B := C*markMass lam js+markAtom b lam A js
      have hB : 0≤B := add_nonneg (mul_nonneg hC hM) hMA
      have hdom : IntervalIntegrable (fun x=>Iatom b lam j x*B) volume 0 s :=
        (Iatom_integrable hb hlp hj).intervalIntegrable.mul_const _
      have hpt (x : ℝ) (hx : x∈Icc 0 s) :
          densityAtom b x*markG b lam j x*Dsum N b (s-x) (marks b lam js) (fun t=>preInv b p (x::t))≤Iatom b lam j x*B := by
        rw [mark_density]
        by_cases hx' : b<x
        · have hpx : ∀ a∈p++[x],b<a := by
            intro a ha
            rcases List.mem_append.mp ha with ha|ha
            · exact hp a ha
            · rw [List.mem_singleton.mp ha];exact hx'
          have hlen : (p++[x]).length+js.length≤4 := by simp at hcap ⊢;omega
          have hsu : (p++[x]).sum+(s-x)=S := by simp [List.sum_append];linarith
          have h := ih hjs' (p++[x]) hpx hlen (s-x) (sub_nonneg.mpr hx.2) hsu N
          have he : (fun t=>preInv b p (x::t))=preInv b (p++[x]) := by funext t;unfold preInv;rw [List.append_assoc];rfl
          rw [he]
          exact mul_le_mul_of_nonneg_left h (Iatom_nn hb lam j x)
        · unfold Iatom
          rw [if_neg hx',zero_mul,zero_mul]
      have hIntegral : (∫ x in (0:ℝ)..s,densityAtom b x*markG b lam j x*Dsum N b (s-x) (marks b lam js) (fun t=>preInv b p (x::t)))≤
          (Real.exp (-(j*lam))/lam)*B := by
        refine (intervalIntegral.integral_mono_on hs hI hdom hpt).trans ?_
        rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_of_le hs]
        have hI0 := Iatom_integrable hb hlp hj
        have hsmall : (∫ x in Ioc 0 s,Iatom b lam j x)≤Real.exp (-(j*lam))/lam := by
          refine (setIntegral_le_integral hI0 (Eventually.of_forall fun x=>Iatom_nn hb lam j x)).trans ((Iatom_mass hb hlp hj).trans ?_)
          have hj1 : (1:ℝ)≤j:=by exact_mod_cast hj
          exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hlp (by nlinarith only [mul_nonneg (show 0≤(j:ℝ)-1 by linarith) hlp.le])
        exact mul_le_mul_of_nonneg_right hsmall hB
      have hAtom0 : natInt 0 b s (decorated (markG b lam j::marks b lam js) (preInv b p))≤
          if js=[] then A/b*Real.exp (-(j*lam)) else 0 := by
        have hsp := lt_of_le_of_ne hs (Ne.symm hz)
        cases js with
        | nil =>
          rw [show marks b lam []=[] by rfl,decorated_atom91 hsp]
          simp only [if_pos rfl,if_true,decorated]
          rw [mark_density]
          by_cases hsb : b<s
          · have hpx : ∀ x∈p++[s],b<x := by
              intro x hx
              rcases List.mem_append.mp hx with hx|hx
              · exact hp x hx
              · rw [List.mem_singleton.mp hx];exact hsb
            have hlen : (p++[s]).length≤4 := by simp at hcap ⊢;omega
            have hsum' : (p++[s]).sum=S := by simpa [List.sum_append] using hsum
            have he : preInv b p [s]=preInv b (p++[s]) [] := by simp [preInv]
            rw [he]
            exact (mul_le_mul (Iatom_sup hb hlp hj s) (hatom _ hpx hlen hsum') (preInv_nn hb _ _) (by positivity)).trans_eq (by ring)
          · unfold Iatom
            rw [if_neg hsb,zero_mul]
            positivity
        | cons k rest =>
          simp only [List.cons_ne_nil,if_false,marks,List.map_cons,decorated_atom_zero91 hsp,le_rfl]
      refine (add_le_add hAtom0 hIntegral).trans ?_
      unfold B
      rw [markMass_cons hlam j js,mul_add]
      cases js with
      | nil => simp [markAtom,markMass];ring_nf; apply le_rfl
      | cons k js =>
        simp only [List.cons_ne_nil,if_false,zero_add]
        have h := markAtom_cons_le hb hlam hA j k js
        calc
          _ = C*(Real.exp (-(j*lam))/lam*markMass lam (k::js))+(Real.exp (-(j*lam))/lam)*markAtom b lam A (k::js) := by ring
          _≤_ := add_le_add_left h _

#print axioms decorated_uniform91
end EHReflect.MaskFourier91
