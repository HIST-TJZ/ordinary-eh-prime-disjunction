import EHReflect.K497AtomList
noncomputable section
namespace EHReflect.Resolution.K497
open Polynomial Set Real ABudget Interval Leibniz
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
structure RootBox where
  a : ℚ
  b : ℚ
  k : ℕ
  r : ℚ

def boxValid (n : ℕ) (C : ℚ) (s : RootBox) : Prop :=
  s.a≤s.b ∧ 0≤s.r ∧ (s.k:ℚ)+s.r≤s.a ∧
  hornerR s.a (rootList n)*hornerR s.b (rootList n)≤0 ∧
  max |(hornerLoHi s.a s.b (atomList n)).1| |(hornerLoHi s.a s.b (atomList n)).2|≤C*expLower s.k s.r
instance (n : ℕ) (C : ℚ) (s : RootBox) : Decidable (boxValid n C s) := by unfold boxValid;infer_instance

theorem atom_box_bound {n : ℕ} {C : ℚ} (hC : 0<C)
    {s : RootBox} (hs : boxValid n C s) {u : ℝ}
    (hu : u∈Icc (s.a:ℝ) (s.b:ℝ)) :
    |(atomPoly n).eval u/Real.exp u|≤(C:ℝ) := by
  obtain ⟨_,hr,hk,_,hcap⟩ := hs
  have ht := horner_enclose hu.1 hu.2 (atomList n)
  have h := expLower_le hr (le_trans (by exact_mod_cast hk) hu.1)
  have hcap' : max |((hornerLoHi s.a s.b (atomList n)).1:ℝ)|
     |((hornerLoHi s.a s.b (atomList n)).2:ℝ)|≤(C:ℝ)*(expLower s.k s.r:ℝ) := by exact_mod_cast hcap
  have hC' : 0<(C:ℝ) := by exact_mod_cast hC
  rw [atomList_eq,abs_div,abs_of_pos (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  refine (abs_le.mpr ⟨?_,?_⟩).trans ((hcap').trans (mul_le_mul_of_nonneg_left h hC'.le))
  · have hn := neg_abs_le ((hornerLoHi s.a s.b (atomList n)).1:ℝ)
    linarith only [ht.1,hn,le_max_left |((hornerLoHi s.a s.b (atomList n)).1:ℝ)| |((hornerLoHi s.a s.b (atomList n)).2:ℝ)|]
  · exact ht.2.trans ((le_abs_self _).trans (le_max_right _ _))

theorem atom_cert_bound {n : ℕ} {C : ℚ} (hC : 0<C)
    (hzero : (atomPoly n).eval 0=0)
    (hfac : criticalList n=List.replicate n 0 ++ rootList n)
    (hlen : (rootList n).length≤n+1)
    (hnz : hornerR 0 (rootList n)≠0)
    (s : Fin n→RootBox) (hvalid : ∀ i,boxValid n C (s i))
    (hsep : ∀ i j,i<j→(s i).b<(s j).a) (x : ℝ) :
    |D n expNegInvGlue x|≤(C:ℝ) := by
  rw [atomJet]
  by_cases hx : 0<x
  · rw [expNegInvGlue,if_neg hx.not_le,Real.exp_neg,← div_eq_mul_inv]
    apply exp_poly_critical_bound (by exact_mod_cast hC) hzero _ (inv_nonneg.mpr hx.le)
    intro u hu hroot
    rw [critical_factor hfac,eval_mul,eval_pow,eval_X] at hroot
    have hr : (intPoly (rootList n)).eval u=0 :=
      (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero _ hu.ne')
    have hnon : intPoly (rootList n)≠0 := by
      intro he
      have he' : ((intPoly (rootList n)).eval ((0:ℚ):ℝ))=0 := by simp [he]
      rw [eval_intPoly] at he'
      exact hnz (by exact_mod_cast he')
    have hd := (degree_intPoly (rootList n)).trans (show (rootList n).length-1≤n by omega)
    obtain ⟨i,hi⟩ := root_cover hnon hd
      (a:=fun i=>(s i).a) (b:=fun i=>(s i).b)
      (fun i=>by dsimp;exact_mod_cast (hvalid i).1)
      (fun i j hij=>by dsimp;exact_mod_cast hsep i j hij)
      (fun i=>by rw [eval_intPoly,eval_intPoly]; exact_mod_cast (hvalid i).2.2.2.1) hr
    exact atom_box_bound hC (hvalid i) hi
  · rw [expNegInvGlue.zero_of_nonpos (le_of_not_gt hx),mul_zero,abs_zero]
    exact_mod_cast hC.le
#print axioms atom_cert_bound
end EHReflect.Resolution.K497
