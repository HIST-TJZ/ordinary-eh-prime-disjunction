import EHReflect.MaskDecoratedBase91
noncomputable section
namespace EHReflect.MaskFourier91
open EHReflect.H4Color91 EHReflect.MaskRenewal91
open MeasureTheory Set Filter Finset
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 15000

def W4 (b lam : ℝ) (l : Parts) := (wordSum (markG b lam 1) l)^4*maxInv b l

theorem weightPow_markG (b lam : ℝ) (j : ℕ) : weightPow (markG b lam 1) j=markG b lam j := by
  funext x
  unfold weightPow markG
  rw [←Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem W4_patterns_decorated (b lam : ℝ) (l : Parts) :
    W4 b lam l=decorated (marks b lam [4]) (preInv b []) l+
      4*decorated (marks b lam [3,1]) (preInv b []) l+
      3*decorated (marks b lam [2,2]) (preInv b []) l+
      6*decorated (marks b lam [2,1,1]) (preInv b []) l+
      decorated (marks b lam [1,1,1,1]) (preInv b []) l := by
  unfold W4
  rw [W4_patterns]
  simp only [weightPow_markG,←markedProd_single]
  simp only [decorated_eq (preInv_symm b []),marks,List.map_cons,List.map_nil,preInv,List.nil_append]
  ring

theorem decorated_test91 {b lam : ℝ} (hb : 0<b) (hlam : 0<lam) (js : List ℕ) (n : ℕ) :
    STest n (decorated (marks b lam js) (preInv b [])) := by
  convert (markedProd_test (mark_list_test hb hlam js) n).mul (preInv_test hb [] n) using 1
  funext l
  exact decorated_eq (preInv_symm b []) _ _

theorem W4_test {b lam : ℝ} (hb : 0<b) (hlam : 0<lam) (n : ℕ) : STest n (W4 b lam) := by
  have h0:=decorated_test91 hb hlam [4] n
  have h1:=(STest.const n 4).mul (decorated_test91 hb hlam [3,1] n)
  have h2:=(STest.const n 3).mul (decorated_test91 hb hlam [2,2] n)
  have h3:=(STest.const n 6).mul (decorated_test91 hb hlam [2,1,1] n)
  have h4:=decorated_test91 hb hlam [1,1,1,1] n
  convert (((h0.add h1).add h2).add h3).add h4 using 1
  funext l
  exact W4_patterns_decorated b lam l

theorem W4_natInt {b lam s : ℝ} (hb : 0<b) (hlam : 0<lam) (hs : s≤1) (n : ℕ) :
    natInt n b s (W4 b lam)=
      natInt n b s (decorated (marks b lam [4]) (preInv b []))+
      4*natInt n b s (decorated (marks b lam [3,1]) (preInv b []))+
      3*natInt n b s (decorated (marks b lam [2,2]) (preInv b []))+
      6*natInt n b s (decorated (marks b lam [2,1,1]) (preInv b []))+
      natInt n b s (decorated (marks b lam [1,1,1,1]) (preInv b [])) := by
  have h0:=decorated_test91 hb hlam [4] (n+1)
  have h1:=(STest.const (n+1) 4).mul (decorated_test91 hb hlam [3,1] (n+1))
  have h2:=(STest.const (n+1) 3).mul (decorated_test91 hb hlam [2,2] (n+1))
  have h3:=(STest.const (n+1) 6).mul (decorated_test91 hb hlam [2,1,1] (n+1))
  have h4:=decorated_test91 hb hlam [1,1,1,1] (n+1)
  rw [show W4 b lam=(fun l=>decorated (marks b lam [4]) (preInv b []) l+4*decorated (marks b lam [3,1]) (preInv b []) l+
      3*decorated (marks b lam [2,2]) (preInv b []) l+6*decorated (marks b lam [2,1,1]) (preInv b []) l+
      decorated (marks b lam [1,1,1,1]) (preInv b []) l) from funext (W4_patterns_decorated b lam)]
  rw [natInt_add hb hs (((h0.add h1).add h2).add h3) h4,natInt_add hb hs ((h0.add h1).add h2) h3,
    natInt_add hb hs (h0.add h1) h2,natInt_add hb hs h0 h1,natInt_const_mul,natInt_const_mul,natInt_const_mul]

theorem W4_Dsum {b lam s : ℝ} (hb : 0<b) (hlam : 0<lam) (hs : s≤1) (N : ℕ) :
    (∑ n∈range N,natInt n b s (W4 b lam))=
      Dsum N b s (marks b lam [4]) (preInv b [])+
      4*Dsum N b s (marks b lam [3,1]) (preInv b [])+
      3*Dsum N b s (marks b lam [2,2]) (preInv b [])+
      6*Dsum N b s (marks b lam [2,1,1]) (preInv b [])+
      Dsum N b s (marks b lam [1,1,1,1]) (preInv b []) := by
  simp_rw [W4_natInt hb hlam hs,sum_add_distrib,←mul_sum]
  rfl

theorem markMass_le_four {lam : ℝ} (hlam : 1≤lam) {js : List ℕ} (hsum : js.sum=4) :
    markMass lam js≤Real.exp (-(4*lam)) := by
  unfold markMass
  rw [hsum]
  norm_cast
  exact (div_le_iff₀ (by positivity : 0<lam^js.length)).mpr
    (le_mul_of_one_le_right (Real.exp_nonneg _) (one_le_pow₀ hlam))

theorem markAtom_eq_four {b lam A : ℝ} {js : List ℕ} (hn : js≠[]) (hsum : js.sum=4) :
    markAtom b lam A js=A/b*Real.exp (-(4*lam)) := by simp [markAtom,hn,hsum]

theorem pattern_high {b lam S : ℝ} (hb : 0<b) (hlam : 1≤lam) (hS : 1/2≤S) (hS' : S≤1)
    (js : List ℕ) (hjs : ∀ j∈js,0<j) (hcap : js.length≤4) (hn : js≠[]) (hsum : js.sum=4) (N : ℕ) :
    Dsum N b S (marks b lam js) (preInv b [])≤32*Real.exp (-(4*lam))/b := by
  have h:=decorated_uniform91 hb hlam (by positivity : 0≤16/b) (by norm_num : 0≤(16:ℝ))
    (by linarith : 0<S) hS' (high_base hb hS hS') (high_atom hb hS) js hjs [] (by simp) (by simpa using hcap)
    S (by linarith) (by simp) N
  rw [markAtom_eq_four hn hsum] at h
  exact h.trans ((add_le_add_right (mul_le_mul_of_nonneg_left (markMass_le_four hlam hsum) (by positivity)) _).trans_eq (by ring))

theorem pattern_low {b lam S : ℝ} (hb : 0<b) (hlam : 1≤lam) (hS : 0<S) (hS' : S≤1)
    (js : List ℕ) (hjs : ∀ j∈js,0<j) (hcap : js.length≤4) (hn : js≠[]) (hsum : js.sum=4) (N : ℕ) :
    Dsum N b S (marks b lam js) (preInv b [])≤2*Real.exp (-(4*lam))/b^2 := by
  have h:=decorated_uniform91 hb hlam (by positivity : 0≤1/b^2) (by positivity : 0≤1/b)
    hS hS' (low_base hb hS') (low_atom (S:=S) hb) js hjs [] (by simp) (by simpa using hcap)
    S hS.le (by simp) N
  rw [markAtom_eq_four hn hsum] at h
  exact h.trans ((add_le_add_right (mul_le_mul_of_nonneg_left (markMass_le_four hlam hsum) (by positivity)) _).trans_eq (by ring))

theorem W4_high {b lam S : ℝ} (hb : 0<b) (hlam : 1≤lam) (hS : 1/2≤S) (hS' : S≤1) (N : ℕ) :
    (∑ n∈range N,natInt n b S (W4 b lam))≤480*Real.exp (-(4*lam))/b := by
  rw [W4_Dsum hb (by linarith) hS' N]
  have h0:=pattern_high hb hlam hS hS' [4] (by decide) (by decide) (by decide) (by decide) N
  have h1:=pattern_high hb hlam hS hS' [3,1] (by decide) (by decide) (by decide) (by decide) N
  have h2:=pattern_high hb hlam hS hS' [2,2] (by decide) (by decide) (by decide) (by decide) N
  have h3:=pattern_high hb hlam hS hS' [2,1,1] (by decide) (by decide) (by decide) (by decide) N
  have h4:=pattern_high hb hlam hS hS' [1,1,1,1] (by decide) (by decide) (by decide) (by decide) N
  exact (add_le_add (add_le_add (add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤4))) (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤3))) (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ)≤6))) h4).trans_eq (by ring)

theorem W4_low {b lam S : ℝ} (hb : 0<b) (hlam : 1≤lam) (hS' : S≤1) (N : ℕ) :
    (∑ n∈range N,natInt n b S (W4 b lam))≤30*Real.exp (-(4*lam))/b^2 := by
  by_cases hS : 0<S
  · rw [W4_Dsum hb (by linarith) hS' N]
    have h0:=pattern_low hb hlam hS hS' [4] (by decide) (by decide) (by decide) (by decide) N
    have h1:=pattern_low hb hlam hS hS' [3,1] (by decide) (by decide) (by decide) (by decide) N
    have h2:=pattern_low hb hlam hS hS' [2,2] (by decide) (by decide) (by decide) (by decide) N
    have h3:=pattern_low hb hlam hS hS' [2,1,1] (by decide) (by decide) (by decide) (by decide) N
    have h4:=pattern_low hb hlam hS hS' [1,1,1,1] (by decide) (by decide) (by decide) (by decide) N
    exact (add_le_add (add_le_add (add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤4))) (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤3))) (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ)≤6))) h4).trans_eq (by ring)
  · simp [natInt_void (le_of_not_gt hS)]
    positivity

#print axioms W4_high
#print axioms W4_low
end EHReflect.MaskFourier91
