import EHReflect.MaskDecoratedCap91
import EHReflect.MaskSmallBound91
noncomputable section
namespace EHReflect.MaskFourier91
open EHReflect.H4Color91 EHReflect.MaskRenewal91
open MeasureTheory Set Filter Finset
set_option maxHeartbeats 300000

private theorem greatest_nn91 (l : Parts) : 0 ≤ greatest l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => exact ih.trans (le_max_right _ _)

theorem greatest_append91 (p l : Parts) : greatest (p++l)=max (greatest p) (greatest l) := by
  induction p with
  | nil => simp [greatest,greatest_nn91]
  | cons x p ih => simp [greatest,ih,max_assoc]

theorem preInv_le {b : ℝ} (hb : 0<b) (p l : Parts) : preInv b p l≤ maxInv b l := by
  unfold preInv maxInv
  rw [greatest_append91]
  exact one_div_le_one_div_of_le (hb.trans_le (le_max_left _ _)) (max_le_max_left _ (le_max_right _ _))

theorem preInv_le_prefix {b : ℝ} (hb : 0<b) (p l : Parts) {v : ℝ} (hv : 0<v) (h : v≤greatest p) :
    preInv b p l≤1/v := by
  unfold preInv maxInv
  rw [greatest_append91]
  exact one_div_le_one_div_of_le hv (h.trans ((le_max_left _ _).trans (le_max_right _ _)))

theorem Dsum_preInv {b : ℝ} (hb : 0<b) (p : Parts) {s : ℝ} (hs : s≤1) (N : ℕ) :
    Dsum N b s [] (preInv b p)≤ invRenew N b s := by
  unfold Dsum invRenew
  simp only [decorated]
  exact sum_le_sum fun n _=>natInt_mono hb hs (preInv_test hb p _) (preInv_test hb [] _) (fun l _ _ _=>preInv_le hb p l)

theorem Dsum_preInv_bound {b : ℝ} (hb : 0<b) (p : Parts) {s : ℝ} (hs : 0≤s) (hs' : s≤1)
    (N : ℕ) {v : ℝ} (hv : 0<v) (h : v≤greatest p) : Dsum N b s [] (preInv b p)≤(1/v)*(1/b) := by
  have hrenew := renew_le (m:=N) hb hs hs hs'
  refine (show Dsum N b s [] (preInv b p)≤(1/v)*renew N b s s from ?_).trans (mul_le_mul_of_nonneg_left hrenew (by positivity))
  unfold Dsum renew
  simp only [decorated,mul_sum]
  apply sum_le_sum
  intro i hi
  unfold natInt
  rw [←mul_div_assoc,←integral_const_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply integral_mono_ae (((density_test hb _).mul (preInv_test hb p _)).integrable hs')
    ((((density_test hb _).mul (cap_test s _)).integrable hs').const_mul _)
  filter_upwards [simplex_ae i s] with l hl
  have hMax := greatest_bound hl.2.1 hl.2.2 hs
  have hcap : EHReflect.MaskRenewal91.cap s l=1 := by simp [EHReflect.MaskRenewal91.cap,hMax]
  rw [hcap,mul_one,mul_comm (1/v)]
  exact mul_le_mul_of_nonneg_left (preInv_le_prefix hb p l hv h) (density_nonneg hb _)

theorem high_base {b S : ℝ} (hb : 0<b) (hS : 1/2≤S) (hS' : S≤1) (p : Parts) (s : ℝ) (N : ℕ)
    (hp : ∀ x∈p,b<x) (hlen : p.length≤4) (hs : 0≤s) (hSum : p.sum+s=S) :
    Dsum N b s [] (preInv b p)≤16/b := by
  have hp0 : 0≤p.sum := List.sum_nonneg (fun x hx=>(hb.trans (hp x hx)).le)
  have hs' : s≤1 := by linarith
  by_cases hlow : p.sum≤S/2
  · have hsp : 0<s := by linarith
    have h := (Dsum_preInv hb p hs' N).trans (inv_renew_bound (m:=N) hb hsp hs')
    refine h.trans ?_
    apply (div_le_iff₀ (mul_pos hb hsp)).mpr
    have hq : 16*s≥(12/5:ℝ) := by linarith
    calc
      _≤16*s := hq
      _=16/b*(b*s) := by field_simp <;> ring
  · have hpL := sum_le_greatest p
    have hpM : (1/16:ℝ)≤greatest p := by
      have hlen' : (p.length:ℝ)≤4 := by exact_mod_cast hlen
      have hh := mul_le_mul_of_nonneg_right hlen' (greatest_nn91 p)
      linarith [not_le.mp hlow]
    exact (Dsum_preInv_bound hb p hs hs' N (by norm_num : (0:ℝ)<1/16) hpM).trans_eq (by ring)

theorem high_atom {b S : ℝ} (hb : 0<b) (hS : 1/2≤S) (p : Parts)
    (hp : ∀ x∈p,b<x) (hlen : p.length≤4) (hSum : p.sum=S) : preInv b p []≤16 := by
  have hpL := sum_le_greatest p
  have hlen' : (p.length:ℝ)≤4 := by exact_mod_cast hlen
  have hh := mul_le_mul_of_nonneg_right hlen' (greatest_nn91 p)
  have hpM : (1/16:ℝ)≤greatest p := by linarith
  exact (preInv_le_prefix hb p [] (by norm_num : (0:ℝ)<1/16) hpM).trans_eq (by norm_num)

theorem low_base {b S : ℝ} (hb : 0<b) (hS' : S≤1) (p : Parts) (s : ℝ) (N : ℕ)
    (hp : ∀ x∈p,b<x) (hlen : p.length≤4) (hs : 0≤s) (hSum : p.sum+s=S) :
    Dsum N b s [] (preInv b p)≤1/b^2 := by
  have hp0 : 0≤p.sum := List.sum_nonneg (fun x hx=>(hb.trans (hp x hx)).le)
  have hs' : s≤1 := by linarith
  by_cases hz : s=0
  · subst s
    unfold Dsum
    simp [natInt_void le_rfl]
    positivity
  · exact (Dsum_preInv hb p hs' N).trans (inv_renew_simple (m:=N) hb (lt_of_le_of_ne hs (Ne.symm hz)) hs')

theorem low_atom {b S : ℝ} (hb : 0<b) (p : Parts)
    (hp : ∀ x∈p,b<x) (hlen : p.length≤4) (hSum : p.sum=S) : preInv b p []≤1/b := by
  unfold preInv maxInv
  exact one_div_le_one_div_of_le hb (le_max_left _ _)

#print axioms high_base
#print axioms high_atom
#print axioms low_base
#print axioms low_atom
end EHReflect.MaskFourier91
