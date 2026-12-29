import EHReflect.Reference
noncomputable section
namespace EHReflect.MaskRenewal91
open Finset Filter MeasureTheory Set
open Limit
open scoped Classical
set_option maxHeartbeats 1000000

def cap (v : ℝ) (l : Parts) : ℝ := if greatest l≤v then 1 else 0
def renew (m : ℕ) (b v s : ℝ) := ∑ n∈range m,natInt n b s (cap v)
def run (m : ℕ) (b v s x : ℝ) := if b<x ∧ x≤v then renew m b v (s-x) else 0

theorem cap_nn (v : ℝ) (l : Parts) : 0≤cap v l := by unfold cap;split <;> norm_num
theorem cap_test (v : ℝ) (k : ℕ) : STest k (cap v) := by
  refine ⟨Measurable.ite (isClosed_le greatest_cont continuous_const).measurableSet measurable_const measurable_const,1,by norm_num,?_⟩
  intro l _ _
  unfold cap
  split <;> norm_num

theorem cap_sym (v : ℝ) : SymmetricTest (cap v) := by
  intro l t h
  have hn (l : Parts) : 0≤greatest l := by
    induction l with
    | nil=>exact le_rfl
    | cons x l ih=>exact ih.trans (le_max_right _ _)
  unfold cap
  apply if_congr _ rfl rfl
  by_cases hv : 0≤v
  · rw [greatest_le hv,greatest_le hv];exact ⟨fun h1 x hx=>h1 x (h.mem_iff.mpr hx),fun h2 x hx=>h2 x (h.mem_iff.mp hx)⟩
  · exact iff_of_false (fun hh=>hv ((hn l).trans hh)) (fun hh=>hv ((hn t).trans hh))

theorem cap_cons {v x : ℝ} (hv : 0≤v) (l : Parts) :
    cap v (x::l)=if x≤v then cap v l else 0 := by
  unfold cap
  simp only [greatest,max_le_iff]
  by_cases h : x≤v <;> simp [h]

theorem gate_eq {m : ℕ} {b v s : ℝ} (hb : 0<b) (hv : 0≤v) (x : ℝ) :
    run m b v s x=∑ n∈range m,gateSlice n b s (cap v) x := by
  by_cases hx : b<x
  · by_cases hy : x≤v
    · simp [run,hx,hy,renew,gateSlice,sieveGate,cap_cons hv]
    · simp [run,hx,hy,renew,gateSlice,sieveGate,cap_cons hv,natInt]
  · simp [run,hx,gateSlice,sieveGate]

theorem run_int {m : ℕ} {b v s : ℝ} (hb : 0<b) (hv : 0≤v) (hs : 0≤s) (hs' : s≤1) :
    IntervalIntegrable (run m b v s) volume 0 s := by
  have h := IntervalIntegrable.sum (range m) (f:=fun n=>gateSlice n b s (cap v))
    (fun n _=>gateSlice_int hb hs hs' (cap_test v (n+2)))
  convert h using 1
  funext x
  rw [gate_eq hb hv,Finset.sum_apply]

theorem recurrence {m : ℕ} {b v s : ℝ} (hb : 0<b) (hv : 0≤v) (hs : 0<s) (hs' : s≤1) :
    s*renew (m+1) b v s=sieveGate b s (cap v [s])+∫ x in (0:ℝ)..s,run m b v s x := by
  unfold renew
  rw [sum_range_succ',mul_add,add_comm,natInt_atom hs]
  congr 1
  rw [mul_sum,show run m b v s=(fun x=>∑ n∈range m,gateSlice n b s (cap v) x) from funext (gate_eq hb hv),
    intervalIntegral.integral_finset_sum (s:=range m) (f:=fun n=>gateSlice n b s (cap v))
      (fun n _=>gateSlice_int hb hs.le hs' (cap_test v (n+2)))]
  exact sum_congr rfl fun n _=>natInt_split hb hs.le hs' (cap_test v (n+2)) (cap_sym v)

theorem zero_below {m : ℕ} {b v s : ℝ} (hs : s≤b) : renew m b v s=0 := by
  unfold renew
  apply sum_eq_zero
  intro n _
  unfold natInt
  rw [show (∫ l,density b l*cap v l ∂simplex n s)=0 from ?_,zero_div]
  calc
    _ = (∫ l, (0:ℝ) ∂simplex n s) := ?_
    _ = 0 := integral_zero Parts ℝ
  apply integral_congr_ae
  filter_upwards [simplex_ae n s] with l hl
  have hne : l≠[] := by intro h;rw [h] at hl;simp at hl
  obtain ⟨x,t,rfl⟩ := List.exists_cons_of_ne_nil hne
  have hxs : x≤s := by
    have hnn : 0≤t.sum := List.sum_nonneg fun y hy=>(hl.2.1 y (by simp [hy])).le
    rw [List.sum_cons] at hl
    linarith [hl.2.2]
  rw [density_cons,densityAtom,sieveGate,if_neg (not_lt.mpr (hxs.trans hs)),zero_mul,zero_mul]

theorem renew_nn {m : ℕ} {b v s : ℝ} (hb : 0<b) : 0≤renew m b v s :=
  sum_nonneg fun k _=>natInt_pos hb k s (cap_nn v)

theorem run_restrict {m : ℕ} {b v s : ℝ} (hb : 0<b) (hv : 0≤v) (hs : b≤s) (hs' : s≤1) :
    (∫ x in (0:ℝ)..s,run m b v s x)=∫ x in b..s,run m b v s x := by
  have hi:=run_int (m:=m) hb hv (hb.le.trans hs) hs'
  have h0 : (∫ x in (0:ℝ)..b,run m b v s x)=0 := by
    calc
      _ = (∫ x in (0:ℝ)..b,(0:ℝ)) := ?_
      _ = 0 := by simp
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x≤b := (show x∈Icc (0:ℝ) b by simpa [uIcc_of_le hb.le] using hx).2
    simp [run,not_lt.mpr hx']
  have hib : IntervalIntegrable (run m b v s) volume 0 b :=
    hi.mono_set (by rw [uIcc_of_le hb.le,uIcc_of_le (hb.le.trans hs)];exact Icc_subset_Icc_right hs)
  have hbs : IntervalIntegrable (run m b v s) volume b s :=
    hi.mono_set (by rw [uIcc_of_le hs,uIcc_of_le (hb.le.trans hs)];exact Icc_subset_Icc_left hb.le)
  linarith [intervalIntegral.integral_add_adjacent_intervals hib hbs]

theorem renew_le {m : ℕ} {b v s : ℝ} (hb : 0<b) (hv : 0≤v) (hs : 0≤s) (hs' : s≤1) :
    renew m b v s≤1/b := by
  induction m generalizing s with
  | zero => simpa [renew] using (div_nonneg (show (0:ℝ)≤1 by norm_num) hb.le)
  | succ m ih =>
    by_cases hsb : s≤b
    · rw [zero_below hsb];positivity
    have hbs := lt_of_not_ge hsb
    have hS : 0<s := hb.trans hbs
    apply (mul_le_mul_left hS).mp
    rw [recurrence hb hv hS hs',run_restrict hb hv hbs.le hs']
    have hgate : sieveGate b s (cap v [s])≤1 := by
      unfold sieveGate cap
      split <;> split <;> norm_num
    have hi:=run_int (m:=m) hb hv hs hs'
    have hbsI : IntervalIntegrable (run m b v s) volume b s :=
      hi.mono_set (by rw [uIcc_of_le hbs.le,uIcc_of_le hs];exact Icc_subset_Icc_left hb.le)
    have hI := intervalIntegral.integral_mono_on hbs.le hbsI
        (continuous_const.intervalIntegrable (μ:=volume) b s) (g:=fun _=>(1/b:ℝ)) (fun x hx=>by
      unfold run
      split
      · exact ih (by linarith [hx.2]) (by linarith [hx.1,hb])
      · positivity)
    rw [intervalIntegral.integral_const,smul_eq_mul] at hI
    calc
      _ ≤ 1+(s-b)*(1/b) := add_le_add hgate hI
      _ = s*(1/b) := by field_simp

#print axioms renew_le
end EHReflect.MaskRenewal91
