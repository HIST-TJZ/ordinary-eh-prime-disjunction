import EHReflect.K91SlabBill
noncomputable section
namespace EHReflect.Resolution.K91
open Finset Set
set_option maxHeartbeats 1000000
theorem slabU_real (j : ℕ) : (slabU j:ℝ)=(t:ℝ)/(4*(d:ℝ))*2^j := by unfold slabU;push_cast;ring
theorem slabW_real (j : ℕ) : (slabW j:ℝ)=2*((d:ℝ)+(slabU j:ℝ)) := by unfold slabW;push_cast;ring
theorem slabU_pos (j : ℕ) : 0<(slabU j:ℝ) := by rw [slabU_real];norm_num [t,d]
theorem slabU_le {i j : ℕ} (h : i≤j) : (slabU i:ℝ)≤(slabU j:ℝ) := by
  rw [slabU_real,slabU_real]
  gcongr <;> norm_num [t,d]
theorem slabU_lt {i j : ℕ} (h : i<j) : (slabU i:ℝ)<(slabU j:ℝ) := by
  rw [slabU_real,slabU_real]
  gcongr <;> norm_num [t,d]
theorem slabU_end_real : (slabU 52:ℝ)=1/64 := by
  have h := congrArg (fun x:ℚ=>(x:ℝ)) slab_end
  norm_num at h
  exact h
theorem slabU_start_real : (slabU 0:ℝ)=(t:ℝ)/(4*(d:ℝ)) := by exact_mod_cast slab_start
theorem slabU_step_real (j : ℕ) : (slabU (j+1):ℝ)=2*(slabU j:ℝ) := by exact_mod_cast slab_step j
theorem slab_partition {x : ℝ} (hx : (slabU 0:ℝ)≤x) (hx' : x<(slabU 52:ℝ)) :
    ∃ j<52, (slabU j:ℝ)≤x ∧ x<(slabU (j+1):ℝ) := by
  let p : ℕ→Prop := fun j=>x<(slabU j:ℝ)
  have hp : ∃ j,p j := ⟨52,hx'⟩
  let k := Nat.find hp
  have hk : k≤52 := Nat.find_min' hp hx'
  have hkpos : 0<k := by
    by_contra! h
    have he : k=0 := by omega
    have hn := Nat.find_spec hp
    change x<(slabU k:ℝ) at hn
    rw [he] at hn
    exact (not_lt_of_ge hx hn)
  refine ⟨k-1,by omega,?_ ,?_⟩
  · exact le_of_not_gt (Nat.find_min hp (show k-1<k by omega))
  · have hn := Nat.find_spec hp
    simpa only [Nat.sub_add_cancel (show 1≤k by omega)] using hn

theorem slabGrade (j : ℕ) (hj : j<52) :
    (slabN j+7:ℕ) + (3*(91+40)+4:ℕ) < 1/(50*f) := by
  have hg := (slabCells j hj).2.2.2.2.2.2.1
  -- Bound the integer grade via the certified floor inequality and the frozen global slack.
  have h0 : (0:ℚ)≤5/(2*d)+7 := by norm_num [d]
  have h1 : (((5/(2*d)+7:ℚ).floor.toNat):ℚ)≤5/(2*d)+7 := by decide +kernel
  have h2 : ((slabN j+7:ℕ):ℚ)≤5/(2*d)+7 := (by exact_mod_cast hg : ((slabN j+7:ℕ):ℚ)≤(((5/(2*d)+7:ℚ).floor.toNat):ℚ)).trans h1
  have h3 := pure_grade_guard
  push_cast at h2 ⊢
  linarith only [h2,h3]
#print axioms slab_partition
#print axioms slabGrade
end EHReflect.Resolution.K91
