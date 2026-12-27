import EHReflect.K497ResidualClosed
import EHReflect.K497TurnTransfer
noncomputable section
namespace EHReflect.Resolution.K497
open Leibniz Radius Grid Four Set ABudget
set_option maxHeartbeats 2000000
def project (F : ℝ→ℝ) : ℝ→ℝ := fun x=>(1/2:ℝ)*(F x+F (1-x))
def rawF (s : Bool) : ℝ→ℝ := if s then narrow else broad
def projectedF (s : Bool) : ℝ→ℝ := project (rawF s)
theorem rawTower (s : Bool) : HasTower (rawF s) := by cases s <;> simp [rawF,broadTower,narrowTower]
theorem projectTower {F : ℝ→ℝ} (hF : HasTower F) : HasTower (project F) := by
  have hr : HasTower (fun x=>F (1-x)) := by simpa only [neg_one_mul,neg_add_eq_sub] using affineCompTower hF (-1) 1
  exact scaleLeftTower (addTower hF hr) (1/2)
theorem projectD {F : ℝ→ℝ} (hF : HasTower F) (n : ℕ) (x : ℝ) :
    D n (project F) x = (1/2:ℝ)*(D n F x+(-1:ℝ)^n*D n F (1-x)) := by
  have he : (fun x=>F (1-x)) = fun x=>F ((-1:ℝ)*x+1) := by funext x;congr 1;ring
  change D n (fun x=>(1/2:ℝ)*(F x+F (1-x))) x = _
  have he' : (fun x=>(1/2:ℝ)*(F x+F (1-x))) = fun x=>(1/2:ℝ)*(F x+F ((-1:ℝ)*x+1)) := by funext y; congr 2; ring
  rw [he',D_scaleLeft (addTower hF (affineCompTower hF _ _)),
    tower_add_D hF (affineCompTower hF _ _),D_affineComp hF]
  simp only [neg_one_mul,neg_add_eq_sub]
theorem profile_high_zero {η : ℝ} (hη : 0<η) {n : ℕ} (hn : 2≤n) {x : ℝ} (hx : 1/2≤x) :
    D n (Four.profile η) x=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [profileD_exact hη.ne']
  have hz : location η x-1/2<0 := by
    have hh : location η x≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    linarith only [hh]
  rw [show 2+k=k+1+1 by omega,turnDerivative,transition_flatL (k+1) _ hz,transition_flatL k _ hz]
  ring
theorem raw_high_zero (s : Bool) {n : ℕ} (hn : 2≤n) {x : ℝ} (hx : 1/2≤x) :
    D n (rawF s) x=0 := by
  cases s
  · exact profile_high_zero (by norm_num : (0:ℝ)<1/2) hn hx
  · exact profile_high_zero (by norm_num : (0:ℝ)<1/8) hn hx
theorem raw_first_zero (s : Bool) {x : ℝ} (hx : 1/2≤x) : D 1 (rawF s) x=0 := by
  cases s
  · exact profileDZero (by norm_num : (0:ℝ)<1/2) (by linarith)
  · exact profileDZero (by norm_num : (0:ℝ)<1/8) (by linarith)
theorem projected_first_left (s : Bool) {x : ℝ} (hx : x≤1/2) :
    D 1 (projectedF s) x=(1/2:ℝ)*D 1 (rawF s) x := by
  rw [projectedF,projectD (rawTower s),raw_first_zero s (x:=1-x) (by linarith),mul_zero,add_zero]
theorem projected_first_right (s : Bool) {x : ℝ} (hx : 1/2≤x) :
    D 1 (projectedF s) x= -(1/2:ℝ)*D 1 (rawF s) (1-x) := by
  rw [projectedF,projectD (rawTower s),raw_first_zero s hx,zero_add]
  ring
theorem projected_second_left (s : Bool) {x : ℝ} (hx : x≤1/2) :
    D 2 (projectedF s) x=(1/2:ℝ)*D 2 (rawF s) x := by
  rw [projectedF,projectD (rawTower s),raw_high_zero s (by decide : 2≤2) (x:=1-x) (by linarith),mul_zero,add_zero]
theorem projected_second_right (s : Bool) {x : ℝ} (hx : 1/2≤x) :
    D 2 (projectedF s) x=(1/2:ℝ)*D 2 (rawF s) (1-x) := by
  rw [projectedF,projectD (rawTower s),raw_high_zero s (by decide : 2≤2) hx,zero_add]
  norm_num
theorem projected_high_bound {s : Bool} {n : ℕ} (hn : 1≤n) (hi : n+1≤39) (x : ℝ) :
    |D (n+1) (projectedF s) x|≤
      (1/2:ℝ)*(if s then (8:ℝ) else 2)^n*((3/2:ℝ)*qBound (n+1)+((n:ℝ)+1)*qBound n) := by
  have h (y : ℝ) : |D (n+1) (rawF s) y|≤(if s then (8:ℝ) else 2)^n*((3/2:ℝ)*qBound (n+1)+((n:ℝ)+1)*qBound n) := by
    cases s
    · have hh := high_profile (by norm_num : (0:ℝ)<1/2) transition39 hn hi y
      simpa [rawF,broad] using hh
    · have hh := high_profile (by norm_num : (0:ℝ)<1/8) transition39 hn hi y
      simpa [rawF,narrow] using hh
  rw [projectedF,projectD (rawTower s)]
  rcases le_total x (1/2:ℝ) with hx|hx
  · rw [raw_high_zero s (by omega) (show 1/2≤1-x by linarith),mul_zero,add_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact (mul_le_mul_of_nonneg_left (h x) (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring)
  · rw [raw_high_zero s (by omega) hx,zero_add,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact (mul_le_mul_of_nonneg_left (h (1-x)) (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring)

theorem projected_B2 (s : Bool) (x : ℝ) :
    |D 2 (projectedF s) x|≤ (if s then 94 else 24) := by
  have h := projected_high_bound (s:=s) (n:=1) (by decide) (by decide) x
  cases s <;> norm_num [qBound,qNat] at h ⊢ <;> linarith only [h]
theorem projected_C3 (s : Bool) (x : ℝ) :
    |D 3 (projectedF s) x|≤ (if s then 41568 else 2598) := by
  have h := projected_high_bound (s:=s) (n:=2) (by decide) (by decide) x
  cases s <;> norm_num [qBound,qNat] at h ⊢ <;> linarith only [h]
theorem projected_Lip (s : Bool) (x y : ℝ) :
    |D 2 (projectedF s) x-D 2 (projectedF s) y|≤(if s then 41568 else 2598)*|x-y| := by
  simpa only [Real.norm_eq_abs] using ((convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le (fun z _=>(projectTower (rawTower s) 2 z).differentiableAt)
    (fun z _=>by rw [Real.norm_eq_abs,(projectTower (rawTower s) 2 z).deriv];exact projected_C3 s z)
    (Set.mem_univ y) (Set.mem_univ x))
#print axioms projected_Lip
end EHReflect.Resolution.K497
