import EHReflect.K497CapTable
import EHReflect.K497WideReference
noncomputable section
namespace EHReflect.Resolution.K497
open Leibniz Radius Four Set Real
set_option maxHeartbeats 2000000
theorem profile_affine (η : ℝ) (hη : η≠0) :
    Four.profile η = fun x=>η*turn ((-1/η)*x+(1/2)/η) := by
  funext x
  unfold Four.profile location
  congr 2
  field_simp
  ring
theorem profileTower {η : ℝ} (hη : η≠0) : HasTower (Four.profile η) := by
  rw [profile_affine η hη]
  exact scaleLeftTower (affineCompTower turnTower _ _) _
theorem profileD_exact {η : ℝ} (hη : η≠0) (n : ℕ) (x : ℝ) :
    D n (Four.profile η) x = η*(-1/η)^n*D n turn (location η x) := by
  rw [profile_affine η hη,D_scaleLeft (affineCompTower turnTower _ _),D_affineComp turnTower]
  have he : (-1/η)*x+1/2/η=location η x := by unfold location;field_simp;ring
  dsimp
  rw [he]
  ring
theorem turn_high_generic (ht : ∀ n≤39,∀ x,|D n Real.smoothTransition x|≤qBound n)
    (n : ℕ) (hn : 1≤n) (hi : n+1≤39) (x : ℝ) :
    |D (n+1) turn x| ≤ (3/2:ℝ)*qBound (n+1)+((n:ℝ)+1)*qBound n := by
  have h0 := ht n (by omega) (x-1/2)
  have h1 := ht (n+1) hi (x-1/2)
  rw [turnDerivative]
  rcases lt_or_ge x (1/2) with hl|hl
  · have hL := transition_flatL n (x-1/2) (by linarith)
    have hL' := transition_flatL (n-1) (x-1/2) (by linarith)
    rw [show n-1+1=n by omega] at hL'
    rw [hL,hL',mul_zero,mul_zero,add_zero,abs_zero]
    exact add_nonneg (mul_nonneg (by norm_num) ( (abs_nonneg _).trans h1)) (mul_nonneg (by positivity) ((abs_nonneg _).trans h0))
  rcases le_or_gt x (3/2) with hu|hu
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤(n:ℝ)+1)]
    exact add_le_add (mul_le_mul (by rw [abs_of_nonneg (by linarith)];exact hu) h1
      (abs_nonneg _) (by norm_num)) (mul_le_mul_of_nonneg_left h0 (by positivity))
  · have hR := transition_flatR n (x-1/2) (by linarith)
    have hR' := transition_flatR (n-1) (x-1/2) (by linarith)
    rw [show n-1+1=n by omega] at hR'
    rw [hR,hR',mul_zero,mul_zero,add_zero,abs_zero]
    exact add_nonneg (mul_nonneg (by norm_num) ( (abs_nonneg _).trans h1)) (mul_nonneg (by positivity) ((abs_nonneg _).trans h0))
theorem high_profile {η : ℝ} (hη : 0<η)
    (ht : ∀ n≤39,∀ x,|D n Real.smoothTransition x|≤qBound n)
    {n : ℕ} (hn : 1≤n) (hi : n+1≤39) (x : ℝ) :
    |D (n+1) (Four.profile η) x|≤
       (1/η)^n*((3/2:ℝ)*qBound (n+1)+((n:ℝ)+1)*qBound n) := by
  rw [profileD_exact hη.ne']
  simp only [abs_mul,abs_pow]
  rw [abs_of_pos hη,abs_div,abs_neg,abs_one,abs_of_pos hη,pow_succ',← mul_assoc]
  rw [show η*(1/η)=1 by field_simp,one_mul]
  exact mul_le_mul_of_nonneg_left (turn_high_generic ht n hn hi (location η x)) (by positivity)
theorem id_high (n : ℕ) : D (n+2) (fun x : ℝ=>x)=fun _=>0 := by
  induction n with
  | zero => simp [D,deriv_id,deriv_const]
  | succ n ih => rw [show n+1+2=n+2+1 by omega,D,ih]; exact funext fun _=>deriv_const _ _
theorem idTower : HasTower (fun x : ℝ=>x) := by
  intro n x
  cases n with
  | zero => simpa [D,deriv_id] using hasDerivAt_id x
  | succ n =>
    cases n with
    | zero => simpa [D,deriv_id,deriv_const] using hasDerivAt_const x (1:ℝ)
    | succ n =>
      rw [show n+1+1=n+2 by omega,id_high,show n+1+1+1=(n+1)+2 by omega,id_high]
      exact hasDerivAt_const x 0
theorem lineTower497 : HasTower (fun x : ℝ=>1/2-x) := by
  have h := affineCompTower idTower (-1) (1/2)
  simpa only [neg_one_mul,neg_add_eq_sub] using h

theorem line_high (n : ℕ) (hn : 2≤n) : D n (fun x : ℝ=>1/2-x)=fun _=>0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
    funext x
    change deriv (deriv (fun x : ℝ=>1/2-x)) x=0
    have he : deriv (fun x : ℝ=>1/2-x) = fun _=>-1 := by
      funext y
      simpa using ((hasDerivAt_id' y).const_sub (1/2:ℝ)).deriv
    rw [he,deriv_const]
  | succ k ih =>
    rw [show 2+(k+1)=2+k+1 by omega,D,ih (by omega)]
    exact funext fun _=>deriv_const _ _
theorem broadTower : HasTower broad := profileTower (by norm_num)
theorem narrowTower : HasTower narrow := profileTower (by norm_num)
theorem narrow_reflectedTower : HasTower (fun x=>narrow (1-x)) := by
  have h := affineCompTower narrowTower (-1) 1
  simpa only [neg_one_mul,neg_add_eq_sub] using h
theorem reflectTower : HasTower reflect :=
  scaleLeftTower (addTower narrowTower (addTower lineTower497 narrow_reflectedTower)) (1/2)
theorem reflectD_high {n : ℕ} (hn : 2≤n) (x : ℝ) :
    D n reflect x=(1/2:ℝ)*(D n narrow x+(-1:ℝ)^n*D n narrow (1-x)) := by
  unfold reflect
  rw [D_scaleLeft (addTower narrowTower (addTower lineTower497 narrow_reflectedTower)),
    tower_add_D narrowTower (addTower lineTower497 narrow_reflectedTower),
    tower_add_D lineTower497 narrow_reflectedTower,line_high n hn]
  have he : (fun x=>narrow (1-x))=fun x=>narrow ((-1:ℝ)*x+1) := by funext x;congr 1;ring
  rw [he,D_affineComp narrowTower]
  simp only [zero_add,neg_one_mul,neg_add_eq_sub]
theorem high_narrow_zero {n : ℕ} (hn : 2≤n) {x : ℝ} (hx : 1/2≤x) :
    D n narrow x=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [narrow,profileD_exact (by norm_num : (1/8:ℝ)≠0)]
  have hl : location (1/8) x-1/2<0 := by unfold location;norm_num;linarith
  rw [show 2+k=k+1+1 by omega,turnDerivative,transition_flatL (k+1) _ hl,transition_flatL k _ hl]
  ring

#print axioms high_profile
#print axioms reflectD_high
end EHReflect.Resolution.K497
