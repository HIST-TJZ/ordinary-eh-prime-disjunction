import EHReflect.K497Projected
import EHReflect.K497UnitClosed
import EHReflect.Radius47Combine
noncomputable section
namespace EHReflect.Resolution.K497
open Radius Grid Leibniz Set Finset Weighted
set_option maxHeartbeats 2000000

theorem project_sample (F : ℝ→ℝ) {d : ℕ} (hd : 0<d) :
    mixedEnergy d (reflectAverage d (sample d F))=mixedEnergy d (sample d (project F)) := by
  apply mixed_local
  intro j hj
  unfold reflectAverage sample project
  have hh : ((d-j:ℕ):ℝ)/(d:ℝ)=1-(j:ℝ)/d := by
    rw [Nat.cast_sub hj]
    field_simp
  rw [hh]
  ring

theorem reflect_project : project reflect=projectedF true := by
  funext x
  unfold projectedF rawF project reflect
  simp only [if_true,Bool.true_eq]
  rw [show 1-(1-x)=x by ring]
  ring

theorem correction_small {F H : ℝ→ℝ} (hF : HasTower F) (hH : HasTower H)
    {B : ℝ} (hB : 0≤B) (he : ∀ x∈Icc (0:ℝ) 1,|D 2 H x-D 2 F x|≤B)
    {d : ℕ} (hd : 0<d) :
    mixedEnergy d (reflectAverage d (sample d (fun x=>H x-F x)))≤B^2 := by
  have hT := addTower hH (scaleLeftTower hF (-1))
  have hfun : (fun x=>H x-F x)=fun x=>H x+(-1:ℝ)*F x := by funext x;ring
  have hT' : HasTower (fun x=>H x-F x) := by rw [hfun];exact hT
  have hD2 (x : ℝ) : D 2 (fun x=>H x-F x) x=D 2 H x-D 2 F x := by
    rw [hfun,tower_add_D hH (scaleLeftTower hF (-1)),D_scaleLeft hF]
    ring
  have hb : Bend (fun x=>H x-F x) B := by
    refine ⟨hT' 0, hT' 1,?_⟩
    intro x hx
    change |D 2 (fun x=>H x-F x) x|≤B
    rw [hD2]
    exact he x hx
  refine (projected_energy d _).trans ?_
  apply mixedEnergy_lip hd B hB
  intro i j hj
  have hg := hb.gap hd hj
  rwa [←change_step] at hg

theorem corrected_marked {F : ℝ→ℝ} (hF : HasTower F) {d : ℕ} (hd : 0<d) (k r : ℕ)
    {E B t : ℝ} (hB : 0≤B) (ht : 0<t)
    (he : ∀ x∈Icc (0:ℝ) 1,|D 2 (corrFn d k F) x-D 2 F x|≤B)
    (hE : mixedEnergy d (sample d (project F))≤E) :
    (d:ℝ)^2*(∑ n∈ranks r,markedMass (n+1) d (coeffs d k F))≤(1+t)*E+(1+1/t)*B^2 := by
  have hcorr := correction_small hF (corrTower hF d k) hB he hd
  have hraw := (project_sample F hd).trans_le hE
  have h := mixedEnergy_add (D:=d) (reflectAverage d (sample d F))
    (reflectAverage d (sample d (fun x=>corrFn d k F x-F x))) ht
  have heq : reflectAverage d (coeffs d k F)=fun j=>reflectAverage d (sample d F) j+
      reflectAverage d (sample d (fun x=>corrFn d k F x-F x)) j := by
    rw [←corrSample]
    funext j
    unfold reflectAverage sample
    ring
  refine (marked_average_bound hd _ r).trans ?_
  rw [heq]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hraw (by linarith)) (mul_le_mul_of_nonneg_left hcorr (by positivity)))

#print axioms corrected_marked
end EHReflect.Resolution.K497
