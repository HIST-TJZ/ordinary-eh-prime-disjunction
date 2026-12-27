import EHReflect.GeoBase

/-! Summing test comparisons on the unit simplex, including multiplication by one minus a coordinate. -/
noncomputable section
namespace EHReflect.Resolution.Geo
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {n i N : ℕ} {f c : Parts → ℝ} {B : ℝ}

theorem Dom.overSum {α : Type*} {S : Finset α} {g : α → Parts → ℝ}
    (hc : AllTests c) (h : ∀ j ∈ S, Dom n c B N (g j))
    (hf : Continuous f) (he : ∀ t : Parts, t.length = n+1 → t.sum = 1 →
      f t = ∑ j ∈ S, g j t) : Dom n c B N f := by
  refine ⟨hf,?_⟩
  intro w hl hp hd
  have ht : STest (n+1) (mon w) := by rw [← hl];exact mon_test w
  have ha : ∀ j ∈ S, STest (n+1) (fun t => mon w t * g j t) := fun j hj =>
    ht.mul (continuous_STest (h j hj).cont _)
  have ha' : ∀ j ∈ S, Integrable (fun t => mon w t * g j t) (simplex n 1) :=
    fun j hj => (ha j hj).integrable le_rfl
  have hb' : ∀ j ∈ S, Integrable (fun t => mon w t * g j t*c t) (simplex n 1) :=
    fun j hj => ((ha j hj).mul (hc _)).integrable le_rfl
  have e₁ : (∫ t, mon w t*f t*c t ∂simplex n 1) =
      ∑ j ∈ S, ∫ t, mon w t*g j t*c t ∂simplex n 1 := by
    rw [← integral_finset_sum _ (f:=fun j t => mon w t*g j t*c t) hb']
    apply integral_congr_ae
    filter_upwards [simplex_ae n 1] with t ht'
    rw [he t ht'.1 ht'.2.2,mul_sum,sum_mul]
  have e₂ : (∫ t, mon w t*f t ∂simplex n 1) =
      ∑ j ∈ S, ∫ t, mon w t*g j t ∂simplex n 1 := by
    rw [← integral_finset_sum _ (f:=fun j t => mon w t*g j t) ha']
    apply integral_congr_ae
    filter_upwards [simplex_ae n 1] with t ht'
    rw [he t ht'.1 ht'.2.2,mul_sum]
  rw [e₁,e₂,mul_sum]
  exact sum_le_sum (fun j hj => (h j hj).bound w hl hp hd)

theorem Dom.compl (h : Dom n c B (N+1) f) (hc : AllTests c) (hi : i < n+1) :
    Dom n c B N (fun t => (1-t.getD i 0)*f t) := by
  apply Dom.overSum (S:=(range (n+1)).erase i)
    (g:=fun j t => t.getD j 0*f t) hc
    (fun _ hj => h.byCoord (mem_range.mp (mem_erase.mp hj).2))
    ((continuous_const.sub (parts_coord i)).mul h.cont)
  intro t ht hs
  have hv : (∑ j ∈ range (n+1), t.getD j 0) = 1 := by rw [← ht,coord_sum,hs]
  rw [← sum_mul,sum_erase_eq_sub (mem_range.mpr hi),hv]

theorem Dom.complPow (k : ℕ) (h : Dom n c B (N+k) f) (hc : AllTests c) (hi : i < n+1) :
    Dom n c B N (fun t => (1-t.getD i 0)^k*f t) := by
  induction k generalizing N with
  | zero => simpa only [pow_zero,one_mul,Nat.add_zero] using h
  | succ k ih =>
    have hu := ih (N:=N+1) (h.down (by omega))
    simp_rw [pow_succ',mul_assoc]
    exact hu.compl hc hi

#print axioms Dom.overSum
#print axioms Dom.compl
#print axioms Dom.complPow

end EHReflect.Resolution.Geo
