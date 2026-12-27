import EHReflect.GeoSum

/-! A continuous polynomial test approximating the inverse coordinate product without a zero power at any face. -/
noncomputable section
namespace EHReflect.Resolution.Geo
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {n i N M : ℕ} {f c : Parts → ℝ} {B : ℝ}

def geom (M : ℕ) (x : ℝ) := ∑ j ∈ range M, (1-x)^j
def tensor (M : ℕ) (t : Parts) := (t.map (geom M)).prod
def probe (M : ℕ) (t : Parts) := t.prod * (tensor M t)^2

theorem geomCont (M : ℕ) : Continuous (geom M) :=
  continuous_finset_sum _ (fun _ _ => (continuous_const.sub continuous_id).pow _)

theorem tensorCont (M : ℕ) : Continuous (tensor M) := by
  apply parts_cont_chart continuous_id (fun _ t => tensor M t)
  intro a ha
  induction a with
  | nil => exact continuous_const
  | cons x a ih =>
    rw [List.forall_mem_cons] at ha
    simp only [tensor,List.map_cons,List.prod_cons]
    exact ((geomCont M).comp ha.1).mul (ih ha.2)

theorem probeCont (M : ℕ) : Continuous (probe M) :=
  List.continuous_prod.mul ((tensorCont M).pow _)

theorem tensor_eq (M : ℕ) (t : Parts) :
    tensor M t = ∏ i ∈ range t.length, geom M (t.getD i 0) := by
  induction t with
  | nil => simp [tensor]
  | cons x t ih =>
    simp only [tensor] at ih ⊢
    rw [List.map_cons,List.prod_cons,List.length_cons,prod_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero,ih,mul_comm]

theorem Dom.byGeom (h : Dom n c B (N+M) f) (hc : AllTests c) (hi : i < n+1) :
    Dom n c B N (fun t => geom M (t.getD i 0)*f t) := by
  apply Dom.overSum (S:=range M) (g:=fun j t => (1-t.getD i 0)^j*f t) hc
    (fun j hj => Dom.complPow j (h.down (by have := mem_range.mp hj;omega)) hc hi)
    (((geomCont M).comp (parts_coord i)).mul h.cont)
  intro t _ _
  exact Finset.sum_mul (range M) (fun j => (1-t.getD i 0)^j) (f t)

theorem Dom.byRange (s : ℕ) (h : Dom n c B (N+s*M) f) (hc : AllTests c) (hs : s ≤ n+1) :
    Dom n c B N (fun t => (∏ i ∈ range s, geom M (t.getD i 0))*f t) := by
  induction s generalizing N with
  | zero => simpa using h
  | succ s ih =>
    have hu := ih (N:=N+M) (h.down (by rw [Nat.succ_mul];omega)) (by omega)
    have hv := hu.byGeom (M:=M) (N:=N) hc (by omega : s < n+1)
    simp only [prod_range_succ,mul_comm _ (geom M _),mul_assoc]
    exact hv

theorem Dom.byTensor (h : Dom n c B (N+(n+1)*M) f) (hc : AllTests c) :
    Dom n c B N (fun t => tensor M t * f t) := by
  have hh := Dom.byRange (n+1) h hc le_rfl
  refine ⟨(tensorCont M).mul h.cont,?_⟩
  intro w hl hp hd
  have h₁ := hh.bound w hl hp hd
  have he : ∀ᵐ t ∂simplex n 1, tensor M t = ∏ i ∈ range (n+1), geom M (t.getD i 0) := by
    filter_upwards [simplex_ae n 1] with t ht
    rw [tensor_eq,ht.1]
  refine le_trans ?_ (h₁.trans_eq (congrArg (fun x => B*x) ?_))
  · exact (integral_congr_ae (he.mono fun t ht => by simp only [ht])).le
  · exact integral_congr_ae (he.mono fun t ht => by simp only [ht])

#print axioms probeCont
#print axioms Dom.byGeom
#print axioms Dom.byTensor

end EHReflect.Resolution.Geo
