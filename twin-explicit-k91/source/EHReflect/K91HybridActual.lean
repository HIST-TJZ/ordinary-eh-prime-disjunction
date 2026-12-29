import EHReflect.K91HybridPoint
noncomputable section
namespace EHReflect.Resolution.K91Hybrid
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
def coarseTest (F : ℝ→ℝ) (b : ℝ) (w : Pair) : ℝ := Q (fun x=>F (x/b)) (last w)
def residualTest (F : ℝ→ℝ) (b lam : ℝ) (w : Pair) : ℝ :=
  Q (fun x=>F (x/b)-baseG (lam/b) x) (last w)

theorem split_coarse (F : ℝ→ℝ) (b lam : ℝ) (w : Pair) :
    coarseTest F b w=Q (baseG (lam/b)) (last w)+residualTest F b lam w := by
  unfold coarseTest residualTest Q
  rw [diff_sub]
  ring

theorem hybrid_actual {β : Type*} {R : Row β Pair}
    (hp : R.Pos) {F : ℝ→ℝ} {χ P : Pair→ℝ} {b lam W : ℝ}
    (hb : 0<b) (hlam : 0≤lam) (hW : 0<W)
    (hχ : ∀ w,0≤χ w) (hP : ∀ w,0≤P w) :
    R.eval (fun w=>χ w*(6*P w*(coarseTest F b w)^2))≤
      (3/2)*R.eval (fun w=>χ w*(6*P w))+
      3*W*R.eval (fun w=>χ w*(6*P w*P w))+
      (6/W)*R.eval (fun w=>χ w*(residualTest F b lam w)^4) := by
  simp_rw [split_coarse F b lam]
  apply hybrid_sum hp hW hχ hP
  intro w
  apply Q_G_bound (div_nonneg hlam hb.le)
  intro t ht
  exact (w.2.2 t ht).le

theorem fixedHybridActual {β : Type*} {R : Row β Pair}
    (hp : R.Pos) {F : ℝ→ℝ} {χ P : Pair→ℝ} {b lam : ℝ}
    (hb : 0<b) (hlam : 0≤lam)
    (hχ : ∀ w,0≤χ w) (hP : ∀ w,0≤P w) :
    R.eval (fun w=>χ w*(6*P w*(coarseTest F b w)^2))≤
      (3/2)*R.eval (fun w=>χ w*(6*P w))+
      3*(2:ℝ)^59*R.eval (fun w=>χ w*(6*P w*P w))+
      (6/(2:ℝ)^59)*R.eval (fun w=>χ w*(residualTest F b lam w)^4) :=
  hybrid_actual hp hb hlam (by positivity) hχ hP
#print axioms hybrid_actual
#print axioms fixedHybridActual
end EHReflect.Resolution.K91Hybrid
