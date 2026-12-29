import EHReflect.FrozenMask91
import EHReflect.MaskSmallBound91
import EHReflect.K91HybridResidual
noncomputable section
namespace EHReflect.MaskFourier91
open EHReflect.Arithmetic.Hybrid91 EHReflect.Resolution.K91Hybrid
open EHReflect.Arithmetic.Frozen91 (qH)
open MeasureTheory Filter Set
set_option maxHeartbeats 600000

def Hscaled (b x : ℝ) := Heven (x/b)
def Hresidual (b x : ℝ) := profile (x/b)-baseG (20/b) x

theorem Hscaled_eq {b x : ℝ} (hb : 0<b) (hx : 0≤x) : Hscaled b x=Hresidual b x := by
  unfold Hscaled Hresidual Heven
  have hfl : 0≤x/b := div_nonneg hx hb.le
  have hz : Hpos (-(x/b))=0 := by rw [←Hj0];exact Hj_nonpos_zero (by decide) (neg_nonpos.mpr hfl)
  rw [hz,add_zero,profile_split hfl]
  have he : expG (x/b)=baseG (20/b) x := by
    unfold expG baseG ExpP
    congr 1 <;> congr 1 <;> ring
  rw [he]
  ring

theorem diff_congr_pos {F G : ℝ→ℝ} (h : ∀ x≥0,F x=G x) {l : Parts}
    (hl : ∀ x∈l,0≤x) {x : ℝ} (hx : 0≤x) : diff l F x=diff l G x := by
  induction l generalizing x with
  | nil => exact h x hx
  | cons a l ih =>
    have hh:=List.forall_mem_cons.mp hl
    rw [diff_cons,diff_cons,ih hh.2 hx,ih hh.2 (add_nonneg hx hh.1)]

theorem Hscaled_Q {b : ℝ} (hb : 0<b) {l : Parts} (hl : ∀ x∈l,0≤x) :
    Q (Hscaled b) l=Q (Hresidual b) l :=
  diff_congr_pos (fun x hx=>Hscaled_eq hb hx) hl le_rfl

theorem Exp40_Q (b : ℝ) (l : Parts) : Q (ExpP (2*(20/b))) l=expoQ b l := by
  rw [Q_exp]
  unfold expoQ
  congr 1
  apply List.map_congr_left
  intro x hx
  congr 1
  congr 1
  ring

def Wbig (b : ℝ) (l : Parts) := (l.map fun x=>Real.exp (-(20*x/b))).sum

theorem H4_split {b : ℝ} (hb : 0<b) {l r : Parts} (hl : ∀ x∈l,0≤x)
    (hr : ∀ x∈r,b<x) :
    (Q (Hresidual b) (l++r))^4≤8*(Q (Hscaled b) l)^4+648*(expoQ b l)^4*(Wbig b r)^4 := by
  have hF : ∀ t≥b,profile (t/b)=0 := by
    intro t ht
    exact profile_ends _ ((le_div_iff₀ hb).mpr (by simpa using ht))
  have h := Q_H_fourth (F:=fun x=>profile (x/b)) (lam:=20/b) (l:=l) (r:=r)
    (by positivity) hb.le hF hl (fun x hx=>(hr x hx).le)
  change (Q (Hresidual b) (l++r))^4≤8*(Q (Hresidual b) l)^4+648*(Q (ExpP (2*(20/b))) l)^4*((r.map (fun a=>Real.exp (- (20/b)*a))).sum)^4 at h
  rw [←Hscaled_Q hb hl, Exp40_Q] at h
  have he : (r.map (fun a=>Real.exp (-(20/b)*a))).sum=Wbig b r := by
    unfold Wbig
    congr 1
    apply List.map_congr_left
    intro x hx
    congr 1
    ring
  rwa [he] at h

#print axioms H4_split
end EHReflect.MaskFourier91
