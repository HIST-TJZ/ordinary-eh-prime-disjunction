import EHReflect.Frozen91
import EHReflect.Unweight
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set
open Lower91

theorem profile_rough91 {F : ℝ→ℝ} (hF : GenericShield224.Profile F)
    {b : ℝ} (hb : 0<b) (hb' : b≤1) {l : Parts} (hl : b≤least l) :
    Q (rescale b F) l=1 := by
  rw [Q_rough hb (fun x hx=>show rescale b F x=0 from hF.ends _ ((one_le_div hb).mpr hx))
    ((least_ge hb').mp hl),rescale,zero_div,hF.unit]

theorem dual_unweight91 {a G : Parts→ℝ} (ha : AllTests a)
    (hn : ∀ l,0≤a l) (hG : Continuous G) (hGn : ∀ l,0≤G l)
    {v : ℝ} (hv : 0<v) (hv' : v≤1) (n : ℕ) :
    dual n a (unweight v n G)≤natInt n v 1 (fun l=>G l*a l) := by
  have hc : Continuous (inverseWeight v n) :=
    (ramp_cont v).div (continuous_const.max List.continuous_prod)
      (fun _ => (lt_of_lt_of_le (pow_pos hv (n+1)) (le_max_left _ _)).ne')
  unfold dual natInt
  have he : (fun l=>a l*unweight v n G l)=fun l=>(inverseWeight v n l*(G l*a l))/((n+1).factorial:ℝ) := by
    funext l;unfold unweight;ring
  rw [he,integral_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hleft : STest (n+1) (fun l=>inverseWeight v n l*(G l*a l)) :=
    (continuous_STest hc _).mul ((continuous_STest hG _).mul (ha _))
  have hright : STest (n+1) (fun l=>density v l*(G l*a l)) :=
    (density_test hv _).mul ((continuous_STest hG _).mul (ha _))
  apply integral_mono_ae (hleft.integrable le_rfl) (hright.integrable le_rfl)
  filter_upwards [simplex_ae n 1] with l hl
  exact mul_le_mul_of_nonneg_right (inverse_le hv hv' hl.1) (mul_nonneg (hGn _) (hn _))

def roughRank91 (x y : Pair→Parts) (b v : ℝ) (n : ℕ) (G : Parts→ℝ) (w : Pair) : ℝ :=
  if (x w).length=n+1 ∧ 2*v≤least (x w) ∧ b≤least (y w) then G (x w) else 0

theorem roughRank_le91 {F : ℝ→ℝ} (hF : GenericShield224.Profile F)
    {b v : ℝ} (hb : 0<b) (hb' : b≤1) (hv : 0<v) (hv' : v≤1)
    (n : ℕ) (x y : Pair→Parts)
    (hx : ∀ w,0≤(x w).prod) {G : Parts→ℝ} (hG : ∀ l,0≤G l) (w : Pair) :
    roughRank91 x y b v n G w≤ markedGeneric x y F b n (unweight v n G) w := by
  by_cases h : (x w).length=n+1 ∧ 2*v≤least (x w) ∧ b≤least (y w)
  · rw [roughRank91,if_pos h,markedGeneric,selectRank,if_pos h.1,profile_rough91 hF hb hb' h.2.2,
      one_pow,mul_one,recover hv hv' h.2.1 h.1 G]
  · rw [roughRank91,if_neg h,markedGeneric,selectRank]
    split
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx _))
          (unweight_nn hv n hG _)) (sq_nonneg _)
    · exact le_rfl

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
theorem roughRank_event91 {F : ℝ→ℝ} (hF : GenericShield224.Profile F)
    {a : Parts→ℝ} {x y : Pair→Parts} {b δ C v : ℝ}
    (hf : Family u (samplesGeneric R x y F b δ) C a)
    (hs : unitRows u R x) (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos)
    (hx : ∀ w,0≤(x w).prod) (hb : 0<b) (hb' : b≤1) (hδ : 0<δ)
    (hv : 0<v) (hv' : v≤1) (n : ℕ) (hr : 50*δ*Four.rankFactor n≤1)
    {G : Parts→ℝ} (hG : Continuous G) (hGn : ∀ l,0≤G l)
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),(R i).eval (roughRank91 x y b v n G)≤natInt n v 1 (fun l=>G l*a l)+eps := by
  have ht := exact_rank hf hs hδ hr (unweight_cont hv n hG)
  have hh := dual_unweight91 hf.tests (fun l=>(hf.bounds l).1) hG hGn hv hv' n
  have hlim := ht.eventually (gt_mem_nhds (hh.trans_lt (lt_add_of_pos_right _ heps)))
  filter_upwards [hp,hlim] with i hi hi'
  exact (Row.mono hi (fun j _=>roughRank_le91 hF hb hb' hv hv' n x y hx hGn ((R i).point j))).trans hi'.le
#print axioms profile_rough91
#print axioms dual_unweight91
#print axioms roughRank_event91
end EHReflect.Arithmetic.Frozen91
