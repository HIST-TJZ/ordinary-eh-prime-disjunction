import EHReflect.FixedRows
import EHReflect.Unweight
import EHReflect.OrderedColumn
import EHReflect.SieveSquare
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Finset Limit Moments Set
abbrev hRho91 : ℝ := 3/3250
abbrev hWidth91 : ℝ := hRho91/55
abbrev hRanks91 : ℕ := 1085

def hRoughRank91 (x y : Pair→Parts) (b v : ℝ) (n : ℕ) (G : Parts→ℝ) (w : Pair) : ℝ :=
  if (x w).length=n+1 ∧ 2*v≤least (x w) ∧ b≤least (y w) then G (x w) else 0

theorem hRoughRank_nn91 {G : Parts→ℝ} (hG : ∀ l,0≤G l)
    (x y : Pair→Parts) (b v : ℝ) (n : ℕ) (w : Pair) : 0≤hRoughRank91 x y b v n G w := by
  unfold hRoughRank91
  split <;> first | exact hG _ | exact le_rfl

theorem hRoughRank_le91 {b v : ℝ} (hb : 0<b) (hb' : b≤1)
    (hv : 0<v) (hv' : v≤1) (n : ℕ) (x y : Pair→Parts)
    (hxy : Facing x y) {G : Parts→ℝ} (hG : ∀ l,0≤G l) (w : Pair) :
    hRoughRank91 x y b v n G w≤marked x y b n (unweight v n G) w := by
  by_cases h : (x w).length=n+1 ∧ 2*v≤least (x w) ∧ b≤least (y w)
  · rw [hRoughRank91,if_pos h,marked,if_pos h.1,square_rough hb hb' h.2.2,
      mul_one,recover hv hv' h.2.1 h.1 G]
  · rw [hRoughRank91,if_neg h]
    exact marked_nn hxy b n (fun l _=>unweight_nn hv n hG l) w

def hRoughAll91 (x y : Pair→Parts) (b v : ℝ) (N : ℕ) (G : Parts→ℝ) (w : Pair) : ℝ :=
  ∑ n∈range N,hRoughRank91 x y b v n G w

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
theorem limited_rough91 {x y : Pair→Parts} {b δ C v : ℝ}
    (hL : UpperRanks u R x y b (δ-b) (C*b))
    (hs : unitRows u R x) (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos)
    (hxy : Facing x y) (hb : 0<b) (hb' : b≤1) (hδ : 0<δ) (hC : 0≤C)
    (hv : 0<v) (hv' : v≤1) (n : ℕ) (hr : 50*δ*Four.rankFactor n≤1)
    {G : Parts→ℝ} (hG : Continuous G) (hGn : ∀ l,0≤G l) {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),(R i).eval (hRoughRank91 x y b v n G)≤C*natInt n v 1 G+eps := by
  have hl : Limited u (samples R x y b δ n) n C := by
    have hh := hL n
    have hEq : b+(δ-b)=δ := by ring
    rw [hEq,mul_div_cancel_right₀ _ hb.ne'] at hh
    exact hh
  have ht := hl.exact hs hδ hr (unweight v n G) (unweight_cont hv n hG)
    (unweight_nn hv n hGn) eps heps
  have hnat := mul_le_mul_of_nonneg_left (unweight_nat hv hv' n hG hGn) hC
  filter_upwards [hp,ht] with i hip hi
  exact ((Row.mono hip (fun j _=>hRoughRank_le91 hb hb' hv hv' n x y hxy hGn ((R i).point j))).trans hi).trans
    (add_le_add_right hnat eps)

theorem limited_all91 {x y : Pair→Parts} {b δ C v : ℝ}
    (hL : UpperRanks u R x y b (δ-b) (C*b))
    (hs : unitRows u R x) (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos)
    (hxy : Facing x y) (hb : 0<b) (hb' : b≤1) (hδ : 0<δ) (hC : 0≤C)
    (hv : 0<v) (hv' : v≤1) (N : ℕ) (hr : ∀ n<N,50*δ*Four.rankFactor n≤1)
    {G : Parts→ℝ} (hG : Continuous G) (hGn : ∀ l,0≤G l) {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),(R i).eval (hRoughAll91 x y b v N G)≤
      C*(∑ n∈range N,natInt n v 1 G)+eps := by
  let e : ℝ := eps/(N+1)
  have he : 0<e := by unfold e;positivity
  have hall : ∀ᶠ i in (u:Filter ι),∀ n∈range N,
      (R i).eval (hRoughRank91 x y b v n G)≤C*natInt n v 1 G+e :=
    (eventually_all_finset _).mpr fun n hn=>limited_rough91 hL hs hp hxy hb hb' hδ hC hv hv' n (hr n (mem_range.mp hn)) hG hGn he
  filter_upwards [hall] with i hi
  have heval : (R i).eval (hRoughAll91 x y b v N G)=
      ∑ n∈range N,(R i).eval (hRoughRank91 x y b v n G) := by
    unfold Row.eval hRoughAll91
    simp_rw [mul_sum]
    rw [sum_comm]
  rw [heval]
  have hsum := sum_le_sum hi
  rw [sum_add_distrib,←mul_sum] at hsum
  refine hsum.trans (add_le_add_left ?_ _)
  rw [sum_const,card_range,nsmul_eq_mul]
  have hn : (N:ℝ)/(N+1)≤1 := (div_le_one (by positivity)).2 (by linarith)
  calc
    (N:ℝ)*e = ((N:ℝ)/(N+1))*eps := by unfold e;ring
    _ ≤ eps := mul_le_of_le_one_left heps.le hn


#print axioms limited_all91
end EHReflect.Arithmetic.Frozen91
