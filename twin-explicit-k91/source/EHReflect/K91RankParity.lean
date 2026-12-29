import EHReflect.K91RankTransfer
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set
open Lower91

def parityRank91 (x y : Pair→Parts) (b v : ℝ) (N : ℕ) (p : Bool) (G : Parts→ℝ) (w : Pair) : ℝ :=
  ∑ n ∈ range N, if decide ((n+1)%2=1)=p then roughRank91 x y b v n G w else 0

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
theorem parityRank_event91 {F : ℝ→ℝ} (hF : GenericShield224.Profile F)
    {a : Parts→ℝ} {x y : Pair→Parts} {b δ C v : ℝ}
    (hf : Family u (samplesGeneric R x y F b δ) C a)
    (hs : unitRows u R x) (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos)
    (hx : ∀ w,0≤(x w).prod) (hb : 0<b) (hb' : b≤1) (hδ : 0<δ)
    (hv : 0<v) (hv' : v≤1) (N : ℕ) (hr : ∀ n<N,50*δ*Four.rankFactor n≤1)
    (p : Bool) {G : Parts→ℝ} (hG : Continuous G) (hGn : ∀ l,0≤G l)
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),(R i).eval (parityRank91 x y b v N p G)≤
      (∑ n∈range N,if decide ((n+1)%2=1)=p then natInt n v 1 (fun l=>G l*a l) else 0)+eps := by
  let e : ℝ := eps/(N+1)
  have he : 0<e := by unfold e;positivity
  have hall : ∀ᶠ i in (u:Filter ι),∀ n∈range N,
      (R i).eval (roughRank91 x y b v n G)≤natInt n v 1 (fun l=>G l*a l)+e :=
    (eventually_all_finset _).mpr fun n hn=>roughRank_event91 hF hf hs hp hx hb hb' hδ hv hv' n (hr n (mem_range.mp hn)) hG hGn he
  filter_upwards [hall] with i hi
  have heval : (R i).eval (parityRank91 x y b v N p G)=
      ∑ n∈range N,if decide ((n+1)%2=1)=p then (R i).eval (roughRank91 x y b v n G) else 0 := by
    unfold Row.eval parityRank91
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    by_cases h : decide ((n+1)%2=1)=p <;> simp [h]
  rw [heval]
  have hsum := sum_le_sum (fun n hn=>show
      (if decide ((n+1)%2=1)=p then (R i).eval (roughRank91 x y b v n G) else 0)≤
      (if decide ((n+1)%2=1)=p then natInt n v 1 (fun l=>G l*a l) else 0)+e from by
    by_cases h : decide ((n+1)%2=1)=p
    · simpa [h] using hi n hn
    · simpa [h] using he.le)
  rw [sum_add_distrib] at hsum
  refine hsum.trans (add_le_add_left ?_ _)
  rw [sum_const,card_range,nsmul_eq_mul]
  have hn : (N:ℝ)/(N+1)≤1 := (div_le_one (by positivity)).2 (by linarith)
  calc
    (N:ℝ)*e = ((N:ℝ)/(N+1))*eps := by unfold e;ring
    _ ≤ eps := mul_le_of_le_one_left heps.le hn
#print axioms parityRank_event91
end EHReflect.Arithmetic.Frozen91
