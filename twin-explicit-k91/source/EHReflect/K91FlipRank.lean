import EHReflect.K91FlipActual
import EHReflect.K91RankGate
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set

theorem old_roughRank_le91 {b v : ℝ} (hb : 0<b) (hb' : b≤1)
    (hv : 0<v) (hv' : v≤1) (n : ℕ) (x y : Pair→Parts)
    (hxy : Facing x y) {G : Parts→ℝ} (hG : ∀ l,0≤G l) (w : Pair) :
    roughRank91 x y b v n G w≤ marked x y b n (unweight v n G) w := by
  by_cases h : (x w).length=n+1 ∧ 2*v≤least (x w) ∧ b≤least (y w)
  · rw [roughRank91,if_pos h,marked,if_pos h.1,square_rough hb hb' h.2.2,
      mul_one,recover hv hv' h.2.1 h.1 G]
  · rw [roughRank91,if_neg h]
    exact marked_nn hxy b n (fun l _=>unweight_nn hv n hG l) w

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
theorem old_roughRank_event91 {a : Parts→ℝ} {x y : Pair→Parts} {b δ C v : ℝ}
    (hf : Family u (samples R x y b δ) C a)
    (hs : unitRows u R x) (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos)
    (hxy : Facing x y) (hb : 0<b) (hb' : b≤1) (hδ : 0<δ)
    (hv : 0<v) (hv' : v≤1) (n : ℕ) (hr : 50*δ*Four.rankFactor n≤1)
    {G : Parts→ℝ} (hG : Continuous G) (hGn : ∀ l,0≤G l)
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),(R i).eval (roughRank91 x y b v n G)≤natInt n v 1 (fun l=>G l*a l)+eps := by
  have ht := hf.exact hs hδ hr _ (unweight_cont hv n hG)
  have hh := dual_unweight91 hf.tests (fun l=>(hf.bounds l).1) hG hGn hv hv' n
  have hlim := ht.eventually (gt_mem_nhds (hh.trans_lt (lt_add_of_pos_right _ heps)))
  filter_upwards [hp,hlim] with i hi hi'
  exact (Row.mono hi (fun j _=>old_roughRank_le91 hb hb' hv hv' n x y hxy hGn ((R i).point j))).trans hi'.le

theorem old_parityRank_event91 {a : Parts→ℝ} {x y : Pair→Parts} {b δ C v : ℝ}
    (hf : Family u (samples R x y b δ) C a)
    (hs : unitRows u R x) (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos)
    (hxy : Facing x y) (hb : 0<b) (hb' : b≤1) (hδ : 0<δ)
    (hv : 0<v) (hv' : v≤1) (N : ℕ) (hr : ∀ n<N,50*δ*Four.rankFactor n≤1)
    (p : Bool) {G : Parts→ℝ} (hG : Continuous G) (hGn : ∀ l,0≤G l)
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),(R i).eval (parityRank91 x y b v N p G)≤
      (∑ n∈range N,if decide ((n+1)%2=1)=p then natInt n v 1 (fun l=>G l*a l) else 0)+eps := by
  let e : ℝ := eps/(N+1)
  have he : 0<e := by unfold e;positivity
  have hall : ∀ᶠ i in (u:Filter ι),∀ n∈range N,
      (R i).eval (roughRank91 x y b v n G)≤natInt n v 1 (fun l=>G l*a l)+e :=
    (eventually_all_finset _).mpr fun n hn=>old_roughRank_event91 hf hs hp hxy hb hb' hδ hv hv' n (hr n (mem_range.mp hn)) hG hGn he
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

theorem flip_expPaidActual91 {u : Ultrafilter ℕ} {S : ℕ→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hbad : ∀ i, Bad (S i))
    {v : ℝ} (hv : 0<v) (hv' : v≤1) (N : ℕ) (hN : N≤2167) {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ℕ),((board (S i)).front false).eval
       (parityRank91 last first flipB91 v N true (rankSq (exp91 65)))≤
       (65/4)*flipDodd91+eps := by
  obtain ⟨a,ha,hc,h0⟩ := flip_ready91 he hS hbad
  have hr : ∀ n<N,50*flipB91*Four.rankFactor n≤1 := by
    intro n hn
    have hq : Four.rankFactor n≤2167 := by
      rw [Four.rankFactor]
      exact_mod_cast ((Nat.succ_le_of_lt hn).trans hN)
    calc
      _ ≤ 50*flipB91*2167 := mul_le_mul_of_nonneg_left hq (by norm_num [flipB91,Path.rad])
      _ ≤ 1 := by norm_num [flipB91,Path.rad]
  have h := old_parityRank_event91 ha (Board.front_other (E:=fun i=>board (S i)) hS false)
    (Eventually.of_forall fun i=>Board.front_pos (board (S i)) false) reverseFacing
    (by norm_num [flipB91,Path.rad]) (by norm_num [flipB91,Path.rad]) (by norm_num [flipB91,Path.rad])
    hv hv' N hr true expRank_cont91 expRank_nn91 heps
  exact h.mono fun i hi=>hi.trans (add_le_add_right (flip_paid91 hc (fun l=>(ha.bounds l).1) h0 hv N) eps)
#print axioms old_parityRank_event91
#print axioms flip_expPaidActual91
end EHReflect.Arithmetic.Frozen91
