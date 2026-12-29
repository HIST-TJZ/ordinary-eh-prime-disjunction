import EHReflect.K91RankActual
import EHReflect.K91FrozenPaid
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set
open Lower91
variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}

theorem expRank_cont91 : Continuous (rankSq (exp91 65)) := by
  unfold rankSq exp91
  exact (Q_cont (Real.continuous_exp.comp (continuous_const.mul continuous_id))).pow 2

theorem expRank_nn91 (l : Parts) : 0≤rankSq (exp91 65) l := sq_nonneg _

theorem reverse_expPaidActual91 (hS : Tendsto S u atTop) (s : Bool) {a : Parts→ℝ}
    (ha : Ready u S (.reverse s d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) a)
    {v B : ℝ} (hv : 0<v) (hv' : v≤1) (N : ℕ) (hN : N≤2167)
    (hB : 0≤B) (hdef : 2*M u S coarse b-a [1]≤B) {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),((board (S i)).switched d).eval
       (parityRank91 (choice s) (choice (!s)) b v N false (rankSq (exp91 65)))≤
       (65/4)*(B+3*90090*rearDelta91)+eps := by
  have h := reverse_parityActual91 hS s ha hv hv' N hN false expRank_cont91 expRank_nn91 heps
  exact h.mono fun i hi=>hi.trans (add_le_add_right (rear_paid91 ha hB hv hdef N) eps)

theorem fine_expPaidActual91 (hS : Tendsto S u atTop) (s : Bool) {a : Parts→ℝ}
    (ha : Ready u S (.direct s) fine f (27/2) (3*f) (26*f) a)
    {v : ℝ} (hv : 0<v) (hv' : v≤1) (N : ℕ) (hN : N≤2167)
    (hbad : a [1]=0) {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),((board (S i)).front s).eval
       (parityRank91 first last f v N true (rankSq (exp91 65)))≤
       (65/4)*(Resolution.K91.DoddR184Sharp:ℝ)+eps := by
  have h := fine_parityActual91 hS s ha hv hv' N hN true expRank_cont91 expRank_nn91 heps
  exact h.mono fun i hi=>hi.trans (add_le_add_right (fine_paid91 ha hv hbad N) eps)

theorem reverse_prodTwoPaidActual91 (hS : Tendsto S u atTop) (s : Bool) {a : Parts→ℝ}
    (ha : Ready u S (.reverse s d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) a)
    {B : ℝ} (hdef : 2*M u S coarse b-a [1]≤B) {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),((board (S i)).switched d).eval
       (rankProd91 (choice s) (choice (!s)) b 1)≤
       (B+3*25*rearDelta91)/12+eps := by
  have h := reverse_prodActual91 hS s ha 1 (Or.inl rfl) heps
  have h2 := (rear_small91 ha).1
  have h2' : integralMom a [1,1]≤B+3*25*rearDelta91 := by linarith only [h2,hdef]
  have H := div_le_div_of_nonneg_right h2' (by norm_num : (0:ℝ)≤12)
  apply h.mono
  intro i hi
  norm_num [ones,weight,Moments.grade,List.sum_replicate,List.replicate_succ] at hi
  exact hi.trans (add_le_add_right H eps)

theorem reverse_prodFourPaidActual91 (hS : Tendsto S u atTop) (s : Bool) {a : Parts→ℝ}
    (ha : Ready u S (.reverse s d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) a)
    {B : ℝ} (hdef : 2*M u S coarse b-a [1]≤B) {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),((board (S i)).switched d).eval
       (rankProd91 (choice s) (choice (!s)) b 3)≤
       (B+3*649*rearDelta91)/120960+eps := by
  have h := reverse_prodActual91 hS s ha 3 (Or.inr rfl) heps
  have h4 := (rear_small91 ha).2
  have h4' : integralMom a [1,1,1,1]≤B+3*649*rearDelta91 := by linarith only [h4,hdef]
  have H := div_le_div_of_nonneg_right h4' (by norm_num : (0:ℝ)≤120960)
  apply h.mono
  intro i hi
  norm_num [ones,weight,Moments.grade,List.sum_replicate,List.replicate_succ] at hi
  exact hi.trans (add_le_add_right H eps)
#print axioms reverse_expPaidActual91
#print axioms fine_expPaidActual91
#print axioms reverse_prodTwoPaidActual91
#print axioms reverse_prodFourPaidActual91
end EHReflect.Arithmetic.Frozen91
