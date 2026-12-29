import EHReflect.H4Pending91
import EHReflect.MaskBigAtoms91
import EHReflect.MaskInvRenew91
noncomputable section
namespace EHReflect.MaskFourier91
open EHReflect.H4Color91 EHReflect.MaskRenewal91
open MeasureTheory Set Filter Finset
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 15000

theorem natInt_pick_integrable91 {n : ℕ} {b s : ℝ} (hb : 0<b) (hs : 0≤s) (hs' : s≤1)
    {G : ℝ→Parts→ℝ} (hG : PickTest (n+1) G) :
    IntervalIntegrable (fun x=>densityAtom b x*natInt n b (s-x) (G x)) volume 0 s := by
  have hT := density_pick_test91 hb hG
  have hi := (headMark_test hT).split_int hs hs'
  have he : (fun x=>densityAtom b x*natInt n b (s-x) (G x))=
      (fun x=>residual n s (headMark (fun x t=>densityAtom b x*density b t*G x t)) x/((n+1).factorial:ℝ)) := by
    funext x
    unfold natInt residual headMark
    simp only [List.getD_cons_zero,List.tail_cons]
    rw [←mul_div_assoc,←integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with l
    ring
  rw [he]
  exact hi.div_const _

theorem decorated_cons_int91 {n : ℕ} {b s : ℝ} (hb : 0<b) (hs : 0≤s) (hs' : s≤1)
    {F : Parts→ℝ} (hf : STest (n+2) F) (hF : SymmetricTest F)
    {g : ℝ→ℝ} (hg : OneTest g) {gs : List (ℝ→ℝ)} (hgs : ∀ j∈gs,OneTest j) :
    IntervalIntegrable (fun x=>densityAtom b x*g x*natInt n b (s-x) (decorated gs (fun t=>F (x::t)))) volume 0 s := by
  have hT : PickTest (n+1) (fun x t=>g x*decorated gs (fun r=>F (x::r)) t) := by
    obtain ⟨A,hA,hA'⟩:=hg.bd
    obtain ⟨B,hB,hB'⟩:=(markedProd_test hgs (n+1)).bd
    obtain ⟨C,hC,hC'⟩:=hf.bd
    rw [show (fun x t=>g x*decorated gs (fun r=>F (x::r)) t)=
      (fun x t=>g x*(markedProd gs t*F (x::t))) from by funext x t;rw [decorated_eq (hF.cons x)]]
    refine ⟨(hg.meas.comp measurable_fst).mul (((markedProd_test hgs (n+1)).meas.comp measurable_snd).mul
      (hf.meas.comp (mcons measurable_fst measurable_snd))),A*(B*C),by positivity,?_⟩
    intro x hx l hl hlbox
    simp only [abs_mul]
    exact mul_le_mul (hA' x hx) (mul_le_mul (hB' l hl hlbox) (hC' _ (by simp [hl]) (hlbox.cons hx)) (abs_nonneg _) hB) (by positivity) hA
  have h := natInt_pick_integrable91 hb hs hs' hT
  convert h using 1
  funext x
  rw [natInt_const_mul]
  ring

def Dsum (N : ℕ) (b s : ℝ) (gs : List (ℝ→ℝ)) (F : Parts→ℝ) := ∑ n∈range N,natInt n b s (decorated gs F)

theorem Dsum_cons91 {N : ℕ} {b s : ℝ} (hb : 0<b) (hs : 0≤s) (hs' : s≤1)
    {F : Parts→ℝ} (hf : ∀ n,STest n F) (hF : SymmetricTest F)
    {g : ℝ→ℝ} (hg : OneTest g) {gs : List (ℝ→ℝ)} (hgs : ∀ j∈gs,OneTest j) :
    Dsum (N+1) b s (g::gs) F=natInt 0 b s (decorated (g::gs) F)+
      ∫ x in (0:ℝ)..s,densityAtom b x*g x*Dsum N b (s-x) gs (fun t=>F (x::t)) := by
  unfold Dsum
  rw [sum_range_succ']
  simp_rw [decorated_cons_natInt91 hb hs hs' (hf _) hF hg hgs]
  rw [←intervalIntegral.integral_finset_sum]
  · simp [mul_sum,add_comm]
  · intro n hn
    exact decorated_cons_int91 hb hs hs' (hf _) hF hg hgs

theorem Dsum_cons_int91 {N : ℕ} {b s : ℝ} (hb : 0<b) (hs : 0≤s) (hs' : s≤1)
    {F : Parts→ℝ} (hf : ∀ n,STest n F) (hF : SymmetricTest F)
    {g : ℝ→ℝ} (hg : OneTest g) {gs : List (ℝ→ℝ)} (hgs : ∀ j∈gs,OneTest j) :
    IntervalIntegrable (fun x=>densityAtom b x*g x*Dsum N b (s-x) gs (fun t=>F (x::t))) volume 0 s := by
  let f := fun n x=>densityAtom b x*g x*natInt n b (s-x) (decorated gs (fun t=>F (x::t)))
  have hAll (T : Finset ℕ) : IntervalIntegrable (fun x=>∑ n∈T,f n x) volume 0 s := by
    classical
    induction T using Finset.induction_on with
    | empty=>simp [intervalIntegrable_const]
    | insert n T hn ih=>
      simp only [sum_insert hn]
      exact (decorated_cons_int91 hb hs hs' (hf _) hF hg hgs).add ih
  convert hAll (range N) using 1
  funext x
  simp [Dsum,f,mul_sum]


#print axioms natInt_pick_integrable91
#print axioms Dsum_cons91
#print axioms Dsum_cons_int91
end EHReflect.MaskFourier91
