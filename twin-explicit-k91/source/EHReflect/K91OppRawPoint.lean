import EHReflect.K91BothBatch
import EHReflect.LowerCore91
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Set Moments Resolution.Aux224
open DirectMark224

def oppRaw91 (d rho : ℝ) (w : Pair) : ℝ :=
  if (first w).length=2 ∧ firstVal (first w)∈Ioc d (2*d) ∧ rho≤least (last w) then 1 else 0

def oppSym91 (d rho : ℝ) (x y : Parts) : ℝ :=
  if x.length=2 ∧ (∃ t∈x,t∈Ioc d (2*d)) ∧ rho≤least y then 1 else 0

def oppPay91 (d : ℝ) (x : Parts) :=
  if firstVal x∈Ioc d (2*d) then 1/firstVal x else 0

def oppTest91 (d rho : ℝ) := Test.plain (oppPay91 d) (fun _=>auxLane (2/5)) (fun _=>auxLane rho)

theorem oppRaw_sym91 (X : ℕ) (d rho : ℝ) :
    ((board X).front false).eval (oppRaw91 d rho)≤
      (Mode.direct false).count (board X) (fun Y Z=>oppSym91 d rho (parts (Real.log X) Y) (parts (Real.log X) Z)) := by
  have h : ∀ x y c z, x.Perm c → y.Perm z → oppSym91 d rho x y=oppSym91 d rho c z := by
    intro x y c z h1 h2
    simp only [oppSym91,h1.length_eq,least_perm h2,h1.mem_iff]
  rw [← board_L,← Mode.count_sym (o:=Mode.direct false) trivial (board X) _ h]
  apply Row.mono (Board.front_pos _ _)
  intro z hz
  unfold oppRaw91 oppSym91
  split
  · rename_i H
    have h : ∃ t∈first (((board X).front false).point z), t∈Ioc d (2*d) := by
      obtain ⟨p,q,hp⟩ := List.length_eq_two.mp H.1
      refine ⟨p,by simp [hp],?_⟩
      simpa [hp,firstVal] using H.2.1
    simp only [Mode.row,Mode.a,Mode.c]
    rw [if_pos ⟨H.1,h,H.2.2⟩]
  · simp only [Mode.row,Mode.a,Mode.c]; split <;> norm_num

theorem oppPay_nn91 {d : ℝ} (hd : 0<d) (x : Parts) : 0≤oppPay91 d x := by
  unfold oppPay91
  split
  · exact div_nonneg (by norm_num) (hd.trans (show d<firstVal x from ‹firstVal x∈Ioc d (2*d)›.1)).le
  · exact le_rfl

theorem oppRaw_charge91 {X : ℕ} {d rho : ℝ} (hd : 0<d) (hd' : d≤1/100)
    (hr : 0<rho) (hr' : rho≤1) (hgap : Real.log 3/Real.log X≤1/10) :
    ((board X).front false).eval (oppRaw91 d rho)≤
      (oppTest91 d rho).observed (.direct false) X 1 {1} := by
  refine (oppRaw_sym91 X d rho).trans ?_
  rw [oppTest91,Test.plain_charge,Mode.charge]
  apply Mode.Allowed.count_mono (o:=.direct false) trivial
  intro Y Z hY hZ
  rw [Batch.prefixOne91 hY]
  have hnn : ∀ p∈Y.primeFactors,0≤coord X p*(oppPay91 d [coord X p]*
    ((auxLane (2/5)).actual (Real.log X) (Y/p)*(auxLane rho).actual (Real.log X) Z)) := by
    intro p hp
    exact mul_nonneg (coord_range hY.log_pos (hY.primes_mem hp)).1.le
      (mul_nonneg (oppPay_nn91 hd _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  unfold oppSym91
  split
  · rename_i H
    obtain ⟨t,ht,htr⟩ := H.2.1
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    have hp' : p∈Y.primeFactors := mem_toList.mp hp
    have hD := Nat.dvd_of_mem_primeFactors hp'
    have hR := hY.residual.div hD
    have hcard : Y.primeFactors.card=2 := by simpa only [prime_parts_length] using H.1
    have hTcard : (Y/p).primeFactors.card=1 := by
      rw [Opened.leftover hY.sq hD,show p.primeFactors={p} from (Nat.prime_of_mem_primeFactors hp').primeFactors,
        card_sdiff (singleton_subset_iff.mpr hp'),hcard,Finset.card_singleton]
    have hT := (squarefree_rank_one hR.sq).mp hTcard
    have hs : coord X p+part (Real.log X) (Y/p)=part (Real.log X) Y := by
      rw [coord,←part_mul (Real.log X) (Nat.prime_of_mem_primeFactors hp').pos hT.pos]
      rw [Nat.mul_div_cancel' hD]
    have htotal : 9/10≤part (Real.log X) Y := by linarith only [(abs_le.mp hY.near).1,hgap]
    unfold coord at hs
    have hbig : 2/5≤part (Real.log X) (Y/p) := by linarith only [htotal,hs,htr.2,hd']
    have hA : (auxLane (2/5)).actual (Real.log X) (Y/p)=1 := by
      apply aux_unit (by norm_num)
      intro q hq
      have hq' : q=Y/p := by simpa [hT.primeFactors] using hq
      simpa [hq'] using hbig
    have hB : (auxLane rho).actual (Real.log X) Z=1 := by
      apply aux_unit hr
      intro q hq
      exact (least_ge hr').mp H.2.2 _ (List.mem_map.mpr ⟨q,mem_toList.mpr hq,rfl⟩)
    have hsum := single_le_sum hnn hp'
    have hterm : coord X p*(oppPay91 d [coord X p]*((auxLane (2/5)).actual (Real.log X) (Y/p)*(auxLane rho).actual (Real.log X) Z))=1 := by
      simp only [oppPay91,firstVal,List.getD_cons_zero,coord,if_pos htr,hA,hB,mul_one]
      exact mul_one_div_cancel (hd.trans htr.1).ne'
    rw [hterm] at hsum
    exact hsum
  · exact sum_nonneg hnn
#print axioms oppRaw_charge91
end EHReflect.Arithmetic
