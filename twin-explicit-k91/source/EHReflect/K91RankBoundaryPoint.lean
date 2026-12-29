import EHReflect.K91MaxPrefixMajor
import EHReflect.K91BoundaryCoreMerged
import EHReflect.K91SmallMarkPoint
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Set Moments
open DirectMark224
set_option maxHeartbeats 60000
set_option synthInstance.maxHeartbeats 12000

theorem boundaryPoint91 {X Y Z r : ℕ} {rho w : ℝ} (s : Bool) (G : ℝ→ℝ)
    (hY : RealColumn X Y) (hr : 2≤r) (hrho : 0<rho) (hrho' : rho≤1)
    (hw : 0<w) (hhead : (r:ℝ)*w≤9/10) (hsmall : (r:ℝ)*rho<9/10)
    (hgap : Real.log 3/Real.log X≤1/10) :
    ((r-1).factorial:ℝ)*rankBoundary91 r rho s G (parts (Real.log X) Y) (parts (Real.log X) Z)≤
      prefixSum (Real.log X) (r-1) Y (fun x T=>boundaryPay91 (((r:ℝ)-1)/r) rho s x*
        ((auxLane w).actual (Real.log X) T*boundaryTarget91 rho s G X Z)) := by
  let F := fun x T=>boundaryPay91 (((r:ℝ)-1)/r) rho s x*
        ((auxLane w).actual (Real.log X) T*boundaryTarget91 rho s G X Z)
  have hTar : 0≤boundaryTarget91 rho s G X Z := by unfold boundaryTarget91;split <;> first | exact abs_nonneg _ | split <;> positivity
  have hF : ∀ x T,0≤F x T := fun x T=>mul_nonneg (boundaryPay_nn91 _ _ _ _)
    (mul_nonneg (sq_nonneg _) hTar)
  by_cases H : (parts (Real.log X) Y).length=r ∧ (if s then least (parts (Real.log X) Y)<rho else least (parts (Real.log X) Z)<rho)
  · rw [rankBoundary91,if_pos H]
    have hcard : Y.primeFactors.card=r := by simpa only [prime_parts_length] using H.1
    apply maxPrefix_lower91 hY hr hcard hF
    intro p hp hmax l hl
    have hD := Nat.dvd_of_mem_primeFactors hp
    have hR := hY.residual.div hD
    have hT : 0<Y/p := Nat.pos_of_ne_zero hR.sq.ne_zero
    have hP := Nat.prime_of_mem_primeFactors hp
    have hpart : coord X p+part (Real.log X) (Y/p)=part (Real.log X) Y := by
      rw [coord,←part_mul (Real.log X) hP.pos hT,Nat.mul_div_cancel' hD]
    have hsum : part (Real.log X) Y=∑ q∈Y.primeFactors,coord X q := by
      unfold coord
      rw [←part_product _ _ (fun p hp=>Nat.prime_of_mem_primeFactors hp),Nat.prod_primeFactors_of_squarefree hY.sq]
    have hmaxsum : part (Real.log X) Y≤(r:ℝ)*coord X p := by
      rw [hsum,←hcard,←nsmul_eq_mul,←sum_const]
      exact sum_le_sum hmax
    have hnear : 9/10≤part (Real.log X) Y := by linarith only [(abs_le.mp hY.near).1,hgap]
    have hRpos : 0<(r:ℝ) := by exact_mod_cast (by omega : 0<r)
    have hbig : rho<coord X p := (mul_lt_mul_left hRpos).mp (hsmall.trans_le (hnear.trans hmaxsum))
    have hwP : w≤coord X p := (mul_le_mul_left hRpos).mp (hhead.trans (hnear.trans hmaxsum))
    have hA : (auxLane w).actual (Real.log X) p=1 := by
      apply aux_unit hw
      intro q hq
      have hq' : q=p := by simpa [hP.primeFactors] using hq
      simpa [hq'] using hwP
    have hR1 : 0≤(r:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast (by omega : 1≤r))
    have hsum' : (digits (Real.log X) l).sum≤((r:ℝ)-1)/r := by
      rw [digits_sum hY.log_pos hl hR.sq]
      apply (le_div_iff₀ hRpos).mpr
      have h := mul_le_mul_of_nonneg_left hY.part_le hR1
      nlinarith only [h,hmaxsum,hpart]
    have hprefix : (if s then least (digits (Real.log X) l)<rho else True) := by
      cases s
      · trivial
      · change least (digits (Real.log X) l)<rho
        by_contra hn
        have h : rho≤least (digits (Real.log X) l) := le_of_not_gt hn
        have hh : rho≤least (parts (Real.log X) Y) := by
          apply (least_ge hrho').mpr
          intro t ht
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
          have hq' := mem_toList.mp hq
          by_cases he : q=p
          · subst q;exact hbig.le
          · have hq0 : q∈(Y/p).primeFactors := by
              rw [Opened.leftover hY.sq hD,hP.primeFactors]
              exact mem_sdiff.mpr ⟨hq',by simpa using he⟩
            exact (least_ge hrho').mp h _ ((digits_perm hY.log_pos hl).mem_iff.mpr
              (List.mem_map.mpr ⟨q,mem_toList.mpr hq0,rfl⟩))
        exact (not_lt_of_ge hh) H.2
    have hpay : boundaryPay91 (((r:ℝ)-1)/r) rho s (digits (Real.log X) l)=1 :=
      if_pos ⟨hsum',hprefix⟩
    have hEq : boundaryTarget91 rho s G X Z=|sieve (Real.log X) G Z| := by
      cases s
      · exact if_pos H.2
      · rfl
    have hparts : (parts (Real.log X) Y).prod=
        coord X p*(digits (Real.log X) l).prod := by
      have ho : p::l∈orders Y := by
        apply in_orders hY.sq
        · intro q hq;rcases List.mem_cons.mp hq with rfl|hq
          · exact hP
          · exact orders_prime hl hq
        · rw [List.prod_cons,order_prod hl hR.sq,Nat.mul_div_cancel' hD]
      rw [←(digits_perm hY.log_pos ho).prod_eq]
      simp [digits,digit_eq hY.log_pos hP,coord]
    dsimp [F]
    rw [hpay,hA,hEq,one_mul,one_mul,hparts]
    have hp' := (coord_range hY.log_pos (hY.primes_mem hp)).2
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (digits_prod _ _).le hp') (abs_nonneg _)
  · rw [rankBoundary91,if_neg H,mul_zero,prefix_words hY.sq]
    exact sum_nonneg fun l _=>mul_nonneg (digits_prod _ _).le (hF _ _)

#print axioms boundaryPoint91
end EHReflect.Arithmetic
