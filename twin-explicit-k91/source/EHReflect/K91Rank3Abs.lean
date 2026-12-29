import EHReflect.K91MaxPrefixMajor
import EHReflect.K91BoundaryCoreMerged
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Set Finset Filter Topology Moments
open DirectMark224 Resolution.Aux224

def anyRankAbs91 (r : ℕ) (G : ℝ→ℝ) (x y : Parts) :=
  if x.length=r then x.prod*|Q G y| else 0

theorem anyRank_charge91 {X r : ℕ} {w rho : ℝ} {o : Mode} (ho : o.Allowed) (G : ℝ→ℝ)
    (hr : 2≤r) (hw : 0<w) (hhead : (r:ℝ)*w≤9/10) (hgap : Real.log 3/Real.log X≤1/10) :
    ((r-1).factorial:ℝ)*(o.row (board X)).eval (fun z=>anyRankAbs91 r G (o.a z) (o.c z))≤
      o.charge X (r-1) (fun x T Z=>boundaryPay91 (((r:ℝ)-1)/r) rho false x*
        ((auxLane w).actual (Real.log X) T*|sieve (Real.log X) G Z|)) := by
  rw [Mode.count_sym (o:=o) ho _ _ (fun _ _ _ _ h h'=>by simp [anyRankAbs91,h.length_eq,h.prod_eq,Q_perm h']),board_L,Mode.charge]
  have hmul : ((r-1).factorial:ℝ)*o.count (board X) (fun Y Z=>anyRankAbs91 r G (parts (Real.log X) Y) (parts (Real.log X) Z)) =
      o.count (board X) (fun Y Z=>((r-1).factorial:ℝ)*anyRankAbs91 r G (parts (Real.log X) Y) (parts (Real.log X) Z)) := by
    unfold Mode.count
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro n _
    ring
  rw [hmul]
  apply ho.count_mono
  intro Y Z hY hZ
  let F := fun x T=>boundaryPay91 (((r:ℝ)-1)/r) rho false x*
        ((auxLane w).actual (Real.log X) T*|sieve (Real.log X) G Z|)
  have hF : ∀ x T,0≤F x T := fun x T=>mul_nonneg (boundaryPay_nn91 _ _ _ _) (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  unfold anyRankAbs91
  split
  · rename_i H
    have hcard : Y.primeFactors.card=r := by simpa only [prime_parts_length] using H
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
    have hA : (auxLane w).actual (Real.log X) p=1 := by
      apply aux_unit hw
      intro q hq
      have hq' : q=p := by simpa [hP.primeFactors] using hq
      rw [hq']
      by_contra! h
      have H := mul_lt_mul_of_pos_left h hRpos
      linarith only [H,hhead,hnear,hmaxsum]
    have hR1 : 0≤(r:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast (by omega : 1≤r))
    have hsum' : (digits (Real.log X) l).sum≤((r:ℝ)-1)/r := by
      rw [digits_sum hY.log_pos hl hR.sq]
      apply (le_div_iff₀ hRpos).mpr
      have h := mul_le_mul_of_nonneg_left hY.part_le hR1
      nlinarith only [h,hmaxsum,hpart]
    have hpay : boundaryPay91 (((r:ℝ)-1)/r) rho false (digits (Real.log X) l)=1 :=
      if_pos ⟨hsum',trivial⟩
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
    rw [hpay,hA,one_mul,one_mul,hparts]
    have hp' := (coord_range hY.log_pos (hY.primes_mem hp)).2
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (digits_prod _ _).le hp') (abs_nonneg _)
  · rw [mul_zero,prefix_words hY.sq]
    exact sum_nonneg fun l _=>mul_nonneg (digits_prod _ _).le (hF _ _)
#print axioms anyRank_charge91
end EHReflect.Arithmetic
