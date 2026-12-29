import EHReflect.K91MaxPrefixMajor
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Set Moments
open DirectMark224

def rankPartnerGate91 (r : ℕ) (rho : ℝ) (G : ℝ→ℝ) (x y : Parts) :=
  if x.length=r ∧ rho≤least x then (Q G y)^2 else 0

def partnerPay91 (rho T : ℝ) (x : Parts) :=
  if rho≤least x ∧ x.sum≤T then 1/x.prod else 0

def partnerTest91 (rho T w : ℝ) (G : ℝ→ℝ) :=
  Test.plain (partnerPay91 rho T) (fun _=>auxLane w) (fun _=>Lane.squared G)

theorem partnerPay_nn91 {rho T : ℝ} (hrho : 0<rho) (hrho' : rho≤1) (x : Parts) :
    0≤partnerPay91 rho T x := by
  unfold partnerPay91
  split
  · have h : posList x := fun z hz=>hrho.trans_le ((least_ge hrho').mp
      (show rho≤least x from ‹rho≤least x ∧ x.sum≤T›.1) z hz)
    exact div_nonneg (by norm_num) (pos_product h).le
  · exact le_rfl

theorem rankPartner_point91 {X Y Z r : ℕ} {rho w : ℝ} (G : ℝ→ℝ)
    (hY : RealColumn X Y) (hr : 2≤r) (hrho : 0<rho) (hrho' : rho≤1)
    (hw : 0<w) (hroom : (r:ℝ)*w≤9/10) (hgap : Real.log 3/Real.log X≤1/10) :
    ((r-1).factorial:ℝ)*rankPartnerGate91 r rho G (parts (Real.log X) Y) (parts (Real.log X) Z)≤
      prefixSum (Real.log X) (r-1) Y (fun x T=>partnerPay91 rho (((r:ℝ)-1)/r) x*
        ((auxLane w).actual (Real.log X) T*(Lane.squared G).actual (Real.log X) Z)) := by
  let F := fun x T=>partnerPay91 rho (((r:ℝ)-1)/r) x*((auxLane w).actual (Real.log X) T*(Lane.squared G).actual (Real.log X) Z)
  have hF : ∀ x T,0≤F x T := fun x T=>mul_nonneg (partnerPay_nn91 hrho hrho' _)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold rankPartnerGate91
  split
  · rename_i H
    have hcard : Y.primeFactors.card=r := by simpa only [prime_parts_length] using H.1
    apply maxPrefix_lower91 hY hr hcard hF
    intro p hp hmax l hl
    have hD := Nat.dvd_of_mem_primeFactors hp
    have hR := hY.residual.div hD
    have hT : 0<Y/p := Nat.pos_of_ne_zero hR.sq.ne_zero
    have hP : p.Prime := Nat.prime_of_mem_primeFactors hp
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
    have hhead : w≤coord X p := by
      by_contra! h
      exact (not_lt_of_ge (hroom.trans hnear |>.trans hmaxsum)) (mul_lt_mul_of_pos_left h hRpos)
    have hA : (auxLane w).actual (Real.log X) p=1 := by
      apply aux_unit hw
      intro q hq
      have hq' : q=p := by simpa [hP.primeFactors] using hq
      simpa [hq'] using hhead
    have hR1 : 0≤(r:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast (by omega : 1≤r))
    have hsum' : (digits (Real.log X) l).sum≤((r:ℝ)-1)/r := by
      rw [digits_sum hY.log_pos hl hR.sq]
      apply (le_div_iff₀ hRpos).mpr
      have h := mul_le_mul_of_nonneg_left hY.part_le hR1
      nlinarith only [h,hmaxsum,hpart]
    have hrough : rho≤least (digits (Real.log X) l) := by
      apply (least_ge hrho').mpr
      intro a ha
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
      have hq' := (orders_mem.mp hl).mem_iff.mp hq
      have hqY := hR.primes_mem (mem_toList.mp hq')
      have hqY' : q∈Y.primeFactors := by
        have HH := Opened.leftover hY.sq hD
        exact (mem_sdiff.mp (HH ▸ mem_toList.mp hq')).1
      rw [digit_eq hY.log_pos (orders_prime hl hq)]
      exact (least_ge hrho').mp H.2 _ (List.mem_map.mpr ⟨q,mem_toList.mpr hqY',rfl⟩)
    have hpos := digits_prod (Real.log X) l
    dsimp [F,partnerPay91]
    rw [if_pos ⟨hrough,hsum'⟩,hA,one_mul,←mul_assoc,mul_one_div_cancel hpos.ne',one_mul]
    exact le_rfl
  · rw [mul_zero]
    rw [prefix_words hY.sq]
    exact sum_nonneg fun l _=>mul_nonneg (digits_prod _ _).le (hF _ _)

theorem rankPartner_charge91 {X r : ℕ} {rho w : ℝ} {o : Mode} (ho : o.Allowed) (G : ℝ→ℝ)
    (hr : 2≤r) (hrho : 0<rho) (hrho' : rho≤1)
    (hw : 0<w) (hroom : (r:ℝ)*w≤9/10) (hgap : Real.log 3/Real.log X≤1/10) :
    ((r-1).factorial:ℝ)*(o.row (board X)).eval (fun z=>rankPartnerGate91 r rho G (o.a z) (o.c z))≤
      (partnerTest91 rho (((r:ℝ)-1)/r) w G).observed o X (r-1) {1} := by
  rw [Mode.count_sym (o:=o) ho _ _ (fun _ _ _ _ h h'=>by simp [rankPartnerGate91,h.length_eq,least_perm h,Q_perm h']),board_L]
  rw [partnerTest91,Test.plain_charge,Mode.charge]
  have hmul : ((r-1).factorial:ℝ)*o.count (board X) (fun Y Z=>rankPartnerGate91 r rho G (parts (Real.log X) Y) (parts (Real.log X) Z)) =
      o.count (board X) (fun Y Z=>((r-1).factorial:ℝ)*rankPartnerGate91 r rho G (parts (Real.log X) Y) (parts (Real.log X) Z)) := by
    unfold Mode.count
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro n _
    ring
  rw [hmul]
  exact ho.count_mono (fun Y Z hY _=>rankPartner_point91 G hY hr hrho hrho' hw hroom hgap)
#print axioms rankPartner_charge91
end EHReflect.Arithmetic
