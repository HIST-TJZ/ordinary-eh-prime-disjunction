import EHReflect.K91IntegerDP
namespace EHReflect.Moments.Coupled
open Finset

def fromScaled91 (A : ℕ→Bool→ℤ) (k : ℕ) (p : Bool) : ℚ := (A k p : ℚ)/scaleInt91
def alphaNum91 (I : ℕ→Bool→ℕ) (k : ℕ) (p : Bool) : ℚ := stepQ91 k p (I k p)

def checkIntRow91 (H : ℕ→ℤ) (I : ℕ→Bool→ℕ) (A C : ℕ→Bool→ℤ) (k : ℕ) (p : Bool) : Prop :=
  I k p ≤ k ∧ 0≤A k p ∧ 0≤A k p+C k p ∧ (Dnum91 k p=0 → 0≤C k p) ∧
  (2*scaleInt91*Pnum91 k p (I k p) +
    ∑ j∈range (k-1), (scaleInt91*|Pnum91 k p (j+1)-Pnum91 k p (I k p)| *tau2Int91 j (k-2-j) +
       2*Pnum91 k p (j+1)*A (k-1-j) (!p)) ≤ 2*Dnum91 k p*A k p) ∧
  (-4*scaleInt91*Pnum91 k p (I k p) +
    ∑ j∈range (k-1), (|Pnum91 k p (j+1)-Pnum91 k p (I k p)| *sig4Int91 H j (k-2-j) +
       4*Pnum91 k p (j+1)*(A (k-1-j) (!p)+C (k-1-j) (!p))) ≤ 4*Dnum91 k p*C k p)

instance (H : ℕ→ℤ) (I : ℕ→Bool→ℕ) (A C : ℕ→Bool→ℤ) (k : ℕ) (p : Bool) :
    Decidable (checkIntRow91 H I A C k p) := by unfold checkIntRow91;infer_instance

theorem intRowSound91 (H : ℕ→ℤ) (I : ℕ→Bool→ℕ) (A C : ℕ→Bool→ℤ) (k : ℕ) (p : Bool)
    (hH : ∀ n≤k, harmonicQ91 n ≤ (H n:ℚ)/scaleInt91)
    (h : checkIntRow91 H I A C k p) :
    checkRowQ91 (alphaNum91 I) (fromScaled91 A) (fromScaled91 C) k p := by
  obtain ⟨hi,hA,hAC,hC0,h1,h2⟩ := h
  let D : ℚ := Dnum91 k p
  let S : ℚ := scaleInt91
  let P : ℕ→ℚ := fun i=>Pnum91 k p i
  have hS : 0<S := by norm_num [S,scaleInt91]
  have hD : 0≤D := by dsimp [D]; exact_mod_cast Dnum_nn91 k p
  have hp (i : ℕ) : 0≤P i := by dsimp [P]; exact_mod_cast Pnum_nn91 k i p
  have ha : alphaNum91 I k p=P (I k p)/D := stepNum_cast91 k _ p hi
  have hstep (j : ℕ) (hj : j∈range (k-1)) :
      stepQ91 k p (j+1)=P (j+1)/D := stepNum_cast91 k _ p (by have:=mem_range.mp hj;omega)
  have hA' : 0≤fromScaled91 A k p := by
    exact div_nonneg (by exact_mod_cast hA) hS.le
  have hAC' : 0≤fromScaled91 A k p+fromScaled91 C k p := by
    unfold fromScaled91
    rw [← add_div]
    exact div_nonneg (by exact_mod_cast hAC) hS.le
  refine ⟨hA',hAC',?_,?_⟩
  · by_cases hz : D=0
    · unfold costAQ91
      rw [ha,hz,div_zero]
      have hzero : (∑ j∈range (k-1), |stepQ91 k p (j+1)-0| *tauQ91 j (k-2-j))=0 := by
        apply sum_eq_zero
        intro j hj
        rw [hstep j hj,hz,div_zero]
        simp
      have hf : (∑ j∈range (k-1),stepQ91 k p (j+1)*fromScaled91 A (k-1-j) (!p))=0 := by
        apply sum_eq_zero
        intro j hj
        rw [hstep j hj,hz,div_zero,zero_mul]
      rw [hzero,hf]; simpa using hA'
    · have Hd : 0<D := lt_of_le_of_ne hD (Ne.symm hz)
      have H : 2*S*P (I k p)+
            ∑ j∈range (k-1),(S*|P (j+1)-P (I k p)| *(tau2Int91 j (k-2-j):ℚ) +
            2*P (j+1)*(A (k-1-j) (!p):ℚ)) ≤ 2*D*(A k p:ℚ) := by
        dsimp [D,S,P]; exact_mod_cast h1
      unfold costAQ91
      rw [ha,add_assoc,← sum_add_distrib]
      apply le_of_mul_le_mul_left _ (show 0<2*D*S by positivity)
      have hfirst : 2*D*S*(P (I k p)/D)=2*S*P (I k p) := by field_simp; ring
      have hlast : 2*D*S*fromScaled91 A k p=2*D*(A k p:ℚ) := by
        change 2*D*S*((A k p:ℚ)/S)=_
        field_simp
        ring
      have he (j : ℕ) (hj : j∈range (k-1)) :
          2*D*S*(|stepQ91 k p (j+1)-P (I k p)/D| *tauQ91 j (k-2-j) +
               stepQ91 k p (j+1)*fromScaled91 A (k-1-j) (!p)) =
             S*|P (j+1)-P (I k p)| *(tau2Int91 j (k-2-j):ℚ) +
               2*P (j+1)*(A (k-1-j) (!p):ℚ) := by
        rw [hstep j hj,← sub_div,abs_div,abs_of_pos Hd,tau2_cast91]
        unfold fromScaled91
        change _ = _
        field_simp
        ring
      rw [mul_add,hfirst,hlast,mul_sum,sum_congr rfl he]
      exact H
  · by_cases hz : D=0
    · unfold costCQ91
      rw [ha,hz,div_zero,neg_zero]
      have hzero : (∑ j∈range (k-1), |stepQ91 k p (j+1)-0| *sigQ91 j (k-2-j))=0 := by
        apply sum_eq_zero
        intro j hj
        rw [hstep j hj,hz,div_zero]
        simp
      have hf : (∑ j∈range (k-1),stepQ91 k p (j+1)*(fromScaled91 A (k-1-j) (!p)+fromScaled91 C (k-1-j) (!p)))=0 := by
        apply sum_eq_zero
        intro j hj
        rw [hstep j hj,hz,div_zero,zero_mul]
      rw [hzero,hf]
      have hc : 0≤C k p := hC0 (by change (Dnum91 k p:ℚ)=0 at hz; exact_mod_cast hz)
      exact (show 0+0+0≤fromScaled91 C k p by
        simp only [zero_add]
        exact div_nonneg (by exact_mod_cast hc) hS.le)
    · have Hd : 0<D := lt_of_le_of_ne hD (Ne.symm hz)
      have H' : -4*S*P (I k p) +
          ∑ j∈range (k-1), (|P (j+1)-P (I k p)| * (sig4Int91 H j (k-2-j):ℚ) +
            4*P (j+1)*((A (k-1-j) (!p):ℚ)+C (k-1-j) (!p))) ≤ 4*D*(C k p:ℚ) := by
        dsimp [D,S,P]; exact_mod_cast h2
      unfold costCQ91
      rw [ha,add_assoc,← sum_add_distrib]
      apply le_of_mul_le_mul_left _ (show 0<4*D*S by positivity)
      have hfirst : 4*D*S*(-(P (I k p)/D))= -4*S*P (I k p) := by field_simp;ring
      have hlast : 4*D*S*fromScaled91 C k p=4*D*(C k p:ℚ) := by
        change 4*D*S*((C k p:ℚ)/S)=_
        field_simp
        ring
      have he (j : ℕ) (hj : j∈range (k-1)) :
          4*D*S*(|stepQ91 k p (j+1)-P (I k p)/D| *sigQ91 j (k-2-j) +
            stepQ91 k p (j+1)*(fromScaled91 A (k-1-j) (!p)+fromScaled91 C (k-1-j) (!p))) ≤
            |P (j+1)-P (I k p)| *(sig4Int91 H j (k-2-j):ℚ) +
              4*P (j+1)*((A (k-1-j) (!p):ℚ)+C (k-1-j) (!p)) := by
        have hj' := mem_range.mp hj
        have hb := sig4_upper91 H j (k-2-j) (fun n hn=>hH n (by omega))
        push_cast at hb
        change sigQ91 j (k-2-j) ≤ (sig4Int91 H j (k-2-j):ℚ)/(4*S) at hb
        rw [hstep j hj,← sub_div,abs_div,abs_of_pos Hd]
        have heq : 4*D*S*(|P (j+1)-P (I k p)|/D*sigQ91 j (k-2-j) +
            P (j+1)/D*(fromScaled91 A (k-1-j) (!p)+fromScaled91 C (k-1-j) (!p))) =
            |P (j+1)-P (I k p)| *(4*S*sigQ91 j (k-2-j)) +
               4*P (j+1)*((A (k-1-j) (!p):ℚ)+C (k-1-j) (!p)) := by
          unfold fromScaled91
          change _=_
          field_simp
          ring
        rw [heq]
        have HB := (le_div_iff₀ (show 0<4*S by positivity)).mp hb
        rw [mul_comm (sigQ91 j (k-2-j))] at HB
        exact add_le_add_right (mul_le_mul_of_nonneg_left HB (abs_nonneg _)) _
      rw [mul_add,hfirst,hlast,mul_sum]
      exact (add_le_add_left (sum_le_sum he) _).trans H'


end EHReflect.Moments.Coupled
