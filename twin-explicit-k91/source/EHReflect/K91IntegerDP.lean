import EHReflect.K91RationalDP
namespace EHReflect.Moments.Coupled
open Finset

def qNum91 (i : ℕ) : ℤ := if i=0 then 0 else 2^i-2
def apNum91 (k : ℕ) (p : Bool) : ℤ :=
  if k=0 then if p then 0 else 2 else if k=1 then 0
  else 2^(k-2)+(if p then -1 else 1)*(1-(k:ℤ))
def Pnum91 (k : ℕ) (p : Bool) (i : ℕ) : ℤ := qNum91 i * apNum91 (k-i) (!p)
def Dnum91 (k : ℕ) (p : Bool) : ℤ := (k:ℤ)*apNum91 k p

theorem qNum_cast91 (i : ℕ) :
    (qNum91 i:ℚ)=qQ91 i*(2:ℚ)^i := by
  unfold qNum91 qQ91
  split
  · simp
  · push_cast
    field_simp

theorem apNum_cast91 (k : ℕ) (p : Bool) :
    (apNum91 k p:ℚ)=apQ91 k p*(2:ℚ)^(k+1) := by
  rcases k with _|(_|k)
  · cases p <;> norm_num [apNum91,apQ91]
  · cases p <;> norm_num [apNum91,apQ91]
  · have h0 : k+1+1≠0 := by omega
    have h1 : k+1+1≠1 := by omega
    simp only [apNum91,apQ91,h0,h1,if_false]
    rw [show k+1+1-2=k by omega]
    cases p <;> simp only [Bool.false_eq_true,if_false,if_true,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,Int.cast_neg]
    all_goals rw [show k+1+1+1=k+3 by omega,pow_add]
    all_goals field_simp
    all_goals ring

theorem stepNum_cast91 (k i : ℕ) (p : Bool) (hi : i≤k) :
    stepQ91 k p i = (Pnum91 k p i:ℚ)/(Dnum91 k p:ℚ) := by
  unfold stepQ91 Pnum91 Dnum91
  push_cast
  rw [qNum_cast91,apNum_cast91,apNum_cast91]
  have e : i+(k-i+1)=k+1 := by omega
  rw [show qQ91 i * 2^i * (apQ91 (k-i) (!p)*2^(k-i+1)) =
      (qQ91 i*apQ91 (k-i) (!p))*((2:ℚ)^i*2^(k-i+1)) by ring,← pow_add,e]
  rw [← mul_assoc,mul_div_mul_right _ _ (show (2:ℚ)^(k+1)≠0 by positivity)]

theorem Dnum_nn91 (k : ℕ) (p : Bool) : 0≤Dnum91 k p := by
  have hh : 0≤(apNum91 k p:ℚ) := by
    rw [apNum_cast91]
    have h : 0≤apQ91 k p := by apply (Rat.cast_nonneg (K:=ℝ)).mp; simpa using ap91_nn k p
    positivity
  exact mul_nonneg (by positivity) (by exact_mod_cast hh)

theorem Pnum_nn91 (k i : ℕ) (p : Bool) : 0≤Pnum91 k p i := by
  have hh : 0≤(apNum91 (k-i) (!p):ℚ) := by
    rw [apNum_cast91]
    have h : 0≤apQ91 (k-i) (!p) := by apply (Rat.cast_nonneg (K:=ℝ)).mp; simpa using ap91_nn (k-i) (!p)
    positivity
  have hq : 0≤(qNum91 i:ℚ) := by
    rw [qNum_cast91]
    have h : 0≤qQ91 i := by apply (Rat.cast_nonneg (K:=ℝ)).mp; simpa using q91_nn i
    positivity
  exact mul_nonneg (by exact_mod_cast hq) (by exact_mod_cast hh)

def scaleInt91 : ℤ := 281474976710656
def tau2Int91 (a b : ℕ) : ℤ := if a=0 then if b=0 then 2 else 3 else if b=0 then 3 else 4
def sig4Int91 (H : ℕ→ℤ) (a b : ℕ) : ℤ :=
  if a=0 then if b=0 then -4*scaleInt91 else 6*H (b+1)-11*scaleInt91
  else if b=0 then 6*H (a+1)-11*scaleInt91 else
    (6*H (a+1)+2*H (a+2)-12*scaleInt91)+(6*H (b+1)+2*H (b+2)-12*scaleInt91)

theorem tau2_cast91 (a b : ℕ) : (tau2Int91 a b:ℚ)=2*tauQ91 a b := by
  unfold tau2Int91 tauQ91
  split <;> split <;> norm_num

theorem sig4_upper91 (H : ℕ→ℤ) (a b : ℕ)
    (h : ∀ n≤a+b+2,harmonicQ91 n ≤ (H n:ℚ)/scaleInt91) :
    sigQ91 a b ≤ (sig4Int91 H a b:ℚ)/(4*scaleInt91:ℤ) := by
  unfold sig4Int91 sigQ91 betaQ91 ggQ91
  have ha := h (a+1) (by omega)
  have ha' := h (a+2) (by omega)
  have hb := h (b+1) (by omega)
  have hb' := h (b+2) (by omega)
  unfold scaleInt91 at *
  by_cases h1 : a=0 <;> by_cases h2 : b=0 <;> simp [h1,h2] <;>
    push_cast <;> linarith only [ha,ha',hb,hb']

#print axioms stepNum_cast91
#print axioms sig4_upper91
end EHReflect.Moments.Coupled
