import EHReflect.RadiusFastGlue
import EHReflect.GridProfile
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
namespace EHReflect.Resolution.Radius
open Finset Set Moments Grid Four Mirror Leibniz
theorem atom_eq3 : atomPrice 3 0 = 1623 := by
  exact atom_three
theorem atom_eq4 : atomPrice 4 0 = 131223 := by
  exact atom_four
theorem atom_eq5 : atomPrice 5 0 = 17152023 := by
  exact atom_five
theorem atom_eq6 : atomPrice 6 0 = 3293958423 := by
  exact atom_six
theorem atom_eq7 : atomPrice 7 0 = 872841529623 := by
  exact atom_high.1
theorem atom_eq8 : atomPrice 8 0 = 305101911558423 := by
  exact atom_high.2.1
theorem atom_eq9 : atomPrice 9 0 = 136001977271814423 := by
  exact atom_high.2.2
theorem atom_eq10 : atomPrice 10 0 = 75292771628410374423 := by
  norm_num [atomPrice,Nat.factorial]
theorem atom_eq11 : atomPrice 11 0 = 50681195167194244614423 := by
  norm_num [atomPrice,Nat.factorial]

def caps11 : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 81
  | 3 => 27075
  | 4 => 3205485
  | 5 => 457360695
  | 6 => 91696279005
  | 7 => 23808879002895
  | 8 => 7794163717894365
  | 9 => 3209552608091565015
  | 10 => 1648144333682158963245
  | _ => 1041235287305371280454255

theorem denom_inv_five (x : ℝ) : |(expNegInvGlue x + expNegInvGlue (1-x))⁻¹| ≤ 5 := by
  rw [abs_of_pos (inv_pos.mpr (Real.smoothTransition.pos_denom x))]
  apply inv_le_of_inv_le₀ (by norm_num)
  simpa only [Sharp.den,show (5:ℝ)⁻¹=1/5 by norm_num] using denom_fifth x

set_option maxHeartbeats 30000000 in
theorem cap11_sufficient {i : ℕ} (hl : 3 ≤ i) (hi : i ≤ 11) :
    (atomCap i+tail denCap caps11 i 0)*5 ≤ caps11 i := by
  interval_cases i <;>
    norm_num [tail,row,denCap,atomCap,caps11,atom_eq3,atom_eq4,atom_eq5,atom_eq6,
      atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11]

theorem divideStepFive {A B C : ℕ → ℝ} {f g p : ℝ → ℝ} {n : ℕ}  (hf : HasTower f) (hg : HasTower g)
    (he : (fun x => f x*g x) = p)
    (h₀ : ∀ x, f x ≠ 0) (h₁ : ∀ x, |(f x)⁻¹| ≤ 5)
    (hA : ∀ i x, |D i f x| ≤ A i) (hC : ∀ i x, |D i p x| ≤ C i)
    (hB : ∀ i < n, ∀ x, |D i g x| ≤ B i)
    (ht : (C n + tail A B n 0)*5 ≤ B n) (x : ℝ) :
    |D n g x| ≤ B n := by
  have h := leadingD hf hg n x
  rw [he] at h
  have hr : D n g x = (D n p x-tail (sequence f x) (sequence g x) n 0)*(f x)⁻¹ := by
    rw [h,add_sub_cancel_right,mul_comm (f x),mul_assoc,mul_inv_cancel₀ (h₀ x),mul_one]
  have hz := tailBound (n:=n) (j:=0) (f:=sequence f x) (g:=sequence g x)
    (A:=A) (B:=B) (fun i => hA i x) (fun i hi => hB i (by simpa using hi) x)
  have hu := (abs_sub (D n p x) _).trans (add_le_add (hC n x) hz)
  rw [hr,abs_mul]
  exact (mul_le_mul hu (h₁ x) (abs_nonneg _) ((abs_nonneg _).trans hu)).trans ht


theorem transition11_derivative (i : ℕ) (hi : i ≤ 11) (x : ℝ) :
    |D i Real.smoothTransition x| ≤ caps11 i := by
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    by_cases h : i≤2
    · exact (transitionD i (by omega) x).trans_eq (by interval_cases i <;> norm_num [quotCap,caps11])
    have he : (fun t => Sharp.den t*Real.smoothTransition t) = expNegInvGlue := by
      funext t
      rw [mul_comm]
      exact div_mul_cancel₀ _ (Sharp.den_pos t).ne'
    exact divideStepFive (tower fun n => ⟨_,denomJet n⟩) smoothTower he
      (fun t => (Sharp.den_pos t).ne') (fun t => denom_inv_five t) denD atomD
      (fun i' hi' y => ih i' hi' (by omega) y) (cap11_sufficient (by omega) hi) x

theorem transition11 : Jet univ 11 (2^80) Real.smoothTransition :=
  uniform smoothTower (by positivity) (fun i hi x =>
    (transition11_derivative i hi x).trans (by interval_cases i <;> norm_num [caps11]))

theorem line11 : Jet (Icc 0 1) 11 1 (fun x => 1/2-x) := by
  have h := Jet.affine (c:=1/2) (Icc 0 1) 11 (by norm_num : |(-1:ℝ)| ≤ 1)
    (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
  simpa only [neg_one_mul,neg_add_eq_sub] using h

theorem approx11 (n : ℕ) (hn : n≤2) : Jet (Icc 0 1) 11 (2^157) (approximant n) := by
  have hu := transition11.affine_global (by norm_num : (1:ℝ)≤64)
    (show |-(2^(n+4):ℝ)|≤64 by rw [abs_neg,abs_of_nonneg (by positivity)];interval_cases n <;> norm_num)
    (2^(n+4)/2-1/2) (Icc 0 1)
  rw [Grid.real_form]
  exact (line11.mul hu).mono (subset_refl _) (by norm_num [productPrice])

theorem mirror11 (n : ℕ) (hn : n≤2) : Jet (Icc 0 1) 11 (2^158) (sym n) := by
  have h := approx11 n hn
  have hg : Jet (Icc 0 1) 11 (2^157) (fun x => approximant n (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym n = fun x => (approximant n x+(1/2-x+approximant n (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  rw [hsym]
  exact ((h.add (line11.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])

#print axioms transition11
#print axioms approx11
#print axioms mirror11
end EHReflect.Resolution.Radius
