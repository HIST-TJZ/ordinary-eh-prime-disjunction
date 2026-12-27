import EHReflect.CentralSum

/-! The two-prime column is a sum over the actual marked prime m.
The mark is bounded by three uniformly, even as d decreases. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Short Finset Classical

variable {o : Mode} {X m n : ℕ}

theorem Allowed.mark_bounds (h : o.Allowed) (hm : m ∈ o.multipliers X) :
    0 ≤ o.factorMark X m ∧ o.factorMark X m ≤ 3 := by
  cases o with
  | direct s => norm_num [factorMark]
  | reverse s d =>
    obtain ⟨_,he⟩ := mem_filter.mp hm
    unfold Allowed at h
    obtain ⟨h₁,_,_,h₂⟩ := switchWindow_bounds h.1 h.2
    rw [factorMark,mark,Set.indicator_of_mem he]
    have ht : 0 ≤ part (Real.log X) m := (h.1.trans he.1).le
    have hu : part (Real.log X) m ≤ 2*d := he.2
    constructor
    · exact div_nonneg (mul_nonneg ht (by linarith [h.2])) h₁.le
    · refine (div_le_div_of_nonneg_right
        ((mul_le_of_le_one_right ht (by linarith : 1-2*part (Real.log X) m ≤ 1)).trans hu)
        h₁.le).trans ?_
      linarith only [h₂,show 2*d/switchWindow d = 2*(d/switchWindow d) by ring]

theorem mark_zero {L d : ℝ} (he : part L m ∉ Set.Ioc d (2*d)) : mark L d m = 0 := by
  rw [mark,Set.indicator_of_not_mem he,mul_zero,zero_div]

theorem reverse_present (s : Bool) (d : ℝ) :
    (reverse s d).present X m n ↔ m ∣ n ∧ (n/m).Prime := by
  simp only [present,push,On]
  exact ⟨fun h => ⟨⟨_,h.1⟩,h.2⟩,fun h => ⟨(Nat.mul_div_cancel' h.1).symm,h.2⟩⟩

theorem mass_price (o : Mode) (hn : n ∈ ambient X) :
    o.mass (board X) n = ∑ m ∈ o.multipliers X, o.factorMark X m * o.price X m n := by
  obtain ⟨ha,hb⟩ := ambient_mem.mp hn
  obtain ⟨hp,hu⟩ := mem_Icc.mp ha
  cases o with
  | direct s =>
    have he : (direct s).On X 1 n (reflected s X n) := by
      cases s <;> simp only [On,reflected,Bool.false_eq_true,if_false,if_true] <;> omega
    simp only [mass,board_X,multipliers,sum_singleton,factorMark,one_mul,price,present,he,
      true_and,push]
  | reverse s d =>
    let I := (reverse s d).multipliers X
    let J := I.filter fun m => m ∣ n ∧ (n/m).Prime
    have hh : J ⊆ twoPrimes n := by
      intro m hm
      obtain ⟨hi,hd,he⟩ := mem_filter.mp hm
      exact two_mem.mpr ⟨hd,Nat.ne_of_gt hp,(below_mem.mp (mem_filter.mp hi).1).1,he⟩
    simp only [mass,board_L,markMass,price,reverse_present,push,factorMark,mul_ite,mul_zero,
      ← sum_filter]
    symm
    apply sum_subset hh
    intro m hm he
    obtain ⟨h₁,_,h₂,h₃⟩ := two_mem.mp hm
    have h₄ : part (Real.log X) m ∉ Set.Ioc d (2*d) := by
      intro ht
      exact he (mem_filter.mpr ⟨mem_filter.mpr ⟨below_mem.mpr
        ⟨h₂,(Nat.le_of_dvd hp h₁).trans hu⟩,ht⟩,h₁,h₃⟩)
    rw [mark_zero h₄,zero_mul]

theorem present_dvd (h : o.Location X m) (he : o.present X m n) : m ∣ n := by
  cases o with
  | direct s => rw [h.fixed s rfl]; exact one_dvd n
  | reverse s d => exact ((reverse_present s d).mp he).1

#print axioms mass_price
#print axioms Allowed.mark_bounds
end EHReflect.Arithmetic.Mode
