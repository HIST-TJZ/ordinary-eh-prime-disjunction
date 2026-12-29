import EHReflect.K91RankLaw
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Grid

def parityLaw91 (F : Word → ℝ) (l : Word) (n k : ℕ) (p : Bool) : ℝ :=
  ∑ r ∈ range (n+1), if decide (r%2=1)=p then rankLaw91 F l r k else 0

theorem rankLaw_zero91 (F : Word → ℝ) (l : Word) {k : ℕ} (hk : k≠0) :
    rankLaw91 F l 0 k=0 := by simp [rankLaw91,counts,hk]

theorem rankLaw_n_zero91 (F : Word → ℝ) (l : Word) {n : ℕ} (hn : 0<n) :
    rankLaw91 F l n 0=0 := by
  unfold rankLaw91
  suffices h : ∀ w ∈ counts n 0, partitionWeight91 w = 0 by
    rw [sum_eq_zero (fun w hw => by rw [h w hw,zero_mul]),zero_div]
  intro w hw
  have hm := Grid.mem.mp hw
  cases w with
  | nil => simp at hm; omega
  | cons a w =>
    simp only [List.sum_cons] at hm
    have ha : a=0 := by omega
    simp [partitionWeight91,ha,q91_zero]

theorem rankLaw_big91 (F : Word → ℝ) (l : Word) {n k : ℕ} (h : k<n) :
    rankLaw91 F l n k=0 := by
  unfold rankLaw91
  suffices h : ∀ w ∈ counts n k, partitionWeight91 w=0 by
    rw [sum_eq_zero (fun w hw => by rw [h w hw,zero_mul]),zero_div]
  intro w hw
  have hm := Grid.mem.mp hw
  have hz : 0∈w := by
    by_contra hn
    have aux (v : Word) (hn : 0∉v) : v.length ≤ v.sum := by
      induction v with
      | nil => simp
      | cons a v ih =>
        simp only [List.mem_cons,not_or] at hn
        simp only [List.length_cons,List.sum_cons]
        have hh := ih hn.2
        omega
    have hh := aux w hn
    omega
  unfold partitionWeight91
  apply List.prod_eq_zero
  exact List.mem_map.mpr ⟨0,hz,by simp [q91_zero]⟩

theorem parityLaw_stable91 (F : Word → ℝ) (l : Word) {n k : ℕ} (h : k≤n) (p : Bool) :
    parityLaw91 F l n k p=parityLaw91 F l k k p := by
  unfold parityLaw91
  symm
  apply sum_subset (range_mono (by omega : k+1≤n+1))
  intro r hr hnot
  have hkr : k<r := by simp only [mem_range,not_lt] at hnot; omega
  rw [rankLaw_big91 F l hkr]
  split <;> rfl

theorem parityFlip91 (j : ℕ) : decide ((j+1)%2=1) = !decide (j%2=1) := by
  by_cases h : j%2=1
  · simp [h,show (j+1)%2≠1 by omega]
  · simp [h,show (j+1)%2=1 by omega]

theorem parityLaw_step91 (F : Word → ℝ) (hs : ∀ w v, w.Perm v → F w=F v)
    (l : Word) (n k : ℕ) (hk : k≠0) (p : Bool) :
    (k:ℝ)*parityLaw91 F l (n+1) k p =
      ∑ i ∈ range (k+1), q91 i * parityLaw91 F (l++[i-1]) n (k-i) (!p) := by
  unfold parityLaw91
  rw [sum_range_succ']
  simp only [rankLaw_zero91 F l hk,ite_self,add_zero]
  rw [mul_sum]
  simp only [mul_ite,mul_zero,rankLaw91_step F hs,parityFlip91]
  have h (r : ℕ) :
      ((!decide (r%2=1))=p) ↔ decide (r%2=1)=(!p) := by
    cases p <;> cases decide (r%2=1) <;> simp
  simp only [h]
  have hh (r : ℕ) :
      (if decide (r%2=1)=(!p) then ∑ i ∈ range (k+1), q91 i * rankLaw91 F (l++[i-1]) r (k-i) else 0) =
       ∑ i ∈ range (k+1), q91 i * (if decide (r%2=1)=(!p) then rankLaw91 F (l++[i-1]) r (k-i) else 0) := by
    split <;> simp [*]
  simp only [hh]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]


#print axioms parityLaw_step91
end EHReflect.Moments.Coupled
