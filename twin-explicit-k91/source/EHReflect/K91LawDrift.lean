import EHReflect.K91LawLinear
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset Grid

theorem Law_drift91 (F : Word → ℝ) (hs : ∀ w v, w.Perm v → F w=F v)
    (n : ℕ) (l : Word) (k : ℕ) (p : Bool) (hk : 0<k) (hn : k≤n) :
    ap91 k p * chainDrift91 F n l k p =
      Law91 F l k p - ap91 k p * F (node l [] (k-1)) := by
  induction n generalizing l k p with
  | zero => omega
  | succ n ih =>
    by_cases hp : ap91 k p=0
    · rw [hp,zero_mul,zero_mul,sub_zero,Law_zeroMass91 _ _ _ _ hp]
    have hkn : (k:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hk)
    have H := Law_step91 F hs l k hk p
    have HM := apMass91 k p
    rw [sum_range_succ'] at HM
    simp only [q91_zero,zero_mul,add_zero] at HM
    have HM' : (k:ℝ)*ap91 k p = ∑ j ∈ range k, q91 (j+1)*ap91 (k-1-j) (!p) := by
      rw [HM]
      apply sum_congr rfl
      intro j hj
      rw [show k-(j+1)=k-1-j by omega]
    clear HM
    have HM := HM'

    have splitSum (g : ℕ → ℝ) : (∑ j ∈ range k,g j) =
        (∑ j ∈ range (k-1),g j)+g (k-1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1≤k),sum_range_succ]
    rw [splitSum] at H HM
    simp only [Nat.sub_self,show k-1+1=k by omega] at H HM
    have hstop : Law91 F (l++[k-1]) 0 (!p) =
        ap91 0 (!p)*F (node l [] (k-1)) := by
      cases p <;> simp [Law_zero91,ap91,node]
    rw [hstop] at H
    have hsub :
      (k:ℝ)*(Law91 F l k p-ap91 k p*F (node l [] (k-1))) =
        ∑ j ∈ range (k-1), q91 (j+1) *
          (Law91 F (l++[j]) (k-1-j) (!p) -
            ap91 (k-1-j) (!p)*F (node l [] (k-1))) := by
      rw [mul_sub,H,show (k:ℝ)*(ap91 k p*F (node l [] (k-1))) =
          ((k:ℝ)*ap91 k p)*F (node l [] (k-1)) by ring,HM,add_mul]
      have hcancel (x y z F : ℝ) : x+y*(z*F)-(x*0+0+y*z*F)=x := by ring
      have heq :
          (∑ j ∈ range (k-1), q91 (j+1)*Law91 F (l++[j]) (k-1-j) (!p)) +
          q91 k*(ap91 0 (!p)*F (node l [] (k-1))) -
          ((∑ j ∈ range (k-1), q91 (j+1)*ap91 (k-1-j) (!p))*F (node l [] (k-1)) +
           q91 k*ap91 0 (!p)*F (node l [] (k-1))) =
          (∑ j ∈ range (k-1), q91 (j+1)*Law91 F (l++[j]) (k-1-j) (!p)) -
           (∑ j ∈ range (k-1), q91 (j+1)*ap91 (k-1-j) (!p))*F (node l [] (k-1)) := by ring
      rw [heq,sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      ring
    apply mul_left_cancel₀ hkn
    rw [hsub]
    simp only [chainDrift91]
    rw [← mul_assoc,mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have Hrec := ih (l++[j]) (k-1-j) (!p) (by omega) (by omega)
    rw [piece,show (k-1)-1-j=k-2-j by omega]
    have hnext : node (l++[j]) [] (k-1-j-1) = pair l [] j (k-2-j) := by
      simp [node,pair,show k-1-j-1=k-2-j by omega]
    rw [hnext] at Hrec
    unfold step91
    rw [show k-(j+1)=k-1-j by omega]
    have he : (k:ℝ)*ap91 k p *
        (q91 (j+1)*ap91 (k-1-j) (!p)/((k:ℝ)*ap91 k p) *
         (F (pair l [] j (k-2-j))-F (node l [] (k-1))+
           chainDrift91 F n (l++[j]) (k-1-j) (!p))) =
         q91 (j+1)* (ap91 (k-1-j) (!p) *
          (F (pair l [] j (k-2-j))-F (node l [] (k-1))+
           chainDrift91 F n (l++[j]) (k-1-j) (!p))) := by
      field_simp
      ring
    rw [he]
    congr 1
    rw [mul_add,Hrec]
    ring

#print axioms Law_drift91
end EHReflect.Moments.Coupled
