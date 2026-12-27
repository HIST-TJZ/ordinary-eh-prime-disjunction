import EHReflect.K224MomentMass
import EHReflect.CrossRect
namespace EHReflect.Moments
noncomputable section
open MeasureTheory Filter Set

theorem raw_adjacent {f : Parts→ℝ} (hf : AllTests f) (p r : Word) (a b : ℕ)
    {s : ℝ} (hs : 0≤s) (hs' : s≤1)
    (h : ∀ (l : Parts),l.length=p.length → ∀ x y t, f (l++x::y::t)=f (l++y::x::t)) :
    (∫ l, mon (p++a::b::r) l*f l ∂simplex (p.length+r.length+1) s)=
      ∫ l, mon (p++b::a::r) l*f l ∂simplex (p.length+r.length+1) s := by
  induction p generalizing f s with
  | nil=>
    simp only [List.nil_append,List.length_nil,zero_add]
    have h1 : STest (r.length+2) (fun l=>mon (a::b::r) l*f l) :=
      (show STest (r.length+2) (mon (a::b::r)) from by simpa only [List.length_cons,Nat.add_assoc] using mon_test (a::b::r)).mul (hf _)
    have h2 : STest (r.length+2) (fun l=>mon (b::a::r) l*f l) :=
      (show STest (r.length+2) (mon (b::a::r)) from by simpa only [List.length_cons,Nat.add_assoc] using mon_test (b::a::r)).mul (hf _)
    apply h1.exchange h2 _ hs hs'
    intro x y l
    have he := h [] rfl x y l
    simp only [List.nil_append] at he
    simp only [mon_cons,he]
    ring
  | cons z p ih=>
    have h1 : STest (p.length+r.length+3) (fun l=>mon (z::p++a::b::r) l*f l) :=
      (show STest (p.length+r.length+3) (mon (z::p++a::b::r)) from by simpa only [List.length_cons,List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using mon_test (z::p++a::b::r)).mul (hf _)
    have h2 : STest (p.length+r.length+3) (fun l=>mon (z::p++b::a::r) l*f l) :=
      (show STest (p.length+r.length+3) (mon (z::p++b::a::r)) from by simpa only [List.length_cons,List.length_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using mon_test (z::p++b::a::r)).mul (hf _)
    simp only [List.length_cons,List.cons_append,show p.length+1+r.length+1=p.length+r.length+2 by omega]
    rw [show p.length+r.length+2=p.length+r.length+1+1 by omega]
    rw [←List.cons_append,←List.cons_append]
    rw [h1.split hs hs',h2.split hs hs']
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hs] at hx
    unfold residual
    simp only [List.cons_append,mon_cons,mul_assoc,integral_const_mul]
    apply congrArg (fun y : ℝ=>term z x*y)
    apply ih (fun k=>(hf (k+1)).cons ⟨hx.1,hx.2.trans hs'⟩) (sub_nonneg.mpr hx.2) (by linarith [hx.1])
    intro l hl u v t
    exact h (x::l) (by simp [hl]) u v t

theorem integralMom_adjacent {f : Parts→ℝ} (hf : AllTests f) (p r : Word) (a b : ℕ)
    (h : ∀ (l : Parts),l.length=p.length → ∀ x y t, f (l++x::y::t)=f (l++y::x::t)) :
    integralMom f (p++a::b::r)=integralMom f (p++b::a::r) := by
  have hw : weight (p++a::b::r)=weight (p++b::a::r) := by
    unfold weight grade
    simp only [List.length_append,List.length_cons,List.sum_append,List.sum_cons]
    rw [show a+(b+r.sum)=b+(a+r.sum) by omega]
  unfold integralMom raw
  rw [hw]
  simp only [List.length_append,List.length_cons,show ∀ x y : ℕ, x+(y+1+1)-1=x+y+1 by omega]
  rw [raw_adjacent hf p r a b (by norm_num : (0:ℝ)≤1) le_rfl h]

#print axioms integralMom_adjacent
end
end EHReflect.Moments
