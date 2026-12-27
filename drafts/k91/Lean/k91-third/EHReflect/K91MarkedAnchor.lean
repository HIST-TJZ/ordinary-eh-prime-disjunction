import EHReflect.K91MarkedStability
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0

theorem telescope_grade91 {F : Word→ℝ} {N : ℕ} {T : ℝ} (hT : 0≤T)
    (hs : ∀ z a b, grade (node [] z (a+b+1))≤N → |span F [] z a b|≤T)
    (w : Word) (hl : 0<w.length) (hg : grade w≤N) :
    |F w-F [grade w-1]|≤(w.length-1:ℕ)*T := by
  have aux (n : ℕ) : ∀ w : Word, w.length=n → 0<w.length → grade w≤N →
      |F w-F [grade w-1]|≤(w.length-1:ℕ)*T := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro (_|⟨a,(_|⟨b,z⟩)⟩) hn hl hg
      · simp at hl
      · have he : grade [a]-1=a := by simp [grade]
        rw [he,sub_self,abs_zero]
        simp
      · let t := node [] z (a+b+1)
        have he : (a::b::z).length=t.length+1 := pair_len [] z a b
        have hgt : grade t≤N := by rw [←pair_grade]; exact hg
        have ht := ih t.length (by omega) t rfl (by simp [t,node]) hgt
        have hu := hs z a b hgt
        rw [span,abs_sub_comm] at hu
        have hg_eq : grade t=grade (a::b::z) := (pair_grade [] z a b).symm
        rw [hg_eq] at ht
        refine (abs_sub_le (F (a::b::z)) (F t) (F [grade (a::b::z)-1])).trans ?_
        rw [he,Nat.add_sub_cancel]
        have ht' : (t.length:ℝ)=(t.length-1:ℕ)+1 := by
          exact_mod_cast (by simp [t,node] : t.length=(t.length-1)+1)
        rw [ht',add_mul,one_mul]
        change |F (a::b::z)-F t|≤T at hu
        exact (add_le_add hu ht).trans_eq (by ring)
  exact aux _ w rfl hl hg

theorem distinct_rank2_anchor91 {f : Parts→ℝ} (hf : AllTests f) {δ : ℝ} (hδ : 0≤δ)
    (N a : ℕ) (hD : ∀ (k i : ℕ), 1 ≤ i → i≤k → k+1≤N+(a+1) →
      ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
    (w : Word) (hw : 0<w.length) (hg : grade w≤N) :
    |thirdD91 f (a::w)-thirdD91 f [a,grade w-1]| ≤ (w.length-1:ℕ)*(2*(N+a+1:ℕ)*δ) := by
  exact telescope_grade91 (F:=fun w=>thirdD91 f (a::w)) (T:=2*(N+a+1:ℕ)*δ) (by positivity)
    (fun z b c hgt=>distinct_span_fixed91 hf hδ N a hD [] z b c hgt) w hw hg

theorem distinct_rank2_diameter91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (N : ℕ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i≤k → k+1≤N →
      ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
    (a b c d : ℕ) (hgrade : a+b+2=c+d+2) (hg : a+b+2≤N) :
    |thirdD91 f [a,b]-thirdD91 f [c,d]|≤4*(N:ℝ)*δ := by
  have hab : ∀ (a b c d : ℕ), c<a → a+b+2=c+d+2 → a+b+2≤N →
      |thirdD91 f [a,b]-thirdD91 f [c,d]|≤4*(N:ℝ)*δ := by
    intro a b c d hc he hg
    let t := a-c-1
    have ht1 : c+t+1=a := by dsimp [t]; omega
    have ht2 : b+t+1=d := by dsimp [t]; omega
    have hb : N-b-1+b+1=N := by omega
    have hcc : N-c-1+c+1=N := by omega
    have h1 := distinct_span_fixed91 hf hδ (N-b-1) b
      (fun k i hi hk hn=>hD k i hi hk (by omega)) [] [] c t
      (by rw [node_grade,ht1]; simp [grade]; omega)
    have h2 := distinct_span_fixed91 hf hδ (N-c-1) c
      (fun k i hi hk hn=>hD k i hi hk (by omega)) [] [] b t
      (by rw [node_grade,ht2]; simp [grade]; omega)
    simp only [node,pair,List.nil_append,ht1,ht2,hb,hcc] at h1 h2
    have hswap : thirdD91 f [b,c,t]=thirdD91 f [c,b,t] := secondDistinct_swap91 hf hs b c [t]
    have ha : thirdD91 f [a,b]=thirdD91 f [b,a] := secondDistinct_swap91 hf hs a b []
    rw [hswap] at h1
    rw [ha]
    have h := abs_sub_le (thirdD91 f [b,a]) (thirdD91 f [c,b,t]) (thirdD91 f [c,d])
    rw [abs_sub_comm (thirdD91 f [c,b,t])] at h
    exact h.trans (by linarith only [h1,h2])
  rcases lt_trichotomy c a with hc|hc|hc
  · exact hab a b c d hc hgrade hg
  · have hbd : b=d := by omega
    subst c
    subst d
    rw [sub_self,abs_zero]
    positivity
  · rw [abs_sub_comm]
    exact hab c d a b hc hgrade.symm (by omega)

#print axioms distinct_rank2_anchor91
#print axioms distinct_rank2_diameter91
end EHReflect.Moments
