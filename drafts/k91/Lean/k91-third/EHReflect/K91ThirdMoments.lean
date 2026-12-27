import EHReflect.K91ThirdSource
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section

theorem secondSame_perm91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (a : ℕ) {w v : Word} (hp : w.Perm v) :
    integralMom (error (error f)) (a::w)=integralMom (error (error f)) (a::v) :=
  integralMom_tail_perm hf.error_all.error_all (error_tail_tail91 (error_tail hs)) a hp

theorem secondDistinct_tail_perm91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (a b : ℕ) {w v : Word} (hp : w.Perm v) :
    integralMom (side (error f)) (a::b::w)=integralMom (side (error f)) (a::b::v) := by
  have hh := integralMom_perm_from hf.error_all.side_all91 2 (by
    intro l hl x y t
    cases l with
    | nil => simp at hl
    | cons z l =>
      cases l with
      | nil => simp at hl
      | cons u l =>
        exact side_tail2_91 (error_tail hs) z u _ _ ((List.Perm.swap y x t).append_left l))
    hp [a,b] (by simp)
  simpa using hh

theorem secondDistinct_swap91 {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (a b : ℕ) (w : Word) :
    integralMom (side (error f)) (a::b::w)=integralMom (side (error f)) (b::a::w) := by
  have hg := hf.error_all.side_all91
  have h1 : STest (w.length+2) (mon (b::a::w)) := by simpa only [List.length_cons,Nat.add_assoc] using mon_test (b::a::w)
  have hr := bring_ok (n:=w.length+1) (i:=1) (by omega) 1 zero_le_one le_rfl _ (h1.mul (hg _))
  have hw : weight (a::b::w)=weight (b::a::w) := by
    unfold weight grade
    simp only [List.length_cons,List.sum_cons]
    rw [show a+(b+w.sum)=b+(a+w.sum) by omega]
  unfold integralMom raw
  rw [hw]
  simp only [List.length_cons,show ∀ t : ℕ,t+1+1-1=t+1 by omega]
  rw [←hr]
  congr 1
  apply integral_congr_ae
  filter_upwards [simplex_ae (w.length+1) 1,simplex_box (w.length+1) (s:=1) le_rfl] with t ht hb
  cases t with
  | nil => simp at ht
  | cons x t =>
    cases t with
    | nil => simp at ht
    | cons y l =>
      obtain ⟨hx,hy,hl⟩ : x ∈ Icc (0:ℝ) 1 ∧ y ∈ Icc (0:ℝ) 1 ∧ inBox l := by
        have h := hb.2
        obtain ⟨hx,h⟩ := List.forall_mem_cons.mp h
        obtain ⟨hy,hl⟩ := List.forall_mem_cons.mp h
        exact ⟨hx,hy,hl⟩
      simp only [bring_next,skipAt,List.getD_cons_zero,List.tail_cons,mon_cons]
      rw [side_exchange hf hs hx hy hl]
      ring

-- Anchor-free first normalized source for the density with only its constant
-- singleton subtracted. The first marked error is not itself centered.
def thirdF91 (f : Parts→ℝ) (w : Word) := integralMom f w - f [1]
def thirdE91 (f : Parts→ℝ) (w : Word) := integralMom (error f) w
def thirdS91 (f : Parts→ℝ) (w : Word) := integralMom (error (error f)) w
def thirdD91 (f : Parts→ℝ) (w : Word) := integralMom (side (error f)) w

theorem thirdF_anchor91 (f : Parts→ℝ) : thirdF91 f [0]=0 := by
  rw [thirdF91,value_single,sub_self]

theorem thirdF_perm91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {w v : Word} (hp : w.Perm v) : thirdF91 f w=thirdF91 f v := by
  unfold thirdF91
  rw [integralMom_perm hf hs hp]

theorem thirdF_split91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (l r : Word) (n : ℕ) : splitGap (thirdF91 f) l r n =
      coeff l r n*thirdE91 f (n::(l++r)) := by
  unfold splitGap thirdF91
  rw [av_sub,av_const]
  have he := integral_source hf hs (grade (parent l r n)) l r n le_rfl
  unfold splitGap at he
  unfold thirdE91
  linarith only [he]

theorem thirdF_mass91 {f : Parts→ℝ} (hf : AllTests f) (w : Word) (hw : 0<w.length) :
    (∑ i∈range w.length, ((w.getD i 0:ℝ)+1)*thirdF91 f (wordBump w i)) =
      (grade w:ℝ)*thirdF91 f w :=
  unit_moment_sub_const_mass hf w hw _

#print axioms secondDistinct_swap91
#print axioms secondDistinct_tail_perm91
#print axioms thirdF_split91
end
end EHReflect.Moments
