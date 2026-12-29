import EHReflect.K224MomentSwap
namespace EHReflect.Moments
noncomputable section
open MeasureTheory Filter Set

theorem integralMom_perm_from {f : Parts→ℝ} (hf : AllTests f) (q : ℕ)
    (hs : ∀ (l : Parts),q≤l.length → ∀ x y t,f (l++x::y::t)=f (l++y::x::t))
    {w v : Word} (hp : w.Perm v) (p : Word) (hq : q≤p.length) :
    integralMom f (p++w)=integralMom f (p++v) := by
  induction hp generalizing p with
  | nil=>rfl
  | cons x hp ih=>
    have h := ih (p++[x]) (by simp;omega)
    simpa only [List.append_assoc,List.singleton_append] using h
  | swap x y w=>
    exact integralMom_adjacent hf p w _ _ (fun l hl=>hs l (by omega))
  | trans hp1 hp2 ih1 ih2=>
    exact (ih1 p hq).trans (ih2 p hq)

theorem integralMom_perm {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {w v : Word} (hp : w.Perm v) :
    integralMom f w=integralMom f v := by
  have h := integralMom_perm_from hf 0 (fun l _ x y t=>hs _ _ ((List.Perm.swap y x t).append_left l)) hp [] (by simp)
  simpa using h

theorem integralMom_tail_perm {f : Parts→ℝ} (hf : AllTests f) (hs : TailSym f)
    (a : ℕ) {w v : Word} (hp : w.Perm v) :
    integralMom f (a::w)=integralMom f (a::v) := by
  have h := integralMom_perm_from hf 1 (by
    intro l hl x y t
    cases l with
    | nil=>simp at hl
    | cons z l=>exact hs z _ _ ((List.Perm.swap y x t).append_left l))
    hp [a] (by simp)
  simpa using h
#print axioms integralMom_perm
#print axioms integralMom_tail_perm
end
end EHReflect.Moments
