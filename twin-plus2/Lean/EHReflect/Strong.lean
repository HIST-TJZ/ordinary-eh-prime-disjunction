import EHReflect.Dilate
import EHReflect.LastSlice
import EHReflect.EverySplit

/-! Estimates on slices after freezing an arbitrary prefix. The frozen entries
are stored at the end to keep the marked entries at the front. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter

theorem simplex_pair_ae {P : Parts → Prop} {s : ℝ} (hs : s ≤ 1)
    (h : ∀ᵐ t ∂simplex 1 s, P t) : ∀ᵐ x ∂volume.restrict (Ioo 0 s), P [x,s-x] := by
  have ha := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hs)
    (simplex_first_ae (n:=0) h)
  filter_upwards [ha,ae_restrict_mem measurableSet_Ioo] with x hx ht
  rw [simplex_atom (sub_pos.mpr ht.2)] at hx
  rw [ae_dirac_eq] at hx
  exact hx

namespace Moments
structure Strong (f : Parts → ℝ) (b C s : ℝ) (z : Parts) : Prop where
  pos : 0 < s
  le : s ≤ 1
  box : inBox z
  bounded : ∀ n, ∀ᵐ t ∂simplex n s, |f (t++z)| ≤ C
  head : ∀ n, ∀ᵐ t ∂simplex n s, |error f (t++z)| ≤ C*b
  other : ∀ n, ∀ᵐ t ∂simplex (n+1) s, |side f (t++z)| ≤
      4*(C*secondVal (t++z))*√(b/secondVal (t++z))

variable {f : Parts → ℝ} {b C s : ℝ} {z : Parts}

theorem strong_empty (hf : AllTests f) (hs : SymmetricTest f)
    (hb : 0 < b) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*b)) :
    Strong (error f) b C 1 [] := by
  refine ⟨zero_lt_one,le_rfl,by simp [inBox],?_,?_,?_⟩
  · intro n; simpa using he n
  · intro n; simpa using hd n
  · intro n; simpa using side_transfer hf hs hb hC he hd n

theorem Strong.child (h : Strong f b C s z) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 s), Strong f b C (s-x) (x::z) := by
  have H {P : Parts → Prop} {r : ℕ}
      (hp : ∀ n, ∀ᵐ t ∂simplex (n+r) s, P (t++z)) :
      ∀ᵐ x ∂volume.restrict (Ioo 0 s), ∀ n, ∀ᵐ t ∂simplex (n+r) (s-x), P (t++x::z) := by
    rw [ae_all_iff]
    intro n
    have hi : ∀ᵐ t ∂simplex (n+r+1) s, P (t++z) := by
      rw [show n+r+1=n+1+r by omega]
      exact hp (n+1)
    have he := simplex_last_ae (P:=fun t => P (t++z)) h.pos.le h.le hi
    simp only [List.append_assoc,List.singleton_append] at he
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl h.le) he
  have h₁ := H (P:=fun t => |f t| ≤ C) (r:=0) h.bounded
  have h₂ := H (P:=fun t => |error f t| ≤ C*b) (r:=0) h.head
  have h₃ := H (P:=fun t => |side f t| ≤ 4*(C*secondVal t)*√(b/secondVal t)) (r:=1) h.other
  filter_upwards [h₁,h₂,h₃,ae_restrict_mem measurableSet_Ioo] with x h₁ h₂ h₃ hx
  exact ⟨sub_pos.mpr hx.2,(sub_le_self _ hx.1.le).trans h.le,h.box.cons ⟨hx.1.le,hx.2.le.trans h.le⟩,
    h₁,h₂,h₃⟩

def scaled (f : Parts → ℝ) (s : ℝ) (z : Parts) (t : Parts) := f (dilate s t++z)

theorem Strong.all (h : Strong f b C s z) (hf : AllTests f) : AllTests (scaled f s z) :=
  fun n => ((hf (n+z.length)).push h.box).scale ⟨h.pos.le,h.le⟩

theorem Strong.scale_bound (h : Strong f b C s z) :
    Almost (fun t => |scaled f s z t| ≤ C) :=
  fun n => scale_ae (P:=fun t => |f (t++z)| ≤ C) h.pos h.le (h.bounded n)

theorem scaled_tail (hf : TailSym f) (s : ℝ) (z : Parts) : TailSym (scaled f s z) :=
  fun x _ _ hp => hf (s*x) _ _ ((hp.map (s*·)).append_right z)

#print axioms Strong.child
end Moments
end EHReflect
