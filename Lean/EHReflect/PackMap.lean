import EHReflect.JoinPack

/-! Reindexing blocks along the operation of prepending a letter. -/
noncomputable section
namespace EHReflect.Arithmetic.Pack
open Short Finset Classical
variable {α β : Type*} [DecidableEq β] {X j : ℕ} {B : ℝ} {P : Pack α} {Q : Pack β} {f : α → β}

structure Send (P : Pack α) (Q : Pack β) (f : α → β) : Prop where
  image : Q.idx = P.idx.image f
  inj : Function.Injective f
  supp : ∀ i ∈ P.idx, Q.supp (f i) = P.supp i
  wt : ∀ i ∈ P.idx, Q.wt (f i) = P.wt i
  ok : ∀ i ∈ P.idx, Q.ok (f i) ↔ P.ok i
  tag : ∀ i ∈ P.idx, Q.tag (f i) = P.tag i

theorem Send.valid (h : Send P Q f) (v : P.Valid X j) : Q.Valid X j := by
  have hh {l} (hl : l ∈ Q.idx) : ∃ i ∈ P.idx, f i = l :=
    mem_image.mp (h.image ▸ hl)
  constructor
  · intro l hl
    obtain ⟨i,hi,rfl⟩ := hh hl
    rw [h.supp _ hi]
    exact v.supports i hi
  · intro l hl he
    obtain ⟨i,hi,rfl⟩ := hh hl
    rw [h.wt _ hi,h.supp _ hi]
    exact v.exactWt i hi ((h.ok i hi).mp he)
  · intro l hl k hk e
    obtain ⟨a,ha,rfl⟩ := hh hl
    obtain ⟨b,hb,rfl⟩ := hh hk
    rw [h.tag _ ha,h.tag _ hb] at e
    exact congrArg f (v.encode ha hb e)
  · intro l hl
    obtain ⟨i,hi,rfl⟩ := hh hl
    rw [h.tag _ hi]
    exact v.length i hi
  · intro l hl
    obtain ⟨i,hi,rfl⟩ := hh hl
    rw [h.tag _ hi,h.supp _ hi]
    exact v.divides i hi

theorem Send.bound (h : Send P Q f) (v : P.Bound X B) : Q.Bound X B := by
  constructor
  · intro l hl
    rw [h.image] at hl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    rw [h.wt _ hi]
    exact v.nn i hi
  · rw [h.image,sum_image h.inj.injOn]
    exact (sum_congr rfl h.wt).le.trans v.mass
  · intro p hp
    rw [h.image,sum_image h.inj.injOn]
    refine le_trans ?_ (v.touch p hp)
    apply sum_le_sum
    intro i hi
    rw [h.wt _ hi,h.supp _ hi]
  · rw [h.image,sum_image h.inj.injOn]
    refine le_trans ?_ v.bad
    apply sum_le_sum
    intro i hi
    simp only [h.wt _ hi,h.ok _ hi,le_refl]

#print axioms Send.valid
#print axioms Send.bound
end EHReflect.Arithmetic.Pack
