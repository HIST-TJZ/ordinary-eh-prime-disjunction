import EHReflect.BoardRows
import EHReflect.PrimeMove

/-! A permutation of labels in one slot fixes the other two.
Prove the ordering hypotheses by actual changes of variables. -/
noncomputable section
namespace EHReflect.Arithmetic
open Limit Filter Topology Set Finset

def labelAt (k : Option Bool) (z : Label) : List ℕ :=
  match k with
  | none => middle z
  | some s => side s z

def update (k : Option Bool) (f : List ℕ → List ℕ) (z : Label) : Label :=
  match k with
  | none => ⟨z.1,f z.2.1,z.2.2⟩
  | some false => ⟨z.1,z.2.1,f z.2.2.1,z.2.2.2⟩
  | some true => ⟨z.1,z.2.1,z.2.2.1,f z.2.2.2⟩

theorem update_label (k : Option Bool) (f : List ℕ → List ℕ) (z : Label) :
    labelAt k (update k f z) = f (labelAt k z) := by
  rcases k with _|(_|_) <;> rfl

theorem update_inverse (k : Option Bool) {f g : List ℕ → List ℕ}
    (h : ∀ t, f (g t) = t) (z : Label) : update k f (update k g z) = z := by
  rcases k with _|(_|_) <;> simp [update,h]

namespace Board
variable {D : Board} {z : Label}

theorem update_mem (k : Option Bool) {f : List ℕ → List ℕ}
    (h : ∀ {n t}, t ∈ orders n → f t ∈ orders n) (hz : z ∈ D.table) :
    update k f z ∈ D.table := by
  obtain ⟨hx,hb,ha,hc⟩ := in_table.mp hz
  rw [in_table]
  rcases k with _|(_|_)
  · exact ⟨hx,h hb,ha,hc⟩
  · exact ⟨hx,hb,h ha,hc⟩
  · exact ⟨hx,hb,ha,h hc⟩

theorem ordered_of_change (D : Board) (r : Row Label Pair) (k : Option Bool)
    (a c : Pair → Parts) (ht : r.tab = D.table)
    (ha : ∀ z, a (r.point z) = digits D.L (labelAt k z))
    (hc : ∀ i z, c (r.point (update k (put i) z)) = c (r.point z))
    (hw : ∀ i z, r.w (update k (put i) z) = r.w z) : Ordered r a c := by
  intro n i hi f
  unfold Row.eval
  rw [ht]
  refine Finset.sum_bij' (fun z _ => update k (put i) z) (fun z _ => update k (pull i) z)
    (fun _ hz => update_mem k (put_mem i) hz) (fun _ hz => update_mem k (pull_mem i) hz)
    (fun z _ => update_inverse k (pull_put i) z) (fun z _ => update_inverse k (put_pull i) z) ?_
  intro z _
  simp only [ha,hw,hc,update_label,digits_length,(put_perm i _).length_eq]
  split
  · next hl => rw [put_digits _ (show i < (labelAt k z).length by omega)]
  · rfl

theorem ordered_front (D : Board) (s : Bool) : Ordered (D.front s) first last :=
  D.ordered_of_change _ none _ _ rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem ordered_switch (D : Board) (d : ℝ) (s : Bool) :
    Ordered (D.switched d) (choice s) (choice (!s)) := by
  apply D.ordered_of_change _ (some s) _ _ rfl
  · intro z
    exact D.switch_choice d s z
  · intro i z
    cases s <;> rfl
  · intro i z
    cases s <;> rfl

#print axioms ordered_front
#print axioms ordered_switch
end Board
end EHReflect.Arithmetic
