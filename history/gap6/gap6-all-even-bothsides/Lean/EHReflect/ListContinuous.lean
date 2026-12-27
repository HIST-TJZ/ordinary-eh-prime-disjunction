import EHReflect.ListTopology
import EHReflect.SimplexBase

/-! Continuous functions of finitely many parts, including the minimum,
maximum, and divisor profiles. -/
noncomputable section
namespace EHReflect
open Filter Topology Set TopologicalSpace

theorem parts_cont_chart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {l : X → Parts} (hl : Continuous l) (f : X → Parts → Y)
    (hf : ∀ a : List (X → ℝ), (∀ g ∈ a, Continuous g) →
      Continuous (fun x => f x (a.map (fun g => g x)))) :
    Continuous (fun x => f x (l x)) := by
  let F := fun p : ℕ × X => f p.2 ((List.range p.1).map (fun i => (l p.2).getD i 0))
  have hF : Continuous F := by
    apply continuous_prod_of_discrete_left.mpr
    intro n
    have hh := hf ((List.range n).map (fun i x => (l x).getD i 0)) (by
      intro g hg
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
      exact (parts_coord i).comp hl)
    simpa only [List.map_map,Function.comp_def,F] using hh
  have he := hF.comp ((parts_length.comp hl).prodMk continuous_id)
  simpa only [F,Function.comp_def,id_eq,chart_length] using he

@[fun_prop] theorem diff_cont {X : Type*} [TopologicalSpace X] {l : X → Parts}
    {F : ℝ → ℝ} {x : X → ℝ} (hl : Continuous l) (hF : Continuous F) (hx : Continuous x) :
    Continuous (fun z => diff (l z) F (x z)) := by
  apply parts_cont_chart hl (fun z a => diff a F (x z))
  intro a ha
  induction a generalizing x with
  | nil => exact hF.comp hx
  | cons g a ih =>
    rw [List.forall_mem_cons] at ha
    simp only [List.map_cons, diff_cons]
    exact (ih hx ha.2).sub (ih (hx.add ha.1) ha.2)

@[fun_prop] theorem Q_cont {F : ℝ → ℝ} (hF : Continuous F) : Continuous (Q F) :=
  diff_cont continuous_id hF continuous_const

def least : Parts → ℝ
  | [] => 1
  | x::t => min x (least t)
def greatest : Parts → ℝ
  | [] => 0
  | x::t => max x (greatest t)

@[fun_prop] theorem least_cont : Continuous least := by
  apply parts_cont_chart continuous_id (fun _ l => least l)
  intro a ha
  induction a with
  | nil => exact continuous_const
  | cons f a ih =>
    rw [List.forall_mem_cons] at ha
    exact ha.1.min (ih ha.2)

@[fun_prop] theorem greatest_cont : Continuous greatest := by
  apply parts_cont_chart continuous_id (fun _ l => greatest l)
  intro a ha
  induction a with
  | nil => exact continuous_const
  | cons f a ih =>
    rw [List.forall_mem_cons] at ha
    exact ha.1.max (ih ha.2)

theorem least_gt {l : Parts} {u : ℝ} (hu : u < 1) :
    u < least l ↔ ∀ x ∈ l, u < x := by
  induction l with
  | nil => simp [least,hu]
  | cons x l ih => simp [least,lt_min_iff,ih]

theorem least_ge {l : Parts} {u : ℝ} (hu : u ≤ 1) :
    u ≤ least l ↔ ∀ x ∈ l, u ≤ x := by
  induction l with
  | nil => simp [least,hu]
  | cons x l ih => simp [least,le_min_iff,ih]

theorem greatest_le {l : Parts} {u : ℝ} (hu : 0 ≤ u) :
    greatest l ≤ u ↔ ∀ x ∈ l, x ≤ u := by
  induction l with
  | nil => simp [greatest,hu]
  | cons x l ih => simp [greatest,max_le_iff,ih]

theorem posList_open : IsOpen {l : Parts | posList l} := by
  have h : {l : Parts | posList l} = {l | 0 < least l} := Set.ext fun _ => (least_gt zero_lt_one).symm
  rw [h]
  exact isOpen_lt continuous_const least_cont

abbrev Interior := {l : Parts // posList l}
instance interiorLocal : LocallyCompactSpace Interior :=
  posList_open.isOpenEmbedding_subtypeVal.locallyCompactSpace

#print axioms Q_cont
#print axioms interiorLocal
end EHReflect
