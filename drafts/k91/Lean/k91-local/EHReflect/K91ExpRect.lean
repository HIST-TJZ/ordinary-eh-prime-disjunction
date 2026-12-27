import EHReflect.K91ExpSeries
import EHReflect.Codes
noncomputable section
namespace EHReflect
open Finset MeasureTheory Set Filter Topology Moments
open Moments.Coupled Grid Arithmetic

def partial91 (L : ℝ) (M : ℕ) (l : Parts) :=
  (l.map (fun x=>∑ i ∈ range M,seriesCoeff91 L x i)).prod

def coeffWord91 (L : ℝ) (w : Word) (l : Parts) :=
  partitionWeight91 w * (2*L)^w.sum * mon (w.map (fun i=>i-1)) l

theorem coeffWord_cons91 (L x : ℝ) (i : ℕ) (w : Word) (l : Parts) :
    coeffWord91 L (i::w) (x::l) = seriesCoeff91 L x i * coeffWord91 L w l := by
  simp only [coeffWord91,seriesCoeff91,partitionWeight91,List.map_cons,List.prod_cons,
    List.sum_cons,pow_add,mon_cons]
  ring

theorem partialRect91 (L : ℝ) (M : ℕ) (l : Parts) :
    partial91 L M l =
      ∑ w ∈ words (range M) l.length, coeffWord91 L w l := by
  induction l with
  | nil => simp [partial91,words,coeffWord91,partitionWeight91,mon]
  | cons x l ih =>
    rw [partial91,List.map_cons,List.prod_cons,List.length_cons,words_sum]
    change (∑ i ∈ range M,seriesCoeff91 L x i)*partial91 L M l = _
    rw [ih,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro w hw
    rw [coeffWord_cons91]

theorem partialLimit91 (L : ℝ) (l : Parts) (h : ∀ x∈l,0<x) :
    Tendsto (fun M : ℕ=>partial91 L M l) atTop (𝓝 (l.map (atom91 L)).prod) := by
  induction l with
  | nil => simp [partial91]
  | cons x l ih =>
    have hx : 0<x := h x (by simp)
    have hl : ∀ y∈l,0<y := fun y hy => h y (by simp [hy])
    simpa only [partial91,List.map_cons,List.prod_cons] using
      ((atomSeries91 L x hx).tendsto_sum_nat.mul (ih hl))

theorem coeffWord_nn91 {L : ℝ} (hL : 0≤L) {l : Parts} (hl : inBox l) (w : Word) :
    0≤coeffWord91 L w l := by
  unfold coeffWord91
  exact mul_nonneg (mul_nonneg (partitionWeight_nn91 w) (by positivity)) (mon_bounds _ hl).1

theorem wordSumLe91 {w : Word} {n M : ℕ} (hw : w ∈ words (range M) n) :
    w.sum≤n*M := by
  obtain ⟨hlen,hall⟩ := words_mem.mp hw
  have aux (w : Word) (h : ∀ x∈w,x<M) : w.sum≤w.length*M := by
    induction w with
    | nil => simp
    | cons a w ih =>
      have ha := h a (by simp)
      have hh := ih (fun x hx=>h x (by simp [hx]))
      simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  rw [← hlen]
  exact aux _ (fun x hx=>mem_range.mp (hall x hx))

theorem rectSubset91 (n M : ℕ) :
    words (range M) n ⊆ (range (n*M+1)).biUnion (counts n) := by
  intro w hw
  apply mem_biUnion.mpr
  exact ⟨w.sum,mem_range.mpr (by have := wordSumLe91 hw;omega),
    Grid.mem.mpr ⟨(words_mem.mp hw).1,rfl⟩⟩

theorem rectUpper91 {L : ℝ} (hL : 0≤L) (M : ℕ) {l : Parts} (hl : inBox l) :
    partial91 L M l ≤ ∑ k ∈ range (l.length*M+1), ∑ w ∈ counts l.length k, coeffWord91 L w l := by
  rw [partialRect91,← sum_biUnion]
  · exact sum_le_sum_of_subset_of_nonneg (rectSubset91 _ _) (fun w _ _=>coeffWord_nn91 hL hl _)
  · intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro w h₁ h₂
    exact hab ((Grid.mem.mp h₁).2.symm.trans (Grid.mem.mp h₂).2)

#print axioms rectUpper91
end EHReflect
