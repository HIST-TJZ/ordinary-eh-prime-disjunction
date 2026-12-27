import EHReflect.K91Span
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset

theorem adaptiveDrift91 {k : ℕ} {B α J : ℝ} {p Δ s : ℕ → ℝ}
    (hB : 0 ≤ B) (ha : 0 ≤ α)
    (hj : |∑ i ∈ range k, Δ i| ≤ B*J)
    (hs : ∀ i ∈ range k, |Δ i| ≤ B*s i) :
    |∑ i ∈ range k, p i*Δ i| ≤ B*(α*J + ∑ i ∈ range k, |p i-α| *s i) := by
  have he : (∑ i ∈ range k, p i*Δ i) =
      α*(∑ i ∈ range k, Δ i) + ∑ i ∈ range k, (p i-α)*Δ i := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg ha]
  have h1 := mul_le_mul_of_nonneg_left hj ha
  have h2 : |∑ i ∈ range k, (p i-α)*Δ i| ≤ ∑ i ∈ range k, |p i-α| * (B*s i) := (abs_sum_le_sum_abs _ _ : |∑ i ∈ range k, (p i-α)*Δ i| ≤ _).trans
    (sum_le_sum (fun i hi => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hs i hi) (abs_nonneg _)))
  have eq : (∑ i ∈ range k, |p i-α| *(B*s i)) =
      B*(∑ i ∈ range k, |p i-α| *s i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [eq] at h2
  linarith only [h1,h2]

theorem adaptiveActual91 {F : Word → ℝ} {N : ℕ} {B α : ℝ}
    (hB : 0 ≤ B) (ha : 0 ≤ α)
    (h : ∀ l r p, grade (node l r p) ≤ N →
      |jump F l r p| ≤ B*((node l r p).length-1 : ℝ))
    (l r : Word) (k : ℕ) (hg : grade (node l r k) ≤ N) (p : ℕ → ℝ) :
    |∑ j ∈ range k, p j*piece F l r k j| ≤
      B*(α*((node l r k).length-1 : ℝ) +
        ∑ j ∈ range k, |p j-α| *spanPrice91 j (k-1-j) (node l r k).length) := by
  apply adaptiveDrift91 hB ha (h _ _ _ hg)
  intro j hj
  have hlt := mem_range.mp hj
  have he : j+(k-1-j)+1=k := by omega
  have hg' : grade (node l r (j+(k-1-j)+1)) ≤ N := by simpa only [he] using hg
  have H := spanBound91 hB h l r j (k-1-j) hg'
  rw [span,he,abs_sub_comm] at H
  exact H

#print axioms adaptiveActual91
end EHReflect.Moments.Coupled
