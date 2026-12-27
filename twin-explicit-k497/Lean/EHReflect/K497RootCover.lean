import EHReflect.K497HighPointwise
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
noncomputable section
namespace EHReflect.Resolution.K497
open Polynomial Set Filter Topology
set_option maxHeartbeats 2000000
theorem root_cover {n : ℕ} {p : ℝ[X]} (hp : p ≠ 0)
    (hd : p.natDegree ≤ n) {a b : Fin n → ℝ}
    (hab : ∀ i,a i≤b i)
    (hsep : ∀ i j,i<j→b i<a j)
    (hsign : ∀ i,p.eval (a i) * p.eval (b i) ≤ 0)
    {x : ℝ} (hx : p.eval x=0) : ∃ i, x∈Icc (a i) (b i) := by
  classical
  have hex (i : Fin n) : ∃ z,z∈Icc (a i) (b i) ∧ p.eval z=0 := by
    have h := hsign i
    by_cases ha : p.eval (a i)≤0
    · by_cases hb : 0≤p.eval (b i)
      · exact intermediate_value_Icc (hab i) p.continuous.continuousOn ⟨ha,hb⟩
      · have hae : p.eval (a i)=0 := by
          by_contra hn
          exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg (lt_of_le_of_ne ha hn) (lt_of_not_ge hb))
        exact ⟨a i,left_mem_Icc.mpr (hab i),hae⟩
    · have hb : p.eval (b i)≤0 := nonpos_of_mul_nonpos_right h (lt_of_not_ge ha)
      exact intermediate_value_Icc' (hab i) p.continuous.continuousOn ⟨hb,(lt_of_not_ge ha).le⟩
  choose z hz hzroot using hex
  have hinj : Function.Injective z := by
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · linarith only [(hz i).2,(hz j).1,hsep i j h,he]
    · exact h
    · linarith only [(hz j).2,(hz i).1,hsep j i h,he]
  let S := Finset.univ.image z
  have hS : S.card=n := by simp [S,Finset.card_image_of_injective _ hinj]
  have hsub : S ⊆ p.roots.toFinset := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hzroot i))
  have hc : p.roots.toFinset.card ≤ S.card := by
    rw [hS]
    exact (Multiset.toFinset_card_le _).trans (p.card_roots'.trans hd)
  have he := Finset.eq_of_subset_of_card_le hsub hc
  have hm : x ∈ S := he ▸ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hx))
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
  exact ⟨i,hz i⟩
#print axioms root_cover
end EHReflect.Resolution.K497
