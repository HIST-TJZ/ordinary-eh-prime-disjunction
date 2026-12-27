import EHReflect.K91MarkedAnchor
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0

theorem midpoint_of_diameter91 (S : Set ℝ) (hne : S.Nonempty) {R : ℝ} (hR : 0≤R)
    (hdiam : ∀ x∈S, ∀ y∈S, |x-y|≤2*R) :
    ∃ m : ℝ, ∀ x∈S, |x-m|≤R := by
  obtain ⟨y,hy⟩ := hne
  have hne : S.Nonempty := ⟨y,hy⟩
  have hbA : BddAbove S := ⟨y+2*R,fun x hx=>(abs_le.mp (hdiam x hx y hy)).2 |> (fun h=>by linarith)⟩
  have hbB : BddBelow S := ⟨y-2*R,fun x hx=>(abs_le.mp (hdiam x hx y hy)).1 |> (fun h=>by linarith)⟩
  have hh : sSup S ≤ sInf S+2*R := by
    apply csSup_le hne
    intro x hx
    have h : x-2*R≤sInf S := le_csInf hne (fun z hz=>by
      have h := (abs_le.mp (hdiam x hx z hz)).2
      linarith)
    linarith
  refine ⟨(sSup S+sInf S)/2,?_⟩
  intro x hx
  have h1 := le_csSup hbA hx
  have h2 := csInf_le hbB hx
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem distinct_midpoint91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (N : ℕ) (hN : 2≤N)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i≤k → k+1≤N →
      ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ) :
    ∃ gD : ℝ, ∀ w : Word, 2≤w.length → grade w=N →
      |thirdD91 f w-gD|≤2*(N:ℝ)*δ*(w.length-1:ℕ) := by
  let S : Set ℝ := {x | ∃ a b : ℕ, a+b+2=N ∧ x=thirdD91 f [a,b]}
  have hne : S.Nonempty := ⟨thirdD91 f [0,N-2],0,N-2,by omega,rfl⟩
  have hdiam : ∀ x∈S, ∀ y∈S, |x-y|≤2*(2*(N:ℝ)*δ) := by
    rintro x ⟨a,b,hab,rfl⟩ y ⟨c,d,hcd,rfl⟩
    exact (distinct_rank2_diameter91 hf hs hδ N hD a b c d (by omega) (by omega)).trans_eq (by ring)
  obtain ⟨m,hm⟩ := midpoint_of_diameter91 S hne (show 0≤2*(N:ℝ)*δ by positivity) hdiam
  refine ⟨m,?_⟩
  rintro (_|⟨a,w⟩) hw hg
  · simp at hw
  have hw' : 0<w.length := by simp only [List.length_cons] at hw; omega
  have hg' : grade w+a+1=N := by simp [grade] at hg ⊢; omega
  have hr : grade w≥1 := (word_grade_ge_length w).trans' hw'
  have h1 := distinct_rank2_anchor91 hf hδ (grade w) a
    (fun k i hi hk hn=>hD k i hi hk (by omega)) w hw' le_rfl
  have h2 := hm (thirdD91 f [a,grade w-1]) (show thirdD91 f [a,grade w-1]∈S from
    ⟨a,grade w-1,by omega,rfl⟩)
  rw [hg'] at h1
  refine (abs_sub_le (thirdD91 f (a::w)) (thirdD91 f [a,grade w-1]) m).trans ?_
  simp only [List.length_cons,Nat.add_sub_cancel]
  have hl : (w.length:ℝ)=(w.length-1:ℕ)+1 := by exact_mod_cast (by omega : w.length=(w.length-1)+1)
  rw [hl]
  linarith only [h1,h2]

#print axioms distinct_midpoint91
end EHReflect.Moments
