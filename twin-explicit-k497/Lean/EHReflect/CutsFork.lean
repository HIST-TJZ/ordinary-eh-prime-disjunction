import EHReflect.CutsMove

/-! The relabelled split uses either daughter of the distinguished piece with exactly the same integral. -/
noncomputable section
namespace EHReflect.Moments.Cuts
open Filter Topology MeasureTheory Set Finset


variable {i j n : ℕ} {t : Parts} {f : Parts → ℝ}

theorem skip_perm {u : Parts} {k : ℕ} (hj : j < t.length) (hk : k < u.length)
    (hp : t.Perm u) (he : t.getD j 0 = u.getD k 0) :
    (skipAt j t).Perm (skipAt k u) := by
  have h := (bring_perm hj).trans (hp.trans (bring_perm hk).symm)
  rw [bring,bring,he] at h
  exact h.cons_inv

theorem fork_same (hi : i < t.length) (hj : j < t.length) (x : ℝ) :
    (fork j x t).Perm (fork (relocate i j) x (bring i t)) := by
  have hp := bring_perm hi
  have hk : relocate i j < (bring i t).length := by
    rw [hp.length_eq]
    unfold relocate
    split_ifs <;> omega
  have hs := skip_perm hk hj hp (moved_value hi hj)
  have hh := fork_perm hk x
  rw [moved_value hi hj] at hh
  exact (fork_perm hj x).trans (((hs.symm.cons _).cons _).trans hh.symm)

theorem tail_eq {u : Parts} {k : ℕ} (hf : TailSym f) (hk : k < u.length)
    (hp : u.Perm t) (he : u.getD k 0 = t.getD 0 0) : f (bring k u) = f t := by
  have ht : 0 < t.length := by rw [← hp.length_eq];omega
  have hs := skip_perm hk ht hp he
  have h₁ := hf (t.getD 0 0) _ _ hs
  rw [bring,he]
  refine h₁.trans ?_
  cases t with
  | nil => simp at ht
  | cons y l => rfl

theorem fork_head (t : Parts) (hne : j ≠ i) (x : ℝ) :
    (fork (relocate i j) x (bring i t)).getD 0 0 = t.getD i 0 := by
  obtain ⟨a,ha⟩ : ∃ a, relocate i j = a+1 :=
    ⟨relocate i j-1,by unfold relocate;split_ifs <;> omega⟩
  rw [ha,bring,fork_cons]
  rfl

theorem fork_seated (hf : TailSym f) (hi : i < t.length) (hj : j < t.length)
    (r : Bool) (x : ℝ) :
    f (bring (seat i j r) (fork j x t)) =
      f (fork (relocate i j) (if j=i ∧ r=true then t.getD j 0-x else x) (bring i t)) := by
  have hk : seat i j r < (fork j x t).length := by
    rw [fork_length hj]
    unfold seat
    split <;> omega
  by_cases h : j=i
  · subst j
    have hp := fork_same hi hi x
    rw [show relocate i i = 0 by simp [relocate],bring,fork_zero] at hp
    rw [show relocate i i = 0 by simp [relocate],show bring i t = t.getD i 0 :: skipAt i t by rfl,fork_zero]
    cases r with
    | false =>
      refine tail_eq hf hk (by simpa using hp) ?_
      rw [seat_value hi hi]
      simp
    | true =>
      refine tail_eq hf hk ?_ ?_
      · simpa using hp.trans (List.Perm.swap _ _ _)
      · rw [seat_value hi hi]
        simp
  · rw [if_neg (fun h' => h h'.1)]
    exact tail_eq hf hk (fork_same hi hj x) (by rw [seat_value hi hj,if_neg h,fork_head t h])

theorem branch_seated (hf : TailSym f) (hi : i < t.length) (hj : j < t.length) (r : Bool) :
    branch j (fun u => f (bring (seat i j r) u)) t = branch (relocate i j) f (bring i t) := by
  rw [branch,branch,moved_value hi hj]
  simp_rw [fork_seated hf hi hj]
  by_cases h : j=i ∧ r=true
  · simp only [if_pos h]
    have haux (g : ℝ → ℝ) (s : ℝ) : (∫ x in (0:ℝ)..s, g (s-x)) = ∫ x in (0:ℝ)..s, g x := by
      rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
    exact haux (fun x => f (fork (relocate i j) x (bring i t))) (t.getD j 0)
  · simp only [if_neg h]

#print axioms fork_same
#print axioms fork_seated
#print axioms branch_seated

end EHReflect.Moments.Cuts
