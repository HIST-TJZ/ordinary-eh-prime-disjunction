import EHReflect.SharpMass

/-! Each tagged integer is counted at most once, even when a tagged prime divides the residual integer. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

abbrev Tagged := Sigma (fun _ : Finset ℕ => ℕ)

def code (z : Tagged) : ℕ := Short.val z.1*z.2

def openTags (X : ℕ) (P : Finset ℕ) (T : Finset (Finset ℕ)) : Finset Tagged :=
  T.sigma (fun U => avoid X (P \ U))

variable {X n : ℕ} {P U : Finset ℕ} {T : Finset (Finset ℕ)} {v : ℝ} {g : ℝ → ℝ}

theorem recover (hp : Primes P) (hu : U ⊆ P) (hn : n ∈ avoid X (P \ U))
    (p : ℕ) (h : p ∈ P) : p ∣ Short.val U*n ↔ p ∈ U := by
  have ha := Arithmetic.Mode.val_dvd_iff (hp p h) (U:=U) (fun a e => hp _ (hu e))
  rw [(hp p h).dvd_mul,ha]
  exact ⟨fun h' => h'.elim id (fun hd => Classical.byContradiction fun he =>
    (avoid_mem.mp hn).2 _ (mem_sdiff.mpr ⟨h,he⟩) hd),Or.inl⟩

theorem unique (hp : Primes P) (ht : ∀ U ∈ T, U ⊆ P) (X : ℕ) :
    Set.InjOn code (openTags X P T) := by
  rintro ⟨U,n⟩ hn ⟨V,m⟩ hm he
  obtain ⟨hU,hn⟩ := Finset.mem_sigma.mp hn
  obtain ⟨hV,hm⟩ := Finset.mem_sigma.mp hm
  have hu := ht U hU
  have hv := ht V hV
  change Short.val U*n = Short.val V*m at he
  have e : U = V := by
    ext p
    by_cases h : p ∈ P
    · rw [← recover hp hu hn p h,← recover hp hv hm p h,he]
    · exact iff_of_false (fun e => h (hu e)) (fun e => h (hv e))
  subst V
  have hn' : 0 < Short.val U := val_pos fun a e => hp _ (hu e)
  rw [Nat.eq_of_mul_eq_mul_left hn' he]

theorem unroll (hp : Primes P) (ht : ∀ U ∈ T, U ⊆ P) (X : ℕ) (v : ℝ) (g : ℝ → ℝ) :
    (∑ U ∈ T, 1/(Short.val U:ℝ) * (-harm v X (P \ U) g (part v (Short.val U)))) =
      ∑ m ∈ (openTags X P T).image code, -g (part v m)/m := by
  rw [sum_image (unique hp ht X),openTags,sum_sigma]
  apply sum_congr rfl
  intro U hU
  have h₀ : 0 < Short.val U := val_pos fun a e => hp _ (ht _ hU e)
  rw [harm,← sum_neg_distrib,mul_sum]
  apply sum_congr rfl
  intro m hm
  have h₁ := (avoid_mem.mp hm).1.1
  simp only [code,part_mul v h₀ h₁,Nat.cast_mul]
  ring

theorem unroll_le (hp : Primes P) (ht : ∀ U ∈ T, U ⊆ P) (hv : 0 < v)
    (hx : v ≤ Real.log X) (hg : ∀ t, g t ≤ 0) (he : Ends g) :
    (∑ U ∈ T, 1/(Short.val U:ℝ) * (-harm v X (P \ U) g (part v (Short.val U)))) ≤
      -harm v X ∅ g 0 := by
  rw [unroll hp ht,harm,avoid_empty,← sum_neg_distrib]
  simp only [zero_add,neg_div]
  let A := (openTags X P T).image code
  have h : ∑ m ∈ A ∩ Finset.Icc 1 X, -(g (part v m)/m) =
      ∑ m ∈ A, -(g (part v m)/m) := by
    apply sum_subset inter_subset_left
    intro m hm hm'
    have ht : m < 1 ∨ X < m := by
      by_contra! h
      exact hm' (mem_inter.mpr ⟨hm,mem_Icc.mpr h⟩)
    rcases ht with h|h
    · rw [show m=0 by omega];simp
    · rw [he _ (part_big hv hx h.le)];simp
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun m _ _ =>
    neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (hg _) (Nat.cast_nonneg _))

#print axioms recover
#print axioms unique
#print axioms unroll
#print axioms unroll_le
end EHReflect.Resolution.Sharp
