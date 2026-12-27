import EHReflect.Whole

/-! Common prime divisors of different columns always divide the
specified obstruction, including at the reflected endpoints. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset

variable {X n m p : ℕ} {o : Mode}

theorem clean_eligible (hn : n ∈ Icc 1 X) (h : clearSmall X n) (ht : ¬ tainted X n) :
    n.primeFactors ⊆ eligible X 1 := by
  intro p hp
  obtain ⟨ha,hb,_⟩ := Nat.mem_primeFactors.mp hp
  have hh := clears_large hn h ha hb
  exact eligible_mem.mpr ⟨hh,fun e => ht ⟨p,hh,hb,Or.inr e⟩,fun e =>
    ha.ne_one (Nat.eq_one_of_dvd_one e)⟩

theorem Whole.eligible_base (h : Whole X n) : n.primeFactors ⊆ eligible X 1 :=
  clean_eligible h.range.1 h.small.1 fun e => h.clean (Or.inl e)

theorem Whole.eligible_side (h : Whole X n) (s : Bool) :
    (reflected s X n).primeFactors ⊆ eligible X 1 := by
  cases s
  · exact clean_eligible h.range.2.1 h.small.2.1 fun e => h.clean (Or.inr (Or.inl e))
  · exact clean_eligible h.range.2.2 h.small.2.2 fun e => h.clean (Or.inr (Or.inr e))

theorem Whole.base_side (h : Whole X n) (s : Bool) :
    Disjoint n.primeFactors (reflected s X n).primeFactors := by
  apply disjoint_left.mpr
  intro p hp ht
  have ha := dvd_add (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors ht)
  have hh := (eligible_mem.mp (h.eligible_base hp)).2.1
  have hn := (mem_Icc.mp h.range.1).2
  apply hh
  cases s
  · change p ∣ n+(X-n) at ha
    rw [Nat.add_sub_of_le hn] at ha
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 6) (X+6)
  · change p ∣ n+(X+6-n) at ha
    rw [Nat.add_sub_of_le (show n ≤ X+6 by omega)] at ha
    exact dvd_mul_of_dvd_right ha (6*X)

theorem Whole.sides (h : Whole X n) (s : Bool) :
    Disjoint (reflected s X n).primeFactors (reflected (!s) X n).primeFactors := by
  suffices Disjoint (X-n).primeFactors (X+6-n).primeFactors by
    cases s
    · exact this
    · exact this.symm
  apply disjoint_left.mpr
  intro p hp ht
  have hn := (mem_Icc.mp h.range.1).2
  have he : p ∣ 6 := by
    rw [show 6 = (X+6-n)-(X-n) by omega]
    exact Nat.dvd_sub (Nat.dvd_of_mem_primeFactors ht) (Nat.dvd_of_mem_primeFactors hp)
  apply (eligible_mem.mp (h.eligible_side false hp)).2.1
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left he X) (X+6)

theorem Whole.eligible_extra (h : Whole X n) (s : Bool) (hd : m ∣ n) :
    (reflected s X n).primeFactors ⊆ eligible X m := by
  intro p hp
  have hh := eligible_mem.mp (h.eligible_side s hp)
  refine eligible_mem.mpr ⟨hh.1,hh.2.1,fun he => ?_⟩
  exact disjoint_left.mp (h.base_side s) (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,he.trans hd,h.valid.base.ne_zero⟩) hp

theorem Whole.routed (h : Whole X n) (hl : o.Location X m) (he : o.On X m n p) :
    Routed X m (o.Y X n) (o.Z X n) := by
  cases o with
  | direct s =>
    rw [hl.fixed s rfl]
    exact ⟨h.valid.base,h.valid.sides _,h.eligible_base,h.eligible_side _,h.base_side _⟩
  | reverse s d =>
    have hd : m ∣ n := ⟨p,he⟩
    exact ⟨h.valid.sides _,h.valid.sides _,h.eligible_extra _ hd,
      h.eligible_extra _ hd,h.sides _⟩

#print axioms Whole.routed
end EHReflect.Arithmetic
