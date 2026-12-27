import EHReflect.RowsMono

/-! Uniform control of the difference between the actual residual
coordinate and the one obtained by completing the prefix to mass one. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit Filter Topology

structure PrefixRoom (X k : ℕ) (x : Parts) (T : ℕ) : Prop where
  len : x.length = k
  box : inBox x
  nonneg : 0 ≤ part (Real.log X) T
  lower : part (Real.log X) T ≤ 1-x.sum
  upper : 1-x.sum ≤ 1
  gap : 1-x.sum-part (Real.log X) T ≤ Real.log 3 / Real.log X

variable {X k Y T : ℕ} {l : List ℕ} {x : Parts}

theorem box_sum_nonneg (hx : inBox x) : 0 ≤ x.sum :=
  List.sum_nonneg fun _ ht => (hx _ ht).1

theorem RealColumn.room (h : RealColumn X Y) (hl : l ∈ selections Y k) :
    PrefixRoom X k (digits (Real.log X) l) (Y/l.prod) := by
  obtain ⟨ha,_,hb⟩ := selections_mem.mp hl
  have hw : l ∈ words (primes X) k :=
    words_mem.mpr ⟨ha,fun _ hp => h.primes_mem (hb (List.mem_toFinset.mpr hp))⟩
  obtain ⟨hx,hu⟩ := digit_box h.log_pos hw
  have hd := selection_dvd h.sq.ne_zero hl
  have hm := Nat.mul_div_cancel' hd
  have hp : 0 < l.prod := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h.sq.ne_zero)
  have ht : 0 < Y/l.prod := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h.sq.ne_zero) hd) hp
  have he := part_mul (Real.log X) hp ht
  rw [hm,← digits_sum h.log_pos (selection_orders h.sq hl) (h.sq.squarefree_of_dvd hd)] at he
  refine ⟨hx,hu,div_nonneg (Real.log_natCast_nonneg _) h.log_pos.le,?_,
    sub_le_self _ (box_sum_nonneg hu),?_⟩
  · linarith only [he,h.part_le]
  · linarith only [he,(abs_le.mp h.near).1]

theorem PrefixRoom.coord (h : PrefixRoom X k x T) : 1-x.sum ∈ Set.Icc (0:ℝ) 1 :=
  ⟨h.nonneg.trans h.lower,h.upper⟩

theorem PrefixRoom.here (h : PrefixRoom X k x T) : part (Real.log X) T ∈ Set.Icc (0:ℝ) 1 :=
  ⟨h.nonneg,h.lower.trans h.upper⟩

theorem log_gap_zero : Tendsto (fun X : ℕ => Real.log 3 / Real.log X) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem sieve_prime_one {b L : ℝ} (hb : 0 < b) (ht : b ≤ part L T) (hp : T.Prime) :
    sieve L (sieveProfile b) T = 1 := by
  apply Eq.trans (Q_rough hb (fun t hu => profile_vanish hb hu) (l:=parts L T) ?_)
    (profile_unit b)
  intro u hu
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hu
  have he : p = T := by simpa [hp.primeFactors] using mem_toList.mp hp'
  subst p
  exact ht

#print axioms RealColumn.room
end EHReflect.Arithmetic
