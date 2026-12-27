import EHReflect.LaneControl

/-! The logarithmic length charged to an opened term. -/
noncomputable section
namespace EHReflect.Arithmetic.Opened
open Short Finset Pack

variable {X k m : ℕ} {K : Finset ℕ} {z : Data} {l : List ℕ}

theorem inBox_prod {x : Parts} (h : inBox x) : x.prod ≤ 1 := by
  induction x with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons]
    have ht := List.forall_mem_cons.mp h
    exact (mul_le_of_le_one_right ht.1.1 (ih ht.2)).trans ht.1.2

theorem word_value (hl : 0 < Real.log X) (hw : l ∈ words (primes X) k)
    (hn : l.Nodup) :
    coord X (Short.val l.toFinset) = (digits (Real.log X) l).sum := by
  have hp : Primes l.toFinset := fun p h =>
    prime_large _ _ p ((words_mem.mp hw).2 p (List.mem_toFinset.mp h))
  have he : digits (Real.log X) l = l.map (part (Real.log X)) :=
    List.map_congr_left fun _ h => digit_eq hl (hp _ (List.mem_toFinset.mpr h))
  rw [coord,Short.val,part_product _ _ hp,List.sum_toFinset _ hn,he]

theorem charge {S T : Finset ℕ} (hp : Primes (S ∪ T)) (hd : Disjoint S T) (X : ℕ) :
    coord X (Short.val (S ∪ T)) = coord X (Short.val S) + coord X (Short.val T) := by
  rw [val_union hd]
  exact part_mul _ (val_pos (primes_mono hp subset_union_left))
    (val_pos (primes_mono hp subset_union_right))

theorem width_eq (hl : 0 < Real.log X) (hz : z ∈ (expansion X k K).live X m) :
    coord X (Short.val ((expansion X k K).supp z)) =
      (digits (Real.log X) z.1).sum + coord X z.2.1 +
      coord X (Short.val (total z.2.2.1)) + coord X (Short.val (total z.2.2.2)) := by
  obtain ⟨hi,ho,hs⟩ := live_mem.mp hz
  obtain ⟨hn,ha,hb,hc⟩ := expansion_ok.mp ho
  have hp : Primes (z.1.toFinset ∪ (foot z.2.1 ∪ (total z.2.2.1 ∪ total z.2.2.2))) :=
    primes_mono (eligible_primes _ _) hs
  have hq := primes_mono hp subset_union_right
  have hr := primes_mono hq subset_union_right
  change coord X (Short.val (z.1.toFinset ∪ (foot z.2.1 ∪
    (total z.2.2.1 ∪ total z.2.2.2)))) = _
  rw [charge hp hc,charge hq hb,charge hr ha,foot_val,
    word_value hl (expansion_mem.mp hi).1 hn]
  ring

theorem slots_prime {z : Slots} (hz : z ∈ (slots X).idx) : Primes (total z) :=
  primes_mono (prime_large _ _) ((slots_valid X).supports z hz)

#print axioms width_eq
end EHReflect.Arithmetic.Opened
