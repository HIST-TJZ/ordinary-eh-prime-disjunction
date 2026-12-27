import EHReflect.Codes
import EHReflect.FlatModel

/-! A block of independent summation variables. Repetitions internal
to a same-column square are allowed. Cross-block collisions are not. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset

abbrev primes (X : ℕ) := large X (pre X)

structure Pack (α : Type*) where
  idx : Finset α
  supp : α → Finset ℕ
  wt : α → ℝ
  ok : α → Prop
  tag : α → List ℕ

namespace Pack
open Classical

variable {α β : Type*} {X j k : ℕ} {B C : ℝ} {P : Pack α} {Q : Pack β}

def times (P : Pack α) (Q : Pack β) : Pack (α × β) where
  idx := P.idx ×ˢ Q.idx
  supp := fun i => P.supp i.1 ∪ Q.supp i.2
  wt := fun i => P.wt i.1 * Q.wt i.2
  ok := fun i => P.ok i.1 ∧ Q.ok i.2 ∧ Disjoint (P.supp i.1) (Q.supp i.2)
  tag := fun i => P.tag i.1 ++ Q.tag i.2

structure Valid (P : Pack α) (X j : ℕ) : Prop where
  supports : ∀ i ∈ P.idx, P.supp i ⊆ primes X
  exactWt : ∀ i ∈ P.idx, P.ok i → P.wt i = 1/(Short.val (P.supp i):ℝ)
  encode : Set.InjOn P.tag P.idx
  length : ∀ i ∈ P.idx, (P.tag i).length = j
  divides : ∀ i ∈ P.idx, ∀ d ∈ P.tag i, d ∣ Short.val (P.supp i)

structure Bound (P : Pack α) (X : ℕ) (B : ℝ) : Prop where
  nn : ∀ i ∈ P.idx, 0 ≤ P.wt i
  mass : ∑ i ∈ P.idx, P.wt i ≤ B
  touch : ∀ p ∈ primes X, (∑ i ∈ P.idx, if p ∈ P.supp i then P.wt i else 0) ≤ B*(1/p)
  bad : (∑ i ∈ P.idx, if P.ok i then 0 else P.wt i) ≤ B*(1/pre X)

theorem Bound.nonneg (h : P.Bound X B) : 0 ≤ B :=
  (sum_nonneg h.nn).trans h.mass

theorem Valid.fibre (h : P.Valid X j) {I : Finset α} (hs : I ⊆ P.idx) :
    Fibre I (fun i => Short.val (P.supp i)) j :=
  Fibre.of_code (h.encode.mono hs) (fun i hi => h.length i (hs hi))
    (fun i hi => h.divides i (hs hi))

theorem val_subset {A D : Finset ℕ} (hs : A ⊆ D) : Short.val A ∣ Short.val D :=
  prod_dvd_prod_of_subset _ _ id hs

theorem Valid.times (h : P.Valid X j) (g : Q.Valid X k) :
    (P.times Q).Valid X (j+k) where
  supports i hi := union_subset (h.supports _ (mem_product.mp hi).1)
    (g.supports _ (mem_product.mp hi).2)
  exactWt i hi ho := by
    obtain ⟨ha,hb⟩ := mem_product.mp hi
    change P.wt i.1 * Q.wt i.2 = 1 / (Short.val (P.supp i.1 ∪ Q.supp i.2):ℝ)
    rw [h.exactWt _ ha ho.1,g.exactWt _ hb ho.2.1,val_union ho.2.2,Nat.cast_mul,
      div_mul_div_comm,one_mul]
  encode := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    have hh : P.tag a = P.tag c ∧ Q.tag b = Q.tag d := List.append_inj he
      ((h.length _ ha).trans (h.length _ hc).symm)
    exact Prod.ext (h.encode ha hc hh.1) (g.encode hb hd hh.2)
  length i hi := by
    obtain ⟨ha,hb⟩ := mem_product.mp hi
    change (P.tag i.1 ++ Q.tag i.2).length = j+k
    rw [List.length_append,h.length _ ha,g.length _ hb]
  divides i hi d hd := by
    obtain ⟨ha,hb⟩ := mem_product.mp hi
    rcases List.mem_append.mp hd with e | e
    · exact (h.divides _ ha d e).trans (val_subset subset_union_left)
    · exact (g.divides _ hb d e).trans (val_subset subset_union_right)

#print axioms Valid.times
#print axioms Valid.fibre
end Pack
end EHReflect.Arithmetic
