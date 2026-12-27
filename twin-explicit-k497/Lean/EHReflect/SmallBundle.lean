import EHReflect.SmallLayer

/-! A simultaneous estimate of any collection of retained small-prime
layers. The absolute bound covers both the alternating sum and its remainder. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Short Finset

def bundle (I : Finset (Finset ℕ)) (c : Finset ℕ → ℝ) (a : ℕ → ℝ) :=
  ∑ S ∈ I, c S * ∏ p ∈ S, a p

def retained (X : ℕ) (a : ℕ → ℝ) := incl (Short.below (pre X)) (layers X) a
def remainder (X : ℕ) (a : ℕ → ℝ) := layer (Short.below (pre X)) (layers X) a

variable {o : Mode} {X m : ℕ} {U V : Finset ℕ}

theorem Sift.bundle_le (h : o.Sift X m) (hu : U ∪ V ⊆ eligible X m) (hd : Disjoint U V)
    {I : Finset (Finset ℕ)} (hi : I ⊆ deck (Short.below (pre X)) (layers X))
    {c : Finset ℕ → ℝ} (hc : ∀ S, |c S| ≤ 1) :
    |o.primeSum X m (fun n => o.event X n U V * bundle I c (o.hit X n)) -
      o.volume X m / tot (U ∪ V) * bundle I c (risk X)| ≤
      o.fee X m (Short.val (U ∪ V)) := by
  let g := fun S : Finset ℕ => fun n => c S * (o.event X n U V * (∏ p ∈ S, o.hit X n p))
  have he : (fun n => o.event X n U V * bundle I c (o.hit X n)) =
      fun n => ∑ S ∈ I, g S n := by
    funext n
    rw [bundle,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he,primeSum_sum o X m I g,bundle,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans <| le_trans ?_
    (sum_le_sum_of_subset_of_nonneg hi (f:=o.layerFee X m (Short.val (U ∪ V)))
       fun _ _ _ => layerFee_nn _ _ _ _ _)
  apply sum_le_sum
  intro S hs
  dsimp only [g]
  rw [primeSum_mul,mul_left_comm (o.volume X m / tot (U ∪ V)) (c S),← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hc S)).trans
    (h.one_layer hu hd (deck_mem.mp (hi hs)).1)

theorem Sift.retained_le (h : o.Sift X m) (hu : U ∪ V ⊆ eligible X m) (hd : Disjoint U V) :
    |o.primeSum X m (fun n => o.event X n U V * retained X (o.hit X n)) -
      o.volume X m / tot (U ∪ V) * retained X (risk X)| ≤
      o.fee X m (Short.val (U ∪ V)) :=
  h.bundle_le hu hd (I:=deck (Short.below (pre X)) (layers X)) (Subset.refl _)
    (c:=fun S => (-1:ℝ)^S.card) (fun S => by simp [abs_pow])

theorem Sift.remainder_le (h : o.Sift X m) (hu : U ∪ V ⊆ eligible X m) (hd : Disjoint U V) :
    |o.primeSum X m (fun n => o.event X n U V * remainder X (o.hit X n)) -
      o.volume X m / tot (U ∪ V) * remainder X (risk X)| ≤
      o.fee X m (Short.val (U ∪ V)) := by
  have hi : edge (Short.below (pre X)) (layers X) ⊆ deck (Short.below (pre X)) (layers X) :=
    fun _ hs => deck_mem.mpr ⟨(edge_mem.mp hs).1,(edge_mem.mp hs).2.le⟩
  simpa only [bundle,one_mul,remainder,layer] using
    h.bundle_le hu hd hi (c:=fun _ => 1) (fun _ => by simp)

open scoped Classical in
def screened (o : Mode) (X m : ℕ) (U V : Finset ℕ) :=
  o.primeSum X m fun n => if passSmall X n then o.event X n U V else 0

theorem primeSum_sub (o : Mode) (X m : ℕ) (f g : ℕ → ℝ) :
    o.primeSum X m (fun n => f n - g n) = o.primeSum X m f - o.primeSum X m g := by
  simp only [primeSum,mul_sub,sum_sub_distrib]

theorem Sift.binary_le (h : o.Sift X m) (U V : Finset ℕ) :
    |o.screened X m U V -
      o.primeSum X m (fun n => o.event X n U V * retained X (o.hit X n))| ≤
      o.primeSum X m (fun n => o.event X n U V * remainder X (o.hit X n)) := by
  classical
  rw [screened,← primeSum_sub]
  apply (primeSum_abs _ _ _ _).trans
  apply primeSum_mono h.toLocation
  intro n p hp hn he
  have hb := bonferroni (Short.below (pre X)) (fun l _ => o.hit_binary hn l) (layers X)
  rw [pass_product he hn h.unit (h.clear_prime hp)] at hb
  have hh : (if passSmall X n then o.event X n U V else 0) =
      o.event X n U V * (if passSmall X n then 1 else 0) := by split <;> simp
  rw [hh,← mul_sub,abs_mul,abs_of_nonneg (event_nn _ _ _ _ _)]
  exact mul_le_mul_of_nonneg_left hb (event_nn _ _ _ _ _)

#print axioms Sift.binary_le
#print axioms Sift.remainder_le
end EHReflect.Arithmetic.Mode
