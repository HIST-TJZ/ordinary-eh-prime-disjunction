import EHReflect.K91RankTransfer
import EHReflect.K91SlabFiniteMerged
noncomputable section
namespace EHReflect.Resolution.K91
open EHReflect EHReflect.Limit EHReflect.Moments EHReflect.Arithmetic Filter Topology MeasureTheory Finset Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

theorem back_rowGeneric91 {β : Type*} {r : Row β Pair} {a c : Pair→Parts}
    {k i : ℕ} (hr : Ordered r a c) (hi : i≤k) (F : ℝ→ℝ) (b : ℝ) (g : Parts→ℝ) :
    r.eval (markedGeneric a c F b k (g∘back i))=r.eval (markedGeneric a c F b k g) := by
  let G := fun l t : Parts=>((k+1).factorial:ℝ)*l.prod*g l*(Q (rescale b F) t)^2
  refine Eq.trans ?_ (hr k i hi G)
  congr 1
  funext w
  unfold markedGeneric selectRank
  split
  · next hl =>
    have he := back_perm (show i<(a w).length by omega)
    simp only [G,he.prod_eq,Function.comp_apply]
  · rfl

theorem oriented_evalGeneric91 {β : Type*} {r : Row β Pair} (ho : Ordered r first last)
    (j : ℕ) (o : Bool) :
    r.eval (markedGeneric first last EHReflect.Arithmetic.Frozen91.fine (f:ℝ) 2 (slabOriented j o)) =
      r.eval (markedGeneric first last EHReflect.Arithmetic.Frozen91.fine (f:ℝ) 2 (slabTest j)) := by
  cases o
  · rfl
  · change r.eval (markedGeneric first last EHReflect.Arithmetic.Frozen91.fine (f:ℝ) 2 ((slabTest j∘back 2)∘back 1))=_
    rw [back_rowGeneric91 ho (by decide : 1≤2),back_rowGeneric91 ho (by decide : 2≤2)]

theorem fine_marked_eq91 {g : Parts→ℝ} (w : Pair) (hr : (tau:ℝ)≤least (last w)) :
    markedGeneric first last EHReflect.Arithmetic.Frozen91.fine (f:ℝ) 2 g w=marked first last (f:ℝ) 2 g w := by
  have hf : 0<(f:ℝ) := by norm_num [f]
  have hf1 : (f:ℝ)≤1 := by norm_num [f]
  have hft : (f:ℝ)≤(tau:ℝ) := by norm_num [f,tau]
  unfold markedGeneric selectRank marked
  have hQ : Q (rescale (f:ℝ) EHReflect.Arithmetic.Frozen91.fine) (last w)=1 :=
    EHReflect.Arithmetic.Frozen91.profile_rough91 EHReflect.Arithmetic.Quartic91.actual_profile hf hf1 (hft.trans hr)
  simp only [hQ,square_rough hf hf1 (hft.trans hr),one_pow]

theorem generic_oriented_nn91 (j : ℕ) (o : Bool) (w : Pair) :
    0 ≤ markedGeneric first last EHReflect.Arithmetic.Frozen91.fine (f:ℝ) 2 (slabOriented j o) w := by
  unfold markedGeneric selectRank
  split
  · next hl =>
    obtain ⟨x,y,z,hxyz⟩:=triple_of_length (by omega : (first w).length=3)
    have hpos : posList (first w) := w.1.2
    rw [hxyz] at hpos
    have hx:0<x:=hpos x (by simp)
    have hy:0<y:=hpos y (by simp)
    have hz:0<z:=hpos z (by simp)
    have hn:=slabNorm_pos (slabN j)
    have htest : 0≤slabOriented j o (first w) := by
      rw [hxyz]
      cases o <;> simp [slabOriented,slabTest,back,slabG] <;> positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pos_product w.1.2).le) htest) (sq_nonneg _)
  · exact le_rfl

theorem slab_row_approxGeneric91 {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
    (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos) (hs : unitRows u R first)
    (ho : ∀ᶠ i in (u:Filter ι),Ordered (R i) first last)
    (j : ℕ) (hj : j<52) (o : Bool) (k : ℕ) (hk:k=1∨k=2) (ε : ℝ) (he:0<ε) :
    ∀ᶠ i in (u:Filter ι),
      (R i).eval (maskedCore (slabMask j o) k) ≤
      (1+ε)*(if k=1 then lowPrice j else weightedPrice j) *
        (R i).eval (markedGeneric first last EHReflect.Arithmetic.Frozen91.fine (f:ℝ) 2 (slabTest j)) := by
  obtain ⟨η,hη,hpoint⟩:=slab_point_mask j hj o k hk he
  filter_upwards [hp,hs η hη,ho] with i hip his hio
  rw [←oriented_evalGeneric91 hio j o,←Row.smul]
  apply eval_mono_holds hip his
  intro w hw
  classical
  change maskedCore (slabMask j o) k w ≤ (1+ε)*(if k=1 then lowPrice j else weightedPrice j) *
    markedGeneric first last EHReflect.Arithmetic.Frozen91.fine (f:ℝ) 2 (slabOriented j o) w
  by_cases h : slabMask j o w
  · rw [fine_marked_eq91 w h.1.2.2.2.2]
    exact hpoint w h hw
  · rw [maskedCore,if_neg h]
    have hc : 0≤(if k=1 then lowPrice j else weightedPrice j) := by split <;> first | exact (lowPrice_pos j).le | exact (weightedPrice_pos j).le
    exact mul_nonneg (mul_nonneg (by linarith) hc) (generic_oriented_nn91 j o w)

theorem regular_row_approxGeneric91 {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
    (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos) (hs : unitRows u R first)
    (k : ℕ) (hk:k=1∨k=2) (ε : ℝ) (he:0<ε) :
    ∀ᶠ i in (u:Filter ι),
      (R i).eval (maskedCore regularMask k) ≤
      (1+ε)^(if k=1 then 2 else 1)*(if k=1 then regLowPrice else regWeightedPrice) *
        (R i).eval (markedGeneric first last EHReflect.Arithmetic.Frozen91.fine (f:ℝ) 2 regularTest) := by
  obtain ⟨η,hη,hpoint⟩:=regular_point_mask k hk he
  filter_upwards [hp,hs η hη] with i hip his
  rw [←Row.smul]
  apply eval_mono_holds hip his
  intro w hw
  classical
  change maskedCore regularMask k w ≤ (1+ε)^(if k=1 then 2 else 1)*(if k=1 then regLowPrice else regWeightedPrice)*
    markedGeneric first last EHReflect.Arithmetic.Frozen91.fine (f:ℝ) 2 regularTest w
  by_cases h : regularMask w
  · rw [fine_marked_eq91 w h.1.2.2.2.2]
    exact hpoint w h hw
  · rw [maskedCore,if_neg h]
    have hc : 0≤(if k=1 then regLowPrice else regWeightedPrice) := by
      unfold regLowPrice regWeightedPrice
      have := cutP_pos
      split <;> positivity
    have hn : 0 ≤ markedGeneric first last EHReflect.Arithmetic.Frozen91.fine (f:ℝ) 2 regularTest w := by
      unfold markedGeneric selectRank regularTest
      split
      · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pos_product w.1.2).le) (sq_nonneg _)) (sq_nonneg _)
      · exact le_rfl
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) hc) hn
#print axioms slab_row_approxGeneric91
#print axioms regular_row_approxGeneric91
end EHReflect.Resolution.K91
