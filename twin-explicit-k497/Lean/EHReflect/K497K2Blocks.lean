import EHReflect.K497K2Partition
namespace EHReflect.Resolution.K497
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0

structure K2Block where
  len : ℕ
  lo : ℤ
  hi : ℤ

def blockLen : List K2Block→ℕ
  | []=>0
  | x::xs=>x.len+blockLen xs

def blockOK (r : Bool) (a : ℕ) (x : K2Block) : Prop :=
  ∀ i : Fin x.len, k2Lo r (a+i)=x.lo ∧ k2Hi r (a+i)=x.hi

instance (r : Bool) (a : ℕ) (x : K2Block) : Decidable (blockOK r a x) := inferInstanceAs (Decidable (∀ i : Fin x.len, k2Lo r (a+i)=x.lo ∧ k2Hi r (a+i)=x.hi))

def blocksOK (r : Bool) (a : ℕ) : List K2Block → Prop
  | []=>True
  | x::xs=>blockOK r a x ∧ blocksOK r (a+x.len) xs

instance (r : Bool) (a : ℕ) (xs : List K2Block) : Decidable (blocksOK r a xs) := by
  induction xs generalizing a with
  | nil=>simp [blocksOK];infer_instance
  | cons x xs ih=>
    letI := ih (a+x.len)
    exact instDecidableAnd

def qRect (Q : ℕ→ℕ) (c m n : ℕ) : ℕ :=
  Q (c+m+n)+Q c-(Q (c+m)+Q (c+n))
def blockRect (Q : ℕ→ℕ) (x y : K2Block) (c : ℕ) : ℕ :=
  (max (x.lo-y.hi).natAbs (x.hi-y.lo).natAbs)^2*qRect Q c x.len y.len

def blockRow (Q : ℕ→ℕ) (x : K2Block) (c : ℕ) : List K2Block→ℕ
  | []=>0
  | y::ys=>blockRect Q x y c+blockRow Q x (c+y.len) ys

def blockBill (Q : ℕ→ℕ) : List K2Block→ℕ
  | []=>0
  | x::xs=>(x.lo-x.hi).natAbs^2 * Q x.len+blockRow Q x 0 xs+blockBill Q xs

theorem blockRow_correct (r : Bool) (a b : ℕ) (x : K2Block) (ys : List K2Block)
    (hab : a+x.len≤b) (hx : blockOK r a x) (hy : blocksOK r b ys) :
    rectangleSum (farPair r) a x.len b (blockLen ys)=blockRow k2Q x (b-a-x.len) ys := by
  induction ys generalizing b with
  | nil=>unfold rectangleSum; simp [blockLen,blockRow,sumNR,sumNR_eq]
  | cons y ys ih=>
    have hy' := hy
    change blockOK r b y ∧ blocksOK r (b+y.len) ys at hy'
    simp only [blockLen,blockRow,rectSplit]
    rw [farRect_constant r a x.len b y.len hab x.lo x.hi y.lo y.hi (fun i hi=>hx ⟨i,hi⟩) (fun i hi=>hy'.1 ⟨i,hi⟩)]
    rw [ih (b+y.len) (by omega) hy'.2]
    have he : b+y.len-a-x.len=b-a-x.len+y.len := by omega
    rw [he]
    rfl

theorem blockBill_correct (r : Bool) (a : ℕ) (xs : List K2Block) (h : blocksOK r a xs) :
    triangleSum (farPair r) a (blockLen xs)=blockBill k2Q xs := by
  induction xs generalizing a with
  | nil=>rfl
  | cons x xs ih=>
    have h' := h
    change blockOK r a x ∧ blocksOK r (a+x.len) xs at h'
    simp only [blockLen,blockBill,triangleSplit]
    rw [farTriangle_constant r a x.len x.lo x.hi (fun i hi=>h'.1 ⟨i,hi⟩)]
    rw [blockRow_correct r a (a+x.len) x xs (by omega) h'.1 h'.2]
    rw [ih (a+x.len) h'.2,show a+x.len-a-x.len=0 by omega]

def nearRow (r : Bool) (i : ℕ) :=
  k2Diag r i+sumNR (min 4 (k2M r-(i+1))) (k2Rect r i)
def nearBill (r : Bool) := sumNR (k2M r) (nearRow r)

theorem k2Bill_split (r : Bool) :
    k2Bill r=nearBill r+triangleSum (farPair r) 0 (k2M r) := by
  rw [k2Bill_rec]
  unfold nearBill triangleSum k2Row nearRow
  rw [←sumNR_add_fn]
  apply sumNR_congr
  intro i hi
  simp only [zero_add]
  let n := k2M r-(i+1)
  have hp : sumNR n (k2Rect r i)=
      sumNR n (fun k=>if k<4 then k2Rect r i k else 0)+
      sumNR n (fun k=>farPair r i (i+1+k)) := by
    rw [←sumNR_add_fn]
    apply sumNR_congr
    intro k hk
    by_cases hh : k<4
    · simp [hh,farPair,k2FarWeight,show i+1+k-i-1=k by omega]
    · have hk0 : k≠0 := by omega
      have hk3 : ¬ k≤3 := by omega
      simp [hh,farPair,k2FarWeight,k2Rect,hk0,hk3,show i+1+k-i-1=k by omega]
  have hmin : sumNR n (fun k=>if k<4 then k2Rect r i k else 0)=sumNR (min 4 n) (k2Rect r i) := by
    by_cases hn : n≤4
    · rw [min_eq_right hn]
      apply sumNR_congr
      intro k hk
      simp [show k<4 by omega]
    · have h4 : 4≤n := by omega
      rw [min_eq_left h4]
      have he : n=4+(n-4) := by omega
      rw [he,sumNR_append]
      have hz : sumNR (n-4) (fun j=>if 4+j<4 then k2Rect r i (4+j) else 0)=0 := by
        induction (n-4) with
        | zero=>rfl
        | succ m ih=>simp only [sumNR,ih];simp [show ¬4+m<4 by omega]
      rw [hz,Nat.add_zero]
      apply sumNR_congr
      intro k hk
      simp [hk]
  rw [hmin] at hp
  change k2Diag r i + sumNR n (k2Rect r i) = _
  rw [hp]
  simp only [Nat.add_assoc]; rfl

#print axioms blockBill_correct
#print axioms k2Bill_split
end EHReflect.Resolution.K497
