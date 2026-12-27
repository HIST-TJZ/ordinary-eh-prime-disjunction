import EHReflect.K497K2BillData
namespace EHReflect.Resolution.K497
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def k2FarWeight (k : ℕ) := if k<4 then 0 else k2Weight k
def k2P (n : ℕ) := sumNR n k2FarWeight
def k2Q (n : ℕ) := sumNR n k2P

theorem sumNR_append (f : ℕ→ℕ) (a b : ℕ) :
    sumNR (a+b) f=sumNR a f+sumNR b (fun i=>f (a+i)) := by
  induction b with
  | zero=>simp [sumNR]
  | succ n ih=>
    rw [Nat.add_succ,sumNR,ih,sumNR]
    omega

theorem sumNR_congr (n : ℕ) (f g : ℕ→ℕ) (h : ∀ i<n,f i=g i) : sumNR n f=sumNR n g := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [sumNR,sumNR,ih (fun i hi=>h i (by omega)),h n (by omega)]

theorem sumNR_mul (n c : ℕ) (f : ℕ→ℕ) : sumNR n (fun i=>c*f i)=c*sumNR n f := by
  induction n with
  | zero=>simp [sumNR]
  | succ n ih=>rw [sumNR,ih,sumNR,Nat.mul_add]

theorem weight_sub (a b : ℕ) :
    sumNR b (fun i=>k2FarWeight (a+i))=k2P (a+b)-k2P a := by
  unfold k2P
  rw [sumNR_append]
  omega

theorem weight_tri (m : ℕ) :
    sumNR m (fun i=>sumNR (m-(i+1)) k2FarWeight)=k2Q m := by
  rw [sumNR_eq,show k2Q m=∑ i∈range m,k2P i by exact sumNR_eq _ _]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  unfold k2P
  congr 1
  omega

-- A range of prefix sums, in reverse order.
theorem sumNR_reverse (m : ℕ) (f : ℕ→ℕ) :
    sumNR m (fun i=>f (m-1-i))=sumNR m f := by
  simp only [sumNR_eq]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  congr 1
  omega

theorem prefix_rect (c m n : ℕ) :
    sumNR m (fun i=>sumNR n (fun j=>k2FarWeight (c+(m-1-i)+j))) =
      (k2Q (c+m+n)+k2Q c)-(k2Q (c+m)+k2Q (c+n)) := by
  have hr := sumNR_reverse m (fun i=>sumNR n (fun j=>k2FarWeight (c+i+j)))
  rw [hr]
  clear hr
  have e (i : ℕ) : sumNR n (fun j=>k2FarWeight (c+i+j))+k2P (c+i)=k2P (c+i+n) := by
    unfold k2P
    rw [sumNR_append (a:=c+i)]
    omega
  have hh : sumNR m (fun i=>sumNR n (fun j=>k2FarWeight (c+i+j))) +
      sumNR m (fun i=>k2P (c+i))=sumNR m (fun i=>k2P (c+i+n)) := by
    induction m with
    | zero=>rfl
    | succ m ih=>
      simp only [sumNR]
      have hm := e m
      omega
  have h1 := sumNR_append k2P c m
  have h2 := sumNR_append k2P (c+n) m
  have he : sumNR m (fun i=>k2P (c+i+n))=sumNR m (fun i=>k2P (c+n+i)) := by
    apply sumNR_congr
    intro i hi
    congr 1
    omega
  rw [he] at hh
  change k2Q (c+m)=k2Q c+_ at h1
  change k2Q (c+n+m)=k2Q (c+n)+_ at h2
  have h3 : c+n+m=c+m+n := by omega
  rw [h3] at h2
  omega
#print axioms prefix_rect
#print axioms weight_tri
end EHReflect.Resolution.K497
