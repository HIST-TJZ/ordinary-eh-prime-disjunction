import EHReflect.K91BatchAll
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Limit Set Finset Filter Topology Resolution.Aux224
open Resolution.Sharp (aux_guard224)

def absBatch91 (X : ℕ) (w l0 l1 : ℝ) (F : ℝ→ℝ) (j : Fin 4) : Batch :=
  if j=0 then singletonBatch (1/(2*l0)) F else if j=1 then
    singletonBatch (l0/2) (rescale w aux) else if j=2 then markedQ X w l1 F else markedR X w l1

def absM91 (B w l0 l1 : ℝ) (j : Fin 4) : ℝ :=
  if j=0 then 1/(2*l0)*B^2 else if j=1 then l0/2 else if j=2 then Real.sqrt w/(2*l1)*B^2 else w*l1*Real.sqrt w/2

def absE91 (E1 E2 w l0 l1 eta : ℝ) (j : Fin 4) : ℝ :=
  if j=0 then (E1+eta)/(2*l0) else if j=1 then l0/2*((101/100)/w) else if j=2 then
    (E2+eta)/(2*l1)*(2*Real.sqrt w+eta) else (101/100)*l1/2*(2*Real.sqrt w+eta)

theorem absMajor_sum91 (X Y : ℕ) (w l0 l1 : ℝ) (F : ℝ→ℝ) :
    major X w l0 l1 F Y=∑ j:Fin 4,(absBatch91 X w l0 l1 F j).read (Real.log X) Y := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  simp [major,absBatch91,add_assoc]

theorem absE_sum91 (E1 E2 w l0 l1 eta : ℝ) :
    (∑ j:Fin 4,absE91 E1 E2 w l0 l1 eta j)=
      (E1+eta)/(2*l0)+l0/2*((101/100)/w)+((E2+eta)/(2*l1)+(101/100)*l1/2)*(2*Real.sqrt w+eta) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  simp [absE91]
  ring

theorem absM_nn91 {B w l0 l1 : ℝ} (hw : 0<w) (hl0 : 0<l0) (hl1 : 0<l1) (j : Fin 4) :
    0≤absM91 B w l0 l1 j := by
  fin_cases j <;> unfold absM91 <;> norm_num <;> positivity

theorem absBatch_ready91 {L : ℕ} (he : EHAt L) {H : ℝ→ℝ} {B r w l0 l1 E1 E2 eta : ℝ}
    (hc : SmoothCost 7 B H) (hends : Ends H) (hs : ∀ x,r<x→H x=0)
    (hE1 : energy497 H≤E1) (hE2 : cumulative (deriv (deriv H)) 1≤E2)
    (hr : 0<r) (hw : 0<w) (hw1 : w≤r) (hw2 : w≤1) (hl0 : 0<l0) (hl1 : 0<l1)
    (heps : 0<eta) (j : Fin 4) :
    ∀ᶠ X in atTop,(absBatch91 X w l0 l1 H j).Ready X (absM91 B w l0 l1 j) (w+2*r) (absE91 E1 E2 w l0 l1 eta j) := by
  filter_upwards [ready_eventual he hc hends hs hE1 hE2 hr hw hw1 hw2 hl0 hl1 heps] with X h
  fin_cases j
  · simpa [absBatch91,absM91,absE91] using h.1
  · simpa [absBatch91,absM91,absE91] using h.2.1
  · simpa [absBatch91,absM91,absE91] using h.2.2.1
  · simpa [absBatch91,absM91,absE91] using h.2.2.2

theorem absBatch_type91 {H : ℝ→ℝ} {B w l0 l1 E1 eta : ℝ}
    (hc : SmoothCost 7 B H) (hends : Ends H) (hE1 : energy497 H≤E1)
    (hw : 0<w) (hw2 : w≤1) (hl0 : 0<l0) (heps : 0<eta) (j : Fin 4) :
    ∀ᶠ X in atTop,(absBatch91 X w l0 l1 H j).K⊆primes X ∨
      ((absBatch91 X w l0 l1 H j).K={1} ∧ 0≤(absBatch91 X w l0 l1 H j).pay 1 ∧
        0≤Test.norm X ((absBatch91 X w l0 l1 H j).slot 1)) := by
  filter_upwards [norm_fixed hc hends hE1 heps,aux_guard224,sized_eventual hw hw2] with X hN hG hS
  fin_cases j
  · right
    simpa [absBatch91,singletonBatch] using And.intro (rfl : ({1}:Finset ℕ)={1}) (And.intro
      (show 0≤1/(2*l0) by positivity) hN.1)
  · right
    change ({1}:Finset ℕ)={1} ∧ 0≤l0/2 ∧ 0≤Test.norm X (auxLane w)
    exact ⟨rfl,by positivity,(hG _ hS).1⟩
  · left
    change upto X w⊆primes X
    exact filter_subset _ _
  · left
    change upto X w⊆primes X
    exact filter_subset _ _
#print axioms absBatch_ready91
#print axioms absBatch_type91
end EHReflect.Arithmetic.DirectMark224
