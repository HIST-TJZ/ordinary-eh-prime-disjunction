import EHReflect.DirectMarkRate224
import EHReflect.DirectBoardGeneric91
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Set Filter Topology Finset
namespace Batch

theorem coord_inj91 {X p q : ℕ} (hX : 0<Real.log X) (hp : 0<p) (hq : 0<q)
    (h : coord X p=coord X q) : p=q := by
  unfold coord at h
  have h' : Real.log (p:ℝ)=Real.log (q:ℝ) := by
    exact (div_left_inj' hX.ne').mp h
  have h'' := Real.strictMonoOn_log.injOn
    (show (p:ℝ)∈Set.Ioi (0:ℝ) by rw [Set.mem_Ioi];exact_mod_cast hp)
    (show (q:ℝ)∈Set.Ioi (0:ℝ) by rw [Set.mem_Ioi];exact_mod_cast hq) h'
  exact_mod_cast h''

def pick91 (J : Batch) (X : ℕ) (x : Parts) : ℕ :=
  if h : ∃ p∈J.K,x=[coord X p] then Classical.choose h else 1

def pickPay91 (J : Batch) (X : ℕ) (x : Parts) : ℝ :=
  if ∃ p∈J.K,x=[coord X p] then J.pay (J.pick91 X x)/coord X (J.pick91 X x) else 0

def pickLane91 (J : Batch) (X : ℕ) (x : Parts) : Lane := J.slot (J.pick91 X x)

theorem pick_spec91 {J : Batch} {X : ℕ} {x : Parts} (h : ∃ p∈J.K,x=[coord X p]) :
    J.pick91 X x∈J.K ∧ x=[coord X (J.pick91 X x)] := by
  simpa only [pick91,dif_pos h] using Classical.choose_spec h

theorem pick_eq91 {J : Batch} {X q : ℕ} (hX : 0<Real.log X)
    (hK : J.K⊆primes X) (hq : q∈primes X) (h : ∃ p∈J.K,[coord X q]=[coord X p]) :
    J.pick91 X [coord X q]=q := by
  have hs := pick_spec91 h
  have hp := hK hs.1
  exact coord_inj91 hX (prime_large _ _ _ hp).pos (prime_large _ _ _ hq).pos
    (List.singleton_inj.mp hs.2).symm

theorem pickPay_eq91 {J : Batch} {X q : ℕ} (hX : 0<Real.log X)
    (hK : J.K⊆primes X) (hq : q∈primes X) :
    J.pickPay91 X [coord X q]=if q∈J.K then J.pay q/coord X q else 0 := by
  by_cases h : q∈J.K
  · have he : ∃ p∈J.K,[coord X q]=[coord X p] := ⟨q,h,rfl⟩
    rw [pickPay91,if_pos he,if_pos h,pick_eq91 hX hK hq he]
  · have he : ¬∃ p∈J.K,[coord X q]=[coord X p] := by
      intro H
      exact h (pick_eq91 hX hK hq H ▸ (pick_spec91 H).1)
    rw [pickPay91,if_neg he,if_neg h]

theorem selections_one91 (Y : ℕ) :
    selections Y 1 = Y.primeFactors.image (fun p=>[p]) := by
  ext l
  rw [selections_mem,Finset.mem_image]
  constructor
  · rintro ⟨hl,hn,hsub⟩
    obtain ⟨p,rfl⟩ := List.length_eq_one.mp hl
    exact ⟨p,hsub (by simp),rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨rfl,by simp,by simpa only [List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,Finset.singleton_subset_iff] using hp⟩

theorem prefixOne91 {X Y : ℕ} {F : Parts→ℕ→ℝ} (hY : RealColumn X Y) :
    prefixSum (Real.log X) 1 Y F =
      ∑ p∈Y.primeFactors,coord X p*F [coord X p] (Y/p) := by
  rw [prefix_words hY.sq,selections_one91,sum_image (fun _ _ _ _ h=>List.singleton_inj.mp h)]
  apply sum_congr rfl
  intro p hp
  simp [digits,coord,digit_eq hY.log_pos (Nat.prime_of_mem_primeFactors hp)]

theorem probeOne91 {X : ℕ} (hX : 0<Real.log X) (F : Parts→ℝ) :
    probe X 1 F=∑ p∈primes X,primeWt X p*F [coord X p] := by
  rw [probe_step hX]
  simp [probe,words,probeWt,Pack.seqWt,digits,PrimeBand.integral,PrimeBand.cut_all hX]

theorem pick_read91 {J : Batch} {X Y : ℕ} (hY : RealColumn X Y)
    (hK : J.K⊆primes X) :
    prefixSum (Real.log X) 1 Y (fun x T=>J.pickPay91 X x*(J.pickLane91 X x).actual (Real.log X) T)=
      J.read (Real.log X) Y := by
  rw [prefixOne91 hY,read]
  rw [← sum_filter]
  have hI : J.K.filter (fun p=>p∣Y)=Y.primeFactors.filter (fun p=>p∈J.K) := by
    ext p
    simp only [mem_filter,Nat.mem_primeFactors]
    exact ⟨fun h=>⟨⟨prime_large _ _ _ (hK h.1),h.2,hY.sq.ne_zero⟩,h.1⟩,
      fun h=>⟨h.2,h.1.2.1⟩⟩
  rw [hI,sum_filter]
  apply sum_congr rfl
  intro p hp
  have hp' := hY.primes_mem hp
  rw [pickPay_eq91 hY.log_pos hK hp']
  by_cases hm : p∈J.K
  · rw [if_pos hm,if_pos hm,pickLane91,pick_eq91 hY.log_pos hK hp' ⟨p,hm,rfl⟩]
    have h0 := (coord_range hY.log_pos hp').1
    field_simp [h0.ne']
  · rw [if_neg hm,if_neg hm,zero_mul,mul_zero]

theorem pick_probe91 {J : Batch} {X : ℕ} (hX : 0<Real.log X) (hK : J.K⊆primes X) :
    probe X 1 (fun x=>J.pickPay91 X x*Test.norm X (J.pickLane91 X x))=J.amount X := by
  rw [probeOne91 hX,amount]
  have hI : (primes X).filter (fun p=>p∈J.K)=J.K := by
    ext p; simp only [mem_filter];exact ⟨And.right,fun h=>⟨hK h,h⟩⟩
  rw [←hI,sum_filter]
  apply sum_congr rfl
  intro p hp
  rw [pickPay_eq91 hX hK hp]
  by_cases hm : p∈J.K
  · rw [if_pos hm,if_pos hm,pickLane91,pick_eq91 hX hK hp ⟨p,hm,rfl⟩]
    have hc := (coord_range hX hp).1
    unfold primeWt
    field_simp [hc.ne',show (p:ℝ)≠0 by exact_mod_cast (prime_large _ _ _ hp).ne_zero] <;> ring
  · rw [if_neg hm,if_neg hm,zero_mul,mul_zero]
#print axioms pick_read91
#print axioms pick_probe91
end Batch
end EHReflect.Arithmetic
