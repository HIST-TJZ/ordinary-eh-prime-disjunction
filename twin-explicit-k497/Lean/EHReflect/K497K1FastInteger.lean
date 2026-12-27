import EHReflect.K497K1Integer
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace EHReflect.Resolution.K497
open Finset Filter Topology Set MeasureTheory

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

theorem ceilDiv_bound (a b : ℕ) (hb : 0<b) : (a:ℝ)/b ≤ (ceilDiv a b:ℝ) := by
  have hm := Nat.mod_lt (a+b-1) hb
  have hq := Nat.mod_add_div (a+b-1) b
  have h : a≤b*ceilDiv a b := by unfold ceilDiv; omega
  apply (div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)).2
  push_cast at *
  simpa only [mul_comm] using (show (a:ℝ)≤(b:ℝ)*(ceilDiv a b:ℝ) by exact_mod_cast h)

def fastWeight (N k : ℕ) : ℕ := if k=0 then ceilDiv (2*Wscale) N else
  ceilDiv (2*Wscale) (4*N*(k+1)) + ceilDiv Wscale (4*N*k) + ceilDiv Wscale (4*N*(k+2))

theorem fastWeight_upper {N : ℕ} (hN : 0<N) (i k : ℕ) :
    rectWeight N i (i+1+k)≤(fastWeight N k:ℝ)/Wscale := by
  rw [weight_exact hN]
  apply (le_div_iff₀ (show 0<(Wscale:ℝ) by norm_num [Wscale])).2
  by_cases hk : k=0
  · subst k
    simp [weightQ,fastWeight]
    have hh := ceilDiv_bound (2*Wscale) N hN
    push_cast at hh
    convert hh using 1 <;> ring
  · simp only [weightQ,fastWeight,if_neg hk]
    push_cast
    have h1 := ceilDiv_bound (2*Wscale) (4*N*(k+1)) (by positivity)
    have h2 := ceilDiv_bound Wscale (4*N*k) (by have : 0<k := Nat.pos_of_ne_zero hk;positivity)
    have h3 := ceilDiv_bound Wscale (4*N*(k+2)) (by positivity)
    push_cast at h1 h2 h3
    have hh := add_le_add (add_le_add h1 h2) h3
    convert hh using 1
    field_simp [show (N:ℝ)≠0 by positivity,show (k:ℝ)≠0 by exact_mod_cast hk,show (k:ℝ)+1≠0 by positivity,show (k:ℝ)+2≠0 by positivity]
    ring

def billFast (N : ℕ) (lo hi : ℕ→ℤ) : ℕ := ∑ i∈range N,∑ k∈range (N-(i+1)),(gapInt lo hi i (i+1+k))^2*fastWeight N k

theorem grid_fast {g : ℝ→ℝ} (hg : Continuous g) {B : ℝ} (hB : 0≤B)
    (hLip : ∀ x y,|g x-g y|≤B*|x-y|) {N : ℕ} (hN : 0<N) (lo hi' : ℕ→ℤ)
    (hbox : ∀ i<N,∀ x∈Icc (cell N i) (cell N (i+1)),(lo i:ℝ)/Hscale≤g x ∧ g x≤(hi' i:ℝ)/Hscale) :
    (∫ x in (0:ℝ)..1,∫ y in x..1,pairKernel g x y)≤
      (N:ℝ)*B^2*(1/(N:ℝ))^3/6 + (billFast N lo hi':ℝ)/((Hscale:ℝ)^2*Wscale) := by
  have h := grid_bound hg hB hLip hN _ _ hbox
  apply h.trans
  simp_rw [gap_exact]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have hsum : (∑ i∈range N,∑ k∈range (N-(i+1)),((gapInt lo hi' i (i+1+k):ℝ)/Hscale)^2*rectWeight N i (i+1+k))≤
      ∑ i∈range N,∑ k∈range (N-(i+1)),((gapInt lo hi' i (i+1+k):ℝ)/Hscale)^2*((fastWeight N k:ℝ)/Wscale) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_left (fastWeight_upper hN i k) (sq_nonneg _)
  have he : (∑ i∈range N,∑ k∈range (N-(i+1)),((gapInt lo hi' i (i+1+k):ℝ)/Hscale)^2*((fastWeight N k:ℝ)/Wscale)) =
      (billFast N lo hi':ℝ)/((Hscale:ℝ)^2*Wscale) := by
    unfold billFast
    push_cast
    simp_rw [sum_div]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    ring
  rw [he] at hsum
  exact (add_le_add_left hsum _).trans_eq (by ring)

#print axioms grid_fast
end EHReflect.Resolution.K497
