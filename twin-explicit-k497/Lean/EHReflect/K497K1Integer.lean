import EHReflect.K497K1GridBound
import Mathlib.Data.Rat.Floor
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology Set Finset MeasureTheory Grid Four Mirror Weighted Separate Radius

def Hscale : ℕ := 2^16
def Wscale : ℕ := 2^40

def weightQ (N k : ℕ) : ℚ := if k=0 then 2/(N:ℚ) else
  (1/(4*(N:ℚ)))*(2/((k:ℚ)+1)+1/(k:ℚ)+1/((k:ℚ)+2))
def weightInt (N k : ℕ) : ℕ := ⌈(Wscale:ℚ)*weightQ N k⌉₊
def gapInt (lo hi : ℕ→ℤ) (i j : ℕ) : ℕ := max ((lo i-hi j).natAbs) ((hi i-lo j).natAbs)
def billInt (N : ℕ) (lo hi : ℕ→ℤ) : ℕ :=
  ∑ i∈range N,∑ k∈range (N-(i+1)),(gapInt lo hi i (i+1+k))^2*weightInt N k

theorem weight_exact {N : ℕ} (hN : 0<N) (i k : ℕ) :
    rectWeight N i (i+1+k) = (weightQ N k:ℝ) := by
  by_cases hk : k=0
  · subst k
    simp [rectWeight,weightQ]
  · have hne : i+1+k≠i+1 := by omega
    rw [rectWeight,if_neg hne,weightQ,if_neg hk]
    push_cast
    have hN' : (N:ℝ)≠0 := by positivity
    unfold cell
    push_cast
    have e1 : ((i:ℝ)+1+(k:ℝ))/N-(i:ℝ)/N = ((k:ℝ)+1)/N := by ring
    have e2 : ((i:ℝ)+1+(k:ℝ))/N-((i:ℝ)+1)/N = (k:ℝ)/N := by ring
    have e3 : ((i:ℝ)+1+(k:ℝ)+1)/N-(i:ℝ)/N = ((k:ℝ)+2)/N := by ring
    have e4 : ((i:ℝ)+1+(k:ℝ)+1)/N-((i:ℝ)+1)/N = ((k:ℝ)+1)/N := by ring
    rw [e1,e2,e3,e4]
    have hk' : (k:ℝ)≠0 := by exact_mod_cast hk
    field_simp [hN',hk',show (k:ℝ)+1≠0 by positivity,show (k:ℝ)+2≠0 by positivity]
    ring

theorem weight_upper {N : ℕ} (hN : 0<N) (i k : ℕ) :
    rectWeight N i (i+1+k)≤(weightInt N k:ℝ)/Wscale := by
  rw [weight_exact hN]
  have h := Nat.le_ceil ((Wscale:ℚ)*weightQ N k)
  have h' : (Wscale:ℝ)*(weightQ N k:ℝ)≤(weightInt N k:ℝ) := by exact_mod_cast h
  apply (le_div_iff₀ (show 0<(Wscale:ℝ) by norm_num [Wscale])).2
  linarith only [h']

theorem gap_exact (lo hi : ℕ→ℤ) (i j : ℕ) :
    gapCap (fun i=>(lo i:ℝ)/Hscale) (fun i=>(hi i:ℝ)/Hscale) i j=(gapInt lo hi i j:ℝ)/Hscale := by
  unfold gapCap gapInt
  have hs : 0<(Hscale:ℝ) := by norm_num [Hscale]
  rw [show (lo i:ℝ)/Hscale-(hi j:ℝ)/Hscale=((lo i-hi j:ℤ):ℝ)/Hscale by push_cast;ring,
      show (hi i:ℝ)/Hscale-(lo j:ℝ)/Hscale=((hi i-lo j:ℤ):ℝ)/Hscale by push_cast;ring,
      abs_div,abs_div,abs_of_pos hs]
  push_cast
  simp only [Int.cast_natAbs]
  rw [max_div_div_right hs.le]
  simp [Int.cast_abs,Int.cast_sub]

theorem grid_integer {g : ℝ→ℝ} (hg : Continuous g) {B : ℝ} (hB : 0≤B)
    (hLip : ∀ x y,|g x-g y|≤B*|x-y|) {N : ℕ} (hN : 0<N) (lo hi' : ℕ→ℤ)
    (hbox : ∀ i<N,∀ x∈Icc (cell N i) (cell N (i+1)),(lo i:ℝ)/Hscale≤g x ∧ g x≤(hi' i:ℝ)/Hscale) :
    (∫ x in (0:ℝ)..1,∫ y in x..1,pairKernel g x y)≤
      (N:ℝ)*B^2*(1/(N:ℝ))^3/6 + (billInt N lo hi':ℝ)/((Hscale:ℝ)^2*Wscale) := by
  have h := grid_bound hg hB hLip hN _ _ hbox
  apply h.trans
  simp_rw [gap_exact]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have hsum : (∑ i∈range N,∑ k∈range (N-(i+1)),((gapInt lo hi' i (i+1+k):ℝ)/Hscale)^2*rectWeight N i (i+1+k))≤
      ∑ i∈range N,∑ k∈range (N-(i+1)),((gapInt lo hi' i (i+1+k):ℝ)/Hscale)^2*((weightInt N k:ℝ)/Wscale) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_left (weight_upper hN i k) (sq_nonneg _)
  have he : (∑ i∈range N,∑ k∈range (N-(i+1)),((gapInt lo hi' i (i+1+k):ℝ)/Hscale)^2*((weightInt N k:ℝ)/Wscale)) =
      (billInt N lo hi':ℝ)/((Hscale:ℝ)^2*Wscale) := by
    unfold billInt
    push_cast
    simp_rw [sum_div]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    ring
  rw [he] at hsum
  exact (add_le_add_left hsum _).trans_eq (by ring)

#print axioms grid_integer
end EHReflect.Resolution.K497
