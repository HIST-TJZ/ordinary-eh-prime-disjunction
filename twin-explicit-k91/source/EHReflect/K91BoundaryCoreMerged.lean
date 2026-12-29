import EHReflect.PrimeProbes
import EHReflect.PulseMass
import EHReflect.LevelPrimeQuadrature
/- source K91BoundaryDefs -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Set

def rankBoundary91 (r : ℕ) (rho : ℝ) (s : Bool) (G : ℝ→ℝ) (x y : Parts) :=
  if x.length=r ∧ (if s then least x<rho else least y<rho) then x.prod*|Q G y| else 0

def boundaryPay91 (T rho : ℝ) (s : Bool) (x : Parts) : ℝ :=
  if x.sum≤T ∧ (if s then least x<rho else True) then 1 else 0

def boundaryTarget91 (rho : ℝ) (s : Bool) (G : ℝ→ℝ) (X Z : ℕ) :=
  if s then |sieve (Real.log X) G Z| else
    if least (parts (Real.log X) Z)<rho then |sieve (Real.log X) G Z| else 0

theorem boundaryPay_nn91 (T rho : ℝ) (s : Bool) (x : Parts) : 0≤boundaryPay91 T rho s x := by
  cases s <;> simp only [boundaryPay91,Bool.false_eq_true,if_false,if_true,and_true] <;> split <;> norm_num


#print axioms boundaryPay_nn91
end EHReflect.Arithmetic

/- source K91BoundaryProbe -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Set Moments

theorem probeWt_subset_pow91 {X : ℕ} (hX : 0<Real.log X) (D : Finset ℕ) (hD : D⊆primes X)
    (k : ℕ) :
    (∑ l∈words D k,probeWt X l)=(∑ p∈D,primeWt X p)^k := by
  induction k with
  | zero=>simp [words,probeWt,Pack.seqWt,digits]
  | succ k ih=>
    rw [words_sum,pow_succ',←ih,sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [mul_sum]
    apply sum_congr rfl
    intro l hl
    exact (probe_cons hX (hD hp) l).trans (mul_comm _ _)

theorem probeWt_rough_union91 {X : ℕ} (hX : 0<Real.log X) (D E : Finset ℕ)
    (hD : D⊆primes X) (hED : E⊆D) (k : ℕ) :
    (∑ l∈words D (k+1),if ∃ p∈l,p∈E then probeWt X l else 0)≤
      ((k+1:ℕ):ℝ)*(∑ p∈E,primeWt X p)*(∑ p∈D,primeWt X p)^k := by
  let a : ℝ := ∑ p∈E,primeWt X p
  let b : ℝ := ∑ p∈D,primeWt X p
  have ha : 0≤a := sum_nonneg fun _ _=>primeWt_nn _ _
  have hb : 0≤b := sum_nonneg fun _ _=>primeWt_nn _ _
  let g : ℕ→ℝ := fun n=>∑ l∈words D n,if ∃ p∈l,p∈E then probeWt X l else 0
  have hg : ∀ n, g (n+1)≤a*b^n+b*g n := by
    intro n
    unfold g
    rw [words_sum]
    have H : ∀ p∈D,∀ l∈words D n,
      (if ∃ q∈p::l,q∈E then probeWt X (p::l) else 0)≤
        (if p∈E then probeWt X l*primeWt X p else 0)+
        (if ∃ q∈l,q∈E then probeWt X l else 0)*primeWt X p := by
      intro p hp l hl
      rw [probe_cons hX (hD hp)]
      have hnn := mul_nonneg (probeWt_nn X l) (primeWt_nn X p)
      by_cases h : p∈E <;> by_cases h' : ∃ q∈l,q∈E
      · have h2 : ∃ q∈p::l,q∈E := ⟨p,by simp,h⟩
        simp only [if_pos h,if_pos h',if_pos h2]
        linarith only [hnn]
      · have h2 : ∃ q∈p::l,q∈E := ⟨p,by simp,h⟩
        simp only [if_pos h,if_neg h',if_pos h2,zero_mul,add_zero,le_refl]
      · obtain ⟨q,hq,he⟩ := h'
        have h2 : ∃ q∈p::l,q∈E := ⟨q,List.mem_cons_of_mem _ hq,he⟩
        have h' : ∃ q∈l,q∈E := ⟨q,hq,he⟩
        simp only [if_neg h,if_pos h',if_pos h2,zero_add,le_refl]
      · have h2 : ¬∃ q∈p::l,q∈E := by
          rintro ⟨q,hq,he⟩
          rcases List.mem_cons.mp hq with rfl|hq
          · exact h he
          · exact h' ⟨q,hq,he⟩
        simp only [if_neg h,if_neg h',if_neg h2,zero_mul,add_zero,le_refl]
    have Hsum := sum_le_sum (fun p hp=>sum_le_sum (fun l hl=>H p hp l hl))
    refine Hsum.trans ?_
    simp_rw [sum_add_distrib]
    try rw [sum_add_distrib]
    have h₁ : (∑ p∈D,∑ l∈words D n,if p∈E then probeWt X l*primeWt X p else 0)=a*b^n := by
      have he : ∀ p, (∑ l∈words D n,if p∈E then probeWt X l*primeWt X p else 0)=
          if p∈E then b^n*primeWt X p else 0 := by
        intro p
        by_cases h : p∈E
        · simp only [if_pos h,←sum_mul,probeWt_subset_pow91 hX D hD n,b]
        · simp [h]
      simp_rw [he,←sum_filter]
      have hf : D.filter (fun p=>p∈E)=E := by ext p;simp only [mem_filter];exact ⟨And.right,fun h=>⟨hED h,h⟩⟩
      rw [hf,←mul_sum]
      exact mul_comm _ _
    have h₂ : (∑ p∈D,∑ l∈words D n,(if ∃ q∈l,q∈E then probeWt X l else 0)*primeWt X p)=b*g n := by
      simp_rw [←sum_mul]
      unfold g b
      rw [←mul_sum]
      exact mul_comm _ _
    rw [h₁,h₂]
  have hzero : g 0=0 := by simp [g,words]
  have H (n : ℕ) : g (n+1)≤((n+1:ℕ):ℝ)*a*b^n := by
    induction n with
    | zero =>
      have h := hg 0
      rw [hzero,pow_zero,mul_zero,add_zero] at h
      simpa using h
    | succ n ih =>
      refine (hg (n+1)).trans ?_
      have hh := mul_le_mul_of_nonneg_left ih hb
      rw [pow_succ]
      push_cast at *
      nlinarith only [hh]
  exact H k

#print axioms probeWt_subset_pow91
#print axioms probeWt_rough_union91
end EHReflect.Arithmetic

/- source K91BoundaryProbeActual -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Set Moments Filter Topology

theorem boundaryProbeY91 {X k : ℕ} (hX : 0<Real.log X) (rho T : ℝ) :
    probe X k (boundaryPay91 T rho false)≤(cum X T)^k := by
  have hsub : upto X T⊆primes X := filter_subset _ _
  rw [probe,cum,←probeWt_subset_pow91 hX (upto X T) hsub k]
  have hD : words (upto X T) k⊆words (primes X) k := by
    intro l hl
    apply words_mem.mpr
    exact ⟨(words_mem.mp hl).1,fun p hp=>hsub ((words_mem.mp hl).2 p hp)⟩
  have hf : (words (primes X) k).filter (fun l=>l∈words (upto X T) k)=words (upto X T) k := by
    ext l;simp only [mem_filter];exact ⟨And.right,fun h=>⟨hD h,h⟩⟩
  rw [←hf,sum_filter]
  apply sum_le_sum
  intro l hl
  have hb := digit_box hX hl
  unfold boundaryPay91
  simp only [Bool.false_eq_true,if_false,and_true]
  by_cases h : (digits (Real.log X) l).sum≤T
  · rw [if_pos h,mul_one]
    have he : l∈words (upto X T) k := by
      apply words_mem.mpr
      refine ⟨(words_mem.mp hl).1,?_⟩
      intro p hp
      have hp' := (words_mem.mp hl).2 p hp
      have hmem : digit (Real.log X) p∈digits (Real.log X) l := List.mem_map.mpr ⟨p,hp,rfl⟩
      have hx : digit (Real.log X) p≤(digits (Real.log X) l).sum :=
        List.single_le_sum (fun x hx=>(hb.2 x hx).1) _ hmem
      apply upto_mem.mpr
      exact ⟨hp',by simpa [coord,digit_eq hX (prime_large _ _ _ hp')] using hx.trans h⟩
    rw [if_pos he]
  · rw [if_neg h,mul_zero]
    split <;> first | exact probeWt_nn _ _ | exact le_rfl

theorem boundaryProbeX91 {X k : ℕ} (hX : 0<Real.log X) {rho T : ℝ}
    (hrho : rho≤1) (hRT : rho≤T) :
    probe X (k+1) (boundaryPay91 T rho true)≤((k+1:ℕ):ℝ)*cum X rho*(cum X T)^k := by
  let D := upto X T
  let E := upto X rho
  have hD : D⊆primes X := filter_subset _ _
  have hE : E⊆D := fun p hp=>upto_mem.mpr ⟨(upto_mem.mp hp).1,(upto_mem.mp hp).2.trans hRT⟩
  have H := probeWt_rough_union91 hX D E hD hE k
  refine le_trans ?_ H
  rw [probe]
  have hsub : words D (k+1)⊆words (primes X) (k+1) := by
    intro l hl
    apply words_mem.mpr
    exact ⟨(words_mem.mp hl).1,fun p hp=>hD ((words_mem.mp hl).2 p hp)⟩
  have hf : (words (primes X) (k+1)).filter (fun l=>l∈words D (k+1))=words D (k+1) := by
    ext l;simp only [mem_filter];exact ⟨And.right,fun h=>⟨hsub h,h⟩⟩
  rw [←hf,sum_filter]
  apply sum_le_sum
  intro l hl
  have hb := digit_box hX hl
  unfold boundaryPay91
  simp only [if_true]
  by_cases h : (digits (Real.log X) l).sum≤T ∧ least (digits (Real.log X) l)<rho
  · rw [if_pos h,mul_one]
    have he : l∈words D (k+1) := by
      apply words_mem.mpr
      refine ⟨(words_mem.mp hl).1,?_⟩
      intro p hp
      have hp' := (words_mem.mp hl).2 p hp
      have hmem : digit (Real.log X) p∈digits (Real.log X) l := List.mem_map.mpr ⟨p,hp,rfl⟩
      have hx : digit (Real.log X) p≤(digits (Real.log X) l).sum :=
        List.single_le_sum (fun x hx=>(hb.2 x hx).1) _ hmem
      apply upto_mem.mpr
      exact ⟨hp',by simpa [coord,digit_eq hX (prime_large _ _ _ hp')] using hx.trans h.1⟩
    have hp : ∃ p∈l,p∈E := by
      by_contra! hn
      have h' : rho≤least (digits (Real.log X) l) := by
        apply (least_ge hrho).mpr
        intro t ht
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
        have hprime := (words_mem.mp hl).2 p hp
        have hno := hn p hp
        have hval : rho<coord X p := by
          by_contra! H;exact hno (upto_mem.mpr ⟨hprime,H⟩)
        simpa [coord,digit_eq hX (prime_large _ _ _ hprime)] using hval.le
      exact (not_lt_of_ge h') h.2
    rw [if_pos he,if_pos hp]
  · rw [if_neg h,mul_zero]
    split
    · split <;> first | exact probeWt_nn _ _ | exact le_rfl
    · exact le_rfl

theorem boundaryProbe_limit91 {L : ℕ} (he : EHAt L) {rho T : ℝ} (hrho : 0<rho) (hRT : rho≤T) (hT : T≤1)
    (k : ℕ) (s : Bool) (eps : ℝ) (heps : 0<eps) :
    ∀ᶠ X in atTop,probe X (k+1) (boundaryPay91 T rho s)≤
      (if s then ((k+1:ℕ):ℝ)*rho*T^k else T^(k+1))+eps := by
  have H := cum_limit_at_level he (hrho.le.trans hRT) hT
  cases s
  · have ht := (H.pow (k+1)).eventually (gt_mem_nhds (lt_add_of_pos_right _ heps))
    filter_upwards [ht,window_eventual] with X hx hw
    exact (boundaryProbeY91 hw.log_pos rho T).trans hx.le
  · have H' := cum_limit_at_level he hrho.le (hRT.trans hT)
    have ht := ((H'.const_mul ((k+1:ℕ):ℝ)).mul (H.pow k)).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ heps))
    filter_upwards [ht,window_eventual] with X hx hw
    exact (boundaryProbeX91 hw.log_pos (hRT.trans hT) hRT).trans hx.le
#print axioms boundaryProbe_limit91
end EHReflect.Arithmetic
