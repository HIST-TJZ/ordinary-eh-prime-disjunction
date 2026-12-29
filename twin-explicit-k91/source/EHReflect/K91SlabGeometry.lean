import EHReflect.K91SlabReal
noncomputable section
namespace EHReflect.Resolution.K91
open Set Filter Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem lower_log {w : ℝ} (hw : 0≤w) (hw' : w≤1/6) :
    6*w*Real.log (5/6)≤Real.log (1-w) := by
  have hconc : ConcaveOn ℝ (Ioi 0) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have h := hconc.2
    (show (1:ℝ)∈Ioi 0 by norm_num) (show (5/6:ℝ)∈Ioi 0 by norm_num)
    (by linarith : 0≤1-6*w) (by positivity : 0≤6*w) (by ring : 1-6*w+6*w=1)
  simp only [smul_eq_mul,Real.log_one,mul_zero,zero_add] at h
  have he : (1-6*w)*(1:ℝ)+6*w*(5/6)=1-w := by ring
  rw [he] at h
  exact h

theorem lower_power {w : ℝ} (hw : 0<w) (hw' : w≤1/6) {n c : ℕ}
    (hn : (n:ℝ)*w≤c) : (5/6:ℝ)^(6*c)≤(1-w)^n := by
  have h1 : 0<(1-w) := by linarith
  have h2 : 0<(5/6:ℝ) := by norm_num
  have hl := mul_le_mul_of_nonneg_left (lower_log hw.le hw') (show 0≤(n:ℝ) by positivity)
  have hlog : Real.log (5/6:ℝ)≤0 := Real.log_nonpos h2.le (by norm_num)
  have h3 := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ)≤6)) hlog
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  push_cast
  calc
    6*(c:ℝ)*Real.log (5/6) ≤ 6*((n:ℝ)*w)*Real.log (5/6) := h3
    _ = (n:ℝ)*(6*w*Real.log (5/6)) := by ring
    _ ≤ _ := hl

theorem slab_lower_power (j : ℕ) (hj : j<52) :
    (5/6:ℝ)^(6*slabC j)≤(1-(slabW j:ℝ))^(slabN j) := by
  have hW : 0<(slabW j:ℝ) := by
    rw [slabW_real]
    have hu := slabU_pos j
    have hd : 0<(d:ℝ) := by norm_num [d]
    linarith only [hu,hd]
  have h := slabCells j hj
  have hW' : (slabW j:ℝ)≤1/6 := by have hh := (Rat.cast_le (K:=ℝ)).mpr h.2.2.2.2.2.1; push_cast at hh; exact hh
  have hn : (slabN j:ℝ)≤(slabC j:ℝ)/(slabW j:ℝ) := by exact_mod_cast h.2.2.2.1
  exact lower_power hW hW' ((le_div_iff₀ hW).1 hn)

theorem slab_approx_lower (j : ℕ) (hj : j<52) {ε : ℝ} (he : 0<ε) :
    ∃ η>0, ∀ z : ℝ, 0≤z→1-(slabW j:ℝ)-η≤z →
      (5/6:ℝ)^(6*slabC j)/(1+ε)≤z^(slabN j) ∧
      (5/6:ℝ)^(6*slabC j)/(1+ε)≤z^(slabN j-1) := by
  let L : ℝ := (5/6:ℝ)^(6*slabC j)
  have hL : 0<L := by unfold L;positivity
  have h₀ := slab_lower_power j hj
  have hlt : L/(1+ε)<(1-(slabW j:ℝ))^(slabN j) :=
    (div_lt_self hL (by linarith)).trans_le h₀
  have hc : Continuous (fun η:ℝ=>(1-(slabW j:ℝ)-η)^(slabN j)) := by fun_prop
  have hE : ∀ᶠ η : ℝ in 𝓝 0, L/(1+ε)<(1-(slabW j:ℝ)-η)^(slabN j) :=
    (hc.continuousAt.eventually (lt_mem_nhds (by simpa using hlt)))
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp hE
  have hw : (slabW j:ℝ)≤1/6 := by have hh := (Rat.cast_le (K:=ℝ)).mpr (slabCells j hj).2.2.2.2.2.1; push_cast at hh; exact hh
  let η' := min (η/2) (1/4)
  have hη' : 0<η' := lt_min (by positivity) (by norm_num)
  have hηlt : η'<η := (min_le_left ..).trans_lt (by linarith)
  have hy : L/(1+ε)<(1-(slabW j:ℝ)-η')^(slabN j) := hball (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hη']; exact hηlt)
  refine ⟨η',hη',fun z hz hz' => ?_⟩
  have hbase : 0≤1-(slabW j:ℝ)-η' := by
    have hh : η'≤1/4 := min_le_right _ _
    linarith only [hh,hw]
  have hpow := (hy.le.trans (pow_le_pow_left₀ hbase hz' _))
  refine ⟨hpow,?_⟩
  by_cases hz1 : 1≤z
  · have hL1 : L≤1 := by unfold L;exact pow_le_one₀ (by norm_num) (by norm_num)
    exact ((div_le_self hL.le (by linarith)).trans hL1).trans (one_le_pow₀ hz1)
  · have hn : slabN j-1≤slabN j := Nat.sub_le _ _
    exact hpow.trans (pow_le_pow_of_le_one hz (le_of_not_ge hz1) hn)

theorem min_pos_of_product {x y z : ℝ} (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hd : x≤2*(d:ℝ)) (hs : x+y+z≤2) (hp : (t:ℝ)<x*y*z) :
    (slabU 0:ℝ) < min y z := by
  rw [slabU_start_real,lt_min_iff]
  have hden : 0<4*(d:ℝ) := by norm_num [d]
  constructor
  · apply (div_lt_iff₀ hden).2
    have hz2 : z≤2 := by linarith
    exact hp.trans_le (calc
      x*y*z ≤ (2*(d:ℝ))*y*2 := mul_le_mul (mul_le_mul_of_nonneg_right hd hy.le) hz2 hz.le (mul_nonneg (by norm_num [d]) hy.le)
      _ = y*(4*(d:ℝ)) := by ring)
  · apply (div_lt_iff₀ hden).2
    have hy2 : y≤2 := by linarith
    exact hp.trans_le (calc
      x*y*z ≤ (2*(d:ℝ))*2*z := mul_le_mul_of_nonneg_right (mul_le_mul hd hy2 hy.le (by norm_num [d])) hz.le
      _ = z*(4*(d:ℝ)) := by ring)

#print axioms slab_approx_lower
#print axioms min_pos_of_product
end EHReflect.Resolution.K91
