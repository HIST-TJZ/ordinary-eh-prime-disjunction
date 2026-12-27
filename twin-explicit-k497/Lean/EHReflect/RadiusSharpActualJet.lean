import EHReflect.RadiusSharpProfileJet
import EHReflect.RadiusFastReference
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology Set Finset Moments Grid Four Mirror Leibniz

theorem uniformOn {f : ℝ→ℝ} {S : Set ℝ} {B : ℝ} {n : ℕ} (h : HasTower f)
    (hp : 0≤B) (hb : ∀ i≤n, ∀ x∈S, |D i f x|≤B) : Jet S n B f := by
  have hr (i j : ℕ) (hi : i+j≤n) : Jet S j B (D i f) := by
    induction j generalizing i with
    | zero => exact ⟨hp,fun x hx => hb i (by omega) x hx,continuousD h i⟩
    | succ j ih => exact ⟨hp,fun x hx => hb i (by omega) x hx,_,h i,ih (i+1) (by omega)⟩
  exact hr 0 n (by omega)

theorem approx_affine (j : ℕ) : approximant j =
    fun t => width j * turn ((-1/width j)*t+(1/2)/width j) := by
  funext x
  unfold approximant profile location
  congr 2
  ring

theorem approxTower (j : ℕ) : HasTower (approximant j) := by
  rw [approx_affine]
  exact scaleLeftTower (affineCompTower turnTower _ _) _

theorem approx_high_bound (j n : ℕ) (hj : j≤2) (hn : 1≤n) (hi : n+1≤13) (x : ℝ) :
    |D (n+1) (approximant j) x| ≤
     (64:ℝ)^n*((3/2:ℝ)*caps13 (n+1)+((n:ℝ)+1)*caps13 n) := by
  rw [approx_affine,D_scaleLeft (affineCompTower turnTower _ _),D_affineComp turnTower]
  simp only [abs_mul,abs_pow]
  have hp := width_pos j
  rw [abs_of_pos hp,abs_div,abs_neg,abs_one,abs_of_pos hp,pow_succ',← mul_assoc]
  have he : width j*(1/width j)=1 := by field_simp
  rw [← mul_assoc,he,one_mul]
  have hx : 1/width j≤64 := by interval_cases j <;>norm_num [width,dy]
  have ht := turnHigherBound n hn hi ((-1/width j)*x+(1/2)/width j)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hx _) ht (abs_nonneg _) (by positivity)

theorem approx_zero_bound (j : ℕ) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    |D 0 (approximant j) x|≤1 := by
  rw [D,Grid.real_form,abs_mul]
  have ha : |1/2-x|≤1 := abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hb (t : ℝ) : |Real.smoothTransition t|≤1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  exact mul_le_one₀ ha (abs_nonneg _) (hb _)

theorem approx_first_bound (j : ℕ) (x : ℝ) : |D 1 (approximant j) x|≤7/2 := by
  change |deriv (approximant j) x|≤7/2
  obtain ⟨h1,h2⟩:=refApproxRange j x
  exact abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩

-- The literal finite inequalities are separate from profile differentiation.
theorem approxSharp4 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 4 (2^41) (approximant j) := by
  apply uniformOn (approxTower j) (by norm_num)
  intro i hi x hx
  cases i with
  | zero => exact (approx_zero_bound j x hx).trans (by norm_num)
  | succ k =>
    by_cases hk : k=0
    · subst k;exact (approx_first_bound j x).trans (by norm_num)
    have hh := approx_high_bound j k hj (by omega) (by omega) x
    refine hh.trans ?_
    have hk1 : 1≤k := by omega
    have hk2 : k≤3 := by omega
    interval_cases k <;>norm_num [caps13]

theorem mirrorSharp4 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 4 (2^42) (sym j) := by
  have h := approxSharp4 j hj
  have hg : Jet (Icc 0 1) 4 (2^41) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  have hline : Jet (Icc 0 1) 4 1 (fun x => 1/2-x) := by
    have h := Jet.affine (c:=1/2) (Icc 0 1) 4 (by norm_num : |(-1:ℝ)| ≤ 1)
      (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
    simpa only [neg_one_mul,neg_add_eq_sub] using h
  rw [hsym]
  exact ((h.add (hline.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])

theorem approxSharp6 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 6 (2^68) (approximant j) := by
  apply uniformOn (approxTower j) (by norm_num)
  intro i hi x hx
  cases i with
  | zero => exact (approx_zero_bound j x hx).trans (by norm_num)
  | succ k =>
    by_cases hk : k=0
    · subst k;exact (approx_first_bound j x).trans (by norm_num)
    have hh := approx_high_bound j k hj (by omega) (by omega) x
    refine hh.trans ?_
    have hk1 : 1≤k := by omega
    have hk2 : k≤5 := by omega
    interval_cases k <;>norm_num [caps13]

theorem mirrorSharp6 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 6 (2^69) (sym j) := by
  have h := approxSharp6 j hj
  have hg : Jet (Icc 0 1) 6 (2^68) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  have hline : Jet (Icc 0 1) 6 1 (fun x => 1/2-x) := by
    have h := Jet.affine (c:=1/2) (Icc 0 1) 6 (by norm_num : |(-1:ℝ)| ≤ 1)
      (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
    simpa only [neg_one_mul,neg_add_eq_sub] using h
  rw [hsym]
  exact ((h.add (hline.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])

theorem approxSharp8 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 8 (2^96) (approximant j) := by
  apply uniformOn (approxTower j) (by norm_num)
  intro i hi x hx
  cases i with
  | zero => exact (approx_zero_bound j x hx).trans (by norm_num)
  | succ k =>
    by_cases hk : k=0
    · subst k;exact (approx_first_bound j x).trans (by norm_num)
    have hh := approx_high_bound j k hj (by omega) (by omega) x
    refine hh.trans ?_
    have hk1 : 1≤k := by omega
    have hk2 : k≤7 := by omega
    interval_cases k <;>norm_num [caps13]

theorem mirrorSharp8 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 8 (2^97) (sym j) := by
  have h := approxSharp8 j hj
  have hg : Jet (Icc 0 1) 8 (2^96) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  have hline : Jet (Icc 0 1) 8 1 (fun x => 1/2-x) := by
    have h := Jet.affine (c:=1/2) (Icc 0 1) 8 (by norm_num : |(-1:ℝ)| ≤ 1)
      (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
    simpa only [neg_one_mul,neg_add_eq_sub] using h
  rw [hsym]
  exact ((h.add (hline.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])

theorem approxSharp10 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 10 (2^126) (approximant j) := by
  apply uniformOn (approxTower j) (by norm_num)
  intro i hi x hx
  cases i with
  | zero => exact (approx_zero_bound j x hx).trans (by norm_num)
  | succ k =>
    by_cases hk : k=0
    · subst k;exact (approx_first_bound j x).trans (by norm_num)
    have hh := approx_high_bound j k hj (by omega) (by omega) x
    refine hh.trans ?_
    have hk1 : 1≤k := by omega
    have hk2 : k≤9 := by omega
    interval_cases k <;>norm_num [caps13]

theorem mirrorSharp10 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 10 (2^127) (sym j) := by
  have h := approxSharp10 j hj
  have hg : Jet (Icc 0 1) 10 (2^126) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  have hline : Jet (Icc 0 1) 10 1 (fun x => 1/2-x) := by
    have h := Jet.affine (c:=1/2) (Icc 0 1) 10 (by norm_num : |(-1:ℝ)| ≤ 1)
      (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
    simpa only [neg_one_mul,neg_add_eq_sub] using h
  rw [hsym]
  exact ((h.add (hline.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])

theorem approxSharp12 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 12 (2^156) (approximant j) := by
  apply uniformOn (approxTower j) (by norm_num)
  intro i hi x hx
  cases i with
  | zero => exact (approx_zero_bound j x hx).trans (by norm_num)
  | succ k =>
    by_cases hk : k=0
    · subst k;exact (approx_first_bound j x).trans (by norm_num)
    have hh := approx_high_bound j k hj (by omega) (by omega) x
    refine hh.trans ?_
    have hk1 : 1≤k := by omega
    have hk2 : k≤11 := by omega
    interval_cases k <;>norm_num [caps13]

theorem mirrorSharp12 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 12 (2^157) (sym j) := by
  have h := approxSharp12 j hj
  have hg : Jet (Icc 0 1) 12 (2^156) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  have hline : Jet (Icc 0 1) 12 1 (fun x => 1/2-x) := by
    have h := Jet.affine (c:=1/2) (Icc 0 1) 12 (by norm_num : |(-1:ℝ)| ≤ 1)
      (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
    simpa only [neg_one_mul,neg_add_eq_sub] using h
  rw [hsym]
  exact ((h.add (hline.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])

theorem approxSharp13 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 13 (2^172) (approximant j) := by
  apply uniformOn (approxTower j) (by norm_num)
  intro i hi x hx
  cases i with
  | zero => exact (approx_zero_bound j x hx).trans (by norm_num)
  | succ k =>
    by_cases hk : k=0
    · subst k;exact (approx_first_bound j x).trans (by norm_num)
    have hh := approx_high_bound j k hj (by omega) (by omega) x
    refine hh.trans ?_
    have hk1 : 1≤k := by omega
    have hk2 : k≤12 := by omega
    interval_cases k <;>norm_num [caps13]

theorem mirrorSharp13 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 13 (2^173) (sym j) := by
  have h := approxSharp13 j hj
  have hg : Jet (Icc 0 1) 13 (2^172) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  have hline : Jet (Icc 0 1) 13 1 (fun x => 1/2-x) := by
    have h := Jet.affine (c:=1/2) (Icc 0 1) 13 (by norm_num : |(-1:ℝ)| ≤ 1)
      (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
    simpa only [neg_one_mul,neg_add_eq_sub] using h
  rw [hsym]
  exact ((h.add (hline.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])

#print axioms approxSharp13
#print axioms mirrorSharp13
end EHReflect.Resolution.Radius
