import EHReflect.NaturalMeasure

/-! Mark any one part and sum the integrand over the choices of that part. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set

structure OneTest (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, |g t| ≤ C

def wordSum (g : ℝ → ℝ) (l : Parts) := (l.map g).sum
def chosen (g : ℝ → ℝ) (i : ℕ) (l : Parts) := g (l.getD i 0)

theorem wordSum_cons (g : ℝ → ℝ) (x : ℝ) (l : Parts) :
    wordSum g (x::l) = g x + wordSum g l := by simp [wordSum]

theorem OneTest.at_coord {g : ℝ → ℝ} (hg : OneTest g) (k i : ℕ) :
    STest k (chosen g i) := by
  obtain ⟨C,hC,h⟩ := hg.bd
  exact ⟨hg.meas.comp (coord_meas i),C,hC,fun l _ hl => h _ (hl.coord i)⟩

theorem OneTest.sum {g : ℝ → ℝ} (hg : OneTest g) (k : ℕ) :
    STest k (wordSum g) := by
  obtain ⟨C,hC,h⟩ := hg.bd
  refine ⟨?_,k*C,by positivity,?_⟩
  · apply parts_by_chart
    intro a ha
    induction a with
    | nil => simp [wordSum]
    | cons x a ih =>
      rw [List.forall_mem_cons] at ha
      simp only [List.map_cons,wordSum_cons]
      exact (hg.meas.comp ha.1).add (ih ha.2)
  intro l hl hb
  rw [← hl]
  clear hl
  induction l with
  | nil => simp [wordSum]
  | cons x l ih =>
    have hm := List.forall_mem_cons.mp hb
    rw [wordSum_cons,List.length_cons,Nat.cast_succ]
    exact (abs_add_le _ _).trans ((add_le_add (h _ hm.1) (ih hm.2)).trans
      (le_of_eq (by ring)))

theorem sum_chosen {f : Parts → ℝ} (h : SymmetricTest f)
    {g : ℝ → ℝ} (hg : OneTest g) {n : ℕ} (hf : STest (n+1) f)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∫ l, wordSum g l * f l ∂simplex n s) =
    ((n:ℝ)+1) * (∫ l, chosen g 0 l * f l ∂simplex n s) := by
  induction n generalizing s f with
  | zero =>
    rcases hs.eq_or_lt with hz|hp
    · simp [simplex_void 0 hz.ge]
    · simp [simplex_atom hp,wordSum,chosen]
  | succ n ih =>
    have ht₀ := (hg.at_coord _ 0).mul hf
    have ht₁ := (hg.at_coord _ 1).mul hf
    have he : (∫ l, chosen g 1 l * f l ∂simplex (n+1) s) =
        ∫ l, chosen g 0 l * f l ∂simplex (n+1) s := by
      apply ht₁.exchange ht₀ _ hs hs'
      intro x y l
      simp only [chosen,List.getD_cons_succ,List.getD_cons_zero]
      rw [h _ _ (List.Perm.swap y x l)]
    have substep : (∫ l, wordSum g l * f l ∂simplex (n+1) s) =
        (∫ l, chosen g 0 l * f l ∂simplex (n+1) s) +
        ((n:ℝ)+1) * (∫ l, chosen g 1 l * f l ∂simplex (n+1) s) := by
      rw [((hg.sum _).mul hf).split hs hs',ht₀.split hs hs',ht₁.split hs hs',
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (ht₀.split_int hs hs') ((ht₁.split_int hs hs').const_mul _)]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hs] at hx
      have ht := hf.cons ⟨hx.1,hx.2.trans hs'⟩
      have hsx : s-x ≤ 1 := by linarith [hx.1]
      have h₃ := ih (h.cons x) ht (sub_nonneg.mpr hx.2) hsx
      have h₄ := ((STest.const _ (g x)).mul ht).integrable hsx
      have h₅ := ((hg.sum _).mul ht).integrable hsx
      simp only [residual,chosen,List.getD_cons_zero,List.getD_cons_succ,wordSum_cons,add_mul]
      unfold chosen at h₃
      rw [integral_add h₄ h₅,h₃]
      ring
    rw [substep,he,Nat.cast_succ]
    ring

theorem natInt_chosen {f : Parts → ℝ} (h : SymmetricTest f)
    {g : ℝ → ℝ} (hg : OneTest g) {n : ℕ} (hf : STest (n+2) f)
    {s u : ℝ} (hu : 0 < u) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    natInt (n+1) u s (fun l => wordSum g l * f l) =
    ∫ x in (0:ℝ)..s, densityAtom u x * g x * natInt n u (s-x) (fun l => f (x::l)) := by
  let w := fun l => density u l * f l
  have hw := (density_test hu _).mul hf
  have hy : SymmetricTest w :=
    fun l k he => congrArg₂ (· * ·) (density_symm u l k he) (h l k he)
  have hadj : (fun l => density u l * (wordSum g l * f l)) =
      fun l => wordSum g l * w l := by funext l; unfold w; ring
  have hres : residual n s (fun l => chosen g 0 l * w l) = fun x =>
      densityAtom u x * g x * (∫ l, density u l * f (x::l) ∂simplex n (s-x)) := by
    funext x
    rw [residual,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with l
    simp only [chosen,List.getD_cons_zero,w,density_cons]
    ring
  rw [natInt,hadj,sum_chosen hy hg hw hs hs',((hg.at_coord _ 0).mul hw).split hs hs',
    hres,Nat.factorial_succ,Nat.cast_mul]
  simp_rw [natInt,← mul_div_assoc]
  rw [intervalIntegral.integral_div]
  push_cast
  field_simp
  ring

theorem natInt_chosen_integrable {f : Parts → ℝ}
    {g : ℝ → ℝ} (hg : OneTest g) {n : ℕ} (hf : STest (n+2) f)
    {s u : ℝ} (hu : 0 < u) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    IntervalIntegrable (fun x => densityAtom u x * g x * natInt n u (s-x) (fun l => f (x::l)))
      volume 0 s := by
  have ht := ((hg.at_coord _ 0).mul ((density_test hu _).mul hf)).split_int hs hs'
  have he : (fun x => densityAtom u x * g x * natInt n u (s-x) (fun l => f (x::l))) =
      (fun x => residual n s (fun l => chosen g 0 l * (density u l * f l)) x /
      ((n+1).factorial:ℝ)) := by
    funext x
    rw [natInt,← mul_div_assoc,← integral_const_mul,residual]
    congr 1
    apply integral_congr_ae
    filter_upwards with l
    simp only [chosen,List.getD_cons_zero,density_cons]
    ring
  rw [he]
  exact ht.div_const _

#print axioms sum_chosen
#print axioms natInt_chosen
end EHReflect
