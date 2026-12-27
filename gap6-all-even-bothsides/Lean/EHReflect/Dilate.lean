import EHReflect.SimplexAE

/-! Scaling an entire simplex, with the exact volume power. -/
noncomputable section
namespace EHReflect
open MeasureTheory Filter Set

def dilate (s : ℝ) (l : Parts) : Parts := l.map (s * ·)
@[simp] theorem dilate_cons (s x : ℝ) (l : Parts) :
    dilate s (x::l) = s*x :: dilate s l := rfl
@[simp] theorem dilate_len (s : ℝ) (l : Parts) : (dilate s l).length = l.length := List.length_map _

@[fun_prop] theorem dilate_meas {α : Type*} [MeasurableSpace α]
    {s : α → ℝ} {l : α → Parts} (hs : Measurable s) (hl : Measurable l) :
    Measurable (fun x => dilate (s x) (l x)) := by
  apply parts_by_length hl (fun x a => dilate (s x) a)
  intro a ha
  induction a with
  | nil => exact measurable_const
  | cons g a ih =>
    rw [List.forall_mem_cons] at ha
    exact mcons (hs.mul ha.1) (ih ha.2)

theorem inBox.dilate_box {s : ℝ} {l : Parts} (hl : inBox l) (hs : s ∈ Icc (0:ℝ) 1) :
    inBox (dilate s l) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact ⟨mul_nonneg hs.1 (hl _ hy).1, mul_le_one₀ hs.2 (hl _ hy).1 (hl _ hy).2⟩

theorem inBox.append_box {l k : Parts} (hl : inBox l) (hk : inBox k) : inBox (l++k) :=
  fun x hx => (List.mem_append.mp hx).elim (hl x) (hk x)

theorem STest.scale {s : ℝ} {f : Parts → ℝ} {n : ℕ} (hf : STest n f) (hs : s ∈ Icc (0:ℝ) 1) :
    STest n (fun l => f (dilate s l)) := by
  obtain ⟨A,hA,ha⟩ := hf.bd
  exact ⟨hf.meas.comp (dilate_meas measurable_const measurable_id),A,hA,
    fun l h hb => ha _ (by simp [h]) (hb.dilate_box hs)⟩

theorem STest.push {z : Parts} {f : Parts → ℝ} {n : ℕ} (hf : STest (n+z.length) f) (hz : inBox z) :
    STest n (fun l => f (l++z)) := by
  obtain ⟨A,hA,ha⟩ := hf.bd
  exact ⟨hf.meas.comp (mappend measurable_id measurable_const),A,hA,
    fun l h hb => ha _ (by simp [h]) (hb.append_box hz)⟩

theorem scale_integral {s a : ℝ} {f : Parts → ℝ} {n : ℕ}
    (hs : 0 < s) (hs' : s ≤ 1) (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : STest (n+1) f) :
    s^n * (∫ l, f (dilate s l) ∂simplex n a) = ∫ l, f l ∂simplex n (s*a) := by
  induction n generalizing a f with
  | zero =>
    rcases ha.eq_or_lt with h0|h0
    · subst a; simp [simplex_void _ le_rfl]
    · simp [simplex_atom h0,simplex_atom (mul_pos hs h0),dilate]
  | succ n ih =>
    rw [(hf.scale ⟨hs.le,hs'⟩).split ha ha',hf.split (mul_nonneg hs.le ha)
      (mul_le_one₀ hs' ha ha'),pow_succ',mul_assoc,
      ← intervalIntegral.integral_const_mul]
    have h₀ := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=a)
      (residual n (s*a) f) s
    rw [smul_eq_mul,mul_zero] at h₀
    rw [← h₀]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha] at hx
    simp only [residual,dilate_cons,← mul_sub]
    exact ih (sub_nonneg.mpr hx.2) ((sub_le_self _ hx.1).trans ha')
      (hf.cons ⟨mul_nonneg hs.le hx.1,mul_le_one₀ hs' hx.1 (hx.2.trans ha')⟩)

theorem scale_ae {s : ℝ} {n : ℕ} {P : Parts → Prop} (hs : 0 < s) (hs' : s ≤ 1)
    (h : ∀ᵐ t ∂simplex n s, P t) : ∀ᵐ t ∂simplex n 1, P (dilate s t) := by
  obtain ⟨f,hf,hn,hz,hi⟩ := null_witness h
  have he := scale_integral hs hs' zero_le_one le_rfl (hf (n+1))
  rw [mul_one,hi] at he
  have he' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero n hs.ne')
  have ha := (integral_eq_zero_iff_of_nonneg (fun t => hn (dilate s t))
    (((hf _).scale ⟨hs.le,hs'⟩).integrable le_rfl)).mp he'
  filter_upwards [ha] with t ht
  exact hz _ ht

#print axioms scale_integral
end EHReflect
