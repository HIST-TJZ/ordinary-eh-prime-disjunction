import EHReflect.LabelAction

/-! No assumption on the concentration of the actual logarithmic coordinates
is required. The entire support satisfies a two-sided bound. -/
noncomputable section
namespace EHReflect.Arithmetic
open Limit Filter Topology Set

theorem central_side {X n : ℕ} (hX : 18 ≤ X) (hn : Central X n) (s : Bool) :
    X ≤ 3 * reflected s X n ∧ reflected s X n ≤ X := by
  unfold Central at hn
  cases s <;> simp only [reflected,Bool.false_eq_true,if_true,if_false] <;> constructor <;> omega

theorem central_part {X n : ℕ} (hX : 18 ≤ X) (hl : X ≤ 3*n) (hr : n ≤ X) :
    |part (Real.log X) n - 1| ≤ Real.log 3 / Real.log X := by
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hy : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have h₁ := Real.log_le_log hx (show (X:ℝ) ≤ 3*n by exact_mod_cast hl)
  rw [Real.log_mul (by norm_num) hy.ne'] at h₁
  have h₂ := Real.log_le_log hy (show (n:ℝ) ≤ X by exact_mod_cast hr)
  have h₃ : part (Real.log X) n ≤ 1 := (div_le_iff₀ hL).mpr (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr h₃),part]
  field_simp
  exact div_le_div_of_nonneg_right (by linarith) hL.le

namespace Board
variable {D : Board} {z : Label}

theorem B_near (hz : z ∈ D.table) : |(D.B z).sum - 1| ≤ Real.log 3 / D.L := by
  rw [B_sum hz]
  have hh := (good hz).central
  exact central_part (good hz).large hh.1 (by have := hh.2; omega)

theorem Y_near (hz : z ∈ D.table) (s : Bool) :
    |(D.Y s z).sum - 1| ≤ Real.log 3 / D.L := by
  rw [Y_sum hz s]
  have hh := central_side (good hz).large (good hz).central s
  exact central_part (good hz).large hh.1 hh.2

variable {ι : Type*} {u : Ultrafilter ι} {E : ι → Board}

theorem near_zero (h : Tendsto (fun i => (E i).X) u atTop) :
    Tendsto (fun i => Real.log 3 / (E i).L) u (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp h))

theorem front_basic (h : Tendsto (fun i => (E i).X) u atTop) (s : Bool) :
    Basic u (fun i => (E i).front s) first last := by
  refine ⟨Eventually.of_forall fun _ => front_pos _ _,?_,
    Eventually.of_forall fun _ => ordered_front _ _⟩
  intro ε hε
  filter_upwards [(near_zero h).eventually (gt_mem_nhds hε)] with i hi z hz _
  exact (B_near hz).trans hi.le

theorem front_other (h : Tendsto (fun i => (E i).X) u atTop) (s : Bool) :
    unitRows u (fun i => (E i).front s) last := by
  intro ε hε
  filter_upwards [(near_zero h).eventually (gt_mem_nhds hε)] with i hi z hz _
  exact (Y_near hz (!s)).trans hi.le

theorem switch_basic (h : Tendsto (fun i => (E i).X) u atTop) (s : Bool)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/12) :
    Basic u (fun i => (E i).switched d) (choice s) (choice (!s)) := by
  refine ⟨Eventually.of_forall fun _ => switch_pos _ hd hd',?_,
    Eventually.of_forall fun _ => ordered_switch _ _ _⟩
  intro ε hε
  filter_upwards [(near_zero h).eventually (gt_mem_nhds hε)] with i hi z hz _
  rw [switch_choice]
  exact (Y_near hz s).trans hi.le

#print axioms switch_basic
#print axioms front_basic
end Board
end EHReflect.Arithmetic
