import EHReflect.BalanceWindow

/-! An explicit depth for the mixed bound, chosen before any arithmetic limit. -/
noncomputable section
namespace EHReflect.Path
open MeasureTheory Filter Set Topology Moments Moments.Balanced

def charge : ℝ := 2^30

theorem charge_ge : 1 ≤ charge := by norm_num [charge]
theorem charge_pos : 0 < charge := zero_lt_one.trans_le charge_ge

def Depth (m : ℕ) := ∃ n : ℕ, 1 ≤ 2^n*width m ∧ 2+4*((↑(n+n)):ℝ) ≤ charge

theorem depth_binary {a : ℕ} (ha : a ≤ 1048576) : Depth (2^a) := by
  refine ⟨a*64,?_,?_⟩
  · rw [width,rad,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,← pow_mul]
    rw [mul_one_div,div_self (by positivity)]
  · unfold charge
    push_cast
    have h : (a:ℝ) ≤ 1048576 := by exact_mod_cast ha
    linarith only [h]

theorem Depth.flat {m : ℕ} {C : ℝ} {f : Parts → ℝ} (h : Depth m)
    (hm : 2 ≤ m) (hf : AllTests f) (hs : SymmetricTest f) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*width m)) :
    Flat (error f) (width m) C (charge*C*width m) 1 [] := by
  obtain ⟨n,hn,hu⟩ := h
  have h₀ := initial hf hs (width_pos hm) hC he hd hn
  have hl : Balanced.cap C (width m) (n+n) ≤ charge*C*width m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hC) (width_pos hm).le
  refine ⟨h₀.base,h₀.large.trans hl,?_⟩
  intro k
  filter_upwards [h₀.other k] with t ht
  exact ht.trans hl

theorem Depth.integral {m : ℕ} {C : ℝ} {f : Parts → ℝ} (h : Depth m)
    (hm : 2 ≤ m) (hf : AllTests f) (hs : SymmetricTest f) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*width m))
    {w : Word} (hw : 0 < w.length) (hp : 0 ∉ w) :
    |integralMom f w - f [1]| ≤ 4*(grade w:ℝ)^4*(charge*C*width m) := by
  obtain ⟨n,hn,hu⟩ := h
  refine (moments hf hs (width_pos hm) hC he hd hn hw hp).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu hC) (width_pos hm).le) (by positivity)

#print axioms depth_binary
#print axioms Depth.flat
#print axioms Depth.integral
end EHReflect.Path
