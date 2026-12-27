import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform stability of the normalized moments on simplices of every rank.
Normalize x^k by (sum k + length k - 1)! / ∏ kᵢ!.
Then splitting a marked monomial reduces its degree and gives an arithmetic mean.
-/
noncomputable section
namespace EHReflect.Moments
open Finset
abbrev Word := List ℕ
def zeros (r : ℕ) : Word := List.replicate r 0
def grade (w : Word) : ℕ := w.length + w.sum
def parent (l r : Word) (n : ℕ) : Word := l ++ (n+1)::r
def child (l r : Word) (n i : ℕ) : Word := l ++ i::(n-i)::r
def reduced (l r : Word) (n : ℕ) : Word := l ++ n::r

def av (n : ℕ) (f : ℕ → ℝ) : ℝ := (∑ i ∈ range (n+1), f i)/((n:ℝ)+1)

def splitGap (F : Word → ℝ) (l r : Word) (n : ℕ) : ℝ :=
  av n (fun i => F (child l r n i)) - F (parent l r n)
def massGap (F : Word → ℝ) (r : ℕ) : ℝ := F (zeros (r+1)) - F (zeros r)

/-- N is an upper bound on the sum of degree and rank, not a bound on X. -/
structure Controlled (F : Word → ℝ) (N : ℕ) (ε : ℝ) : Prop where
  mass : ∀ r, 1 ≤ r → r+1 ≤ N → |massGap F r| ≤ ε
  split : ∀ l r n, grade (parent l r n) ≤ N → |splitGap F l r n| ≤ ε

theorem av_const (n : ℕ) (x : ℝ) : av n (fun _ => x) = x := by
  unfold av
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact mul_div_cancel_left₀ x (by positivity)

theorem av_sub (n : ℕ) (f g : ℕ → ℝ) :
    av n (fun i => f i - g i) = av n f - av n g := by
  rw [av,av,av,sum_sub_distrib,sub_div]

theorem av_mul (n : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    av n (fun i => c * f i) = c * av n f := by
  rw [av,av,← mul_sum,mul_div_assoc]

theorem av_close {n : ℕ} {f : ℕ → ℝ} {x δ : ℝ}
    (h : ∀ i ∈ range (n+1), |f i - x| ≤ δ) :
    |av n f - x| ≤ δ := by
  have hh : av n (fun i => f i - x) = av n f - x := by rw [av_sub n f (fun _ => x),av_const]
  rw [← hh,av,abs_div,abs_of_pos (by positivity : (0:ℝ) < n+1)]
  rw [div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  have h' := sum_le_sum h
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm δ] using h'

theorem child_stats (l r : Word) (n i : ℕ) (hi : i ∈ range (n+1)) :
    (child l r n i).length = (parent l r n).length+1 ∧
    (child l r n i).sum + 1 = (parent l r n).sum ∧
    grade (child l r n i) = grade (parent l r n) := by
  have := mem_range.mp hi
  simp only [grade,child,parent,List.length_append,List.length_cons,List.sum_append,List.sum_cons]
  omega

theorem positive_decomp (w : Word) (hw : w.sum ≠ 0) :
    ∃ l r n, w = parent l r n := by
  have hx : ¬ ∀ x ∈ w, x = 0 := fun h => hw (List.sum_eq_zero_iff.mpr h)
  push_neg at hx
  obtain ⟨x,hx,hne⟩ := hx
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
  obtain ⟨l,r,he⟩ := List.append_of_mem hx
  exact ⟨l,r,k,he⟩

theorem masses {F : Word → ℝ} {N : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : Controlled F N ε) (r : ℕ) (hr : 0 < r) (hg : r ≤ N) :
    |F (zeros r) - F [0]| ≤ (r:ℝ)*ε := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h0 : r = 0
    · subst r
      simpa [zeros] using hε
    · have h₁ := h.mass r (by omega) hg
      have h₂ := ih (by omega) (by omega)
      apply le_trans (abs_sub_le _ (F (zeros r)) _)
      rw [Nat.cast_succ]
      unfold massGap at h₁
      linarith only [h₁,h₂]

theorem stability {F : Word → ℝ} {N : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : Controlled F N ε) (w : Word) (hw : 0 < w.length) (hg : grade w ≤ N) :
    |F w - F [0]| ≤ ((w.length:ℝ)+2*w.sum)*ε := by
  have aux : ∀ d : ℕ, ∀ v : Word, v.sum = d → 0 < v.length → grade v ≤ N →
      |F v - F [0]| ≤ ((v.length:ℝ)+2*v.sum)*ε := by
    intro d
    induction d with
    | zero =>
      intro v hv hlen hgr
      have hz : v = zeros v.length := List.eq_replicate_of_mem (List.sum_eq_zero_iff.mp hv)
      have he := masses hε h v.length hlen (by unfold grade at hgr; omega)
      rw [← hz] at he
      simpa only [hv,Nat.cast_zero,mul_zero,add_zero] using he
    | succ d ih =>
      intro v hv hlen hgr
      obtain ⟨l,r,n,rfl⟩ := positive_decomp v (by omega)
      have h₁ := h.split l r n hgr
      have h₂ : |av n (fun i => F (child l r n i)) - F [0]| ≤
          (((parent l r n).length:ℝ)+1+2*d)*ε := by
        apply av_close
        intro i hi
        obtain ⟨hs₁,hs₂,hs₃⟩ := child_stats l r n i hi
        have he := ih (child l r n i) (by omega) (by omega) (by omega)
        rw [hs₁, show (child l r n i).sum = d by omega, Nat.cast_succ] at he
        exact he
      apply le_trans (abs_sub_le _ (av n (fun i => F (child l r n i))) _)
      unfold splitGap at h₁
      rw [abs_sub_comm (F _), hv, Nat.cast_succ]
      linarith only [h₁,h₂]
  exact aux w.sum w rfl hw hg

theorem uniform_stability {F : Word → ℝ} {N : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : Controlled F N ε) (w : Word) (hw : 0 < w.length) (hg : grade w ≤ N) :
    |F w - F [0]| ≤ 2*N*ε := by
  apply (stability hε h w hw hg).trans
  apply mul_le_mul_of_nonneg_right _ hε
  unfold grade at hg
  exact_mod_cast (by omega : w.length + 2*w.sum ≤ 2*N)

#print axioms stability
#print axioms uniform_stability
end EHReflect.Moments
