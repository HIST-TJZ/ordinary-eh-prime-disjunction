import EHReflect.Unweight

/-! A rank-dependent, fixed opposite-column sieve width. This choice
retains only linear growth in the rank and the inverse roughness. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Four Finset

def auxWidth (q n : ℕ) := dy q / (200*rankFactor n)
def rankCap (p : ℕ) := ⌈2 / low p⌉₊
def layer (a c : Pair → Parts) (p : ℕ × ℕ) (n : ℕ) (f : Parts → ℝ) :=
  marked a c (auxWidth p.2 n) n (unweight (low p.1/2) n f)

theorem rank_one (n : ℕ) : 1 ≤ rankFactor n := by
  unfold rankFactor
  simp

theorem aux_pos (q n : ℕ) : 0 < auxWidth q n :=
  div_pos (dy_pos q) (mul_pos (by norm_num) (zero_lt_one.trans_le (rank_one n)))

theorem aux_low (q n : ℕ) : auxWidth q n ≤ low q := by
  unfold auxWidth low
  exact div_le_div_of_nonneg_left (dy_pos _).le (by norm_num) (by linarith [rank_one n])

theorem aux_level (q n : ℕ) : 100 * auxWidth q n * rankFactor n ≤ 1 := by
  have h : 0 < rankFactor n := zero_lt_one.trans_le (rank_one n)
  unfold auxWidth
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (dy_le q) h.le]

theorem layer_coeff (A : ℝ) (q n : ℕ) :
    A / auxWidth q n = (200*A)/dy q * rankFactor n := by
  rw [auxWidth,div_div_eq_mul_div]
  ring

variable {a c : Pair → Parts} {f : Parts → ℝ}

theorem half_low (q : ℕ) : low q / 2 ≤ 1 :=
  (half_le_self (low_pos _).le).trans (low_le _)

theorem layer_pos (h : Facing a c) (p : ℕ × ℕ) (n : ℕ)
    (hf : ∀ l, 0 ≤ f l) (w : Pair) : 0 ≤ layer a c p n f w :=
  marked_nn h _ n (fun l _ => unweight_nn (half_pos (low_pos _)) n hf l) w

theorem layer_recover {p : ℕ × ℕ} {n : ℕ} {w : Pair} (hw : w ∈ region a c p)
    (hl : (a w).length = n+1) (f : Parts → ℝ) : layer a c p n f w = f (a w) := by
  have he := square_rough (aux_pos p.2 n) ((aux_low p.2 n).trans (low_le _))
    ((aux_low p.2 n).trans hw.2.le)
  rw [layer,marked,if_pos hl,he,mul_one]
  exact recover (half_pos (low_pos p.1)) (half_low p.1) (by linarith [hw.1]) hl f

theorem layer_cover (h : Facing a c) (p : ℕ × ℕ) (hf : ∀ l, 0 ≤ f l)
    (w : Pair) (hw : |(a w).sum-1| ≤ 1/2) :
    (region a c p).indicator (f ∘ a) w ≤
      ∑ n ∈ range (rankCap p.1), layer a c p n f w := by
  by_cases hh : w ∈ region a c p
  · rw [Set.indicator_of_mem hh,Function.comp_apply]
    have hn : (a w).length ≠ 0 := by
      intro he
      rw [List.length_eq_zero_iff.mp he,List.sum_nil] at hw
      norm_num at hw
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hm : n ∈ range (rankCap p.1) := by
      have hb := rank_bound (low_pos p.1) (low_le p.1)
        (show (a w).sum ≤ 2 by linarith [(abs_le.mp hw).2]) hh.1.le
      rw [hn] at hb
      exact mem_range.mpr hb
    rw [← layer_recover hh hn f]
    exact single_le_sum (f:=fun i => layer a c p i f w) (fun i _ => layer_pos h p i hf w) hm
  rw [Set.indicator_of_not_mem hh]
  exact sum_nonneg (fun i _ => layer_pos h p i hf w)

theorem layer_sum {β : Type*} (h : Facing a c) (p : ℕ × ℕ) (hf : ∀ l, 0 ≤ f l)
    {r : Row β Pair} (hr : r.Pos) (hw : Holds r (fun w => |(a w).sum-1| ≤ 1/2)) :
    r.eval ((region a c p).indicator (f ∘ a)) ≤
      ∑ n ∈ range (rankCap p.1), r.eval (layer a c p n f) := by
  simp only [Row.eval]
  rw [sum_comm (s:=range (rankCap p.1))]
  apply sum_le_sum
  intro b hb
  rw [← mul_sum]
  by_cases hz : r.w b = 0
  · rw [hz,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (layer_cover h p hf _ (hw b hb hz)) (hr b hb)

#print axioms layer_sum
#print axioms aux_level
end EHReflect.Limit
