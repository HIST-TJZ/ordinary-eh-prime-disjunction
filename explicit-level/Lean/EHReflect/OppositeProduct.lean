import EHReflect.TiltConclusion

/-! On a three-coordinate row a small first coordinate can be paid for with the product weight already present. -/
noncomputable section
namespace EHReflect.Resolution.Opposite
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments

variable {b : ℝ} {l : Parts}

theorem threeProd (hp : posList l) (hn : l.length = 3) (hs : l.sum ≤ 2)
    (hb : 0 < b) (hb' : b ≤ 1) :
    l.prod ≤ 8 ∧ (b ≤ least l ∨ l.prod ≤ 4*b) := by
  rcases l with _|⟨x,l⟩
  · simp at hn
  rcases l with _|⟨y,l⟩
  · simp at hn
  rcases l with _|⟨z,l⟩
  · simp at hn
  have he : l = [] := by simpa using hn
  subst l
  obtain ⟨hx,hy,hz,_⟩ := (show 0 < x ∧ 0 < y ∧ 0 < z ∧ posList [] by
    simpa [posList] using hp)
  simp only [List.sum_cons,List.sum_nil,add_zero] at hs
  have hx' : x ≤ 2 := by linarith
  have hy' : y ≤ 2 := by linarith
  have hz' : z ≤ 2 := by linarith
  simp only [List.prod_cons,List.prod_nil,mul_one,least,le_min_iff]
  constructor
  · calc
      _ ≤ (2:ℝ)*(2*2) := by gcongr
      _ = 8 := by norm_num
  by_cases hx₁ : x < b
  · right
    calc
      _ ≤ b*(2*2) := by gcongr
      _ = 4*b := by ring
  by_cases hy₁ : y < b
  · right
    calc
      _ ≤ 2*(b*2) := by gcongr
      _ = 4*b := by ring
  by_cases hz₁ : z < b
  · right
    calc
      _ ≤ 2*(2*b) := by gcongr
      _ = 4*b := by ring
  exact Or.inl ⟨le_of_not_gt hx₁,le_of_not_gt hy₁,le_of_not_gt hz₁,hb'⟩

def wide (a : ℝ) := marked first last a 2 (fun _ => 1)

theorem wide_nn (a : ℝ) (w : Pair) : 0 ≤ wide a w :=
  marked_nn forwardFacing _ _ (fun _ _ => zero_le_one) w

theorem thirdWide (a : ℝ) (w : Pair) : third a w = (first w).prod * wide a w := by
  rw [third,wide,marked,marked]
  split <;> ring

theorem thirdSmall {a b : ℝ} {w : Pair} (hs : (first w).prod ≤ 4*b) :
    third a w ≤ 4*b*wide a w := by
  rw [thirdWide]
  exact mul_le_mul_of_nonneg_right hs (wide_nn a w)

theorem thirdLarge {a : ℝ} {w : Pair} (hl : (first w).length = 3)
    (hp : (first w).prod ≤ 8) :
    third a w ≤ 384*(4:ℝ)^(last w).length := by
  have hh := pos_product w.1.2
  change 0 < (first w).prod at hh
  have hs : square a (last w) ≤ (4:ℝ)^(last w).length := by
    apply square_bound.trans
    rw [← pow_mul,mul_comm, pow_mul]
    norm_num
  rw [third,marked,if_pos (show (first w).length = 2+1 from hl)]
  apply mul_le_mul _ hs (sq_nonneg _) (by norm_num)
  norm_num [Nat.factorial]
  nlinarith only [hp,hh]

#print axioms threeProd
#print axioms thirdLarge

end EHReflect.Resolution.Opposite
