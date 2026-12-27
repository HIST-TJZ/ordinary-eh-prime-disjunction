import EHReflect.Transport

/-! The two actual prime intervals, including the one reflected
with a shift by six. Integer endpoints are used throughout. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Finset

def leftEnd : Mode → ℕ → ℕ → ℕ
  | .direct s, X, _ => reflected s X 0 - (2*X)/3 - 1
  | .reverse _ _, X, m => ((X-1)/3)/m

def rightEnd : Mode → ℕ → ℕ → ℕ
  | .direct s, X, _ => reflected s X 0 - (X-1)/3 - 1
  | .reverse _ _, X, m => ((2*X)/3)/m

def pull : Mode → ℕ → ℕ → ℕ → ℕ
  | .direct s, X, _, p => reflected s X 0 - p
  | .reverse _ _, _, m, p => m*p

def push : Mode → ℕ → ℕ → ℕ → ℕ
  | .direct s, X, _, n => reflected s X n
  | .reverse _ _, _, m, n => n/m

def interval (o : Mode) (X m : ℕ) := Ioc (o.leftEnd X m) (o.rightEnd X m)
def primeInterval (o : Mode) (X m : ℕ) := (o.interval X m).filter Nat.Prime
def volume (o : Mode) (X m : ℕ) : ℝ := (o.rightEnd X m:ℝ) - o.leftEnd X m

structure Location (o : Mode) (X m : ℕ) : Prop where
  ge : 36 ≤ X
  tri : GoodBase X
  pos : 0 < m
  small : 12*m ≤ X
  fixed : ∀ s, o = direct s → m = 1

variable {o : Mode} {X m p n : ℕ}

theorem interval_mem : p ∈ o.interval X m ↔ o.leftEnd X m < p ∧ p ≤ o.rightEnd X m :=
  mem_Ioc

theorem prime_interval : p ∈ o.primeInterval X m ↔ p ∈ o.interval X m ∧ p.Prime := mem_filter

theorem Location.division (h : o.Location X m) :
    ((X-1)/3)/m < p ∧ p ≤ ((2*X)/3)/m ↔ Central X (m*p) := by
  rw [Nat.div_lt_iff_lt_mul h.pos,Nat.le_div_iff_mul_le h.pos,mul_comm p m]
  have ht := h.tri
  have hh := h.ge
  unfold Central
  omega

theorem Location.on_interval (h : o.Location X m) (hp : p ∈ o.interval X m) :
    Central X (o.pull X m p) ∧ o.On X m (o.pull X m p) p := by
  rw [interval_mem] at hp
  have ht := h.tri
  have hh := h.ge
  cases o with
  | direct s =>
    cases s <;> simp only [leftEnd,rightEnd,pull,On,reflected,
      Bool.false_eq_true,if_false,if_true,Central] at hp ⊢ <;> omega
  | reverse s d => exact ⟨h.division.mp hp,rfl⟩

theorem Location.of_on (h : o.Location X m) (hn : Central X n) (he : o.On X m n p) :
    p ∈ o.interval X m ∧ o.pull X m p = n ∧ o.push X m n = p := by
  rw [interval_mem]
  have ht := h.tri
  have hh := h.ge
  cases o with
  | direct s =>
    cases s <;> simp only [leftEnd,rightEnd,pull,push,On,reflected,
      Bool.false_eq_true,if_false,if_true,Central] at hn he ⊢ <;> omega
  | reverse s d =>
    change n=m*p at he
    subst n
    exact ⟨h.division.mpr hn,rfl,Nat.mul_div_cancel_left p h.pos⟩

theorem Location.end_bounds (h : o.Location X m) :
    X ≤ 4*(m*o.leftEnd X m) ∧ o.leftEnd X m ≤ o.rightEnd X m ∧
    m*o.rightEnd X m ≤ X := by
  have ht := h.tri
  have hh := h.ge
  have h₁ := h.small
  cases o with
  | direct s =>
    rw [h.fixed s rfl]
    cases s <;> simp only [leftEnd,rightEnd,reflected,Bool.false_eq_true,if_false,if_true,
      one_mul] <;> omega
  | reverse s d =>
    have he := Nat.div_add_mod ((X-1)/3) m
    have hb := Nat.mod_lt ((X-1)/3) h.pos
    have hc := Nat.mul_div_le ((2*X)/3) m
    exact ⟨by simp only [leftEnd]; omega,Nat.div_le_div_right (by omega : (X-1)/3 ≤ (2*X)/3),
      by simp only [rightEnd]; omega⟩

theorem Location.volume_bounds (h : o.Location X m) :
    |(m:ℝ) * o.volume X m - X/3| ≤ m := by
  have hh := h.ge
  have ab : (X-1)/3 ≤ (2*X)/3 := by omega
  have u : 3*((2*X)/3) ≤ X + 3*((X-1)/3) + 3 := by omega
  have l : X + 3*((X-1)/3) ≤ 3*((2*X)/3) + 3 := by omega
  have ur : 3*((↑((2*X)/3)):ℝ) ≤ X + 3*((↑((X-1)/3)):ℝ) + 3 := by exact_mod_cast u
  have lr : (X:ℝ) + 3*((↑((X-1)/3)):ℝ) ≤ 3*((↑((2*X)/3)):ℝ) + 3 := by exact_mod_cast l
  cases o with
  | direct s =>
    have hm := h.fixed s rfl
    subst m
    have eq' : (Mode.direct s).rightEnd X 1 + (X-1)/3 =
        (Mode.direct s).leftEnd X 1 + (2*X)/3 := by
      cases s <;> simp only [leftEnd,rightEnd,reflected,Bool.false_eq_true,if_false,if_true] <;> omega
    have er : ((Mode.direct s).rightEnd X 1:ℝ) + ↑((X-1)/3) =
        ((Mode.direct s).leftEnd X 1:ℝ) + ↑((2*X)/3) := by exact_mod_cast eq'
    rw [volume,abs_le]
    constructor <;> norm_num <;> linarith
  | reverse s d =>
    let a := (X-1)/3
    let b := (2*X)/3
    have ea := Nat.div_add_mod a m
    have eb := Nat.div_add_mod b m
    have ha := Nat.mod_lt a h.pos
    have hb := Nat.mod_lt b h.pos
    have ea' : m*(↑(a/m):ℝ) + ↑(a%m) = a := by exact_mod_cast ea
    have eb' : m*(↑(b/m):ℝ) + ↑(b%m) = b := by exact_mod_cast eb
    have ha' : (↑(a%m):ℝ)+1 ≤ m := by exact_mod_cast (show a%m+1 ≤ m by omega)
    have hb' : (↑(b%m):ℝ)+1 ≤ m := by exact_mod_cast (show b%m+1 ≤ m by omega)
    change 3*(b:ℝ) ≤ X+3*(a:ℝ)+3 at ur
    change (X:ℝ)+3*(a:ℝ) ≤ 3*(b:ℝ)+3 at lr
    have han : 0 ≤ (↑(a%m):ℝ) := by positivity
    have hbn : 0 ≤ (↑(b%m):ℝ) := by positivity
    rw [volume,abs_le]
    change - (m:ℝ) ≤ (m:ℝ)*((↑(b/m):ℝ)-↑(a/m)) - X/3 ∧
      (m:ℝ)*((↑(b/m):ℝ)-↑(a/m)) - X/3 ≤ m
    constructor <;> linarith

#print axioms Location.on_interval
#print axioms Location.of_on
#print axioms Location.end_bounds
#print axioms Location.volume_bounds
end EHReflect.Arithmetic.Mode
