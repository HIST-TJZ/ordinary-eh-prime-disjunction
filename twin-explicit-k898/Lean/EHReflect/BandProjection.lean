import EHReflect.DyadicScales
import EHReflect.FourthEnd

/-! Measurable pairs of dyadic bands and the precise form of one-column
domination which suffices at the last step. -/
noncomputable section
namespace EHReflect.Four
open MeasureTheory Set Filter

def strip (m : ℕ) : Set Parts := small (dy m) \ small (low m)
def patch (m : ℕ) : Set Parts :=
  strip m ∪ {l | m = 0 ∧ l ∉ ⋃ i, strip i}

theorem strip_meas (m : ℕ) : MeasurableSet (strip m) :=
  (small_meas _).diff (small_meas _)

theorem patch_meas (m : ℕ) : MeasurableSet (patch m) := by
  apply (strip_meas m).union
  by_cases hm : m = 0
  · simp only [hm,true_and]
    exact (MeasurableSet.iUnion strip_meas).compl
  · simp [hm]

theorem patch_cover (l : Parts) : ∃ m, l ∈ patch m := by
  by_cases h : l ∈ ⋃ i, strip i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ⟨i,Or.inl hi⟩
  · exact ⟨0,Or.inr ⟨rfl,h⟩⟩

theorem dy_mono {i j : ℕ} (h : i ≤ j) : dy j ≤ dy i :=
  pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h

theorem strip_unique_lt {i j : ℕ} (h : i < j) {l : Parts}
    (hi : l ∈ strip i) (hj : l ∈ strip j) : False := by
  have he : dy j ≤ low i := by rw [← dy_succ]; exact dy_mono h
  obtain ⟨x,hx,hle⟩ := hj.1
  exact hi.2 ⟨x,hx,hle.trans he⟩

theorem patch_unique {i j : ℕ} {l : Parts} (hi : l ∈ patch i) (hj : l ∈ patch j) : i = j := by
  rcases hi with hi|⟨hi,h₁⟩ <;> rcases hj with hj|⟨hj,h₂⟩
  · exact le_antisymm (le_of_not_gt fun h => strip_unique_lt h hj hi)
      (le_of_not_gt fun h => strip_unique_lt h hi hj)
  · exact False.elim (h₂ (mem_iUnion.mpr ⟨i,hi⟩))
  · exact False.elim (h₁ (mem_iUnion.mpr ⟨j,hj⟩))
  · exact hi.trans hj.symm

theorem small_missing {l : Parts} (hl : posList l) :
    ∃ n, l ∉ small (dy n) := by
  induction l with
  | nil => exact ⟨0,by simp [small]⟩
  | cons x l ih =>
    obtain ⟨hx,hl'⟩ := List.forall_mem_cons.mp hl
    obtain ⟨i,hi⟩ := ih hl'
    obtain ⟨j,hj⟩ := (dy_zero.eventually (gt_mem_nhds hx)).exists
    refine ⟨max i j,?_⟩
    rintro ⟨y,hy,h⟩
    rcases List.mem_cons.mp hy with hxy|hy
    · exact (not_le.mpr (lt_of_le_of_lt (dy_mono (le_max_right i j)) hj)) (hxy ▸ h)
    · exact hi ⟨y,hy,h.trans (dy_mono (le_max_left i j))⟩

theorem strip_of_simplex {l : Parts} (hl : posList l) (hs : l.sum = 1) :
    ∃ i, l ∈ strip i := by
  have h0 : l ∈ small (dy 0) := by
    rcases List.eq_nil_or_concat l with he|⟨k,x,he⟩
    · simp [he] at hs
    have hx : x ∈ l := by rw [he]; simp
    exact ⟨x,hx,by simpa [dy,hs] using List.single_le_sum (fun y hy => (hl y hy).le) x hx⟩
  classical
  have h := small_missing hl
  generalize hn : Nat.find h = n
  have he := Nat.find_spec h
  rw [hn] at he
  cases n with
  | zero => exact (he h0).elim
  | succ n =>
    refine ⟨n,?_,by rw [← dy_succ]; exact he⟩
    exact Classical.byContradiction fun hh => Nat.find_min h (by omega : n < Nat.find h) hh

theorem patch_real {l : Parts} (hl : posList l) (hs : l.sum = 1) {m : ℕ} :
    l ∈ patch m ↔ l ∈ strip m := by
  obtain ⟨i,hi⟩ := strip_of_simplex hl hs
  exact ⟨fun hp => (patch_unique hp (show l ∈ patch i from Or.inl hi)).symm ▸ hi,Or.inl⟩

variable {Ω : Type*}

def blocks (a c : Ω → Parts) (p : ℕ × ℕ) : Set Ω :=
  {w | a w ∈ patch p.1 ∧ c w ∈ patch p.2}

theorem blocks_meas [MeasurableSpace Ω] {a c : Ω → Parts} (ha : Measurable a) (hc : Measurable c) (p : ℕ × ℕ) :
    MeasurableSet (blocks a c p) := (ha (patch_meas _)).inter (hc (patch_meas _))

theorem blocks_cover (a c : Ω → Parts) : ⋃ p, blocks a c p = univ := by
  apply eq_univ_of_forall
  intro w
  obtain ⟨i,hi⟩ := patch_cover (a w)
  obtain ⟨j,hj⟩ := patch_cover (c w)
  exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩

theorem blocks_disjoint (a c : Ω → Parts) :
    Pairwise fun i j => Disjoint (blocks a c i) (blocks a c j) := by
  intro i j h
  exact disjoint_left.mpr fun _ hi hj =>
    h (Prod.ext (patch_unique hi.1 hj.1) (patch_unique hi.2 hj.2))

theorem blocks_swap (a c : Ω → Parts) (p : ℕ × ℕ) : blocks a c p = blocks c a p.swap := by
  ext w
  exact and_comm

def rankFactor (i : ℕ) : ℝ := (i:ℝ)+1

/-- Both directions will be used. The right side tests only one list.
The finite rank cutoff is allowed to depend on the patch and test. -/
def Projection [MeasurableSpace Ω] (μ : Measure Ω) (a c : Ω → Parts) (P : ℝ) : Prop :=
  ∀ (p : ℕ × ℕ) (f : Parts → ℝ), (∀ k, STest k f) → (∀ l, 0 ≤ f l) →
    ∃ m, BudgetBound (μ.restrict (blocks a c p)) (fun w => f (a w))
      (P / dy p.2 * bandTotal m (low p.1) (dy p.1) 1 rankFactor f)

#print axioms patch_real
#print axioms blocks_disjoint
end EHReflect.Four
