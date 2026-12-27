import EHReflect.Stride224
import EHReflect.FlipEstimate
import EHReflect.OneEstimate
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Short Finset
def modelCost224 (δ : ℝ) (j X : ℕ) :=
  bandCost (stride224 δ) j X + logOne X * (1/pre X) * logOne X ^ (2^(j+1))

theorem modelCost224_nn (δ : ℝ) (j X : ℕ) : 0 ≤ modelCost224 δ j X := by
  have := bandCost_nn (stride224 δ) j X
  have := logOne_pos X
  unfold modelCost224
  positivity

theorem ordinary_model224_at_level {δ : ℝ} (he : EHAt (stride224 δ)) (j : ℕ) :
    Rapid (modelCost224 δ j) :=
  (ordinary_band224_at_level he j).plus ((Slow.log.times Rapid.preInv).mul (Slow.log.pow _))


variable {α : Type*} {I : Finset α} {U V : α → Finset ℕ} {X m j : ℕ} {o : Mode} {δ : ℝ}

theorem Room224.model (h : o.Room224 X m δ) (c : Config I U V o X m j δ) :
    ∑ i ∈ I, |o.screened X m (U i) (V i) - normalVolume X m *
        (1/Short.val (U i ∪ V i))| ≤ modelCost224 δ j X * (X/m) := by
  have hc := h.blocks c.clean c.apart c.reps c.fits
  have hf (i) (hi : i ∈ I) : Short.val (U i ∪ V i) ∈ Icc 1 X := h.toLocation.level_size
    (h.paid (val_pos (primes_mono (eligible_primes _ _) (c.clean i hi))) (c.fits i hi))
  have ha := c.reps.main hf
  refine (sum_le_sum fun i _ => abs_sub_le _ (o.volume X m / tot (U i ∪ V i) *
    smallProduct X) _).trans ?_
  rw [sum_add_distrib,modelCost224,add_mul]
  apply add_le_add hc
  have hn := logOne_pos X
  rw [mul_right_comm (logOne X * (1/(pre X:ℝ))),mul_comm _ ((X:ℝ)/m),← mul_assoc ((X:ℝ)/m)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [val_totient (primes_mono (eligible_primes _ _) (c.clean i hi))]
  exact h.toBand.flatten_den (c.clean i hi) (mem_Icc.mp (hf i hi)).2

theorem Room224.weight (h : o.Room224 X m δ) (c : Config I U V o X m j δ)
    {M : ℝ} (hn : 0 ≤ M) {a : α → ℝ} (ha : ∀ i ∈ I, |a i| ≤ M) :
    |(∑ i ∈ I, a i * o.screened X m (U i) (V i)) - normalVolume X m *
      ∑ i ∈ I, a i * (1/Short.val (U i ∪ V i))| ≤ M * (modelCost224 δ j X * (X/m)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.model c) hn)
  rw [mul_sum,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [mul_left_comm (normalVolume X m),← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (ha _ hi) (abs_nonneg _)

end EHReflect.Arithmetic.Mode
namespace EHReflect.Arithmetic.Pack
open Short Finset Classical
variable {α : Type*} {P : Pack α} {o : Mode} {X m j : ℕ} {B M δ : ℝ}
    {a : α → ℝ} {U V : α → Finset ℕ}

def payCost224 (δ : ℝ) (j X : ℕ) (B : ℝ) := Mode.modelCost224 δ j X + dropCost X B

theorem payRapid224_at_level {δ : ℝ} (he : EHAt (stride224 δ)) {f : Scale} (h : Slow f) (j : ℕ) :
    Rapid (fun X => payCost224 δ j X (f X)) :=
  (Mode.ordinary_model224_at_level he j).plus (dropRapid h)

theorem Valid.on_live224 (v : P.Valid X j) (h : o.Room224 X m δ) (hu : P.Assign U V X m)
    (hn : 0 ≤ M) (ha : ∀ i ∈ P.idx, |a i| ≤ M) (hl : P.Fits o X m δ a) :
    |P.dispatch U V o X m a - normalVolume X m *
      ∑ i ∈ P.live X m, a i * (1/Short.val (P.supp i))| ≤
      M * (Mode.modelCost224 δ j X * (X/m)) := by
  let I := (P.live X m).filter fun i => a i ≠ 0
  have hi : I ⊆ P.live X m := filter_subset _ _
  have hh : I ⊆ P.idx := hi.trans (filter_subset _ _)
  have he : Mode.Config I U V o X m j δ := by
    constructor
    · intro i hI
      rw [hu.joint _ (hi hI)]
      exact (live_mem.mp (hi hI)).2.2
    · exact fun i hI => hu.apart i (hi hI)
    · intro n hp
      have h₁ : I.filter (fun i => Short.val (U i ∪ V i) = n) =
          I.filter (fun i => Short.val (P.supp i) = n) := by
        apply filter_congr
        intro i hI
        rw [hu.joint _ (hi hI)]
      rw [h₁]
      exact v.fibre hh n hp
    · intro i hI
      rw [hu.joint _ (hi hI)]
      exact hl i (hi hI) (mem_filter.mp hI).2
  have h₁ (f : α → ℝ) :
      ∑ i ∈ I, a i * f i = ∑ i ∈ P.live X m, a i * f i := by
    apply sum_subset hi
    intro i hi' he'
    have hz : a i = 0 := Classical.byContradiction fun e => he' (mem_filter.mpr ⟨hi',e⟩)
    rw [hz,zero_mul]
  have ht := h.weight he hn (a:=a) fun i hI => ha i (hh hI)
  rw [h₁ (fun i => o.screened X m (U i) (V i)),h₁ (fun i => 1/(Short.val (U i ∪ V i):ℝ))] at ht
  have h₂ : (∑ i ∈ P.live X m, a i * (1/(Short.val (U i ∪ V i):ℝ))) =
      ∑ i ∈ P.live X m, a i * (1/(Short.val (P.supp i):ℝ)) := by
    apply sum_congr rfl
    intro i hi'
    rw [hu.joint _ hi']
  rw [h₂] at ht
  exact ht

theorem Bound.compare224 (g : P.Bound X B) (v : P.Valid X j) (h : o.Room224 X m δ)
    (hu : P.Assign U V X m) (hn : 0 ≤ M) (ha : ∀ i ∈ P.idx, |a i| ≤ M)
    (hl : P.Fits o X m δ a) :
    |P.dispatch U V o X m a - normalVolume X m * P.forecast a| ≤
      M * (payCost224 δ j X B * (X/m)) := by
  have hh := v.on_live224 h hu hn ha hl
  refine (abs_sub_le _ (normalVolume X m *
      ∑ i ∈ P.live X m, a i * (1/Short.val (P.supp i))) _).trans ?_
  obtain ⟨hu',hv⟩ := normalVolume_bounds h.multi m
  rw [← mul_sub,abs_mul,abs_of_nonneg hu']
  have he := mul_le_mul hv (g.restrict v h.toBand hn ha) (abs_nonneg _) (by positivity)
  exact (add_le_add hh he).trans (le_of_eq (by unfold payCost224; ring))

end EHReflect.Arithmetic.Pack
namespace EHReflect.Arithmetic.Test
open Short Finset Pack Opened Classical
def cost224 (δ : ℝ) (k X : ℕ) := payCost224 δ (k+5) X (totalCost k X)

theorem costRapid224_at_level {δ : ℝ} (he : EHAt (stride224 δ)) (k : ℕ) : Rapid (cost224 δ k) :=
  payRapid224_at_level he (total_slow k) _

variable {o : Mode} {δ M : ℝ} {X m k : ℕ} {K : Finset ℕ} {J : Test}

theorem cost224_nn (δ : ℝ) (k X : ℕ) : 0 ≤ cost224 δ k X :=
  add_nonneg (Mode.modelCost224_nn _ _ _) (drop_nn X
    (expansion_bound (empty_subset (insert 1 (primes X))) k).nonneg)

theorem ShortTest.open_cost224 (t : J.ShortTest o X k K δ M) (h : o.Room224 X m δ) :
    |J.opened o X m k K - normalVolume X m * J.main X k K| ≤
      M * (cost224 δ k X * (X/m)) := by
  rw [← forecast]
  exact (expansion_bound t.set k).compare224 (expansion_valid t.set k) h
    (assigned X k m K J.side) t.nn t.bound (t.support m)

theorem ShortTest.flip_open_cost224 (t : J.ShortTest o X k K δ M) (h : o.Room224 X m δ) :
    |J.flipOpened o X m k K - normalVolume X m * J.main X k K| ≤
      M * (cost224 δ k X * (X/m)) := by
  rw [← forecast]
  exact (expansion_bound t.set k).compare224 (expansion_valid t.set k) h
    (flipped_assignment X k m K J.side) t.nn t.bound (t.support m)


end EHReflect.Arithmetic.Test
namespace EHReflect.Arithmetic
open Short Finset Pack Opened Filter Topology
structure Stage224 (o : Mode) (X : ℕ) (δ : ℝ) : Prop where
  allowed : o.Allowed
  base : (Mode.direct false).Band X 1
  room : ∀ m ∈ o.multipliers X, o.Room224 X m δ

variable {o : Mode} {X k : ℕ} {δ M : ℝ} {K : Finset ℕ} {J : Test}

theorem Stage224.toStage (h : Stage224 o X δ) : Stage o X δ :=
  ⟨h.allowed,h.base,fun m hm => (h.room m hm).toRoom⟩

theorem Mode.Allowed.stage224 (ho : o.Allowed) (hδ : 0 < δ) :
    ∀ᶠ X in atTop, GoodBase X → Stage224 o X δ := by
  have hd : (Mode.direct false).Allowed := trivial
  filter_upwards [hd.band,ho.room224 hδ] with X hb hr
  intro hX
  exact ⟨ho,hb hX 1 (mem_singleton.mpr rfl),hr hX⟩

theorem Test.ShortTest.mean224 (t : J.ShortTest o X k K δ M) (h : Stage224 o X δ) :
    |J.outgoing o X k K - J.reference o X k K| ≤
      3 * logOne X * M * (X * cost224 δ k X) := by
  have hc := cost224_nn δ k X
  have hm := t.nn
  rw [outgoing,reference,Mode.ratio,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh := mul_le_mul_of_nonneg_left h.toStage.sum_inv
    (show 0 ≤ 3*M*(X*cost224 δ k X) by positivity)
  refine le_trans ?_ (hh.trans (le_of_eq (by ring)))
  rw [mul_sum]
  apply sum_le_sum
  intro m hi
  have he : normalVolume X 1 * J.main X k K * (o.factorMark X m * (1/(m:ℝ))) =
      o.factorMark X m * (normalVolume X m * J.main X k K) := by
    simp only [normalVolume,Nat.cast_one]
    ring
  have ha := h.allowed.mark_bounds hi
  rw [he,← mul_sub,abs_mul,abs_of_nonneg ha.1]
  exact (mul_le_mul ha.2 (t.open_cost224 (h.room m hi)) (abs_nonneg _) (by norm_num)).trans
    (le_of_eq (by ring))
theorem Test.ShortTest.flip_mean224 (t : J.ShortTest o X k K δ M) (h : Stage224 o X δ) :
    |J.flipOutgoing o X k K - J.reference o X k K| ≤
      3 * logOne X * M * (X * cost224 δ k X) := by
  have hc := cost224_nn δ k X
  have hm := t.nn
  rw [flipOutgoing,reference,Mode.ratio,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh := mul_le_mul_of_nonneg_left h.toStage.sum_inv
    (show 0 ≤ 3*M*(X*cost224 δ k X) by positivity)
  refine le_trans ?_ (hh.trans (le_of_eq (by ring)))
  rw [mul_sum]
  apply sum_le_sum
  intro m hi
  have he : normalVolume X 1 * J.main X k K * (o.factorMark X m * (1/(m:ℝ))) =
      o.factorMark X m * (normalVolume X m * J.main X k K) := by
    simp only [normalVolume,Nat.cast_one]
    ring
  have ha := h.allowed.mark_bounds hi
  rw [he,← mul_sub,abs_mul,abs_of_nonneg ha.1]
  exact (mul_le_mul ha.2 (t.flip_open_cost224 (h.room m hi)) (abs_nonneg _) (by norm_num)).trans
    (le_of_eq (by ring))


end EHReflect.Arithmetic
namespace EHReflect.Arithmetic.Test
open Short Finset Filter Topology
def totalError224 (δ : ℝ) (k X : ℕ) :=
  3*logOne X * (rejectCost (orderCost k) X + cost224 δ k X) * scaleBudget X

theorem totalError224_nn (δ : ℝ) (k X : ℕ) : 0 ≤ totalError224 δ k X :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (logOne_pos _).le)
    (add_nonneg (rejectCost_nn _ _) (cost224_nn _ _ _))) (scaleBudget_nn _)

theorem totalRapid224_at_level {δ : ℝ} (he : EHAt (stride224 δ)) (k : ℕ) : Rapid (totalError224 δ k) :=
  (((Slow.constant 3).mul Slow.log).times
    ((rejectRapid _).plus (costRapid224_at_level he k))).mul scaleBudget_slow

variable {o : Mode} {X k : ℕ} {δ M : ℝ} {K : Finset ℕ} {J : Test}

theorem ShortTest.estimate224 (t : J.ShortTest o X k K δ M) (h : Stage224 o X δ) :
    |J.observed o X k K - o.ratio X * J.value X k K| ≤ M * totalError224 δ k X := by
  have ha := (abs_sub_le (J.original o X k K) (J.outgoing o X k K) (J.reference o X k K)).trans
    (add_le_add (t.discard h.toStage) (t.mean224 h))
  have he : J.observed o X k K - o.ratio X * J.value X k K =
      (board X).scale * (J.original o X k K - J.reference o X k K) := by
    change (board X).scale * J.original o X k K - _ = _
    rw [value,← h.toStage.normalized,reference]
    ring
  rw [he,abs_mul,abs_of_nonneg (board X).nn]
  refine (mul_le_mul_of_nonneg_left ha (board X).nn).trans ?_
  have hl := logOne_pos X
  have hd := rejectCost_nn (orderCost k) X
  have hc := cost224_nn δ k X
  have hm := t.nn
  have hh := mul_le_mul_of_nonneg_left h.toStage.scale_le
    (show 0 ≤ M * (3*logOne X * (rejectCost (orderCost k) X + cost224 δ k X)) by positivity)
  refine le_trans (le_of_eq ?_) (hh.trans (le_of_eq ?_))
  · ring
  · unfold totalError224
    ring

theorem ShortTest.flip_estimate224 (t : J.ShortTest o X k K δ M) (h : Stage224 o X δ) :
    |J.flipObserved o X k K - o.ratio X * J.value X k K| ≤ M * totalError224 δ k X := by
  have ha := (abs_sub_le (J.flipOriginal o X k K) (J.flipOutgoing o X k K) (J.reference o X k K)).trans
    (add_le_add (t.flip_discard h.toStage) (t.flip_mean224 h))
  have he : J.flipObserved o X k K - o.ratio X * J.value X k K =
      (board X).scale * (J.flipOriginal o X k K - J.reference o X k K) := by
    change (board X).scale * J.flipOriginal o X k K - _ = _
    rw [value,← h.toStage.normalized,reference]
    ring
  rw [he,abs_mul,abs_of_nonneg (board X).nn]
  refine (mul_le_mul_of_nonneg_left ha (board X).nn).trans ?_
  have hl := logOne_pos X
  have hd := rejectCost_nn (orderCost k) X
  have hc := cost224_nn δ k X
  have hm := t.nn
  have hh := mul_le_mul_of_nonneg_left h.toStage.scale_le
    (show 0 ≤ M * (3*logOne X * (rejectCost (orderCost k) X + cost224 δ k X)) by positivity)
  refine le_trans (le_of_eq ?_) (hh.trans (le_of_eq ?_))
  · ring
  · unfold totalError224
    ring


end EHReflect.Arithmetic.Test
namespace EHReflect.Arithmetic.Test
open Short Filter Topology
variable {ι : Type*} {u : Filter ι} {S : ι → ℕ}
    {o : Mode} {k : ℕ} {δ M a : ℝ} {J : ι → Test} {K : ι → Finset ℕ}

theorem observe_limit224_at_level (he : EHAt (stride224 δ)) (ho : o.Allowed) (hd : 0 < δ)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u, GoodBase (S i))
    (ht : ∀ᶠ i in u, (J i).ShortTest o (S i) k (K i) δ M)
    (hv : Tendsto (fun i => (J i).value (S i) k (K i)) u (𝓝 a)) :
    Tendsto (fun i => (J i).observed o (S i) k (K i)) u (𝓝 a) := by
  have h₁ := ((ho.ratio_limit_at_level he).comp hS).mul hv
  rw [one_mul] at h₁
  have h₂ := ((totalRapid224_at_level he k).to_zero.comp hS).const_mul M
  rw [mul_zero] at h₂
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht,hX,hS.eventually (ho.stage224 hd),Metric.tendsto_nhds.mp h₁ _ (half_pos hε),
    h₂.eventually (gt_mem_nhds (half_pos hε))] with i hi hx hr ha hb
  rw [Real.dist_eq]
  rw [Real.dist_eq] at ha
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add ((hi.estimate224 (hr hx)).trans_lt hb) ha).trans_eq
    (add_halves ε))

end EHReflect.Arithmetic.Test
namespace EHReflect.Arithmetic.Test
open Short Filter Topology
variable {ι : Type*} {u : Filter ι} {S : ι → ℕ} {H : ι → ℝ}
    {o : Mode} {k : ℕ} {δ M a ε : ℝ} {J : ι → Test} {K : ι → Finset ℕ}

theorem observe_upper224_at_level (he : EHAt (stride224 δ)) (ho : o.Allowed) (hd : 0 < δ)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u, GoodBase (S i))
    (ht : ∀ᶠ i in u, (J i).ShortTest o (S i) k (K i) δ M)
    (hb : ∀ᶠ i in u, (J i).value (S i) k (K i) ≤ H i)
    (hv : Tendsto H u (𝓝 a)) (hε : 0 < ε) :
    ∀ᶠ i in u, (J i).observed o (S i) k (K i) ≤ a+ε := by
  have h₁ := ((ho.ratio_limit_at_level he).comp hS).mul hv
  rw [one_mul] at h₁
  have h₂ := ((totalRapid224_at_level he k).to_zero.comp hS).const_mul M
  rw [mul_zero] at h₂
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  filter_upwards [ht,hX,hS.eventually (ho.stage224 hd),hb,
    h₃.eventually (gt_mem_nhds (lt_add_of_pos_right a hε))] with i hi hx hr hu ha
  have hh := (abs_le.mp (hi.estimate224 (hr hx))).2
  exact le_trans ((sub_le_iff_le_add'.mp hh).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hu (ho.ratio_nn _)) _)) ha.le

end EHReflect.Arithmetic.Test
namespace EHReflect.Arithmetic.Test
open Short Filter Topology
variable {o : Mode} {δ M : ℝ} {k : ℕ}
variable {ι : Type*} {u : Filter ι} {S : ι → ℕ} {H : ι → ℝ}
    {a ε : ℝ} {J : ι → Test} {K : ι → Finset ℕ}

theorem flip_upper224_at_level (he : EHAt (stride224 δ)) (ho : o.Allowed) (hd : 0 < δ)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u, GoodBase (S i))
    (ht : ∀ᶠ i in u, (J i).ShortTest o (S i) k (K i) δ M)
    (hb : ∀ᶠ i in u, (J i).value (S i) k (K i) ≤ H i)
    (hv : Tendsto H u (𝓝 a)) (hε : 0 < ε) :
    ∀ᶠ i in u, (J i).flipObserved o (S i) k (K i) ≤ a+ε := by
  have h₁ := ((ho.ratio_limit_at_level he).comp hS).mul hv
  rw [one_mul] at h₁
  have h₂ := ((totalRapid224_at_level he k).to_zero.comp hS).const_mul M
  rw [mul_zero] at h₂
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  filter_upwards [ht,hX,hS.eventually (ho.stage224 hd),hb,
    h₃.eventually (gt_mem_nhds (lt_add_of_pos_right a hε))] with i hi hx hr hu ha
  have hh := (abs_le.mp (hi.flip_estimate224 (hr hx))).2
  exact le_trans ((sub_le_iff_le_add'.mp hh).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hu (ho.ratio_nn _)) _)) ha.le

#print axioms Test.ShortTest.estimate224
#print axioms observe_limit224_at_level
#print axioms observe_upper224_at_level
#print axioms flip_upper224_at_level
end EHReflect.Arithmetic.Test
