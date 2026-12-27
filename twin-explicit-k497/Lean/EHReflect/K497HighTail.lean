import EHReflect.RadiusHighSplitBill
import EHReflect.SupportAtom
import EHReflect.SpeedSum
set_option linter.unusedVariables false
noncomputable section
namespace EHReflect.Resolution.K497
open MeasureTheory Filter Topology Set Finset Limit Arithmetic Four Tilt Tower
set_option maxHeartbeats 800000
def smallCut : ℝ := 1/131072
def bigCut : ℝ := (1025/1024)*smallCut
def omegaWeight (β x : ℝ) : ℝ := β+(1-β)*max 0 (min 1 ((x-smallCut)/(bigCut-smallCut)))
def weightProd (β : ℝ) (l : Parts) := (l.map (omegaWeight β)).prod
theorem omega_cont (β : ℝ) : Continuous (omegaWeight β) := by
  unfold omegaWeight
  fun_prop
theorem omega_range {β : ℝ} (hβ : 0≤β) (hβ' : β≤1) (x : ℝ) :
    β≤omegaWeight β x ∧ omegaWeight β x≤1 := by
  have h0 : 0≤max 0 (min 1 ((x-smallCut)/(bigCut-smallCut))) := le_max_left _ _
  have h1 : max 0 (min 1 ((x-smallCut)/(bigCut-smallCut)))≤1 := max_le (by norm_num) (min_le_left _ _)
  unfold omegaWeight
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hβ') h0,
     mul_nonneg (sub_nonneg.mpr hβ') (sub_nonneg.mpr h1)]
theorem omega_low (β : ℝ) {x : ℝ} (hx : x≤smallCut) : omegaWeight β x=β := by
  have h : (x-smallCut)/(bigCut-smallCut)≤0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by norm_num [smallCut,bigCut])
  simp [omegaWeight,max_eq_left ((min_le_right _ _).trans h)]
theorem prod_range {β : ℝ} (hβ : 0≤β) (hβ' : β≤1) (l : Parts) :
    0≤weightProd β l ∧ weightProd β l≤1 := by
  induction l with
  | nil => simp [weightProd]
  | cons x l ih =>
    simp only [weightProd,List.map_cons,List.prod_cons]
    exact ⟨mul_nonneg (hβ.trans (omega_range hβ hβ' x).1) ih.1,
      mul_le_one₀ (omega_range hβ hβ' x).2 ih.1 ih.2⟩
theorem prod_cont (β : ℝ) : Continuous (weightProd β) := by
  apply parts_cont_chart continuous_id (fun _ l => weightProd β l)
  intro a ha
  induction a with
  | nil => exact continuous_const
  | cons g a ih =>
    rw [List.forall_mem_cons] at ha
    simpa only [List.map_cons,weightProd,List.prod_cons] using ((omega_cont β).comp ha.1).mul (ih ha.2)
theorem prod_test {β : ℝ} (hβ : 0≤β) (hβ' : β≤1) (n : ℕ) : STest n (weightProd β) := by
  refine ⟨(prod_cont β).measurable,1,zero_le_one,?_⟩
  intro l _ _
  rw [abs_of_nonneg (prod_range hβ hβ' l).1]
  exact (prod_range hβ hβ' l).2
theorem prod_sym (β : ℝ) : SymmetricTest (weightProd β) := by
  intro l k hk
  exact (hk.map (omegaWeight β)).prod_eq
def u0 : ℝ := 1/(2:ℝ)^37
def atom (β x : ℝ) := densityAtom u0 x * omegaWeight β x
def atomProd (β : ℝ) (l : Parts) := (l.map (atom β)).prod
theorem atom_nn {β : ℝ} (hβ : 0≤β) (hβ' : β≤1) (x : ℝ) : 0≤atom β x := by
  have hh : 0≤densityAtom u0 x := by simpa [density] using density_nonneg (by norm_num [u0] : 0<u0) [x]
  exact mul_nonneg hh (hβ.trans (omega_range hβ hβ' x).1)
theorem atom_bound {β : ℝ} (hβ : 0≤β) (hβ' : β≤1) (x : ℝ) : atom β x≤1/u0 := by
  have hh : densityAtom u0 x≤1/u0 := by simpa [density] using density_bound (by norm_num [u0] : 0<u0) [x]
  exact (mul_le_mul hh (omega_range hβ hβ' x).2 (hβ.trans (omega_range hβ hβ' x).1) (by norm_num [u0])).trans_eq (mul_one _)
theorem atom_test {β : ℝ} (hβ : 0≤β) (hβ' : β≤1) : OneTest (atom β) := by
  refine ⟨(densityAtom_test (by norm_num [u0] : 0<u0)).meas.mul (omega_cont β).measurable,1/u0,by norm_num [u0],?_⟩
  intro x _
  rw [abs_of_nonneg (atom_nn hβ hβ' x)]
  exact atom_bound hβ hβ' x
theorem atomProd_test {β : ℝ} (hβ : 0≤β) (hβ' : β≤1) (n : ℕ) : STest n (atomProd β) := by
  refine ⟨?_,(1/u0)^n,by norm_num [u0],?_⟩
  · apply parts_by_chart
    intro a ha
    induction a with
    | nil => exact measurable_const
    | cons g a ih =>
      rw [List.forall_mem_cons] at ha
      simpa only [List.map_cons,atomProd,List.prod_cons] using ((atom_test hβ hβ').meas.comp ha.1).mul (ih ha.2)
  · intro l hl _
    rw [← hl]
    clear hl
    rename_i hbox
    clear hbox
    induction l with
    | nil => simp [atomProd]
    | cons x l ih =>
      simp only [atomProd,List.map_cons,List.prod_cons,List.length_cons,pow_succ',abs_mul]
      rw [abs_of_nonneg (atom_nn hβ hβ' x)]
      exact mul_le_mul (atom_bound hβ hβ' x) ih (abs_nonneg _) (by norm_num [u0])
theorem atom_int_bound {β : ℝ} (hβ : 0≤β) (hβ' : β≤1) :
    (∫ x, atom β x ∂unitMeasure) ≤ (17+20*β)*Real.log 2 := by
  have hm : ∀ x, atom β x≤β*densityAtom u0 x+(1-β)*densityAtom smallCut x := by
    intro x
    by_cases hx : x≤smallCut
    · rw [atom,omega_low β hx]
      simp [densityAtom,sieveGate,not_lt.mpr hx,mul_comm]
    · have hx' : smallCut<x := lt_of_not_ge hx
      have hp : u0<x := (by norm_num [u0,smallCut] : u0≤smallCut).trans_lt hx'
      simp only [atom,densityAtom,sieveGate,if_pos hx',if_pos hp]
      have ht : 0≤1/x := by have : 0<x := (by norm_num [smallCut] : 0<smallCut).trans hx'; positivity
      nlinarith [mul_le_mul_of_nonneg_left (omega_range hβ hβ' x).2 ht]
  apply (integral_mono (atom_test hβ hβ').integrable (((densityAtom_test (by norm_num [u0] : 0<u0)).integrable.const_mul β).add
    ((densityAtom_test (by norm_num [smallCut] : 0<smallCut)).integrable.const_mul (1-β))) hm).trans_eq
  change (∫ x, β*densityAtom u0 x+(1-β)*densityAtom smallCut x ∂unitMeasure)=_
  rw [integral_add ((densityAtom_test (by norm_num [u0] : 0<u0)).integrable.const_mul β)
    ((densityAtom_test (by norm_num [smallCut] : 0<smallCut)).integrable.const_mul (1-β)),integral_const_mul,integral_const_mul,
    densityAtom_int (by norm_num [u0] : 0<u0) (by norm_num [u0]),densityAtom_int (by norm_num [smallCut] : 0<smallCut) (by norm_num [smallCut])]
  have hu : 1/u0=(2:ℝ)^37 := by norm_num [u0]
  have hs : 1/smallCut=(2:ℝ)^17 := by norm_num [smallCut]
  rw [hu,hs,Real.log_pow,Real.log_pow]
  ring
theorem atomProd_int {β : ℝ} (hβ : 0≤β) (hβ' : β≤1) (n : ℕ) :
    (∫ l, atomProd β l ∂cube n)=(∫ x, atom β x ∂unitMeasure)^n := by
  induction n with
  | zero => simp [cube,atomProd]
  | succ n ih =>
    rw [(atomProd_test hβ hβ' (n+1)).cube_split]
    simp_rw [show ∀ x l, atomProd β (x::l)=atom β x*atomProd β l from fun _ _ => rfl,integral_const_mul,ih]
    rw [integral_mul_const,pow_succ']


theorem density_prod_le {u β : ℝ} (hu : u0≤u) (hβ : 0≤β) (hβ' : β≤1) (l : Parts) :
    density u l * weightProd β l ≤ atomProd β l := by
  have hp : 0<u := (by norm_num [u0] : 0<u0).trans_le hu
  induction l with
  | nil => simp [density,weightProd,atomProd]
  | cons x l ih =>
    have hx : densityAtom u x≤densityAtom u0 x := by
      by_cases h : u<x
      · simp [densityAtom,sieveGate,if_pos h,if_pos (hu.trans_lt h)]
      · simp only [densityAtom,sieveGate,if_neg h]
        split
        · next h' => exact div_nonneg zero_le_one ((by norm_num [u0] : 0<u0).trans h').le
        · exact le_rfl
    have hx0 : 0≤densityAtom u x := by simpa [density] using density_nonneg hp [x]
    have hw := hβ.trans (omega_range hβ hβ' x).1
    simp only [density_cons,weightProd,List.map_cons,List.prod_cons,atomProd] at *
    calc
      _ = (densityAtom u x*omegaWeight β x)*(density u l*(List.map (omegaWeight β) l).prod) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hx hw) ih
        (mul_nonneg (density_nonneg hp l) (prod_range hβ hβ' l).1) (atom_nn hβ hβ' x)

theorem weighted_nat_bound {u β : ℝ} (hu : u0≤u) (hβ : 0≤β) (hβ' : β≤1) (n : ℕ) :
    natInt n u 1 (weightProd β) ≤ ((17+20*β)*Real.log 2)^n/n.factorial := by
  have hp : 0<u := (by norm_num [u0] : 0<u0).trans_le hu
  have ht := prod_test hβ hβ' (n+1)
  rw [← one_mul (natInt n u 1 (weightProd β)),natInt_cube hp zero_le_one le_rfl ht (prod_sym β)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (integral_mono (cubeCell_integrable hp le_rfl ht) (atomProd_test hβ hβ' n).cube_integrable ?_).trans
  · rw [atomProd_int hβ hβ' n]
    exact pow_le_pow_left₀ (integral_nonneg (atom_nn hβ hβ')) (atom_int_bound hβ hβ') n
  · intro l
    unfold cubeCell sieveGate
    split
    · rw [finish,show weightProd β (l++[1-l.sum])=weightProd β l*omegaWeight β (1-l.sum) by simp [weightProd]]
      calc
        _ = (density u l*weightProd β l)*omegaWeight β (1-l.sum) := by ring
        _ ≤ density u l*weightProd β l := mul_le_of_le_one_right
            (mul_nonneg (density_nonneg hp l) (prod_range hβ hβ' l).1) (omega_range hβ hβ' _).2
        _ ≤ _ := density_prod_le hu hβ hβ' l
    · exact (density_prod_le hu hβ hβ' l).trans' (mul_nonneg (density_nonneg hp l) (prod_range hβ hβ' l).1)

#print axioms weighted_nat_bound


def rankWeight (β : ℝ) (l : Parts) : ℝ := if 168≤l.length then (4:ℝ)^l.length*weightProd β l else 0
theorem rankWeight_nn {β : ℝ} (hβ : 0≤β) (hβ' : β≤1) (l : Parts) : 0≤rankWeight β l := by
  unfold rankWeight
  split
  · exact mul_nonneg (by positivity) (prod_range hβ hβ' l).1
  · exact le_rfl
theorem rankWeight_cont (β : ℝ) : Continuous (rankWeight β) := by
  have hh : Continuous (fun n : ℕ => if 168≤n then (4:ℝ)^n else 0) := continuous_of_discreteTopology
  convert (hh.comp parts_length).mul (prod_cont β) using 1
  funext l
  simp only [rankWeight,Function.comp_apply]
  split <;> simp_all
theorem weighted_sum {u β : ℝ} (hu : u0≤u) (hβ : 0≤β) (hβ' : β≤1) (d : ℕ) :
    (∑ n ∈ range d, natInt n u 1 (rankWeight β)) ≤
      12*(1/3:ℝ)^168*Real.exp (12*((17+20*β)*Real.log 2)) := by
  let z := (17+20*β)*Real.log 2
  have hz : 0≤z := mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
  calc
    _ ≤ ∑ n ∈ range d, (12*(1/3:ℝ)^168)*((12*z)^n/n.factorial) := by
      apply sum_le_sum
      intro n _
      by_cases hn : 168≤n+1
      · rw [natInt_congr (f:=rankWeight β) (g:=fun l => (4:ℝ)^(n+1)*weightProd β l)
            (fun l hl _ _ => by simp [rankWeight,hl,hn]),natInt_const_mul]
        apply (mul_le_mul_of_nonneg_left (weighted_nat_bound hu hβ hβ' n) (by positivity)).trans
        have hh := Radius.rank_geometric (n+1) 168 hn 4 3 (by norm_num) (by norm_num)
        norm_num at hh
        exact (mul_le_mul_of_nonneg_right hh (by positivity : 0≤z^n/n.factorial)).trans_eq (by rw [pow_succ' (12:ℝ) n,mul_pow (12:ℝ) z,show z^n=(17+20*β)^n*Real.log 2^n by dsimp [z];rw [mul_pow]]; ring)
      · rw [natInt_congr (f:=rankWeight β) (g:=fun _ => 0) (fun l hl _ _ => by simp [rankWeight,hl,hn])]
        simp only [natInt,mul_zero,integral_zero,zero_div]
        positivity
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity : 0≤12*z) d) (by positivity)
def highG (l : Parts) : ℝ :=
  rankWeight (1/(2:ℝ)^10) l + (1/(2:ℝ)^12)*rankWeight (1/(2:ℝ)^6) l + (1/(2:ℝ)^243)*rankWeight 1 l
theorem highG_nn (l : Parts) : 0≤highG l := by
  unfold highG
  have h1 := rankWeight_nn (β:=1/(2:ℝ)^10) (by norm_num) (by norm_num) l
  have h2 := rankWeight_nn (β:=1/(2:ℝ)^6) (by norm_num) (by norm_num) l
  have h3 := rankWeight_nn (β:=1) (by norm_num) (by norm_num) l
  positivity
theorem highG_cont : Continuous highG := by
  unfold highG
  exact ((rankWeight_cont _).add (continuous_const.mul (rankWeight_cont _))).add (continuous_const.mul (rankWeight_cont _))
theorem highG_nat_sum {u : ℝ} (hu : u0≤u) (d : ℕ) :
    (∑ n ∈ range d, natInt n u 1 highG) ≤ 12*(1/3:ℝ)^168*((2:ℝ)^205+(2:ℝ)^196+(2:ℝ)^201) := by
  have hp : 0<u := (by norm_num [u0] : 0<u0).trans_le hu
  have ht (β : ℝ) (hβ : 0≤β) (hβ' : β≤1) (n : ℕ) : STest (n+1) (rankWeight β) := by
    refine ⟨(rankWeight_cont β).measurable,(4:ℝ)^(n+1),by positivity,?_⟩
    intro l hl _
    rw [abs_of_nonneg (rankWeight_nn hβ hβ' l),rankWeight,hl]
    split
    · exact mul_le_of_le_one_right (by positivity) (prod_range hβ hβ' l).2
    · positivity
  have he (n : ℕ) : natInt n u 1 highG =
      natInt n u 1 (rankWeight (1/(2:ℝ)^10))+(1/(2:ℝ)^12)*natInt n u 1 (rankWeight (1/(2:ℝ)^6))+
      (1/(2:ℝ)^243)*natInt n u 1 (rankWeight 1) := by
    unfold highG
    let h1 := ht (1/(2:ℝ)^10) (by norm_num) (by norm_num) n
    let h2 := (STest.const (n+1) (1/(2:ℝ)^12)).mul (ht (1/(2:ℝ)^6) (by norm_num) (by norm_num) n)
    let h3 := (STest.const (n+1) (1/(2:ℝ)^243)).mul (ht 1 (by norm_num) (by norm_num) n)
    rw [natInt_add hp le_rfl (h1.add h2) h3,natInt_add hp le_rfl h1 h2,natInt_const_mul,natInt_const_mul]
  simp_rw [he,sum_add_distrib,← mul_sum]
  have h1 := weighted_sum hu (β:=1/(2:ℝ)^10) (by norm_num) (by norm_num) d
  have h2 := weighted_sum hu (β:=1/(2:ℝ)^6) (by norm_num) (by norm_num) d
  have h3 := weighted_sum hu (β:=1) (by norm_num) (by norm_num) d
  have hexp (β : ℝ) (k : ℕ) (hk : 12*(17+20*β)≤k) :
      Real.exp (12*((17+20*β)*Real.log 2))≤(2:ℝ)^k := by
    rw [← Real.exp_log (by norm_num : 0<(2:ℝ)),← Real.exp_nat_mul,Real.log_exp]
    apply Real.exp_le_exp.mpr
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hk (Real.log_nonneg (by norm_num))
  have h1' := h1.trans (mul_le_mul_of_nonneg_left (hexp _ 205 (by norm_num)) (by positivity))
  have h2' := h2.trans (mul_le_mul_of_nonneg_left (hexp _ 208 (by norm_num)) (by positivity))
  have h3' := h3.trans (mul_le_mul_of_nonneg_left (hexp _ 444 (by norm_num)) (by positivity))
  apply (add_le_add (add_le_add h1' (mul_le_mul_of_nonneg_left h2' (by positivity))) (mul_le_mul_of_nonneg_left h3' (by positivity))).trans_eq
  ring_nf
#print axioms highG_nat_sum


def highEnvelope (ρ : ℝ) (a c : Pair→Parts) : Pair→ℝ := Speed.gain ρ (ρ/400) a c highG
theorem highEnvelope_nn (ρ : ℝ) (a c : Pair→Parts) (w : Pair) : 0≤highEnvelope ρ a c w :=
  Speed.gain_nn ρ (ρ/400) a c highG_nn w
theorem high_event {β : Type*} {v : Ultrafilter ℕ} {R : ℕ→Row β Pair}
    {a c : Pair→Parts} {ρ τ : ℝ} (hρ : Down 2 ρ (-36)) (hρ' : ρ≤1)
    (hs : unitRows v R a) (hp : ∀ᶠ i in (v : Filter ℕ), (R i).Pos)
    (ha : Facing a c) (hτ : 0<τ) (hrough : τ≤ρ/400)
    (ht : UpperRanks v R a c (ρ/400) τ Sharp.allowance) :
    ∀ᶠ i in (v : Filter ℕ), (R i).eval (highEnvelope ρ a c)≤1/256 := by
  have hr : 0<ρ := hρ.pos
  have hlo : Four.dy 36≤ρ := ((upDy 36).le (hρ.lower (show -(36:ℤ)≤-36 by norm_num)) (by norm_num))
  have hu : u0≤ρ/2 := by norm_num [Four.dy,u0] at hlo ⊢; linarith
  have hb : 0<ρ/400 := by positivity
  have hb' : ρ/400≤1 := by linarith
  have hd : 0<ρ/400+τ := by positivity
  have hw : ρ/400+τ≤ρ/200 := by linarith
  let d := maxRank ρ
  let ε := 1/((1024:ℝ)*(d+1))
  have he : 0<ε := by positivity
  have hx : (d:ℝ)*ε≤1/1024 := by
    unfold ε
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    ring_nf
    linarith
  have h' : ∀ᶠ i in (v : Filter ℕ), ∀ n ∈ range d,
      (R i).eval (Speed.piece ρ (ρ/400) a c highG n) ≤
      Sharp.allowance/(ρ/400)*natInt n (ρ/2) 1 highG+ε :=
    (eventually_all_finset _).mpr fun n hn => Speed.testOne ht hs Sharp.allowNN hb hd hr hρ'
      (rankWidth hr hρ' hw (mem_range.mp hn)) highG_cont highG_nn ε he
  have hA : Sharp.allowance/(ρ/400)≤6800*(2:ℝ)^36 := by
    have h0 : Four.dy 36/400≤ρ/400 := div_le_div_of_nonneg_right hlo (by norm_num)
    exact (div_le_div_of_nonneg_left Sharp.allowNN (by norm_num [Four.dy] : 0<Four.dy 36/400) h0).trans_eq (by norm_num [Sharp.allowance,Four.dy])
  filter_upwards [hp,hs (1/2) (by norm_num),h'] with i hi hsi hei
  unfold highEnvelope
  refine (Speed.sumPieces hi hsi ha hr hρ' hb hb' highG_nn).trans ((sum_le_sum hei).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  apply (add_le_add (mul_le_mul hA (highG_nat_sum hu d)
    (sum_nonneg (fun n _ => natInt_pos (by positivity : 0<ρ/2) n 1 highG_nn)) (by positivity)) hx).trans
  norm_num
#print axioms high_event
end EHReflect.Resolution.K497
