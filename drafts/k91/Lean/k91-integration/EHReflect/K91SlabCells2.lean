import EHReflect.K91SlabData
namespace EHReflect.Resolution.K91
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem lg_26 : ceilLog (6392509463+7)=33 := by
  unfold ceilLog
  have hn : 2*(6392509463+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^33≤2*(6392509463+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(6392509463+7)-1<2^(33+1))
  omega
theorem lgn_26 : ceilLog (6392509463+1)=33 := by
  unfold ceilLog
  have hn : 2*(6392509463+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^33≤2*(6392509463+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(6392509463+1)-1<2^(33+1))
  omega
theorem slab_cell26 : 1≤slabC 26 ∧ slabC 26≤5 ∧ 2≤slabN 26 ∧
    (slabN 26:ℚ)≤(slabC 26:ℚ)/slabW 26 ∧
    (slabC 26:ℚ)/slabW 26<(slabN 26:ℚ)+1 ∧
    slabW 26≤1/6 ∧ slabN 26+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 26 (slabC 26) (slabN 26)≤(slabLR 26:ℚ)/10^24 ∧
    slabWeighted 26 (slabC 26) (slabN 26)≤(slabJR 26:ℚ)/10^40 := by
  have hc : slabC 26=3 := by decide
  have hn : slabN 26=6392509463 := by decide
  have hl : slabLR 26=1 := by decide
  have hj : slabJR 26=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_26]
    have he : 6392509463+7-7=6392509463 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(6392509463:ℕ)<1000),lgn_26]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_26]
    have he : 6392509463+7-7=6392509463 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(6392509463:ℕ)<1000),lgn_26]
    decide +kernel
theorem lg_27 : ceilLog (3208691520+7)=32 := by
  unfold ceilLog
  have hn : 2*(3208691520+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^32≤2*(3208691520+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(3208691520+7)-1<2^(32+1))
  omega
theorem lgn_27 : ceilLog (3208691520+1)=32 := by
  unfold ceilLog
  have hn : 2*(3208691520+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^32≤2*(3208691520+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(3208691520+1)-1<2^(32+1))
  omega
theorem slab_cell27 : 1≤slabC 27 ∧ slabC 27≤5 ∧ 2≤slabN 27 ∧
    (slabN 27:ℚ)≤(slabC 27:ℚ)/slabW 27 ∧
    (slabC 27:ℚ)/slabW 27<(slabN 27:ℚ)+1 ∧
    slabW 27≤1/6 ∧ slabN 27+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 27 (slabC 27) (slabN 27)≤(slabLR 27:ℚ)/10^24 ∧
    slabWeighted 27 (slabC 27) (slabN 27)≤(slabJR 27:ℚ)/10^40 := by
  have hc : slabC 27=3 := by decide
  have hn : slabN 27=3208691520 := by decide
  have hl : slabLR 27=1 := by decide
  have hj : slabJR 27=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_27]
    have he : 3208691520+7-7=3208691520 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(3208691520:ℕ)<1000),lgn_27]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_27]
    have he : 3208691520+7-7=3208691520 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(3208691520:ℕ)<1000),lgn_27]
    decide +kernel
theorem lg_28 : ceilLog (1607473140+7)=31 := by
  unfold ceilLog
  have hn : 2*(1607473140+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^31≤2*(1607473140+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(1607473140+7)-1<2^(31+1))
  omega
theorem lgn_28 : ceilLog (1607473140+1)=31 := by
  unfold ceilLog
  have hn : 2*(1607473140+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^31≤2*(1607473140+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(1607473140+1)-1<2^(31+1))
  omega
theorem slab_cell28 : 1≤slabC 28 ∧ slabC 28≤5 ∧ 2≤slabN 28 ∧
    (slabN 28:ℚ)≤(slabC 28:ℚ)/slabW 28 ∧
    (slabC 28:ℚ)/slabW 28<(slabN 28:ℚ)+1 ∧
    slabW 28≤1/6 ∧ slabN 28+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 28 (slabC 28) (slabN 28)≤(slabLR 28:ℚ)/10^24 ∧
    slabWeighted 28 (slabC 28) (slabN 28)≤(slabJR 28:ℚ)/10^40 := by
  have hc : slabC 28=3 := by decide
  have hn : slabN 28=1607473140 := by decide
  have hl : slabLR 28=1 := by decide
  have hj : slabJR 28=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_28]
    have he : 1607473140+7-7=1607473140 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(1607473140:ℕ)<1000),lgn_28]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_28]
    have he : 1607473140+7-7=1607473140 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(1607473140:ℕ)<1000),lgn_28]
    decide +kernel
theorem lg_29 : ceilLog (804520703+7)=30 := by
  unfold ceilLog
  have hn : 2*(804520703+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^30≤2*(804520703+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(804520703+7)-1<2^(30+1))
  omega
theorem lgn_29 : ceilLog (804520703+1)=30 := by
  unfold ceilLog
  have hn : 2*(804520703+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^30≤2*(804520703+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(804520703+1)-1<2^(30+1))
  omega
theorem slab_cell29 : 1≤slabC 29 ∧ slabC 29≤5 ∧ 2≤slabN 29 ∧
    (slabN 29:ℚ)≤(slabC 29:ℚ)/slabW 29 ∧
    (slabC 29:ℚ)/slabW 29<(slabN 29:ℚ)+1 ∧
    slabW 29≤1/6 ∧ slabN 29+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 29 (slabC 29) (slabN 29)≤(slabLR 29:ℚ)/10^24 ∧
    slabWeighted 29 (slabC 29) (slabN 29)≤(slabJR 29:ℚ)/10^40 := by
  have hc : slabC 29=3 := by decide
  have hn : slabN 29=804520703 := by decide
  have hl : slabLR 29=1 := by decide
  have hj : slabJR 29=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_29]
    have he : 804520703+7-7=804520703 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(804520703:ℕ)<1000),lgn_29]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_29]
    have he : 804520703+7-7=804520703 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(804520703:ℕ)<1000),lgn_29]
    decide +kernel
theorem lg_30 : ceilLog (402456671+7)=29 := by
  unfold ceilLog
  have hn : 2*(402456671+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^29≤2*(402456671+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(402456671+7)-1<2^(29+1))
  omega
theorem lgn_30 : ceilLog (402456671+1)=29 := by
  unfold ceilLog
  have hn : 2*(402456671+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^29≤2*(402456671+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(402456671+1)-1<2^(29+1))
  omega
theorem slab_cell30 : 1≤slabC 30 ∧ slabC 30≤5 ∧ 2≤slabN 30 ∧
    (slabN 30:ℚ)≤(slabC 30:ℚ)/slabW 30 ∧
    (slabC 30:ℚ)/slabW 30<(slabN 30:ℚ)+1 ∧
    slabW 30≤1/6 ∧ slabN 30+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 30 (slabC 30) (slabN 30)≤(slabLR 30:ℚ)/10^24 ∧
    slabWeighted 30 (slabC 30) (slabN 30)≤(slabJR 30:ℚ)/10^40 := by
  have hc : slabC 30=3 := by decide
  have hn : slabN 30=402456671 := by decide
  have hl : slabLR 30=1 := by decide
  have hj : slabJR 30=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_30]
    have he : 402456671+7-7=402456671 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(402456671:ℕ)<1000),lgn_30]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_30]
    have he : 402456671+7-7=402456671 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(402456671:ℕ)<1000),lgn_30]
    decide +kernel
theorem lg_31 : ceilLog (201277451+7)=28 := by
  unfold ceilLog
  have hn : 2*(201277451+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^28≤2*(201277451+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(201277451+7)-1<2^(28+1))
  omega
theorem lgn_31 : ceilLog (201277451+1)=28 := by
  unfold ceilLog
  have hn : 2*(201277451+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^28≤2*(201277451+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(201277451+1)-1<2^(28+1))
  omega
theorem slab_cell31 : 1≤slabC 31 ∧ slabC 31≤5 ∧ 2≤slabN 31 ∧
    (slabN 31:ℚ)≤(slabC 31:ℚ)/slabW 31 ∧
    (slabC 31:ℚ)/slabW 31<(slabN 31:ℚ)+1 ∧
    slabW 31≤1/6 ∧ slabN 31+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 31 (slabC 31) (slabN 31)≤(slabLR 31:ℚ)/10^24 ∧
    slabWeighted 31 (slabC 31) (slabN 31)≤(slabJR 31:ℚ)/10^40 := by
  have hc : slabC 31=3 := by decide
  have hn : slabN 31=201277451 := by decide
  have hl : slabLR 31=1 := by decide
  have hj : slabJR 31=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_31]
    have he : 201277451+7-7=201277451 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(201277451:ℕ)<1000),lgn_31]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_31]
    have he : 201277451+7-7=201277451 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(201277451:ℕ)<1000),lgn_31]
    decide +kernel
theorem lg_32 : ceilLog (100651009+7)=27 := by
  unfold ceilLog
  have hn : 2*(100651009+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^27≤2*(100651009+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(100651009+7)-1<2^(27+1))
  omega
theorem lgn_32 : ceilLog (100651009+1)=27 := by
  unfold ceilLog
  have hn : 2*(100651009+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^27≤2*(100651009+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(100651009+1)-1<2^(27+1))
  omega
theorem slab_cell32 : 1≤slabC 32 ∧ slabC 32≤5 ∧ 2≤slabN 32 ∧
    (slabN 32:ℚ)≤(slabC 32:ℚ)/slabW 32 ∧
    (slabC 32:ℚ)/slabW 32<(slabN 32:ℚ)+1 ∧
    slabW 32≤1/6 ∧ slabN 32+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 32 (slabC 32) (slabN 32)≤(slabLR 32:ℚ)/10^24 ∧
    slabWeighted 32 (slabC 32) (slabN 32)≤(slabJR 32:ℚ)/10^40 := by
  have hc : slabC 32=3 := by decide
  have hn : slabN 32=100651009 := by decide
  have hl : slabLR 32=1 := by decide
  have hj : slabJR 32=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_32]
    have he : 100651009+7-7=100651009 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(100651009:ℕ)<1000),lgn_32]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_32]
    have he : 100651009+7-7=100651009 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(100651009:ℕ)<1000),lgn_32]
    decide +kernel
theorem lg_33 : ceilLog (50328576+7)=26 := by
  unfold ceilLog
  have hn : 2*(50328576+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^26≤2*(50328576+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(50328576+7)-1<2^(26+1))
  omega
theorem lgn_33 : ceilLog (50328576+1)=26 := by
  unfold ceilLog
  have hn : 2*(50328576+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^26≤2*(50328576+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(50328576+1)-1<2^(26+1))
  omega
theorem slab_cell33 : 1≤slabC 33 ∧ slabC 33≤5 ∧ 2≤slabN 33 ∧
    (slabN 33:ℚ)≤(slabC 33:ℚ)/slabW 33 ∧
    (slabC 33:ℚ)/slabW 33<(slabN 33:ℚ)+1 ∧
    slabW 33≤1/6 ∧ slabN 33+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 33 (slabC 33) (slabN 33)≤(slabLR 33:ℚ)/10^24 ∧
    slabWeighted 33 (slabC 33) (slabN 33)≤(slabJR 33:ℚ)/10^40 := by
  have hc : slabC 33=3 := by decide
  have hn : slabN 33=50328576 := by decide
  have hl : slabLR 33=1 := by decide
  have hj : slabJR 33=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_33]
    have he : 50328576+7-7=50328576 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(50328576:ℕ)<1000),lgn_33]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_33]
    have he : 50328576+7-7=50328576 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(50328576:ℕ)<1000),lgn_33]
    decide +kernel
theorem lg_34 : ceilLog (25165056+7)=25 := by
  unfold ceilLog
  have hn : 2*(25165056+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^25≤2*(25165056+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(25165056+7)-1<2^(25+1))
  omega
theorem lgn_34 : ceilLog (25165056+1)=25 := by
  unfold ceilLog
  have hn : 2*(25165056+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^25≤2*(25165056+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(25165056+1)-1<2^(25+1))
  omega
theorem slab_cell34 : 1≤slabC 34 ∧ slabC 34≤5 ∧ 2≤slabN 34 ∧
    (slabN 34:ℚ)≤(slabC 34:ℚ)/slabW 34 ∧
    (slabC 34:ℚ)/slabW 34<(slabN 34:ℚ)+1 ∧
    slabW 34≤1/6 ∧ slabN 34+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 34 (slabC 34) (slabN 34)≤(slabLR 34:ℚ)/10^24 ∧
    slabWeighted 34 (slabC 34) (slabN 34)≤(slabJR 34:ℚ)/10^40 := by
  have hc : slabC 34=3 := by decide
  have hn : slabN 34=25165056 := by decide
  have hl : slabLR 34=2 := by decide
  have hj : slabJR 34=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_34]
    have he : 25165056+7-7=25165056 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(25165056:ℕ)<1000),lgn_34]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_34]
    have he : 25165056+7-7=25165056 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(25165056:ℕ)<1000),lgn_34]
    decide +kernel
theorem lg_35 : ceilLog (12582720+7)=24 := by
  unfold ceilLog
  have hn : 2*(12582720+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^24≤2*(12582720+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(12582720+7)-1<2^(24+1))
  omega
theorem lgn_35 : ceilLog (12582720+1)=24 := by
  unfold ceilLog
  have hn : 2*(12582720+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^24≤2*(12582720+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(12582720+1)-1<2^(24+1))
  omega
theorem slab_cell35 : 1≤slabC 35 ∧ slabC 35≤5 ∧ 2≤slabN 35 ∧
    (slabN 35:ℚ)≤(slabC 35:ℚ)/slabW 35 ∧
    (slabC 35:ℚ)/slabW 35<(slabN 35:ℚ)+1 ∧
    slabW 35≤1/6 ∧ slabN 35+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 35 (slabC 35) (slabN 35)≤(slabLR 35:ℚ)/10^24 ∧
    slabWeighted 35 (slabC 35) (slabN 35)≤(slabJR 35:ℚ)/10^40 := by
  have hc : slabC 35=3 := by decide
  have hn : slabN 35=12582720 := by decide
  have hl : slabLR 35=4 := by decide
  have hj : slabJR 35=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_35]
    have he : 12582720+7-7=12582720 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(12582720:ℕ)<1000),lgn_35]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_35]
    have he : 12582720+7-7=12582720 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(12582720:ℕ)<1000),lgn_35]
    decide +kernel
theorem lg_36 : ceilLog (6291408+7)=23 := by
  unfold ceilLog
  have hn : 2*(6291408+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^23≤2*(6291408+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(6291408+7)-1<2^(23+1))
  omega
theorem lgn_36 : ceilLog (6291408+1)=23 := by
  unfold ceilLog
  have hn : 2*(6291408+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^23≤2*(6291408+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(6291408+1)-1<2^(23+1))
  omega
theorem slab_cell36 : 1≤slabC 36 ∧ slabC 36≤5 ∧ 2≤slabN 36 ∧
    (slabN 36:ℚ)≤(slabC 36:ℚ)/slabW 36 ∧
    (slabC 36:ℚ)/slabW 36<(slabN 36:ℚ)+1 ∧
    slabW 36≤1/6 ∧ slabN 36+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 36 (slabC 36) (slabN 36)≤(slabLR 36:ℚ)/10^24 ∧
    slabWeighted 36 (slabC 36) (slabN 36)≤(slabJR 36:ℚ)/10^40 := by
  have hc : slabC 36=3 := by decide
  have hn : slabN 36=6291408 := by decide
  have hl : slabLR 36=7 := by decide
  have hj : slabJR 36=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_36]
    have he : 6291408+7-7=6291408 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(6291408:ℕ)<1000),lgn_36]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_36]
    have he : 6291408+7-7=6291408 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(6291408:ℕ)<1000),lgn_36]
    decide +kernel
theorem lg_37 : ceilLog (3145716+7)=22 := by
  unfold ceilLog
  have hn : 2*(3145716+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^22≤2*(3145716+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(3145716+7)-1<2^(22+1))
  omega
theorem lgn_37 : ceilLog (3145716+1)=22 := by
  unfold ceilLog
  have hn : 2*(3145716+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^22≤2*(3145716+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(3145716+1)-1<2^(22+1))
  omega
theorem slab_cell37 : 1≤slabC 37 ∧ slabC 37≤5 ∧ 2≤slabN 37 ∧
    (slabN 37:ℚ)≤(slabC 37:ℚ)/slabW 37 ∧
    (slabC 37:ℚ)/slabW 37<(slabN 37:ℚ)+1 ∧
    slabW 37≤1/6 ∧ slabN 37+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 37 (slabC 37) (slabN 37)≤(slabLR 37:ℚ)/10^24 ∧
    slabWeighted 37 (slabC 37) (slabN 37)≤(slabJR 37:ℚ)/10^40 := by
  have hc : slabC 37=3 := by decide
  have hn : slabN 37=3145716 := by decide
  have hl : slabLR 37=12 := by decide
  have hj : slabJR 37=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_37]
    have he : 3145716+7-7=3145716 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(3145716:ℕ)<1000),lgn_37]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_37]
    have he : 3145716+7-7=3145716 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(3145716:ℕ)<1000),lgn_37]
    decide +kernel
theorem lg_38 : ceilLog (1572861+7)=21 := by
  unfold ceilLog
  have hn : 2*(1572861+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^21≤2*(1572861+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(1572861+7)-1<2^(21+1))
  omega
theorem lgn_38 : ceilLog (1572861+1)=21 := by
  unfold ceilLog
  have hn : 2*(1572861+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^21≤2*(1572861+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(1572861+1)-1<2^(21+1))
  omega
theorem slab_cell38 : 1≤slabC 38 ∧ slabC 38≤5 ∧ 2≤slabN 38 ∧
    (slabN 38:ℚ)≤(slabC 38:ℚ)/slabW 38 ∧
    (slabC 38:ℚ)/slabW 38<(slabN 38:ℚ)+1 ∧
    slabW 38≤1/6 ∧ slabN 38+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 38 (slabC 38) (slabN 38)≤(slabLR 38:ℚ)/10^24 ∧
    slabWeighted 38 (slabC 38) (slabN 38)≤(slabJR 38:ℚ)/10^40 := by
  have hc : slabC 38=3 := by decide
  have hn : slabN 38=1572861 := by decide
  have hl : slabLR 38=21 := by decide
  have hj : slabJR 38=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_38]
    have he : 1572861+7-7=1572861 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(1572861:ℕ)<1000),lgn_38]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_38]
    have he : 1572861+7-7=1572861 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(1572861:ℕ)<1000),lgn_38]
    decide +kernel
end EHReflect.Resolution.K91
