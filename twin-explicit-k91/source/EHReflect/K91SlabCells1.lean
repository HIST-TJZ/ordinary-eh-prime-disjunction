import EHReflect.K91SlabData
namespace EHReflect.Resolution.K91
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem lg_13 : ceilLog (811947048203+7)=40 := by
  unfold ceilLog
  have hn : 2*(811947048203+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(811947048203+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(811947048203+7)-1<2^(40+1))
  omega
theorem lgn_13 : ceilLog (811947048203+1)=40 := by
  unfold ceilLog
  have hn : 2*(811947048203+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(811947048203+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(811947048203+1)-1<2^(40+1))
  omega
theorem slab_cell13 : 1≤slabC 13 ∧ slabC 13≤5 ∧ 2≤slabN 13 ∧
    (slabN 13:ℚ)≤(slabC 13:ℚ)/slabW 13 ∧
    (slabC 13:ℚ)/slabW 13<(slabN 13:ℚ)+1 ∧
    slabW 13≤1/6 ∧ slabN 13+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 13 (slabC 13) (slabN 13)≤(slabLR 13:ℚ)/10^24 ∧
    slabWeighted 13 (slabC 13) (slabN 13)≤(slabJR 13:ℚ)/10^40 := by
  have hc : slabC 13=3 := by decide
  have hn : slabN 13=811947048203 := by decide
  have hl : slabLR 13=1 := by decide
  have hj : slabJR 13=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_13]
    have he : 811947048203+7-7=811947048203 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(811947048203:ℕ)<1000),lgn_13]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_13]
    have he : 811947048203+7-7=811947048203 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(811947048203:ℕ)<1000),lgn_13]
    decide +kernel
theorem lg_14 : ceilLog (799644820200+7)=40 := by
  unfold ceilLog
  have hn : 2*(799644820200+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(799644820200+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(799644820200+7)-1<2^(40+1))
  omega
theorem lgn_14 : ceilLog (799644820200+1)=40 := by
  unfold ceilLog
  have hn : 2*(799644820200+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(799644820200+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(799644820200+1)-1<2^(40+1))
  omega
theorem slab_cell14 : 1≤slabC 14 ∧ slabC 14≤5 ∧ 2≤slabN 14 ∧
    (slabN 14:ℚ)≤(slabC 14:ℚ)/slabW 14 ∧
    (slabC 14:ℚ)/slabW 14<(slabN 14:ℚ)+1 ∧
    slabW 14≤1/6 ∧ slabN 14+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 14 (slabC 14) (slabN 14)≤(slabLR 14:ℚ)/10^24 ∧
    slabWeighted 14 (slabC 14) (slabN 14)≤(slabJR 14:ℚ)/10^40 := by
  have hc : slabC 14=3 := by decide
  have hn : slabN 14=799644820200 := by decide
  have hl : slabLR 14=1 := by decide
  have hj : slabJR 14=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_14]
    have he : 799644820200+7-7=799644820200 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(799644820200:ℕ)<1000),lgn_14]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_14]
    have he : 799644820200+7-7=799644820200 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(799644820200:ℕ)<1000),lgn_14]
    decide +kernel
theorem lg_15 : ceilLog (776125854900+7)=40 := by
  unfold ceilLog
  have hn : 2*(776125854900+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(776125854900+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(776125854900+7)-1<2^(40+1))
  omega
theorem lgn_15 : ceilLog (776125854900+1)=40 := by
  unfold ceilLog
  have hn : 2*(776125854900+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(776125854900+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(776125854900+1)-1<2^(40+1))
  omega
theorem slab_cell15 : 1≤slabC 15 ∧ slabC 15≤5 ∧ 2≤slabN 15 ∧
    (slabN 15:ℚ)≤(slabC 15:ℚ)/slabW 15 ∧
    (slabC 15:ℚ)/slabW 15<(slabN 15:ℚ)+1 ∧
    slabW 15≤1/6 ∧ slabN 15+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 15 (slabC 15) (slabN 15)≤(slabLR 15:ℚ)/10^24 ∧
    slabWeighted 15 (slabC 15) (slabN 15)≤(slabJR 15:ℚ)/10^40 := by
  have hc : slabC 15=3 := by decide
  have hn : slabN 15=776125854900 := by decide
  have hl : slabLR 15=1 := by decide
  have hj : slabJR 15=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_15]
    have he : 776125854900+7-7=776125854900 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(776125854900:ℕ)<1000),lgn_15]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_15]
    have he : 776125854900+7-7=776125854900 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(776125854900:ℕ)<1000),lgn_15]
    decide +kernel
theorem lg_16 : ceilLog (733007751850+7)=40 := by
  unfold ceilLog
  have hn : 2*(733007751850+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(733007751850+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(733007751850+7)-1<2^(40+1))
  omega
theorem lgn_16 : ceilLog (733007751850+1)=40 := by
  unfold ceilLog
  have hn : 2*(733007751850+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(733007751850+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(733007751850+1)-1<2^(40+1))
  omega
theorem slab_cell16 : 1≤slabC 16 ∧ slabC 16≤5 ∧ 2≤slabN 16 ∧
    (slabN 16:ℚ)≤(slabC 16:ℚ)/slabW 16 ∧
    (slabC 16:ℚ)/slabW 16<(slabN 16:ℚ)+1 ∧
    slabW 16≤1/6 ∧ slabN 16+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 16 (slabC 16) (slabN 16)≤(slabLR 16:ℚ)/10^24 ∧
    slabWeighted 16 (slabC 16) (slabN 16)≤(slabJR 16:ℚ)/10^40 := by
  have hc : slabC 16=3 := by decide
  have hn : slabN 16=733007751850 := by decide
  have hl : slabLR 16=1 := by decide
  have hj : slabJR 16=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_16]
    have he : 733007751850+7-7=733007751850 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(733007751850:ℕ)<1000),lgn_16]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_16]
    have he : 733007751850+7-7=733007751850 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(733007751850:ℕ)<1000),lgn_16]
    decide +kernel
theorem lg_17 : ceilLog (659706976665+7)=40 := by
  unfold ceilLog
  have hn : 2*(659706976665+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(659706976665+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(659706976665+7)-1<2^(40+1))
  omega
theorem lgn_17 : ceilLog (659706976665+1)=40 := by
  unfold ceilLog
  have hn : 2*(659706976665+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(659706976665+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(659706976665+1)-1<2^(40+1))
  omega
theorem slab_cell17 : 1≤slabC 17 ∧ slabC 17≤5 ∧ 2≤slabN 17 ∧
    (slabN 17:ℚ)≤(slabC 17:ℚ)/slabW 17 ∧
    (slabC 17:ℚ)/slabW 17<(slabN 17:ℚ)+1 ∧
    slabW 17≤1/6 ∧ slabN 17+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 17 (slabC 17) (slabN 17)≤(slabLR 17:ℚ)/10^24 ∧
    slabWeighted 17 (slabC 17) (slabN 17)≤(slabJR 17:ℚ)/10^40 := by
  have hc : slabC 17=3 := by decide
  have hn : slabN 17=659706976665 := by decide
  have hl : slabLR 17=1 := by decide
  have hj : slabJR 17=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_17]
    have he : 659706976665+7-7=659706976665 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(659706976665:ℕ)<1000),lgn_17]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_17]
    have he : 659706976665+7-7=659706976665 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(659706976665:ℕ)<1000),lgn_17]
    decide +kernel
theorem lg_18 : ceilLog (549755813888+7)=40 := by
  unfold ceilLog
  have hn : 2*(549755813888+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(549755813888+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(549755813888+7)-1<2^(40+1))
  omega
theorem lgn_18 : ceilLog (549755813888+1)=40 := by
  unfold ceilLog
  have hn : 2*(549755813888+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(549755813888+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(549755813888+1)-1<2^(40+1))
  omega
theorem slab_cell18 : 1≤slabC 18 ∧ slabC 18≤5 ∧ 2≤slabN 18 ∧
    (slabN 18:ℚ)≤(slabC 18:ℚ)/slabW 18 ∧
    (slabC 18:ℚ)/slabW 18<(slabN 18:ℚ)+1 ∧
    slabW 18≤1/6 ∧ slabN 18+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 18 (slabC 18) (slabN 18)≤(slabLR 18:ℚ)/10^24 ∧
    slabWeighted 18 (slabC 18) (slabN 18)≤(slabJR 18:ℚ)/10^40 := by
  have hc : slabC 18=3 := by decide
  have hn : slabN 18=549755813888 := by decide
  have hl : slabLR 18=1 := by decide
  have hj : slabJR 18=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_18]
    have he : 549755813888+7-7=549755813888 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(549755813888:ℕ)<1000),lgn_18]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_18]
    have he : 549755813888+7-7=549755813888 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(549755813888:ℕ)<1000),lgn_18]
    decide +kernel
theorem lg_19 : ceilLog (412316860416+7)=39 := by
  unfold ceilLog
  have hn : 2*(412316860416+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^39≤2*(412316860416+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(412316860416+7)-1<2^(39+1))
  omega
theorem lgn_19 : ceilLog (412316860416+1)=39 := by
  unfold ceilLog
  have hn : 2*(412316860416+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^39≤2*(412316860416+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(412316860416+1)-1<2^(39+1))
  omega
theorem slab_cell19 : 1≤slabC 19 ∧ slabC 19≤5 ∧ 2≤slabN 19 ∧
    (slabN 19:ℚ)≤(slabC 19:ℚ)/slabW 19 ∧
    (slabC 19:ℚ)/slabW 19<(slabN 19:ℚ)+1 ∧
    slabW 19≤1/6 ∧ slabN 19+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 19 (slabC 19) (slabN 19)≤(slabLR 19:ℚ)/10^24 ∧
    slabWeighted 19 (slabC 19) (slabN 19)≤(slabJR 19:ℚ)/10^40 := by
  have hc : slabC 19=3 := by decide
  have hn : slabN 19=412316860416 := by decide
  have hl : slabLR 19=1 := by decide
  have hj : slabJR 19=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_19]
    have he : 412316860416+7-7=412316860416 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(412316860416:ℕ)<1000),lgn_19]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_19]
    have he : 412316860416+7-7=412316860416 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(412316860416:ℕ)<1000),lgn_19]
    decide +kernel
theorem lg_20 : ceilLog (274877906944+7)=39 := by
  unfold ceilLog
  have hn : 2*(274877906944+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^39≤2*(274877906944+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(274877906944+7)-1<2^(39+1))
  omega
theorem lgn_20 : ceilLog (274877906944+1)=39 := by
  unfold ceilLog
  have hn : 2*(274877906944+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^39≤2*(274877906944+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(274877906944+1)-1<2^(39+1))
  omega
theorem slab_cell20 : 1≤slabC 20 ∧ slabC 20≤5 ∧ 2≤slabN 20 ∧
    (slabN 20:ℚ)≤(slabC 20:ℚ)/slabW 20 ∧
    (slabC 20:ℚ)/slabW 20<(slabN 20:ℚ)+1 ∧
    slabW 20≤1/6 ∧ slabN 20+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 20 (slabC 20) (slabN 20)≤(slabLR 20:ℚ)/10^24 ∧
    slabWeighted 20 (slabC 20) (slabN 20)≤(slabJR 20:ℚ)/10^40 := by
  have hc : slabC 20=3 := by decide
  have hn : slabN 20=274877906944 := by decide
  have hl : slabLR 20=1 := by decide
  have hj : slabJR 20=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_20]
    have he : 274877906944+7-7=274877906944 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(274877906944:ℕ)<1000),lgn_20]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_20]
    have he : 274877906944+7-7=274877906944 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(274877906944:ℕ)<1000),lgn_20]
    decide +kernel
theorem lg_21 : ceilLog (164926744166+7)=38 := by
  unfold ceilLog
  have hn : 2*(164926744166+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^38≤2*(164926744166+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(164926744166+7)-1<2^(38+1))
  omega
theorem lgn_21 : ceilLog (164926744166+1)=38 := by
  unfold ceilLog
  have hn : 2*(164926744166+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^38≤2*(164926744166+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(164926744166+1)-1<2^(38+1))
  omega
theorem slab_cell21 : 1≤slabC 21 ∧ slabC 21≤5 ∧ 2≤slabN 21 ∧
    (slabN 21:ℚ)≤(slabC 21:ℚ)/slabW 21 ∧
    (slabC 21:ℚ)/slabW 21<(slabN 21:ℚ)+1 ∧
    slabW 21≤1/6 ∧ slabN 21+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 21 (slabC 21) (slabN 21)≤(slabLR 21:ℚ)/10^24 ∧
    slabWeighted 21 (slabC 21) (slabN 21)≤(slabJR 21:ℚ)/10^40 := by
  have hc : slabC 21=3 := by decide
  have hn : slabN 21=164926744166 := by decide
  have hl : slabLR 21=1 := by decide
  have hj : slabJR 21=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_21]
    have he : 164926744166+7-7=164926744166 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(164926744166:ℕ)<1000),lgn_21]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_21]
    have he : 164926744166+7-7=164926744166 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(164926744166:ℕ)<1000),lgn_21]
    decide +kernel
theorem lg_22 : ceilLog (91625968981+7)=37 := by
  unfold ceilLog
  have hn : 2*(91625968981+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^37≤2*(91625968981+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(91625968981+7)-1<2^(37+1))
  omega
theorem lgn_22 : ceilLog (91625968981+1)=37 := by
  unfold ceilLog
  have hn : 2*(91625968981+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^37≤2*(91625968981+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(91625968981+1)-1<2^(37+1))
  omega
theorem slab_cell22 : 1≤slabC 22 ∧ slabC 22≤5 ∧ 2≤slabN 22 ∧
    (slabN 22:ℚ)≤(slabC 22:ℚ)/slabW 22 ∧
    (slabC 22:ℚ)/slabW 22<(slabN 22:ℚ)+1 ∧
    slabW 22≤1/6 ∧ slabN 22+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 22 (slabC 22) (slabN 22)≤(slabLR 22:ℚ)/10^24 ∧
    slabWeighted 22 (slabC 22) (slabN 22)≤(slabJR 22:ℚ)/10^40 := by
  have hc : slabC 22=3 := by decide
  have hn : slabN 22=91625968981 := by decide
  have hl : slabLR 22=1 := by decide
  have hj : slabJR 22=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_22]
    have he : 91625968981+7-7=91625968981 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(91625968981:ℕ)<1000),lgn_22]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_22]
    have he : 91625968981+7-7=91625968981 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(91625968981:ℕ)<1000),lgn_22]
    decide +kernel
theorem lg_23 : ceilLog (48507865931+7)=36 := by
  unfold ceilLog
  have hn : 2*(48507865931+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^36≤2*(48507865931+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(48507865931+7)-1<2^(36+1))
  omega
theorem lgn_23 : ceilLog (48507865931+1)=36 := by
  unfold ceilLog
  have hn : 2*(48507865931+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^36≤2*(48507865931+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(48507865931+1)-1<2^(36+1))
  omega
theorem slab_cell23 : 1≤slabC 23 ∧ slabC 23≤5 ∧ 2≤slabN 23 ∧
    (slabN 23:ℚ)≤(slabC 23:ℚ)/slabW 23 ∧
    (slabC 23:ℚ)/slabW 23<(slabN 23:ℚ)+1 ∧
    slabW 23≤1/6 ∧ slabN 23+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 23 (slabC 23) (slabN 23)≤(slabLR 23:ℚ)/10^24 ∧
    slabWeighted 23 (slabC 23) (slabN 23)≤(slabJR 23:ℚ)/10^40 := by
  have hc : slabC 23=3 := by decide
  have hn : slabN 23=48507865931 := by decide
  have hl : slabLR 23=1 := by decide
  have hj : slabJR 23=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_23]
    have he : 48507865931+7-7=48507865931 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(48507865931:ℕ)<1000),lgn_23]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_23]
    have he : 48507865931+7-7=48507865931 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(48507865931:ℕ)<1000),lgn_23]
    decide +kernel
theorem lg_24 : ceilLog (24988900631+7)=35 := by
  unfold ceilLog
  have hn : 2*(24988900631+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^35≤2*(24988900631+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(24988900631+7)-1<2^(35+1))
  omega
theorem lgn_24 : ceilLog (24988900631+1)=35 := by
  unfold ceilLog
  have hn : 2*(24988900631+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^35≤2*(24988900631+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(24988900631+1)-1<2^(35+1))
  omega
theorem slab_cell24 : 1≤slabC 24 ∧ slabC 24≤5 ∧ 2≤slabN 24 ∧
    (slabN 24:ℚ)≤(slabC 24:ℚ)/slabW 24 ∧
    (slabC 24:ℚ)/slabW 24<(slabN 24:ℚ)+1 ∧
    slabW 24≤1/6 ∧ slabN 24+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 24 (slabC 24) (slabN 24)≤(slabLR 24:ℚ)/10^24 ∧
    slabWeighted 24 (slabC 24) (slabN 24)≤(slabJR 24:ℚ)/10^40 := by
  have hc : slabC 24=3 := by decide
  have hn : slabN 24=24988900631 := by decide
  have hl : slabLR 24=1 := by decide
  have hj : slabJR 24=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_24]
    have he : 24988900631+7-7=24988900631 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(24988900631:ℕ)<1000),lgn_24]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_24]
    have he : 24988900631+7-7=24988900631 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(24988900631:ℕ)<1000),lgn_24]
    decide +kernel
theorem lg_25 : ceilLog (12686672628+7)=34 := by
  unfold ceilLog
  have hn : 2*(12686672628+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^34≤2*(12686672628+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(12686672628+7)-1<2^(34+1))
  omega
theorem lgn_25 : ceilLog (12686672628+1)=34 := by
  unfold ceilLog
  have hn : 2*(12686672628+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^34≤2*(12686672628+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(12686672628+1)-1<2^(34+1))
  omega
theorem slab_cell25 : 1≤slabC 25 ∧ slabC 25≤5 ∧ 2≤slabN 25 ∧
    (slabN 25:ℚ)≤(slabC 25:ℚ)/slabW 25 ∧
    (slabC 25:ℚ)/slabW 25<(slabN 25:ℚ)+1 ∧
    slabW 25≤1/6 ∧ slabN 25+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 25 (slabC 25) (slabN 25)≤(slabLR 25:ℚ)/10^24 ∧
    slabWeighted 25 (slabC 25) (slabN 25)≤(slabJR 25:ℚ)/10^40 := by
  have hc : slabC 25=3 := by decide
  have hn : slabN 25=12686672628 := by decide
  have hl : slabLR 25=1 := by decide
  have hj : slabJR 25=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_25]
    have he : 12686672628+7-7=12686672628 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(12686672628:ℕ)<1000),lgn_25]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_25]
    have he : 12686672628+7-7=12686672628 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(12686672628:ℕ)<1000),lgn_25]
    decide +kernel
end EHReflect.Resolution.K91
