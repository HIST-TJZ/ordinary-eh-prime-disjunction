import EHReflect.K91SlabData
namespace EHReflect.Resolution.K91
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem lg_0 : ceilLog (824632147970+7)=40 := by
  unfold ceilLog
  have hn : 2*(824632147970+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824632147970+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824632147970+7)-1<2^(40+1))
  omega
theorem lgn_0 : ceilLog (824632147970+1)=40 := by
  unfold ceilLog
  have hn : 2*(824632147970+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824632147970+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824632147970+1)-1<2^(40+1))
  omega
theorem slab_cell0 : 1≤slabC 0 ∧ slabC 0≤5 ∧ 2≤slabN 0 ∧
    (slabN 0:ℚ)≤(slabC 0:ℚ)/slabW 0 ∧
    (slabC 0:ℚ)/slabW 0<(slabN 0:ℚ)+1 ∧
    slabW 0≤1/6 ∧ slabN 0+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 0 (slabC 0) (slabN 0)≤(slabLR 0:ℚ)/10^24 ∧
    slabWeighted 0 (slabC 0) (slabN 0)≤(slabJR 0:ℚ)/10^40 := by
  have hc : slabC 0=3 := by decide
  have hn : slabN 0=824632147970 := by decide
  have hl : slabLR 0=32016050 := by decide
  have hj : slabJR 0=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_0]
    have he : 824632147970+7-7=824632147970 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824632147970:ℕ)<1000),lgn_0]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_0]
    have he : 824632147970+7-7=824632147970 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824632147970:ℕ)<1000),lgn_0]
    decide +kernel
theorem lg_1 : ceilLog (824630575115+7)=40 := by
  unfold ceilLog
  have hn : 2*(824630575115+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824630575115+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824630575115+7)-1<2^(40+1))
  omega
theorem lgn_1 : ceilLog (824630575115+1)=40 := by
  unfold ceilLog
  have hn : 2*(824630575115+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824630575115+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824630575115+1)-1<2^(40+1))
  omega
theorem slab_cell1 : 1≤slabC 1 ∧ slabC 1≤5 ∧ 2≤slabN 1 ∧
    (slabN 1:ℚ)≤(slabC 1:ℚ)/slabW 1 ∧
    (slabC 1:ℚ)/slabW 1<(slabN 1:ℚ)+1 ∧
    slabW 1≤1/6 ∧ slabN 1+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 1 (slabC 1) (slabN 1)≤(slabLR 1:ℚ)/10^24 ∧
    slabWeighted 1 (slabC 1) (slabN 1)≤(slabJR 1:ℚ)/10^40 := by
  have hc : slabC 1=3 := by decide
  have hn : slabN 1=824630575115 := by decide
  have hl : slabLR 1=8004059 := by decide
  have hj : slabJR 1=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_1]
    have he : 824630575115+7-7=824630575115 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824630575115:ℕ)<1000),lgn_1]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_1]
    have he : 824630575115+7-7=824630575115 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824630575115:ℕ)<1000),lgn_1]
    decide +kernel
theorem lg_2 : ceilLog (824627429423+7)=40 := by
  unfold ceilLog
  have hn : 2*(824627429423+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824627429423+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824627429423+7)-1<2^(40+1))
  omega
theorem lgn_2 : ceilLog (824627429423+1)=40 := by
  unfold ceilLog
  have hn : 2*(824627429423+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824627429423+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824627429423+1)-1<2^(40+1))
  omega
theorem slab_cell2 : 1≤slabC 2 ∧ slabC 2≤5 ∧ 2≤slabN 2 ∧
    (slabN 2:ℚ)≤(slabC 2:ℚ)/slabW 2 ∧
    (slabC 2:ℚ)/slabW 2<(slabN 2:ℚ)+1 ∧
    slabW 2≤1/6 ∧ slabN 2+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 2 (slabC 2) (slabN 2)≤(slabLR 2:ℚ)/10^24 ∧
    slabWeighted 2 (slabC 2) (slabN 2)≤(slabJR 2:ℚ)/10^40 := by
  have hc : slabC 2=3 := by decide
  have hn : slabN 2=824627429423 := by decide
  have hl : slabLR 2=2001038 := by decide
  have hj : slabJR 2=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_2]
    have he : 824627429423+7-7=824627429423 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824627429423:ℕ)<1000),lgn_2]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_2]
    have he : 824627429423+7-7=824627429423 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824627429423:ℕ)<1000),lgn_2]
    decide +kernel
theorem lg_3 : ceilLog (824621138111+7)=40 := by
  unfold ceilLog
  have hn : 2*(824621138111+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824621138111+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824621138111+7)-1<2^(40+1))
  omega
theorem lgn_3 : ceilLog (824621138111+1)=40 := by
  unfold ceilLog
  have hn : 2*(824621138111+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824621138111+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824621138111+1)-1<2^(40+1))
  omega
theorem slab_cell3 : 1≤slabC 3 ∧ slabC 3≤5 ∧ 2≤slabN 3 ∧
    (slabN 3:ℚ)≤(slabC 3:ℚ)/slabW 3 ∧
    (slabC 3:ℚ)/slabW 3<(slabN 3:ℚ)+1 ∧
    slabW 3≤1/6 ∧ slabN 3+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 3 (slabC 3) (slabN 3)≤(slabLR 3:ℚ)/10^24 ∧
    slabWeighted 3 (slabC 3) (slabN 3)≤(slabJR 3:ℚ)/10^40 := by
  have hc : slabC 3=3 := by decide
  have hn : slabN 3=824621138111 := by decide
  have hl : slabLR 3=500271 := by decide
  have hj : slabJR 3=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_3]
    have he : 824621138111+7-7=824621138111 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824621138111:ℕ)<1000),lgn_3]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_3]
    have he : 824621138111+7-7=824621138111 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824621138111:ℕ)<1000),lgn_3]
    decide +kernel
theorem lg_4 : ceilLog (824608555775+7)=40 := by
  unfold ceilLog
  have hn : 2*(824608555775+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824608555775+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824608555775+7)-1<2^(40+1))
  omega
theorem lgn_4 : ceilLog (824608555775+1)=40 := by
  unfold ceilLog
  have hn : 2*(824608555775+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824608555775+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824608555775+1)-1<2^(40+1))
  omega
theorem slab_cell4 : 1≤slabC 4 ∧ slabC 4≤5 ∧ 2≤slabN 4 ∧
    (slabN 4:ℚ)≤(slabC 4:ℚ)/slabW 4 ∧
    (slabC 4:ℚ)/slabW 4<(slabN 4:ℚ)+1 ∧
    slabW 4≤1/6 ∧ slabN 4+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 4 (slabC 4) (slabN 4)≤(slabLR 4:ℚ)/10^24 ∧
    slabWeighted 4 (slabC 4) (slabN 4)≤(slabJR 4:ℚ)/10^40 := by
  have hc : slabC 4=3 := by decide
  have hn : slabN 4=824608555775 := by decide
  have hl : slabLR 4=125074 := by decide
  have hj : slabJR 4=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_4]
    have he : 824608555775+7-7=824608555775 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824608555775:ℕ)<1000),lgn_4]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_4]
    have he : 824608555775+7-7=824608555775 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824608555775:ℕ)<1000),lgn_4]
    decide +kernel
theorem lg_5 : ceilLog (824583392255+7)=40 := by
  unfold ceilLog
  have hn : 2*(824583392255+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824583392255+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824583392255+7)-1<2^(40+1))
  omega
theorem lgn_5 : ceilLog (824583392255+1)=40 := by
  unfold ceilLog
  have hn : 2*(824583392255+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824583392255+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824583392255+1)-1<2^(40+1))
  omega
theorem slab_cell5 : 1≤slabC 5 ∧ slabC 5≤5 ∧ 2≤slabN 5 ∧
    (slabN 5:ℚ)≤(slabC 5:ℚ)/slabW 5 ∧
    (slabC 5:ℚ)/slabW 5<(slabN 5:ℚ)+1 ∧
    slabW 5≤1/6 ∧ slabN 5+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 5 (slabC 5) (slabN 5)≤(slabLR 5:ℚ)/10^24 ∧
    slabWeighted 5 (slabC 5) (slabN 5)≤(slabJR 5:ℚ)/10^40 := by
  have hc : slabC 5=3 := by decide
  have hn : slabN 5=824583392255 := by decide
  have hl : slabLR 5=31272 := by decide
  have hj : slabJR 5=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_5]
    have he : 824583392255+7-7=824583392255 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824583392255:ℕ)<1000),lgn_5]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_5]
    have he : 824583392255+7-7=824583392255 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824583392255:ℕ)<1000),lgn_5]
    decide +kernel
theorem lg_6 : ceilLog (824533069822+7)=40 := by
  unfold ceilLog
  have hn : 2*(824533069822+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824533069822+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824533069822+7)-1<2^(40+1))
  omega
theorem lgn_6 : ceilLog (824533069822+1)=40 := by
  unfold ceilLog
  have hn : 2*(824533069822+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824533069822+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824533069822+1)-1<2^(40+1))
  omega
theorem slab_cell6 : 1≤slabC 6 ∧ slabC 6≤5 ∧ 2≤slabN 6 ∧
    (slabN 6:ℚ)≤(slabC 6:ℚ)/slabW 6 ∧
    (slabC 6:ℚ)/slabW 6<(slabN 6:ℚ)+1 ∧
    slabW 6≤1/6 ∧ slabN 6+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 6 (slabC 6) (slabN 6)≤(slabLR 6:ℚ)/10^24 ∧
    slabWeighted 6 (slabC 6) (slabN 6)≤(slabJR 6:ℚ)/10^40 := by
  have hc : slabC 6=3 := by decide
  have hn : slabN 6=824533069822 := by decide
  have hl : slabLR 6=7820 := by decide
  have hj : slabJR 6=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_6]
    have he : 824533069822+7-7=824533069822 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824533069822:ℕ)<1000),lgn_6]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_6]
    have he : 824533069822+7-7=824533069822 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824533069822:ℕ)<1000),lgn_6]
    decide +kernel
theorem lg_7 : ceilLog (824432443380+7)=40 := by
  unfold ceilLog
  have hn : 2*(824432443380+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824432443380+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824432443380+7)-1<2^(40+1))
  omega
theorem lgn_7 : ceilLog (824432443380+1)=40 := by
  unfold ceilLog
  have hn : 2*(824432443380+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824432443380+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824432443380+1)-1<2^(40+1))
  omega
theorem slab_cell7 : 1≤slabC 7 ∧ slabC 7≤5 ∧ 2≤slabN 7 ∧
    (slabN 7:ℚ)≤(slabC 7:ℚ)/slabW 7 ∧
    (slabC 7:ℚ)/slabW 7<(slabN 7:ℚ)+1 ∧
    slabW 7≤1/6 ∧ slabN 7+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 7 (slabC 7) (slabN 7)≤(slabLR 7:ℚ)/10^24 ∧
    slabWeighted 7 (slabC 7) (slabN 7)≤(slabJR 7:ℚ)/10^40 := by
  have hc : slabC 7=3 := by decide
  have hn : slabN 7=824432443380 := by decide
  have hl : slabLR 7=1956 := by decide
  have hj : slabJR 7=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_7]
    have he : 824432443380+7-7=824432443380 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824432443380:ℕ)<1000),lgn_7]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_7]
    have he : 824432443380+7-7=824432443380 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824432443380:ℕ)<1000),lgn_7]
    decide +kernel
theorem lg_8 : ceilLog (824231264160+7)=40 := by
  unfold ceilLog
  have hn : 2*(824231264160+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824231264160+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824231264160+7)-1<2^(40+1))
  omega
theorem lgn_8 : ceilLog (824231264160+1)=40 := by
  unfold ceilLog
  have hn : 2*(824231264160+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(824231264160+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(824231264160+1)-1<2^(40+1))
  omega
theorem slab_cell8 : 1≤slabC 8 ∧ slabC 8≤5 ∧ 2≤slabN 8 ∧
    (slabN 8:ℚ)≤(slabC 8:ℚ)/slabW 8 ∧
    (slabC 8:ℚ)/slabW 8<(slabN 8:ℚ)+1 ∧
    slabW 8≤1/6 ∧ slabN 8+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 8 (slabC 8) (slabN 8)≤(slabLR 8:ℚ)/10^24 ∧
    slabWeighted 8 (slabC 8) (slabN 8)≤(slabJR 8:ℚ)/10^40 := by
  have hc : slabC 8=3 := by decide
  have hn : slabN 8=824231264160 := by decide
  have hl : slabLR 8=490 := by decide
  have hj : slabJR 8=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_8]
    have he : 824231264160+7-7=824231264160 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824231264160:ℕ)<1000),lgn_8]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_8]
    have he : 824231264160+7-7=824231264160 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(824231264160:ℕ)<1000),lgn_8]
    decide +kernel
theorem lg_9 : ceilLog (823829200128+7)=40 := by
  unfold ceilLog
  have hn : 2*(823829200128+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(823829200128+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(823829200128+7)-1<2^(40+1))
  omega
theorem lgn_9 : ceilLog (823829200128+1)=40 := by
  unfold ceilLog
  have hn : 2*(823829200128+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(823829200128+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(823829200128+1)-1<2^(40+1))
  omega
theorem slab_cell9 : 1≤slabC 9 ∧ slabC 9≤5 ∧ 2≤slabN 9 ∧
    (slabN 9:ℚ)≤(slabC 9:ℚ)/slabW 9 ∧
    (slabC 9:ℚ)/slabW 9<(slabN 9:ℚ)+1 ∧
    slabW 9≤1/6 ∧ slabN 9+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 9 (slabC 9) (slabN 9)≤(slabLR 9:ℚ)/10^24 ∧
    slabWeighted 9 (slabC 9) (slabN 9)≤(slabJR 9:ℚ)/10^40 := by
  have hc : slabC 9=3 := by decide
  have hn : slabN 9=823829200128 := by decide
  have hl : slabLR 9=123 := by decide
  have hj : slabJR 9=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_9]
    have he : 823829200128+7-7=823829200128 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(823829200128:ℕ)<1000),lgn_9]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_9]
    have he : 823829200128+7-7=823829200128 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(823829200128:ℕ)<1000),lgn_9]
    decide +kernel
theorem lg_10 : ceilLog (823026247691+7)=40 := by
  unfold ceilLog
  have hn : 2*(823026247691+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(823026247691+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(823026247691+7)-1<2^(40+1))
  omega
theorem lgn_10 : ceilLog (823026247691+1)=40 := by
  unfold ceilLog
  have hn : 2*(823026247691+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(823026247691+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(823026247691+1)-1<2^(40+1))
  omega
theorem slab_cell10 : 1≤slabC 10 ∧ slabC 10≤5 ∧ 2≤slabN 10 ∧
    (slabN 10:ℚ)≤(slabC 10:ℚ)/slabW 10 ∧
    (slabC 10:ℚ)/slabW 10<(slabN 10:ℚ)+1 ∧
    slabW 10≤1/6 ∧ slabN 10+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 10 (slabC 10) (slabN 10)≤(slabLR 10:ℚ)/10^24 ∧
    slabWeighted 10 (slabC 10) (slabN 10)≤(slabJR 10:ℚ)/10^40 := by
  have hc : slabC 10=3 := by decide
  have hn : slabN 10=823026247691 := by decide
  have hl : slabLR 10=31 := by decide
  have hj : slabJR 10=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_10]
    have he : 823026247691+7-7=823026247691 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(823026247691:ℕ)<1000),lgn_10]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_10]
    have he : 823026247691+7-7=823026247691 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(823026247691:ℕ)<1000),lgn_10]
    decide +kernel
theorem lg_11 : ceilLog (821425029311+7)=40 := by
  unfold ceilLog
  have hn : 2*(821425029311+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(821425029311+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(821425029311+7)-1<2^(40+1))
  omega
theorem lgn_11 : ceilLog (821425029311+1)=40 := by
  unfold ceilLog
  have hn : 2*(821425029311+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(821425029311+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(821425029311+1)-1<2^(40+1))
  omega
theorem slab_cell11 : 1≤slabC 11 ∧ slabC 11≤5 ∧ 2≤slabN 11 ∧
    (slabN 11:ℚ)≤(slabC 11:ℚ)/slabW 11 ∧
    (slabC 11:ℚ)/slabW 11<(slabN 11:ℚ)+1 ∧
    slabW 11≤1/6 ∧ slabN 11+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 11 (slabC 11) (slabN 11)≤(slabLR 11:ℚ)/10^24 ∧
    slabWeighted 11 (slabC 11) (slabN 11)≤(slabJR 11:ℚ)/10^40 := by
  have hc : slabC 11=3 := by decide
  have hn : slabN 11=821425029311 := by decide
  have hl : slabLR 11=8 := by decide
  have hj : slabJR 11=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_11]
    have he : 821425029311+7-7=821425029311 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(821425029311:ℕ)<1000),lgn_11]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_11]
    have he : 821425029311+7-7=821425029311 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(821425029311:ℕ)<1000),lgn_11]
    decide +kernel
theorem lg_12 : ceilLog (818241211368+7)=40 := by
  unfold ceilLog
  have hn : 2*(818241211368+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(818241211368+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(818241211368+7)-1<2^(40+1))
  omega
theorem lgn_12 : ceilLog (818241211368+1)=40 := by
  unfold ceilLog
  have hn : 2*(818241211368+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^40≤2*(818241211368+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(818241211368+1)-1<2^(40+1))
  omega
theorem slab_cell12 : 1≤slabC 12 ∧ slabC 12≤5 ∧ 2≤slabN 12 ∧
    (slabN 12:ℚ)≤(slabC 12:ℚ)/slabW 12 ∧
    (slabC 12:ℚ)/slabW 12<(slabN 12:ℚ)+1 ∧
    slabW 12≤1/6 ∧ slabN 12+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 12 (slabC 12) (slabN 12)≤(slabLR 12:ℚ)/10^24 ∧
    slabWeighted 12 (slabC 12) (slabN 12)≤(slabJR 12:ℚ)/10^40 := by
  have hc : slabC 12=3 := by decide
  have hn : slabN 12=818241211368 := by decide
  have hl : slabLR 12=2 := by decide
  have hj : slabJR 12=1 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_12]
    have he : 818241211368+7-7=818241211368 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(818241211368:ℕ)<1000),lgn_12]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_12]
    have he : 818241211368+7-7=818241211368 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(818241211368:ℕ)<1000),lgn_12]
    decide +kernel
end EHReflect.Resolution.K91
