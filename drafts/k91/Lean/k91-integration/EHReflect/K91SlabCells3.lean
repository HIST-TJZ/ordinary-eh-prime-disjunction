import EHReflect.K91SlabData
namespace EHReflect.Resolution.K91
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem lg_39 : ceilLog (786431+7)=20 := by
  unfold ceilLog
  have hn : 2*(786431+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^20≤2*(786431+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(786431+7)-1<2^(20+1))
  omega
theorem lgn_39 : ceilLog (786431+1)=20 := by
  unfold ceilLog
  have hn : 2*(786431+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^20≤2*(786431+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(786431+1)-1<2^(20+1))
  omega
theorem slab_cell39 : 1≤slabC 39 ∧ slabC 39≤5 ∧ 2≤slabN 39 ∧
    (slabN 39:ℚ)≤(slabC 39:ℚ)/slabW 39 ∧
    (slabC 39:ℚ)/slabW 39<(slabN 39:ℚ)+1 ∧
    slabW 39≤1/6 ∧ slabN 39+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 39 (slabC 39) (slabN 39)≤(slabLR 39:ℚ)/10^24 ∧
    slabWeighted 39 (slabC 39) (slabN 39)≤(slabJR 39:ℚ)/10^40 := by
  have hc : slabC 39=3 := by decide
  have hn : slabN 39=786431 := by decide
  have hl : slabLR 39=39 := by decide
  have hj : slabJR 39=2 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_39]
    have he : 786431+7-7=786431 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(786431:ℕ)<1000),lgn_39]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_39]
    have he : 786431+7-7=786431 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(786431:ℕ)<1000),lgn_39]
    decide +kernel
theorem lg_40 : ceilLog (393215+7)=19 := by
  unfold ceilLog
  have hn : 2*(393215+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^19≤2*(393215+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(393215+7)-1<2^(19+1))
  omega
theorem lgn_40 : ceilLog (393215+1)=19 := by
  unfold ceilLog
  have hn : 2*(393215+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^19≤2*(393215+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(393215+1)-1<2^(19+1))
  omega
theorem slab_cell40 : 1≤slabC 40 ∧ slabC 40≤5 ∧ 2≤slabN 40 ∧
    (slabN 40:ℚ)≤(slabC 40:ℚ)/slabW 40 ∧
    (slabC 40:ℚ)/slabW 40<(slabN 40:ℚ)+1 ∧
    slabW 40≤1/6 ∧ slabN 40+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 40 (slabC 40) (slabN 40)≤(slabLR 40:ℚ)/10^24 ∧
    slabWeighted 40 (slabC 40) (slabN 40)≤(slabJR 40:ℚ)/10^40 := by
  have hc : slabC 40=3 := by decide
  have hn : slabN 40=393215 := by decide
  have hl : slabLR 40=72 := by decide
  have hj : slabJR 40=5 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_40]
    have he : 393215+7-7=393215 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(393215:ℕ)<1000),lgn_40]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_40]
    have he : 393215+7-7=393215 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(393215:ℕ)<1000),lgn_40]
    decide +kernel
theorem lg_41 : ceilLog (196607+7)=18 := by
  unfold ceilLog
  have hn : 2*(196607+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^18≤2*(196607+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(196607+7)-1<2^(18+1))
  omega
theorem lgn_41 : ceilLog (196607+1)=18 := by
  unfold ceilLog
  have hn : 2*(196607+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^18≤2*(196607+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(196607+1)-1<2^(18+1))
  omega
theorem slab_cell41 : 1≤slabC 41 ∧ slabC 41≤5 ∧ 2≤slabN 41 ∧
    (slabN 41:ℚ)≤(slabC 41:ℚ)/slabW 41 ∧
    (slabC 41:ℚ)/slabW 41<(slabN 41:ℚ)+1 ∧
    slabW 41≤1/6 ∧ slabN 41+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 41 (slabC 41) (slabN 41)≤(slabLR 41:ℚ)/10^24 ∧
    slabWeighted 41 (slabC 41) (slabN 41)≤(slabJR 41:ℚ)/10^40 := by
  have hc : slabC 41=3 := by decide
  have hn : slabN 41=196607 := by decide
  have hl : slabLR 41=131 := by decide
  have hj : slabJR 41=19 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_41]
    have he : 196607+7-7=196607 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(196607:ℕ)<1000),lgn_41]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_41]
    have he : 196607+7-7=196607 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(196607:ℕ)<1000),lgn_41]
    decide +kernel
theorem lg_42 : ceilLog (98303+7)=17 := by
  unfold ceilLog
  have hn : 2*(98303+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^17≤2*(98303+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(98303+7)-1<2^(17+1))
  omega
theorem lgn_42 : ceilLog (98303+1)=17 := by
  unfold ceilLog
  have hn : 2*(98303+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^17≤2*(98303+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(98303+1)-1<2^(17+1))
  omega
theorem slab_cell42 : 1≤slabC 42 ∧ slabC 42≤5 ∧ 2≤slabN 42 ∧
    (slabN 42:ℚ)≤(slabC 42:ℚ)/slabW 42 ∧
    (slabC 42:ℚ)/slabW 42<(slabN 42:ℚ)+1 ∧
    slabW 42≤1/6 ∧ slabN 42+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 42 (slabC 42) (slabN 42)≤(slabLR 42:ℚ)/10^24 ∧
    slabWeighted 42 (slabC 42) (slabN 42)≤(slabJR 42:ℚ)/10^40 := by
  have hc : slabC 42=3 := by decide
  have hn : slabN 42=98303 := by decide
  have hl : slabLR 42=240 := by decide
  have hj : slabJR 42=67 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_42]
    have he : 98303+7-7=98303 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(98303:ℕ)<1000),lgn_42]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_42]
    have he : 98303+7-7=98303 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(98303:ℕ)<1000),lgn_42]
    decide +kernel
theorem lg_43 : ceilLog (49151+7)=16 := by
  unfold ceilLog
  have hn : 2*(49151+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^16≤2*(49151+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(49151+7)-1<2^(16+1))
  omega
theorem lgn_43 : ceilLog (49151+1)=16 := by
  unfold ceilLog
  have hn : 2*(49151+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^16≤2*(49151+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(49151+1)-1<2^(16+1))
  omega
theorem slab_cell43 : 1≤slabC 43 ∧ slabC 43≤5 ∧ 2≤slabN 43 ∧
    (slabN 43:ℚ)≤(slabC 43:ℚ)/slabW 43 ∧
    (slabC 43:ℚ)/slabW 43<(slabN 43:ℚ)+1 ∧
    slabW 43≤1/6 ∧ slabN 43+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 43 (slabC 43) (slabN 43)≤(slabLR 43:ℚ)/10^24 ∧
    slabWeighted 43 (slabC 43) (slabN 43)≤(slabJR 43:ℚ)/10^40 := by
  have hc : slabC 43=3 := by decide
  have hn : slabN 43=49151 := by decide
  have hl : slabLR 43=438 := by decide
  have hj : slabJR 43=244 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_43]
    have he : 49151+7-7=49151 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(49151:ℕ)<1000),lgn_43]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_43]
    have he : 49151+7-7=49151 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(49151:ℕ)<1000),lgn_43]
    decide +kernel
theorem lg_44 : ceilLog (24575+7)=15 := by
  unfold ceilLog
  have hn : 2*(24575+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^15≤2*(24575+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(24575+7)-1<2^(15+1))
  omega
theorem lgn_44 : ceilLog (24575+1)=15 := by
  unfold ceilLog
  have hn : 2*(24575+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^15≤2*(24575+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(24575+1)-1<2^(15+1))
  omega
theorem slab_cell44 : 1≤slabC 44 ∧ slabC 44≤5 ∧ 2≤slabN 44 ∧
    (slabN 44:ℚ)≤(slabC 44:ℚ)/slabW 44 ∧
    (slabC 44:ℚ)/slabW 44<(slabN 44:ℚ)+1 ∧
    slabW 44≤1/6 ∧ slabN 44+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 44 (slabC 44) (slabN 44)≤(slabLR 44:ℚ)/10^24 ∧
    slabWeighted 44 (slabC 44) (slabN 44)≤(slabJR 44:ℚ)/10^40 := by
  have hc : slabC 44=3 := by decide
  have hn : slabN 44=24575 := by decide
  have hl : slabLR 44=796 := by decide
  have hj : slabJR 44=884 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_44]
    have he : 24575+7-7=24575 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(24575:ℕ)<1000),lgn_44]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_44]
    have he : 24575+7-7=24575 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(24575:ℕ)<1000),lgn_44]
    decide +kernel
theorem lg_45 : ceilLog (12287+7)=14 := by
  unfold ceilLog
  have hn : 2*(12287+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^14≤2*(12287+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(12287+7)-1<2^(14+1))
  omega
theorem lgn_45 : ceilLog (12287+1)=14 := by
  unfold ceilLog
  have hn : 2*(12287+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^14≤2*(12287+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(12287+1)-1<2^(14+1))
  omega
theorem slab_cell45 : 1≤slabC 45 ∧ slabC 45≤5 ∧ 2≤slabN 45 ∧
    (slabN 45:ℚ)≤(slabC 45:ℚ)/slabW 45 ∧
    (slabC 45:ℚ)/slabW 45<(slabN 45:ℚ)+1 ∧
    slabW 45≤1/6 ∧ slabN 45+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 45 (slabC 45) (slabN 45)≤(slabLR 45:ℚ)/10^24 ∧
    slabWeighted 45 (slabC 45) (slabN 45)≤(slabJR 45:ℚ)/10^40 := by
  have hc : slabC 45=3 := by decide
  have hn : slabN 45=12287 := by decide
  have hl : slabLR 45=1440 := by decide
  have hj : slabJR 45=3196 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_45]
    have he : 12287+7-7=12287 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(12287:ℕ)<1000),lgn_45]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_45]
    have he : 12287+7-7=12287 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(12287:ℕ)<1000),lgn_45]
    decide +kernel
theorem lg_46 : ceilLog (6143+7)=13 := by
  unfold ceilLog
  have hn : 2*(6143+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^13≤2*(6143+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(6143+7)-1<2^(13+1))
  omega
theorem lgn_46 : ceilLog (6143+1)=13 := by
  unfold ceilLog
  have hn : 2*(6143+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^13≤2*(6143+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(6143+1)-1<2^(13+1))
  omega
theorem slab_cell46 : 1≤slabC 46 ∧ slabC 46≤5 ∧ 2≤slabN 46 ∧
    (slabN 46:ℚ)≤(slabC 46:ℚ)/slabW 46 ∧
    (slabC 46:ℚ)/slabW 46<(slabN 46:ℚ)+1 ∧
    slabW 46≤1/6 ∧ slabN 46+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 46 (slabC 46) (slabN 46)≤(slabLR 46:ℚ)/10^24 ∧
    slabWeighted 46 (slabC 46) (slabN 46)≤(slabJR 46:ℚ)/10^40 := by
  have hc : slabC 46=3 := by decide
  have hn : slabN 46=6143 := by decide
  have hl : slabLR 46=2589 := by decide
  have hj : slabJR 46=11496 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_46]
    have he : 6143+7-7=6143 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(6143:ℕ)<1000),lgn_46]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_46]
    have he : 6143+7-7=6143 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(6143:ℕ)<1000),lgn_46]
    decide +kernel
theorem lg_47 : ceilLog (3071+7)=12 := by
  unfold ceilLog
  have hn : 2*(3071+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^12≤2*(3071+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(3071+7)-1<2^(12+1))
  omega
theorem lgn_47 : ceilLog (3071+1)=12 := by
  unfold ceilLog
  have hn : 2*(3071+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^12≤2*(3071+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(3071+1)-1<2^(12+1))
  omega
theorem slab_cell47 : 1≤slabC 47 ∧ slabC 47≤5 ∧ 2≤slabN 47 ∧
    (slabN 47:ℚ)≤(slabC 47:ℚ)/slabW 47 ∧
    (slabC 47:ℚ)/slabW 47<(slabN 47:ℚ)+1 ∧
    slabW 47≤1/6 ∧ slabN 47+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 47 (slabC 47) (slabN 47)≤(slabLR 47:ℚ)/10^24 ∧
    slabWeighted 47 (slabC 47) (slabN 47)≤(slabJR 47:ℚ)/10^40 := by
  have hc : slabC 47=3 := by decide
  have hn : slabN 47=3071 := by decide
  have hl : slabLR 47=4628 := by decide
  have hj : slabJR 47=41102 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_47]
    have he : 3071+7-7=3071 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(3071:ℕ)<1000),lgn_47]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_47]
    have he : 3071+7-7=3071 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(3071:ℕ)<1000),lgn_47]
    decide +kernel
theorem lg_48 : ceilLog (1535+7)=11 := by
  unfold ceilLog
  have hn : 2*(1535+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^11≤2*(1535+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(1535+7)-1<2^(11+1))
  omega
theorem lgn_48 : ceilLog (1535+1)=11 := by
  unfold ceilLog
  have hn : 2*(1535+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^11≤2*(1535+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(1535+1)-1<2^(11+1))
  omega
theorem slab_cell48 : 1≤slabC 48 ∧ slabC 48≤5 ∧ 2≤slabN 48 ∧
    (slabN 48:ℚ)≤(slabC 48:ℚ)/slabW 48 ∧
    (slabC 48:ℚ)/slabW 48<(slabN 48:ℚ)+1 ∧
    slabW 48≤1/6 ∧ slabN 48+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 48 (slabC 48) (slabN 48)≤(slabLR 48:ℚ)/10^24 ∧
    slabWeighted 48 (slabC 48) (slabN 48)≤(slabJR 48:ℚ)/10^40 := by
  have hc : slabC 48=3 := by decide
  have hn : slabN 48=1535 := by decide
  have hl : slabLR 48=8219 := by decide
  have hj : slabJR 48=145994 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_48]
    have he : 1535+7-7=1535 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(1535:ℕ)<1000),lgn_48]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_48]
    have he : 1535+7-7=1535 := by decide
    rw [he]
    dsimp only
    rw [if_neg (by decide : ¬(1535:ℕ)<1000),lgn_48]
    decide +kernel
theorem lg_49 : ceilLog (767+7)=10 := by
  unfold ceilLog
  have hn : 2*(767+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^10≤2*(767+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(767+7)-1<2^(10+1))
  omega
theorem lgn_49 : ceilLog (767+1)=10 := by
  unfold ceilLog
  have hn : 2*(767+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^10≤2*(767+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(767+1)-1<2^(10+1))
  omega
theorem slab_cell49 : 1≤slabC 49 ∧ slabC 49≤5 ∧ 2≤slabN 49 ∧
    (slabN 49:ℚ)≤(slabC 49:ℚ)/slabW 49 ∧
    (slabC 49:ℚ)/slabW 49<(slabN 49:ℚ)+1 ∧
    slabW 49≤1/6 ∧ slabN 49+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 49 (slabC 49) (slabN 49)≤(slabLR 49:ℚ)/10^24 ∧
    slabWeighted 49 (slabC 49) (slabN 49)≤(slabJR 49:ℚ)/10^40 := by
  have hc : slabC 49=3 := by decide
  have hn : slabN 49=767 := by decide
  have hl : slabLR 49=13521 := by decide
  have hj : slabJR 49=480336 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_49]
    have he : 767+7-7=767 := by decide
    rw [he]
    dsimp only
    rw [if_pos (by decide : (767:ℕ)<1000)]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_49]
    have he : 767+7-7=767 := by decide
    rw [he]
    dsimp only
    rw [if_pos (by decide : (767:ℕ)<1000)]
    decide +kernel
theorem lg_50 : ceilLog (383+7)=9 := by
  unfold ceilLog
  have hn : 2*(383+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^9≤2*(383+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(383+7)-1<2^(9+1))
  omega
theorem lgn_50 : ceilLog (383+1)=9 := by
  unfold ceilLog
  have hn : 2*(383+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^9≤2*(383+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(383+1)-1<2^(9+1))
  omega
theorem slab_cell50 : 1≤slabC 50 ∧ slabC 50≤5 ∧ 2≤slabN 50 ∧
    (slabN 50:ℚ)≤(slabC 50:ℚ)/slabW 50 ∧
    (slabC 50:ℚ)/slabW 50<(slabN 50:ℚ)+1 ∧
    slabW 50≤1/6 ∧ slabN 50+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 50 (slabC 50) (slabN 50)≤(slabLR 50:ℚ)/10^24 ∧
    slabWeighted 50 (slabC 50) (slabN 50)≤(slabJR 50:ℚ)/10^40 := by
  have hc : slabC 50=3 := by decide
  have hn : slabN 50=383 := by decide
  have hl : slabLR 50=23592 := by decide
  have hj : slabJR 50=1676272 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_50]
    have he : 383+7-7=383 := by decide
    rw [he]
    dsimp only
    rw [if_pos (by decide : (383:ℕ)<1000)]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_50]
    have he : 383+7-7=383 := by decide
    rw [he]
    dsimp only
    rw [if_pos (by decide : (383:ℕ)<1000)]
    decide +kernel
theorem lg_51 : ceilLog (191+7)=8 := by
  unfold ceilLog
  have hn : 2*(191+7)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^8≤2*(191+7)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(191+7)-1<2^(8+1))
  omega
theorem lgn_51 : ceilLog (191+1)=8 := by
  unfold ceilLog
  have hn : 2*(191+1)-1 ≠ 0 := by decide
  have h1 := (Nat.le_log2 hn).2 (by decide : 2^8≤2*(191+1)-1)
  have h2 := (Nat.log2_lt hn).2 (by decide : 2*(191+1)-1<2^(8+1))
  omega
theorem slab_cell51 : 1≤slabC 51 ∧ slabC 51≤5 ∧ 2≤slabN 51 ∧
    (slabN 51:ℚ)≤(slabC 51:ℚ)/slabW 51 ∧
    (slabC 51:ℚ)/slabW 51<(slabN 51:ℚ)+1 ∧
    slabW 51≤1/6 ∧ slabN 51+7≤(5/(2*d)+7).floor.toNat ∧
    slabLow 51 (slabC 51) (slabN 51)≤(slabLR 51:ℚ)/10^24 ∧
    slabWeighted 51 (slabC 51) (slabN 51)≤(slabJR 51:ℚ)/10^40 := by
  have hc : slabC 51=3 := by decide
  have hn : slabN 51=191 := by decide
  have hl : slabLR 51=40852 := by decide
  have hj : slabJR 51=5805345 := by decide
  rw [hc,hn,hl,hj]
  refine ⟨by decide,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_⟩
  · unfold slabLow slabCoeff cap3
    rw [lg_51]
    have he : 191+7-7=191 := by decide
    rw [he]
    dsimp only
    rw [if_pos (by decide : (191:ℕ)<1000)]
    decide +kernel
  · unfold slabWeighted slabCoeff cap3
    rw [lg_51]
    have he : 191+7-7=191 := by decide
    rw [he]
    dsimp only
    rw [if_pos (by decide : (191:ℕ)<1000)]
    decide +kernel
end EHReflect.Resolution.K91
