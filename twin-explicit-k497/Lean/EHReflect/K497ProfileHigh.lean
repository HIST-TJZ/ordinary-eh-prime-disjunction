import EHReflect.K497ProfileTower
noncomputable section
namespace EHReflect.Resolution.K497
open Leibniz Radius Four Set Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.unnecessarySeqFocus false
def profileCap (n : ℕ) : ℕ := ([1, 4, 188, 83136, 26112000, 9954426880, 4906390241280, 3032150637281280, 2327717939988398080, 2220616774109280337920, 2623414364025890946416640, 3959700131268317284862525440, 7695521128045620787744006471680, 18171825698577696928253314754150400, 50283724878990977294951154815168675840, 159580508832989359616603577656213357199360, 572994382020863782381826564611952677780193280, 2490773869567155372240106282265061616834880471040, 12225366141403682645501689669296962435894170028605440, 66321766200055248820186227310848271596784243327075614720, 394430469594947144471628507536774603722690455184436321320960, 2559183614317794690120863881009232591206020945252795687150551040, 18628211888368704042438663661939093719854890593253674238188768460800, 152349184470626704578267395214483768637789598955874077837413713004462080, 1349597767218150161285290647892557740872914658655324317749441866753900544000, 12845396440223086059983328600912597332867485505593280998420761107474145670594560, 130942327522537464086084919755685770326283126433824943241779366068182364801780940800, 1426135566750053431778029360022136031496134782374080773320474581130852640519974320865280, 17471051463700076521447397571925753409128142749825004115444800055807811999314941194996285440, 229090434811544624984270179784268655571289203888770114523440010327778959352564108030583001579520, 3186857443305627433603249671098174321476849789064876321197400343434338186500738619810377603187998720, 46914935060322647262700138296635879257892221050187222210461343363040265536239842974296431040655681126400, 729750903513273928914070056831954648544908064322255675007406357130208107095385528907786399155909925944688640, 12250655127776502364058094007605999428278734354980852805408891154513020317726774284405548180231046887302202654720, 222372600020237029527799417511917787001917698796646068354043890652192393744609243094308683249242211551973593338347520, 4252841149075091185338964597184283464173164494027295892259018139070980472865673272055764630034104554678411657828536156160, 85373779181372271226148656361698834099416547795979653031145097485588712039134410052192501561601158045627883981016360445542400, 1796591469797531936309746682050272422012993844791823233463595483708668699886235127633292177492780875775670987979762800928132956160, 39587607091705722168028564047049303921029717973794417270358039488282721230827533254366237769254078857449726538443937267366823209205760, 949837118329550428041456829502272537948134410803154285987398439638716923185293175030731140012864687319127065569092026049104369898236149760] : List ℕ).getD n 0

theorem profileCap_mono {i j : ℕ} (hij : i≤j) (hj : j≤39) : profileCap i≤profileCap j := by
  interval_cases j <;> interval_cases i <;> decide +kernel
theorem capBound {n : ℕ} (hn : n+1≤39) (h : 1≤n) :
    (8:ℝ)^n*((3/2:ℝ)*qBound (n+1)+((n:ℝ)+1)*qBound n)≤(profileCap (n+1):ℝ) := by
  have hn' : n≤38 := by omega
  interval_cases n <;> norm_num [qBound,qNat,profileCap]
theorem high_broadD (ht : ∀ n≤39,∀ x,|D n Real.smoothTransition x|≤qBound n)
    {n : ℕ} (hn : n≤39) (x : ℝ) (hx : 0≤x) :
    |D n broad x|≤(profileCap n:ℝ) := by
  cases n with
  | zero => simpa [D,profileCap] using broadBound hx
  | succ n =>
    by_cases h : n=0
    · subst n
      have h := profileRange (by norm_num : (0:ℝ)<1/2) x
      have h' : |D 1 broad x|≤4 := by
        change |deriv (Four.profile (1/2)) x|≤4
        exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
      simpa [profileCap] using h'
    have hh := high_profile (by norm_num : (0:ℝ)<1/2) ht (show 1≤n by omega) hn x
    change |D (n+1) broad x|≤_ at hh
    norm_num at hh
    refine hh.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by norm_num : (2:ℝ)≤8) n) ?_).trans (capBound hn (by omega)))
    unfold qBound
    positivity

theorem high_narrowD (ht : ∀ n≤39,∀ x,|D n Real.smoothTransition x|≤qBound n)
    {n : ℕ} (hn : n+1≤39) (h : 1≤n) (x : ℝ) :
    |D (n+1) narrow x|≤(profileCap (n+1):ℝ) := by
  have hh := high_profile (by norm_num : (0:ℝ)<1/8) ht h hn x
  change |D (n+1) narrow x|≤_ at hh
  norm_num at hh
  exact hh.trans (capBound hn h)

theorem high_reflectD (ht : ∀ n≤39,∀ x,|D n Real.smoothTransition x|≤qBound n)
    {n : ℕ} (hn : n≤39) (x : ℝ) (hx : 0≤x) :
    |D n reflect x|≤(profileCap n:ℝ) := by
  cases n with
  | zero => simpa [D,profileCap] using reflectBound hx
  | succ n =>
    by_cases h : n=0
    · subst n
      rw [show D 1 reflect=deriv reflect by rfl,(reflectD x).deriv]
      obtain ⟨h1,h2⟩ := profileRange (by norm_num : (0:ℝ)<1/8) x
      obtain ⟨h3,h4⟩ := profileRange (by norm_num : (0:ℝ)<1/8) (1-x)
      change -7/2≤deriv narrow x at h1
      change deriv narrow x≤0 at h2
      change -7/2≤deriv narrow (1-x) at h3
      change deriv narrow (1-x)≤0 at h4
      norm_num [profileCap]
      exact abs_le.mpr ⟨by linarith only [h1,h4],by linarith only [h2,h3]⟩
    rw [reflectD_high (by omega)]
    have h1 := high_narrowD ht hn (by omega) x
    have h2 := high_narrowD ht hn (by omega) (1-x)
    rcases le_total x (1/2:ℝ) with hx'|hx'
    · rw [high_narrow_zero (by omega) (show 1/2≤1-x by linarith),mul_zero,add_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      have hnn := (abs_nonneg _).trans h1
      linarith only [h1,hnn]
    · rw [high_narrow_zero (by omega) hx',zero_add,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),abs_pow,abs_neg,abs_one,one_pow,one_mul]
      have hnn := (abs_nonneg _).trans h2
      linarith only [h2,hnn]

theorem cap_admissible {n : ℕ} (hn : n≤39) :
    (profileCap n:ℝ)*(bigCut/2)^n≤cap n := by
  interval_cases n <;> norm_num [profileCap,bigCut,smallCut,cap]
theorem broadHighJets_of (ht : ∀ n≤39,∀ x,|D n Real.smoothTransition x|≤qBound n) :
    HighJets broad := by
  constructor
  intro n hn
  refine ⟨profileCap n, smooth_from_tower broadTower (fun i hi x hx=>(high_broadD ht (hi.trans hn) x hx).trans ?_), cap_admissible hn⟩
  exact_mod_cast profileCap_mono hi hn
theorem reflectHighJets_of (ht : ∀ n≤39,∀ x,|D n Real.smoothTransition x|≤qBound n) :
    HighJets reflect := by
  constructor
  intro n hn
  refine ⟨profileCap n, smooth_from_tower reflectTower (fun i hi x hx=>(high_reflectD ht (hi.trans hn) x hx).trans ?_),cap_admissible hn⟩
  exact_mod_cast profileCap_mono hi hn
#print axioms broadHighJets_of
#print axioms reflectHighJets_of
end EHReflect.Resolution.K497
