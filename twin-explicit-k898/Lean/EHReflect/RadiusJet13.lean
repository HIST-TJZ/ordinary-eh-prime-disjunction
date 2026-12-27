import EHReflect.RadiusJet11
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
namespace EHReflect.Resolution.Radius
open Finset Set Moments Grid Four Mirror Leibniz
theorem atomMemo0_12 : atomPrice 0 12 = 479001600 := by norm_num [atomPrice,Nat.factorial]
theorem atomMemo0_13 : atomPrice 0 13 = 6227020800 := by norm_num [atomPrice,Nat.factorial]
theorem atomMemo0_14 : atomPrice 0 14 = 87178291200 := by norm_num [atomPrice,Nat.factorial]
theorem atomMemo0_15 : atomPrice 0 15 = 1307674368000 := by norm_num [atomPrice,Nat.factorial]
theorem atomMemo0_16 : atomPrice 0 16 = 20922789888000 := by norm_num [atomPrice,Nat.factorial]
theorem atomMemo0_17 : atomPrice 0 17 = 355687428096000 := by norm_num [atomPrice,Nat.factorial]
theorem atomMemo0_18 : atomPrice 0 18 = 6402373705728000 := by norm_num [atomPrice,Nat.factorial]
theorem atomMemo0_19 : atomPrice 0 19 = 121645100408832000 := by norm_num [atomPrice,Nat.factorial]
theorem atomMemo0_20 : atomPrice 0 20 = 2432902008176640000 := by norm_num [atomPrice,Nat.factorial]
theorem atomMemo0_21 : atomPrice 0 21 = 51090942171709440000 := by norm_num [atomPrice,Nat.factorial]
theorem atomMemo0_22 : atomPrice 0 22 = 1124000727777607680000 := by norm_num [atomPrice,Nat.factorial]
theorem atomMemo0_23 : atomPrice 0 23 = 25852016738884976640000 := by norm_num [atomPrice,Nat.factorial]
theorem atomMemo0_24 : atomPrice 0 24 = 620448401733239439360000 := by norm_num [atomPrice,Nat.factorial]
theorem atomMemo0_25 : atomPrice 0 25 = 15511210043330985984000000 := by norm_num [atomPrice,Nat.factorial]
theorem atomMemo0_26 : atomPrice 0 26 = 403291461126605635584000000 := by norm_num [atomPrice,Nat.factorial]
theorem atomMemo1_11 : atomPrice 1 11 = 11535955200 := by rw [atomPrice,atomMemo0_13,atomMemo0_12];norm_num [Nat.factorial]
theorem atomMemo1_12 : atomPrice 1 12 = 162381542400 := by rw [atomPrice,atomMemo0_14,atomMemo0_13];norm_num [Nat.factorial]
theorem atomMemo1_13 : atomPrice 1 13 = 2447219174400 := by rw [atomPrice,atomMemo0_15,atomMemo0_14];norm_num [Nat.factorial]
theorem atomMemo1_14 : atomPrice 1 14 = 39317409331200 := by rw [atomPrice,atomMemo0_16,atomMemo0_15];norm_num [Nat.factorial]
theorem atomMemo1_15 : atomPrice 1 15 = 670836950784000 := by rw [atomPrice,atomMemo0_17,atomMemo0_16];norm_num [Nat.factorial]
theorem atomMemo1_16 : atomPrice 1 16 = 12114295345152000 := by rw [atomPrice,atomMemo0_18,atomMemo0_17];norm_num [Nat.factorial]
theorem atomMemo1_17 : atomPrice 1 17 = 230841140834304000 := by rw [atomPrice,atomMemo0_19,atomMemo0_18];norm_num [Nat.factorial]
theorem atomMemo1_18 : atomPrice 1 18 = 4628916189241344000 := by rw [atomPrice,atomMemo0_20,atomMemo0_19];norm_num [Nat.factorial]
theorem atomMemo1_19 : atomPrice 1 19 = 97437725427474432000 := by rw [atomPrice,atomMemo0_21,atomMemo0_20];norm_num [Nat.factorial]
theorem atomMemo1_20 : atomPrice 1 20 = 2148252473219973120000 := by rw [atomPrice,atomMemo0_22,atomMemo0_21];norm_num [Nat.factorial]
theorem atomMemo1_21 : atomPrice 1 21 = 49507122964386447360000 := by rw [atomPrice,atomMemo0_23,atomMemo0_22];norm_num [Nat.factorial]
theorem atomMemo1_22 : atomPrice 1 22 = 1190316770716486533120000 := by rw [atomPrice,atomMemo0_24,atomMemo0_23];norm_num [Nat.factorial]
theorem atomMemo1_23 : atomPrice 1 23 = 29807375299934378065920000 := by rw [atomPrice,atomMemo0_25,atomMemo0_24];norm_num [Nat.factorial]
theorem atomMemo1_24 : atomPrice 1 24 = 776180950568282538639360000 := by rw [atomPrice,atomMemo0_26,atomMemo0_25];norm_num [Nat.factorial]
theorem atomMemo2_10 : atomPrice 2 10 = 277744723200 := by rw [atomPrice,atomMemo1_12,atomMemo1_11];norm_num [Nat.factorial]
theorem atomMemo2_11 : atomPrice 2 11 = 4233456057600 := by rw [atomPrice,atomMemo1_13,atomMemo1_12];norm_num [Nat.factorial]
theorem atomMemo2_12 : atomPrice 2 12 = 68684518425600 := by rw [atomPrice,atomMemo1_14,atomMemo1_13];norm_num [Nat.factorial]
theorem atomMemo2_13 : atomPrice 2 13 = 1181969499110400 := by rw [atomPrice,atomMemo1_15,atomMemo1_14];norm_num [Nat.factorial]
theorem atomMemo2_14 : atomPrice 2 14 = 21506099834419200 := by rw [atomPrice,atomMemo1_16,atomMemo1_15];norm_num [Nat.factorial]
theorem atomMemo2_15 : atomPrice 2 15 = 412556878685952000 := by rw [atomPrice,atomMemo1_17,atomMemo1_16];norm_num [Nat.factorial]
theorem atomMemo2_16 : atomPrice 2 16 = 8322395365380096000 := by rw [atomPrice,atomMemo1_18,atomMemo1_17];norm_num [Nat.factorial]
theorem atomMemo2_17 : atomPrice 2 17 = 176129656332005376000 := by rw [atomPrice,atomMemo1_19,atomMemo1_18];norm_num [Nat.factorial]
theorem atomMemo2_18 : atomPrice 2 18 = 3902137933288218624000 := by rw [atomPrice,atomMemo1_20,atomMemo1_19];norm_num [Nat.factorial]
theorem atomMemo2_19 : atomPrice 2 19 = 90324041600666345472000 := by rw [atomPrice,atomMemo1_21,atomMemo1_20];norm_num [Nat.factorial]
theorem atomMemo2_20 : atomPrice 2 20 = 2180461662906223656960000 := by rw [atomPrice,atomMemo1_22,atomMemo1_21];norm_num [Nat.factorial]
theorem atomMemo2_21 : atomPrice 2 21 = 54804078575922766970880000 := by rw [atomPrice,atomMemo1_23,atomMemo1_22];norm_num [Nat.factorial]
theorem atomMemo2_22 : atomPrice 2 22 = 1431944331167566633697280000 := by rw [atomPrice,atomMemo1_24,atomMemo1_23];norm_num [Nat.factorial]
theorem atomMemo3_9 : atomPrice 3 9 = 6733158929280 := by rw [atomPrice,atomMemo2_11,atomMemo2_10];norm_num [Nat.factorial]
theorem atomMemo3_10 : atomPrice 3 10 = 111019082630400 := by rw [atomPrice,atomMemo2_12,atomMemo2_11];norm_num [Nat.factorial]
theorem atomMemo3_11 : atomPrice 3 11 = 1937499241708800 := by rw [atomPrice,atomMemo2_13,atomMemo2_12];norm_num [Nat.factorial]
theorem atomMemo3_12 : atomPrice 3 12 = 35689734302745600 := by rw [atomPrice,atomMemo2_14,atomMemo2_13];norm_num [Nat.factorial]
theorem atomMemo3_13 : atomPrice 3 13 = 692136182760422400 := by rw [atomPrice,atomMemo2_15,atomMemo2_14];norm_num [Nat.factorial]
theorem atomMemo3_14 : atomPrice 3 14 = 14098191754161715200 := by rw [atomPrice,atomMemo2_16,atomMemo2_15];norm_num [Nat.factorial]
theorem atomMemo3_15 : atomPrice 3 15 = 300965588120381184000 := by rw [atomPrice,atomMemo2_17,atomMemo2_16];norm_num [Nat.factorial]
theorem atomMemo3_16 : atomPrice 3 16 = 6720212455523094528000 := by rw [atomPrice,atomMemo2_18,atomMemo2_17];norm_num [Nat.factorial]
theorem atomMemo3_17 : atomPrice 3 17 = 156660386822253490176000 := by rw [atomPrice,atomMemo2_19,atomMemo2_18];norm_num [Nat.factorial]
theorem atomMemo3_18 : atomPrice 3 18 = 3806294418120591581184000 := by rw [atomPrice,atomMemo2_20,atomMemo2_19];norm_num [Nat.factorial]
theorem atomMemo3_19 : atomPrice 3 19 = 96232850292786116861952000 := by rw [atomPrice,atomMemo2_21,atomMemo2_20];norm_num [Nat.factorial]
theorem atomMemo3_20 : atomPrice 3 20 = 2528025905118923981291520000 := by rw [atomPrice,atomMemo2_22,atomMemo2_21];norm_num [Nat.factorial]
theorem atomMemo4_8 : atomPrice 4 8 = 164884354104960 := by rw [atomPrice,atomMemo3_10,atomMemo3_9];norm_num [Nat.factorial]
theorem atomMemo4_9 : atomPrice 4 9 = 2936670985745280 := by rw [atomPrice,atomMemo3_11,atomMemo3_10];norm_num [Nat.factorial]
theorem atomMemo4_10 : atomPrice 4 10 = 55064726723462400 := by rw [atomPrice,atomMemo3_12,atomMemo3_11];norm_num [Nat.factorial]
theorem atomMemo4_11 : atomPrice 4 11 = 1084723260130540800 := by rw [atomPrice,atomMemo3_13,atomMemo3_12];norm_num [Nat.factorial]
theorem atomMemo4_12 : atomPrice 4 12 = 22403825947765785600 := by rw [atomPrice,atomMemo3_14,atomMemo3_13];norm_num [Nat.factorial]
theorem atomMemo4_13 : atomPrice 4 13 = 484242080930710502400 := by rw [atomPrice,atomMemo3_15,atomMemo3_14];norm_num [Nat.factorial]
theorem atomMemo4_14 : atomPrice 4 14 = 10933730689295609395200 := by rw [atomPrice,atomMemo3_16,atomMemo3_15];norm_num [Nat.factorial]
theorem atomMemo4_15 : atomPrice 4 15 = 257463573656407582464000 := by rw [atomPrice,atomMemo3_17,atomMemo3_16];norm_num [Nat.factorial]
theorem atomMemo4_16 : atomPrice 4 16 = 6312860607297570213888000 := by rw [atomPrice,atomMemo3_18,atomMemo3_17];norm_num [Nat.factorial]
theorem atomMemo4_17 : atomPrice 4 17 = 160939855401191861170176000 := by rw [atomPrice,atomMemo3_19,atomMemo3_18];norm_num [Nat.factorial]
theorem atomMemo4_18 : atomPrice 4 18 = 4260217210395476458512384000 := by rw [atomPrice,atomMemo3_20,atomMemo3_19];norm_num [Nat.factorial]
theorem atomMemo5_7 : atomPrice 5 7 = 4090861464485040 := by rw [atomPrice,atomMemo4_9,atomMemo4_8];norm_num [Nat.factorial]
theorem atomMemo5_8 : atomPrice 5 8 = 78558094609464960 := by rw [atomPrice,atomMemo4_10,atomMemo4_9];norm_num [Nat.factorial]
theorem atomMemo5_9 : atomPrice 5 9 = 1580305800642065280 := by rw [atomPrice,atomMemo4_11,atomMemo4_10];norm_num [Nat.factorial]
theorem atomMemo5_10 : atomPrice 5 10 = 33251058549074822400 := by rw [atomPrice,atomMemo4_12,atomMemo4_11];norm_num [Nat.factorial]
theorem atomMemo5_11 : atomPrice 5 11 = 730684166356174060800 := by rw [atomPrice,atomMemo4_13,atomMemo4_12];norm_num [Nat.factorial]
theorem atomMemo5_12 : atomPrice 5 12 = 16744635660464614425600 := by rw [atomPrice,atomMemo4_14,atomMemo4_13];norm_num [Nat.factorial]
theorem atomMemo5_13 : atomPrice 5 13 = 399602072617256731622400 := by rw [atomPrice,atomMemo4_15,atomMemo4_14];norm_num [Nat.factorial]
theorem atomMemo5_14 : atomPrice 5 14 = 9917350638487363546675200 := by rw [atomPrice,atomMemo4_16,atomMemo4_15];norm_num [Nat.factorial]
theorem atomMemo5_15 : atomPrice 5 15 = 255632764510656722052864000 := by rw [atomPrice,atomMemo4_17,atomMemo4_16];norm_num [Nat.factorial]
theorem atomMemo5_16 : atomPrice 5 16 = 6835254896814567160025088000 := by rw [atomPrice,atomMemo4_18,atomMemo4_17];norm_num [Nat.factorial]
theorem atomMemo6_6 : atomPrice 6 6 = 103103263396375920 := by rw [atomPrice,atomMemo5_8,atomMemo5_7];norm_num [Nat.factorial]
theorem atomMemo6_7 : atomPrice 6 7 = 2130212462908325040 := by rw [atomPrice,atomMemo5_9,atomMemo5_8];norm_num [Nat.factorial]
theorem atomMemo6_8 : atomPrice 6 8 = 45893504954211384960 := by rw [atomPrice,atomMemo5_10,atomMemo5_9];norm_num [Nat.factorial]
theorem atomMemo6_9 : atomPrice 6 9 = 1029943693297847825280 := by rw [atomPrice,atomMemo5_11,atomMemo5_10];norm_num [Nat.factorial]
theorem atomMemo6_10 : atomPrice 6 10 = 24051477324026358662400 := by rw [atomPrice,atomMemo5_12,atomMemo5_11];norm_num [Nat.factorial]
theorem atomMemo6_11 : atomPrice 6 11 = 583793064882367530220800 := by rw [atomPrice,atomMemo5_13,atomMemo5_12];norm_num [Nat.factorial]
theorem atomMemo6_12 : atomPrice 6 12 = 14712575509894444805145600 := by rw [atomPrice,atomMemo5_14,atomMemo5_13];norm_num [Nat.factorial]
theorem atomMemo6_13 : atomPrice 6 13 = 384558322810992454386662400 := by rw [atomPrice,atomMemo5_15,atomMemo5_14];norm_num [Nat.factorial]
theorem atomMemo6_14 : atomPrice 6 14 = 10414113599963761355943475200 := by rw [atomPrice,atomMemo5_16,atomMemo5_15];norm_num [Nat.factorial]
theorem atomMemo7_5 : atomPrice 7 5 = 2645728779890204760 := by rw [atomPrice,atomMemo6_7,atomMemo6_6];norm_num [Nat.factorial]
theorem atomMemo7_6 : atomPrice 7 6 = 58674779731661335920 := by rw [atomPrice,atomMemo6_8,atomMemo6_7];norm_num [Nat.factorial]
theorem atomMemo7_7 : atomPrice 7 7 = 1351198227977327525040 := by rw [atomPrice,atomMemo6_9,atomMemo6_8];norm_num [Nat.factorial]
theorem atomMemo7_8 : atomPrice 7 8 = 32291026870409141304960 := by rw [atomPrice,atomMemo6_10,atomMemo6_9];norm_num [Nat.factorial]
theorem atomMemo7_9 : atomPrice 7 9 = 800256360798604758545280 := by rw [atomPrice,atomMemo6_11,atomMemo6_10];norm_num [Nat.factorial]
theorem atomMemo7_10 : atomPrice 7 10 = 20550506158718120110982400 := by rw [atomPrice,atomMemo6_12,atomMemo6_11];norm_num [Nat.factorial]
theorem atomMemo7_11 : atomPrice 7 11 = 546396653419831347283180800 := by rw [atomPrice,atomMemo6_13,atomMemo6_12];norm_num [Nat.factorial]
theorem atomMemo7_12 : atomPrice 7 12 = 15028813473695670809062425600 := by rw [atomPrice,atomMemo6_14,atomMemo6_13];norm_num [Nat.factorial]
theorem atomMemo8_4 : atomPrice 8 4 = 69257694851222154984 := by rw [atomPrice,atomMemo7_6,atomMemo7_5];norm_num [Nat.factorial]
theorem atomMemo8_5 : atomPrice 8 5 = 1644572126635634204760 := by rw [atomPrice,atomMemo7_7,atomMemo7_6];norm_num [Nat.factorial]
theorem atomMemo8_6 : atomPrice 8 6 = 40398216238273106455920 := by rw [atomPrice,atomMemo7_8,atomMemo7_7];norm_num [Nat.factorial]
theorem atomMemo8_7 : atomPrice 8 7 = 1026293548891468747685040 := by rw [atomPrice,atomMemo7_9,atomMemo7_8];norm_num [Nat.factorial]
theorem atomMemo8_8 : atomPrice 8 8 = 26952557045106958179384960 := by rw [atomPrice,atomMemo7_10,atomMemo7_9];norm_num [Nat.factorial]
theorem atomMemo8_9 : atomPrice 8 9 = 731351208848294428282385280 := by rw [atomPrice,atomMemo7_11,atomMemo7_10];norm_num [Nat.factorial]
theorem atomMemo8_10 : atomPrice 8 10 = 20492780007893984281897862400 := by rw [atomPrice,atomMemo7_12,atomMemo7_11];norm_num [Nat.factorial]
theorem atomMemo9_3 : atomPrice 9 3 = 1852345211189300669718 := by rw [atomPrice,atomMemo8_5,atomMemo8_4];norm_num [Nat.factorial]
theorem atomMemo9_4 : atomPrice 9 4 = 46976504744815643274984 := by rw [atomPrice,atomMemo8_6,atomMemo8_5];norm_num [Nat.factorial]
theorem atomMemo9_5 : atomPrice 9 5 = 1228284630082834279964760 := by rw [atomPrice,atomMemo8_7,atomMemo8_6];norm_num [Nat.factorial]
theorem atomMemo9_6 : atomPrice 9 6 = 33110318338455770665495920 := by rw [atomPrice,atomMemo8_8,atomMemo8_7];norm_num [Nat.factorial]
theorem atomMemo9_7 : atomPrice 9 7 = 920019108164043135538085040 := by rw [atomPrice,atomMemo8_9,atomMemo8_8];norm_num [Nat.factorial]
theorem atomMemo9_8 : atomPrice 9 8 = 26343589678680339708156984960 := by rw [atomPrice,atomMemo8_10,atomMemo8_9];norm_num [Nat.factorial]
theorem atomMemo10_2 : atomPrice 10 2 = 50681195167194244614422 := by rw [atomPrice,atomMemo9_4,atomMemo9_3];norm_num [Nat.factorial]
theorem atomMemo10_3 : atomPrice 10 3 = 1369214144317281209789718 := by rw [atomPrice,atomMemo9_5,atomMemo9_4];norm_num [Nat.factorial]
theorem atomMemo10_4 : atomPrice 10 4 = 38023456858787107785354984 := by rw [atomPrice,atomMemo9_6,atomMemo9_5];norm_num [Nat.factorial]
theorem atomMemo10_5 : atomPrice 10 5 = 1085570699856321988865564760 := by rw [atomPrice,atomMemo9_7,atomMemo9_6];norm_num [Nat.factorial]
theorem atomMemo10_6 : atomPrice 10 6 = 31863704327664598521385495920 := by rw [atomPrice,atomMemo9_8,atomMemo9_7];norm_num [Nat.factorial]
theorem atomMemo11_1 : atomPrice 11 1 = 1419895339484475454404141 := by rw [atomPrice,atomMemo10_3,atomMemo10_2];norm_num [Nat.factorial]
theorem atomMemo11_2 : atomPrice 11 2 = 40761885147421670204934422 := by rw [atomPrice,atomMemo10_4,atomMemo10_3];norm_num [Nat.factorial]
theorem atomMemo11_3 : atomPrice 11 3 = 1199641070432683312221629718 := by rw [atomPrice,atomMemo10_5,atomMemo10_4];norm_num [Nat.factorial]
theorem atomMemo11_4 : atomPrice 11 4 = 36205987127089886476847754984 := by rw [atomPrice,atomMemo10_6,atomMemo10_5];norm_num [Nat.factorial]
theorem atomMemo12_0 : atomPrice 12 0 = 40761885147421670204934423 := by rw [atomPrice,atomMemo11_2,atomMemo11_1];norm_num [Nat.factorial]
theorem atomMemo12_1 : atomPrice 12 1 = 1240402955580104982426564141 := by rw [atomPrice,atomMemo11_3,atomMemo11_2];norm_num [Nat.factorial]
theorem atomMemo12_2 : atomPrice 12 2 = 38605269267955253101291014422 := by rw [atomPrice,atomMemo11_4,atomMemo11_3];norm_num [Nat.factorial]
theorem atomMemo13_0 : atomPrice 13 0 = 38605269267955253101291014423 := by rw [atomPrice,atomMemo12_2,atomMemo12_1];norm_num [Nat.factorial]

def caps13 : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 81
  | 3 => 27075
  | 4 => 3205485
  | 5 => 457360695
  | 6 => 91696279005
  | 7 => 23808879002895
  | 8 => 7794163717894365
  | 9 => 3209552608091565015
  | 10 => 1648144333682158963245
  | 11 => 1041235287305371280454255
  | 12 => 796655708748156882547044045
  | _ => 726349851639824776858150749015
theorem rowMemo0_1_11 : row denCap caps13 0 1 11 = 2082470574610742560908510 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_1_12 : row denCap caps13 0 1 12 = 1593311417496313765094088090 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_2_10 : row denCap caps13 0 2 10 = 16481443336821589632450 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_2_11 : row denCap caps13 0 2 11 = 10412352873053712804542550 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_3_9 : row denCap caps13 0 3 9 = 10418207765865220038690 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_3_10 : row denCap caps13 0 3 10 = 5349876507132287994693270 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_4_8 : row denCap caps13 0 4 8 = 2045547091106504516790 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_4_9 : row denCap caps13 0 4 9 = 842334243783198871926690 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_5_7 : row denCap caps13 0 5 7 = 816740880523744213170 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_5_8 : row denCap caps13 0 5 8 = 267371350710179320100790 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_6_6 : row denCap caps13 0 6 6 = 604087461172555618230 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_6_7 : row denCap caps13 0 6 7 = 156850915067547653269170 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_7_5 : row denCap caps13 0 7 5 = 798406817226476735970 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_7_6 : row denCap caps13 0 7 6 = 160072640854923160930230 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_8_4 : row denCap caps13 0 8 4 = 1955999201943703100310 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_8_5 : row denCap caps13 0 8 5 = 279083244632377752767970 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_9_3 : row denCap caps13 0 9 3 = 7364507069268751005450 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_9_4 : row denCap caps13 0 9 4 = 871904596230284111420310 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_10_2 : row denCap caps13 0 10 2 = 12197429003802480656526 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_10_3 : row denCap caps13 0 10 3 = 4077103583678421775005450 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_11_1 : row denCap caps13 0 11 1 = 202724780668776978457692 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_11_2 : row denCap caps13 0 11 2 = 8210353617085467627536526 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_12_0 : row denCap caps13 0 12 0 = 81523770294843340409868846 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_12_1 : row denCap caps13 0 12 1 = 163047540589686680819737692 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo0_13_0 : row denCap caps13 0 13 0 = 77210538535910506202582028846 := by norm_num [row,denCap,atomCap,caps13,atom_eq3,atom_eq4,atom_eq5,atom_eq6,atom_eq7,atom_eq8,atom_eq9,atom_eq10,atom_eq11,atomMemo12_0,atomMemo13_0]
theorem rowMemo1_1_10 : row denCap caps13 1 1 10 = 2098952017947564150540960 := by rw [row,rowMemo0_2_10,rowMemo0_1_11];norm_num
theorem rowMemo1_1_11 : row denCap caps13 1 1 11 = 1603723770369367477898630640 := by rw [row,rowMemo0_2_11,rowMemo0_1_12];norm_num
theorem rowMemo1_2_9 : row denCap caps13 1 2 9 = 26899651102686809671140 := by rw [row,rowMemo0_3_9,rowMemo0_2_10];norm_num
theorem rowMemo1_2_10 : row denCap caps13 1 2 10 = 15762229380186000799235820 := by rw [row,rowMemo0_3_10,rowMemo0_2_11];norm_num
theorem rowMemo1_3_8 : row denCap caps13 1 3 8 = 12463754856971724555480 := by rw [row,rowMemo0_4_8,rowMemo0_3_9];norm_num
theorem rowMemo1_3_9 : row denCap caps13 1 3 9 = 6192210750915486866619960 := by rw [row,rowMemo0_4_9,rowMemo0_3_10];norm_num
theorem rowMemo1_4_7 : row denCap caps13 1 4 7 = 2862287971630248729960 := by rw [row,rowMemo0_5_7,rowMemo0_4_8];norm_num
theorem rowMemo1_4_8 : row denCap caps13 1 4 8 = 1109705594493378192027480 := by rw [row,rowMemo0_5_8,rowMemo0_4_9];norm_num
theorem rowMemo1_5_6 : row denCap caps13 1 5 6 = 1420828341696299831400 := by rw [row,rowMemo0_6_6,rowMemo0_5_7];norm_num
theorem rowMemo1_5_7 : row denCap caps13 1 5 7 = 424222265777726973369960 := by rw [row,rowMemo0_6_7,rowMemo0_5_8];norm_num
theorem rowMemo1_6_5 : row denCap caps13 1 6 5 = 1402494278399032354200 := by rw [row,rowMemo0_7_5,rowMemo0_6_6];norm_num
theorem rowMemo1_6_6 : row denCap caps13 1 6 6 = 316923555922470814199400 := by rw [row,rowMemo0_7_6,rowMemo0_6_7];norm_num
theorem rowMemo1_7_4 : row denCap caps13 1 7 4 = 2754406019170179836280 := by rw [row,rowMemo0_8_4,rowMemo0_7_5];norm_num
theorem rowMemo1_7_5 : row denCap caps13 1 7 5 = 439155885487300913698200 := by rw [row,rowMemo0_8_5,rowMemo0_7_6];norm_num
theorem rowMemo1_8_3 : row denCap caps13 1 8 3 = 9320506271212454105760 := by rw [row,rowMemo0_9_3,rowMemo0_8_4];norm_num
theorem rowMemo1_8_4 : row denCap caps13 1 8 4 = 1150987840862661864188280 := by rw [row,rowMemo0_9_4,rowMemo0_8_5];norm_num
theorem rowMemo1_9_2 : row denCap caps13 1 9 2 = 19561936073071231661976 := by rw [row,rowMemo0_10_2,rowMemo0_9_3];norm_num
theorem rowMemo1_9_3 : row denCap caps13 1 9 3 = 4949008179908705886425760 := by rw [row,rowMemo0_10_3,rowMemo0_9_4];norm_num
theorem rowMemo1_10_1 : row denCap caps13 1 10 1 = 214922209672579459114218 := by rw [row,rowMemo0_11_1,rowMemo0_10_2];norm_num
theorem rowMemo1_10_2 : row denCap caps13 1 10 2 = 12287457200763889402541976 := by rw [row,rowMemo0_11_2,rowMemo0_10_3];norm_num
theorem rowMemo1_11_0 : row denCap caps13 1 11 0 = 81726495075512117388326538 := by rw [row,rowMemo0_12_0,rowMemo0_11_1];norm_num
theorem rowMemo1_11_1 : row denCap caps13 1 11 1 = 171257894206772148447274218 := by rw [row,rowMemo0_12_1,rowMemo0_11_2];norm_num
theorem rowMemo1_12_0 : row denCap caps13 1 12 0 = 77373586076500192883401766538 := by rw [row,rowMemo0_13_0,rowMemo0_12_1];norm_num
theorem rowMemo2_1_9 : row denCap caps13 2 1 9 = 2125851669050250960212100 := by rw [row,rowMemo1_2_9,rowMemo1_1_10];norm_num
theorem rowMemo2_1_10 : row denCap caps13 2 1 10 = 1619485999749553478697866460 := by rw [row,rowMemo1_2_10,rowMemo1_1_11];norm_num
theorem rowMemo2_2_8 : row denCap caps13 2 2 8 = 39363405959658534226620 := by rw [row,rowMemo1_3_8,rowMemo1_2_9];norm_num
theorem rowMemo2_2_9 : row denCap caps13 2 2 9 = 21954440131101487665855780 := by rw [row,rowMemo1_3_9,rowMemo1_2_10];norm_num
theorem rowMemo2_3_7 : row denCap caps13 2 3 7 = 15326042828601973285440 := by rw [row,rowMemo1_4_7,rowMemo1_3_8];norm_num
theorem rowMemo2_3_8 : row denCap caps13 2 3 8 = 7301916345408865058647440 := by rw [row,rowMemo1_4_8,rowMemo1_3_9];norm_num
theorem rowMemo2_4_6 : row denCap caps13 2 4 6 = 4283116313326548561360 := by rw [row,rowMemo1_5_6,rowMemo1_4_7];norm_num
theorem rowMemo2_4_7 : row denCap caps13 2 4 7 = 1533927860271105165397440 := by rw [row,rowMemo1_5_7,rowMemo1_4_8];norm_num
theorem rowMemo2_5_5 : row denCap caps13 2 5 5 = 2823322620095332185600 := by rw [row,rowMemo1_6_5,rowMemo1_5_6];norm_num
theorem rowMemo2_5_6 : row denCap caps13 2 5 6 = 741145821700197787569360 := by rw [row,rowMemo1_6_6,rowMemo1_5_7];norm_num
theorem rowMemo2_6_4 : row denCap caps13 2 6 4 = 4156900297569212190480 := by rw [row,rowMemo1_7_4,rowMemo1_6_5];norm_num
theorem rowMemo2_6_5 : row denCap caps13 2 6 5 = 756079441409771727897600 := by rw [row,rowMemo1_7_5,rowMemo1_6_6];norm_num
theorem rowMemo2_7_3 : row denCap caps13 2 7 3 = 12074912290382633942040 := by rw [row,rowMemo1_8_3,rowMemo1_7_4];norm_num
theorem rowMemo2_7_4 : row denCap caps13 2 7 4 = 1590143726349962777886480 := by rw [row,rowMemo1_8_4,rowMemo1_7_5];norm_num
theorem rowMemo2_8_2 : row denCap caps13 2 8 2 = 28882442344283685767736 := by rw [row,rowMemo1_9_2,rowMemo1_8_3];norm_num
theorem rowMemo2_8_3 : row denCap caps13 2 8 3 = 6099996020771367750614040 := by rw [row,rowMemo1_9_3,rowMemo1_8_4];norm_num
theorem rowMemo2_9_1 : row denCap caps13 2 9 1 = 234484145745650690776194 := by rw [row,rowMemo1_10_1,rowMemo1_9_2];norm_num
theorem rowMemo2_9_2 : row denCap caps13 2 9 2 = 17236465380672595288967736 := by rw [row,rowMemo1_10_2,rowMemo1_9_3];norm_num
theorem rowMemo2_10_0 : row denCap caps13 2 10 0 = 81941417285184696847440756 := by rw [row,rowMemo1_11_0,rowMemo1_10_1];norm_num
theorem rowMemo2_10_1 : row denCap caps13 2 10 1 = 183545351407536037849816194 := by rw [row,rowMemo1_11_1,rowMemo1_10_2];norm_num
theorem rowMemo2_11_0 : row denCap caps13 2 11 0 = 77544843970706965031849040756 := by rw [row,rowMemo1_12_0,rowMemo1_11_1];norm_num
theorem rowMemo3_1_8 : row denCap caps13 3 1 8 = 2165215075009909494438720 := by rw [row,rowMemo2_2_8,rowMemo2_1_9];norm_num
theorem rowMemo3_1_9 : row denCap caps13 3 1 9 = 1641440439880654966363722240 := by rw [row,rowMemo2_2_9,rowMemo2_1_10];norm_num
theorem rowMemo3_2_7 : row denCap caps13 3 2 7 = 54689448788260507512060 := by rw [row,rowMemo2_3_7,rowMemo2_2_8];norm_num
theorem rowMemo3_2_8 : row denCap caps13 3 2 8 = 29256356476510352724503220 := by rw [row,rowMemo2_3_8,rowMemo2_2_9];norm_num
theorem rowMemo3_3_6 : row denCap caps13 3 3 6 = 19609159141928521846800 := by rw [row,rowMemo2_4_6,rowMemo2_3_7];norm_num
theorem rowMemo3_3_7 : row denCap caps13 3 3 7 = 8835844205679970224044880 := by rw [row,rowMemo2_4_7,rowMemo2_3_8];norm_num
theorem rowMemo3_4_5 : row denCap caps13 3 4 5 = 7106438933421880746960 := by rw [row,rowMemo2_5_5,rowMemo2_4_6];norm_num
theorem rowMemo3_4_6 : row denCap caps13 3 4 6 = 2275073681971302952966800 := by rw [row,rowMemo2_5_6,rowMemo2_4_7];norm_num
theorem rowMemo3_5_4 : row denCap caps13 3 5 4 = 6980222917664544376080 := by rw [row,rowMemo2_6_4,rowMemo2_5_5];norm_num
theorem rowMemo3_5_5 : row denCap caps13 3 5 5 = 1497225263109969515466960 := by rw [row,rowMemo2_6_5,rowMemo2_5_6];norm_num
theorem rowMemo3_6_3 : row denCap caps13 3 6 3 = 16231812587951846132520 := by rw [row,rowMemo2_7_3,rowMemo2_6_4];norm_num
theorem rowMemo3_6_4 : row denCap caps13 3 6 4 = 2346223167759734505784080 := by rw [row,rowMemo2_7_4,rowMemo2_6_5];norm_num
theorem rowMemo3_7_2 : row denCap caps13 3 7 2 = 40957354634666319709776 := by rw [row,rowMemo2_8_2,rowMemo2_7_3];norm_num
theorem rowMemo3_7_3 : row denCap caps13 3 7 3 = 7690139747121330528500520 := by rw [row,rowMemo2_8_3,rowMemo2_7_4];norm_num
theorem rowMemo3_8_1 : row denCap caps13 3 8 1 = 263366588089934376543930 := by rw [row,rowMemo2_9_1,rowMemo2_8_2];norm_num
theorem rowMemo3_8_2 : row denCap caps13 3 8 2 = 23336461401443963039581776 := by rw [row,rowMemo2_9_2,rowMemo2_8_3];norm_num
theorem rowMemo3_9_0 : row denCap caps13 3 9 0 = 82175901430930347538216950 := by rw [row,rowMemo2_10_0,rowMemo2_9_1];norm_num
theorem rowMemo3_9_1 : row denCap caps13 3 9 1 = 200781816788208633138783930 := by rw [row,rowMemo2_10_1,rowMemo2_9_2];norm_num
theorem rowMemo3_10_0 : row denCap caps13 3 10 0 = 77728389322114501069698856950 := by rw [row,rowMemo2_11_0,rowMemo2_10_1];norm_num
theorem rowMemo4_1_7 : row denCap caps13 4 1 7 = 2219904523798170001950780 := by rw [row,rowMemo3_2_7,rowMemo3_1_8];norm_num
theorem rowMemo4_1_8 : row denCap caps13 4 1 8 = 1670696796357165319088225460 := by rw [row,rowMemo3_2_8,rowMemo3_1_9];norm_num
theorem rowMemo4_2_6 : row denCap caps13 4 2 6 = 74298607930189029358860 := by rw [row,rowMemo3_3_6,rowMemo3_2_7];norm_num
theorem rowMemo4_2_7 : row denCap caps13 4 2 7 = 38092200682190322948548100 := by rw [row,rowMemo3_3_7,rowMemo3_2_8];norm_num
theorem rowMemo4_3_5 : row denCap caps13 4 3 5 = 26715598075350402593760 := by rw [row,rowMemo3_4_5,rowMemo3_3_6];norm_num
theorem rowMemo4_3_6 : row denCap caps13 4 3 6 = 11110917887651273177011680 := by rw [row,rowMemo3_4_6,rowMemo3_3_7];norm_num
theorem rowMemo4_4_4 : row denCap caps13 4 4 4 = 14086661851086425123040 := by rw [row,rowMemo3_5_4,rowMemo3_4_5];norm_num
theorem rowMemo4_4_5 : row denCap caps13 4 4 5 = 3772298945081272468433760 := by rw [row,rowMemo3_5_5,rowMemo3_4_6];norm_num
theorem rowMemo4_5_3 : row denCap caps13 4 5 3 = 23212035505616390508600 := by rw [row,rowMemo3_6_3,rowMemo3_5_4];norm_num
theorem rowMemo4_5_4 : row denCap caps13 4 5 4 = 3843448430869704021251040 := by rw [row,rowMemo3_6_4,rowMemo3_5_5];norm_num
theorem rowMemo4_6_2 : row denCap caps13 4 6 2 = 57189167222618165842296 := by rw [row,rowMemo3_7_2,rowMemo3_6_3];norm_num
theorem rowMemo4_6_3 : row denCap caps13 4 6 3 = 10036362914881065034284600 := by rw [row,rowMemo3_7_3,rowMemo3_6_4];norm_num
theorem rowMemo4_7_1 : row denCap caps13 4 7 1 = 304323942724600696253706 := by rw [row,rowMemo3_8_1,rowMemo3_7_2];norm_num
theorem rowMemo4_7_2 : row denCap caps13 4 7 2 = 31026601148565293568082296 := by rw [row,rowMemo3_8_2,rowMemo3_7_3];norm_num
theorem rowMemo4_8_0 : row denCap caps13 4 8 0 = 82439268019020281914760880 := by rw [row,rowMemo3_9_0,rowMemo3_8_1];norm_num
theorem rowMemo4_8_1 : row denCap caps13 4 8 1 = 224118278189652596178365706 := by rw [row,rowMemo3_9_1,rowMemo3_8_2];norm_num
theorem rowMemo4_9_0 : row denCap caps13 4 9 0 = 77929171138902709702837640880 := by rw [row,rowMemo3_10_0,rowMemo3_9_1];norm_num
theorem rowMemo5_1_6 : row denCap caps13 5 1 6 = 2294203131728359031309640 := by rw [row,rowMemo4_2_6,rowMemo4_1_7];norm_num
theorem rowMemo5_1_7 : row denCap caps13 5 1 7 = 1708788997039355642036773560 := by rw [row,rowMemo4_2_7,rowMemo4_1_8];norm_num
theorem rowMemo5_2_5 : row denCap caps13 5 2 5 = 101014206005539431952620 := by rw [row,rowMemo4_3_5,rowMemo4_2_6];norm_num
theorem rowMemo5_2_6 : row denCap caps13 5 2 6 = 49203118569841596125559780 := by rw [row,rowMemo4_3_6,rowMemo4_2_7];norm_num
theorem rowMemo5_3_4 : row denCap caps13 5 3 4 = 40802259926436827716800 := by rw [row,rowMemo4_4_4,rowMemo4_3_5];norm_num
theorem rowMemo5_3_5 : row denCap caps13 5 3 5 = 14883216832732545645445440 := by rw [row,rowMemo4_4_5,rowMemo4_3_6];norm_num
theorem rowMemo5_4_3 : row denCap caps13 5 4 3 = 37298697356702815631640 := by rw [row,rowMemo4_5_3,rowMemo4_4_4];norm_num
theorem rowMemo5_4_4 : row denCap caps13 5 4 4 = 7615747375950976489684800 := by rw [row,rowMemo4_5_4,rowMemo4_4_5];norm_num
theorem rowMemo5_5_2 : row denCap caps13 5 5 2 = 80401202728234556350896 := by rw [row,rowMemo4_6_2,rowMemo4_5_3];norm_num
theorem rowMemo5_5_3 : row denCap caps13 5 5 3 = 13879811345750769055535640 := by rw [row,rowMemo4_6_3,rowMemo4_5_4];norm_num
theorem rowMemo5_6_1 : row denCap caps13 5 6 1 = 361513109947218862096002 := by rw [row,rowMemo4_7_1,rowMemo4_6_2];norm_num
theorem rowMemo5_6_2 : row denCap caps13 5 6 2 = 41062964063446358602366896 := by rw [row,rowMemo4_7_2,rowMemo4_6_3];norm_num
theorem rowMemo5_7_0 : row denCap caps13 5 7 0 = 82743591961744882611014586 := by rw [row,rowMemo4_8_0,rowMemo4_7_1];norm_num
theorem rowMemo5_7_1 : row denCap caps13 5 7 1 = 255144879338217889746448002 := by rw [row,rowMemo4_8_1,rowMemo4_7_2];norm_num
theorem rowMemo5_8_0 : row denCap caps13 5 8 0 = 78153289417092362299016006586 := by rw [row,rowMemo4_9_0,rowMemo4_8_1];norm_num
theorem rowMemo6_1_5 : row denCap caps13 6 1 5 = 2395217337733898463262260 := by rw [row,rowMemo5_2_5,rowMemo5_1_6];norm_num
theorem rowMemo6_1_6 : row denCap caps13 6 1 6 = 1757992115609197238162333340 := by rw [row,rowMemo5_2_6,rowMemo5_1_7];norm_num
theorem rowMemo6_2_4 : row denCap caps13 6 2 4 = 141816465931976259669420 := by rw [row,rowMemo5_3_4,rowMemo5_2_5];norm_num
theorem rowMemo6_2_5 : row denCap caps13 6 2 5 = 64086335402574141771005220 := by rw [row,rowMemo5_3_5,rowMemo5_2_6];norm_num
theorem rowMemo6_3_3 : row denCap caps13 6 3 3 = 78100957283139643348440 := by rw [row,rowMemo5_4_3,rowMemo5_3_4];norm_num
theorem rowMemo6_3_4 : row denCap caps13 6 3 4 = 22498964208683522135130240 := by rw [row,rowMemo5_4_4,rowMemo5_3_5];norm_num
theorem rowMemo6_4_2 : row denCap caps13 6 4 2 = 117699900084937371982536 := by rw [row,rowMemo5_5_2,rowMemo5_4_3];norm_num
theorem rowMemo6_4_3 : row denCap caps13 6 4 3 = 21495558721701745545220440 := by rw [row,rowMemo5_5_3,rowMemo5_4_4];norm_num
theorem rowMemo6_5_1 : row denCap caps13 6 5 1 = 441914312675453418446898 := by rw [row,rowMemo5_6_1,rowMemo5_5_2];norm_num
theorem rowMemo6_5_2 : row denCap caps13 6 5 2 = 54942775409197127657902536 := by rw [row,rowMemo5_6_2,rowMemo5_5_3];norm_num
theorem rowMemo6_6_0 : row denCap caps13 6 6 0 = 83105105071692101473110588 := by rw [row,rowMemo5_7_0,rowMemo5_6_1];norm_num
theorem rowMemo6_6_1 : row denCap caps13 6 6 1 = 296207843401664248348814898 := by rw [row,rowMemo5_7_1,rowMemo5_6_2];norm_num
theorem rowMemo6_7_0 : row denCap caps13 6 7 0 = 78408434296430580188762454588 := by rw [row,rowMemo5_8_0,rowMemo5_7_1];norm_num
theorem rowMemo7_1_4 : row denCap caps13 7 1 4 = 2537033803665874722931680 := by rw [row,rowMemo6_2_4,rowMemo6_1_5];norm_num
theorem rowMemo7_1_5 : row denCap caps13 7 1 5 = 1822078451011771379933338560 := by rw [row,rowMemo6_2_5,rowMemo6_1_6];norm_num
theorem rowMemo7_2_3 : row denCap caps13 7 2 3 = 219917423215115903017860 := by rw [row,rowMemo6_3_3,rowMemo6_2_4];norm_num
theorem rowMemo7_2_4 : row denCap caps13 7 2 4 = 86585299611257663906135460 := by rw [row,rowMemo6_3_4,rowMemo6_2_5];norm_num
theorem rowMemo7_3_2 : row denCap caps13 7 3 2 = 195800857368077015330976 := by rw [row,rowMemo6_4_2,rowMemo6_3_3];norm_num
theorem rowMemo7_3_3 : row denCap caps13 7 3 3 = 43994522930385267680350680 := by rw [row,rowMemo6_4_3,rowMemo6_3_4];norm_num
theorem rowMemo7_4_1 : row denCap caps13 7 4 1 = 559614212760390790429434 := by rw [row,rowMemo6_5_1,rowMemo6_4_2];norm_num
theorem rowMemo7_4_2 : row denCap caps13 7 4 2 = 76438334130898873203122976 := by rw [row,rowMemo6_5_2,rowMemo6_4_3];norm_num
theorem rowMemo7_5_0 : row denCap caps13 7 5 0 = 83547019384367554891557486 := by rw [row,rowMemo6_6_0,rowMemo6_5_1];norm_num
theorem rowMemo7_5_1 : row denCap caps13 7 5 1 = 351150618810861376006717434 := by rw [row,rowMemo6_6_1,rowMemo6_5_2];norm_num
theorem rowMemo7_6_0 : row denCap caps13 7 6 0 = 78704642139832244437111269486 := by rw [row,rowMemo6_7_0,rowMemo6_6_1];norm_num
theorem rowMemo8_1_3 : row denCap caps13 8 1 3 = 2756951226880990625949540 := by rw [row,rowMemo7_2_3,rowMemo7_1_4];norm_num
theorem rowMemo8_1_4 : row denCap caps13 8 1 4 = 1908663750623029043839474020 := by rw [row,rowMemo7_2_4,rowMemo7_1_5];norm_num
theorem rowMemo8_2_2 : row denCap caps13 8 2 2 = 415718280583192918348836 := by rw [row,rowMemo7_3_2,rowMemo7_2_3];norm_num
theorem rowMemo8_2_3 : row denCap caps13 8 2 3 = 130579822541642931586486140 := by rw [row,rowMemo7_3_3,rowMemo7_2_4];norm_num
theorem rowMemo8_3_1 : row denCap caps13 8 3 1 = 755415070128467805760410 := by rw [row,rowMemo7_4_1,rowMemo7_3_2];norm_num
theorem rowMemo8_3_2 : row denCap caps13 8 3 2 = 120432857061284140883473656 := by rw [row,rowMemo7_4_2,rowMemo7_3_3];norm_num
theorem rowMemo8_4_0 : row denCap caps13 8 4 0 = 84106633597127945681986920 := by rw [row,rowMemo7_5_0,rowMemo7_4_1];norm_num
theorem rowMemo8_4_1 : row denCap caps13 8 4 1 = 427588952941760249209840410 := by rw [row,rowMemo7_5_1,rowMemo7_4_2];norm_num
theorem rowMemo8_5_0 : row denCap caps13 8 5 0 = 79055792758643105813117986920 := by rw [row,rowMemo7_6_0,rowMemo7_5_1];norm_num
theorem rowMemo9_1_2 : row denCap caps13 9 1 2 = 3172669507464183544298376 := by rw [row,rowMemo8_2_2,rowMemo8_1_3];norm_num
theorem rowMemo9_1_3 : row denCap caps13 9 1 3 = 2039243573164671975425960160 := by rw [row,rowMemo8_2_3,rowMemo8_1_4];norm_num
theorem rowMemo9_2_1 : row denCap caps13 9 2 1 = 1171133350711660724109246 := by rw [row,rowMemo8_3_1,rowMemo8_2_2];norm_num
theorem rowMemo9_2_2 : row denCap caps13 9 2 2 = 251012679602927072469959796 := by rw [row,rowMemo8_3_2,rowMemo8_2_3];norm_num
theorem rowMemo9_3_0 : row denCap caps13 9 3 0 = 84862048667256413487747330 := by rw [row,rowMemo8_4_0,rowMemo8_3_1];norm_num
theorem rowMemo9_3_1 : row denCap caps13 9 3 1 = 548021810003044390093314066 := by rw [row,rowMemo8_4_1,rowMemo8_3_2];norm_num
theorem rowMemo9_4_0 : row denCap caps13 9 4 0 = 79483381711584866062327827330 := by rw [row,rowMemo8_5_0,rowMemo8_4_1];norm_num
theorem rowMemo10_1_1 : row denCap caps13 10 1 1 = 4343802858175844268407622 := by rw [row,rowMemo9_2_1,rowMemo9_1_2];norm_num
theorem rowMemo10_1_2 : row denCap caps13 10 1 2 = 2290256252767599047895919956 := by rw [row,rowMemo9_2_2,rowMemo9_1_3];norm_num
theorem rowMemo10_2_0 : row denCap caps13 10 2 0 = 86033182017968074211856576 := by rw [row,rowMemo9_3_0,rowMemo9_2_1];norm_num
theorem rowMemo10_2_1 : row denCap caps13 10 2 1 = 799034489605971462563273862 := by rw [row,rowMemo9_3_1,rowMemo9_2_2];norm_num
theorem rowMemo10_3_0 : row denCap caps13 10 3 0 = 80031403521587910452421141396 := by rw [row,rowMemo9_4_0,rowMemo9_3_1];norm_num
theorem rowMemo11_1_0 : row denCap caps13 11 1 0 = 90376984876143918480264198 := by rw [row,rowMemo10_2_0,rowMemo10_1_1];norm_num
theorem rowMemo11_1_1 : row denCap caps13 11 1 1 = 3089290742373570510459193818 := by rw [row,rowMemo10_2_1,rowMemo10_1_2];norm_num
theorem rowMemo11_2_0 : row denCap caps13 11 2 0 = 80830438011193881914984415258 := by rw [row,rowMemo10_3_0,rowMemo10_2_1];norm_num
theorem rowMemo12_1_0 : row denCap caps13 12 1 0 = 83919728753567452425443609076 := by rw [row,rowMemo11_2_0,rowMemo11_1_1];norm_num
theorem tailMemo0_12 : tail denCap caps13 0 12 = 0 := by simp [tail]
theorem tailMemo0_13 : tail denCap caps13 0 13 = 0 := by simp [tail]
theorem tailMemo1_11 : tail denCap caps13 1 11 = 2082470574610742560908510 := by rw [tail,rowMemo0_1_11,tailMemo0_12];norm_num
theorem tailMemo1_12 : tail denCap caps13 1 12 = 1593311417496313765094088090 := by rw [tail,rowMemo0_1_12,tailMemo0_13];norm_num
theorem tailMemo2_10 : tail denCap caps13 2 10 = 4181422592558306711449470 := by rw [tail,rowMemo1_1_10,tailMemo1_11];norm_num
theorem tailMemo2_11 : tail denCap caps13 2 11 = 3197035187865681242992718730 := by rw [tail,rowMemo1_1_11,tailMemo1_12];norm_num
theorem tailMemo3_9 : tail denCap caps13 3 9 = 6307274261608557671661570 := by rw [tail,rowMemo2_1_9,tailMemo2_10];norm_num
theorem tailMemo3_10 : tail denCap caps13 3 10 = 4816521187615234721690585190 := by rw [tail,rowMemo2_1_10,tailMemo2_11];norm_num
theorem tailMemo4_8 : tail denCap caps13 4 8 = 8472489336618467166100290 := by rw [tail,rowMemo3_1_8,tailMemo3_9];norm_num
theorem tailMemo4_9 : tail denCap caps13 4 9 = 6457961627495889688054307430 := by rw [tail,rowMemo3_1_9,tailMemo3_10];norm_num
theorem tailMemo5_7 : tail denCap caps13 5 7 = 10692393860416637168051070 := by rw [tail,rowMemo4_1_7,tailMemo4_8];norm_num
theorem tailMemo5_8 : tail denCap caps13 5 8 = 8128658423853055007142532890 := by rw [tail,rowMemo4_1_8,tailMemo4_9];norm_num
theorem tailMemo6_6 : tail denCap caps13 6 6 = 12986596992144996199360710 := by rw [tail,rowMemo5_1_6,tailMemo5_7];norm_num
theorem tailMemo6_7 : tail denCap caps13 6 7 = 9837447420892410649179306450 := by rw [tail,rowMemo5_1_7,tailMemo5_8];norm_num
theorem tailMemo7_5 : tail denCap caps13 7 5 = 15381814329878894662622970 := by rw [tail,rowMemo6_1_5,tailMemo6_6];norm_num
theorem tailMemo7_6 : tail denCap caps13 7 6 = 11595439536501607887341639790 := by rw [tail,rowMemo6_1_6,tailMemo6_7];norm_num
theorem tailMemo8_4 : tail denCap caps13 8 4 = 17918848133544769385554650 := by rw [tail,rowMemo7_1_4,tailMemo7_5];norm_num
theorem tailMemo8_5 : tail denCap caps13 8 5 = 13417517987513379267274978350 := by rw [tail,rowMemo7_1_5,tailMemo7_6];norm_num
theorem tailMemo9_3 : tail denCap caps13 9 3 = 20675799360425760011504190 := by rw [tail,rowMemo8_1_3,tailMemo8_4];norm_num
theorem tailMemo9_4 : tail denCap caps13 9 4 = 15326181738136408311114452370 := by rw [tail,rowMemo8_1_4,tailMemo8_5];norm_num
theorem tailMemo10_2 : tail denCap caps13 10 2 = 23848468867889943555802566 := by rw [tail,rowMemo9_1_2,tailMemo9_3];norm_num
theorem tailMemo10_3 : tail denCap caps13 10 3 = 17365425311301080286540412530 := by rw [tail,rowMemo9_1_3,tailMemo9_4];norm_num
theorem tailMemo11_1 : tail denCap caps13 11 1 = 28192271726065787824210188 := by rw [tail,rowMemo10_1_1,tailMemo10_2];norm_num
theorem tailMemo11_2 : tail denCap caps13 11 2 = 19655681564068679334436332486 := by rw [tail,rowMemo10_1_2,tailMemo10_3];norm_num
theorem tailMemo12_0 : tail denCap caps13 12 0 = 118569256602209706304474386 := by rw [tail,rowMemo11_1_0,tailMemo11_1];norm_num
theorem tailMemo12_1 : tail denCap caps13 12 1 = 22744972306442249844895526304 := by rw [tail,rowMemo11_1_1,tailMemo11_2];norm_num
theorem tailMemo13_0 : tail denCap caps13 13 0 = 106664701060009702270339135380 := by rw [tail,rowMemo12_1_0,tailMemo12_1];norm_num

theorem cap13_sufficient {i : ℕ} (hl : 12 ≤ i) (hi : i ≤ 13) :
    (atomCap i+tail denCap caps13 i 0)*5 ≤ caps13 i := by
  interval_cases i <;> norm_num [atomCap,atomMemo12_0,atomMemo13_0,caps13,tailMemo12_0,tailMemo13_0]

theorem transition13_derivative (i : ℕ) (hi : i ≤ 13) (x : ℝ) :
    |D i Real.smoothTransition x| ≤ caps13 i := by
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    by_cases h : i≤11
    · exact (transition11_derivative i h x).trans_eq (by interval_cases i <;> norm_num [caps11,caps13])
    have he : (fun t => Sharp.den t*Real.smoothTransition t) = expNegInvGlue := by
      funext t
      rw [mul_comm]
      exact div_mul_cancel₀ _ (Sharp.den_pos t).ne'
    exact divideStepFive (tower fun n => ⟨_,denomJet n⟩) smoothTower he
      (fun t => (Sharp.den_pos t).ne') (fun t => denom_inv_five t) denD atomD
      (fun i' hi' y => ih i' hi' (by omega) y) (cap13_sufficient (by omega) hi) x

theorem transitionOrder6 : Jet univ 6 (2^37) Real.smoothTransition :=
  uniform smoothTower (by positivity) (fun i hi x =>
    (transition13_derivative i (by omega) x).trans (by interval_cases i <;> norm_num [caps13]))

theorem lineOrder6 : Jet (Icc 0 1) 6 1 (fun x => 1/2-x) := by
  have h := Jet.affine (c:=1/2) (Icc 0 1) 6 (by norm_num : |(-1:ℝ)| ≤ 1)
    (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
  simpa only [neg_one_mul,neg_add_eq_sub] using h

theorem approxOrder6 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 6 (2^79) (approximant j) := by
  have hu := transitionOrder6.affine_global (by norm_num : (1:ℝ)≤64)
    (show |-(2^(j+4):ℝ)|≤64 by rw [abs_neg,abs_of_nonneg (by positivity)];interval_cases j <;> norm_num)
    (2^(j+4)/2-1/2) (Icc 0 1)
  rw [Grid.real_form]
  exact (lineOrder6.mul hu).mono (subset_refl _) (by norm_num [productPrice])

theorem mirrorOrder6 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 6 (2^80) (sym j) := by
  have h := approxOrder6 j hj
  have hg : Jet (Icc 0 1) 6 (2^79) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  rw [hsym]
  exact ((h.add (lineOrder6.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])

#print axioms mirrorOrder6

theorem transitionOrder8 : Jet univ 8 (2^53) Real.smoothTransition :=
  uniform smoothTower (by positivity) (fun i hi x =>
    (transition13_derivative i (by omega) x).trans (by interval_cases i <;> norm_num [caps13]))

theorem lineOrder8 : Jet (Icc 0 1) 8 1 (fun x => 1/2-x) := by
  have h := Jet.affine (c:=1/2) (Icc 0 1) 8 (by norm_num : |(-1:ℝ)| ≤ 1)
    (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
  simpa only [neg_one_mul,neg_add_eq_sub] using h

theorem approxOrder8 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 8 (2^109) (approximant j) := by
  have hu := transitionOrder8.affine_global (by norm_num : (1:ℝ)≤64)
    (show |-(2^(j+4):ℝ)|≤64 by rw [abs_neg,abs_of_nonneg (by positivity)];interval_cases j <;> norm_num)
    (2^(j+4)/2-1/2) (Icc 0 1)
  rw [Grid.real_form]
  exact (lineOrder8.mul hu).mono (subset_refl _) (by norm_num [productPrice])

theorem mirrorOrder8 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 8 (2^110) (sym j) := by
  have h := approxOrder8 j hj
  have hg : Jet (Icc 0 1) 8 (2^109) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  rw [hsym]
  exact ((h.add (lineOrder8.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])

#print axioms mirrorOrder8

theorem transitionOrder10 : Jet univ 10 (2^71) Real.smoothTransition :=
  uniform smoothTower (by positivity) (fun i hi x =>
    (transition13_derivative i (by omega) x).trans (by interval_cases i <;> norm_num [caps13]))

theorem lineOrder10 : Jet (Icc 0 1) 10 1 (fun x => 1/2-x) := by
  have h := Jet.affine (c:=1/2) (Icc 0 1) 10 (by norm_num : |(-1:ℝ)| ≤ 1)
    (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
  simpa only [neg_one_mul,neg_add_eq_sub] using h

theorem approxOrder10 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 10 (2^141) (approximant j) := by
  have hu := transitionOrder10.affine_global (by norm_num : (1:ℝ)≤64)
    (show |-(2^(j+4):ℝ)|≤64 by rw [abs_neg,abs_of_nonneg (by positivity)];interval_cases j <;> norm_num)
    (2^(j+4)/2-1/2) (Icc 0 1)
  rw [Grid.real_form]
  exact (lineOrder10.mul hu).mono (subset_refl _) (by norm_num [productPrice])

theorem mirrorOrder10 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 10 (2^142) (sym j) := by
  have h := approxOrder10 j hj
  have hg : Jet (Icc 0 1) 10 (2^141) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  rw [hsym]
  exact ((h.add (lineOrder10.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])

#print axioms mirrorOrder10

theorem transitionOrder12 : Jet univ 12 (2^90) Real.smoothTransition :=
  uniform smoothTower (by positivity) (fun i hi x =>
    (transition13_derivative i (by omega) x).trans (by interval_cases i <;> norm_num [caps13]))

theorem lineOrder12 : Jet (Icc 0 1) 12 1 (fun x => 1/2-x) := by
  have h := Jet.affine (c:=1/2) (Icc 0 1) 12 (by norm_num : |(-1:ℝ)| ≤ 1)
    (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
  simpa only [neg_one_mul,neg_add_eq_sub] using h

theorem approxOrder12 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 12 (2^174) (approximant j) := by
  have hu := transitionOrder12.affine_global (by norm_num : (1:ℝ)≤64)
    (show |-(2^(j+4):ℝ)|≤64 by rw [abs_neg,abs_of_nonneg (by positivity)];interval_cases j <;> norm_num)
    (2^(j+4)/2-1/2) (Icc 0 1)
  rw [Grid.real_form]
  exact (lineOrder12.mul hu).mono (subset_refl _) (by norm_num [productPrice])

theorem mirrorOrder12 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 12 (2^175) (sym j) := by
  have h := approxOrder12 j hj
  have hg : Jet (Icc 0 1) 12 (2^174) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  rw [hsym]
  exact ((h.add (lineOrder12.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])

#print axioms mirrorOrder12

theorem transitionOrder13 : Jet univ 13 (2^100) Real.smoothTransition :=
  uniform smoothTower (by positivity) (fun i hi x =>
    (transition13_derivative i (by omega) x).trans (by interval_cases i <;> norm_num [caps13]))

theorem lineOrder13 : Jet (Icc 0 1) 13 1 (fun x => 1/2-x) := by
  have h := Jet.affine (c:=1/2) (Icc 0 1) 13 (by norm_num : |(-1:ℝ)| ≤ 1)
    (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
  simpa only [neg_one_mul,neg_add_eq_sub] using h

theorem approxOrder13 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 13 (2^191) (approximant j) := by
  have hu := transitionOrder13.affine_global (by norm_num : (1:ℝ)≤64)
    (show |-(2^(j+4):ℝ)|≤64 by rw [abs_neg,abs_of_nonneg (by positivity)];interval_cases j <;> norm_num)
    (2^(j+4)/2-1/2) (Icc 0 1)
  rw [Grid.real_form]
  exact (lineOrder13.mul hu).mono (subset_refl _) (by norm_num [productPrice])

theorem mirrorOrder13 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 13 (2^192) (sym j) := by
  have h := approxOrder13 j hj
  have hg : Jet (Icc 0 1) 13 (2^191) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  rw [hsym]
  exact ((h.add (lineOrder13.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])

#print axioms mirrorOrder13

end EHReflect.Resolution.Radius
