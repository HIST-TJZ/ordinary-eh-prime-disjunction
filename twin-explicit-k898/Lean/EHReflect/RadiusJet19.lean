import EHReflect.RadiusSharpActualJet
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
namespace EHReflect.Resolution.Radius
open Finset Set Moments Grid Four Mirror Leibniz
theorem atom19Memo0_14 : atomPrice 0 14 = 87178291200 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_15 : atomPrice 0 15 = 1307674368000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_16 : atomPrice 0 16 = 20922789888000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_17 : atomPrice 0 17 = 355687428096000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_18 : atomPrice 0 18 = 6402373705728000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_19 : atomPrice 0 19 = 121645100408832000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_20 : atomPrice 0 20 = 2432902008176640000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_21 : atomPrice 0 21 = 51090942171709440000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_22 : atomPrice 0 22 = 1124000727777607680000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_23 : atomPrice 0 23 = 25852016738884976640000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_24 : atomPrice 0 24 = 620448401733239439360000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_25 : atomPrice 0 25 = 15511210043330985984000000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_26 : atomPrice 0 26 = 403291461126605635584000000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_27 : atomPrice 0 27 = 10888869450418352160768000000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_28 : atomPrice 0 28 = 304888344611713860501504000000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_29 : atomPrice 0 29 = 8841761993739701954543616000000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_30 : atomPrice 0 30 = 265252859812191058636308480000000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_31 : atomPrice 0 31 = 8222838654177922817725562880000000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_32 : atomPrice 0 32 = 263130836933693530167218012160000000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_33 : atomPrice 0 33 = 8683317618811886495518194401280000000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_34 : atomPrice 0 34 = 295232799039604140847618609643520000000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_35 : atomPrice 0 35 = 10333147966386144929666651337523200000000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_36 : atomPrice 0 36 = 371993326789901217467999448150835200000000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_37 : atomPrice 0 37 = 13763753091226345046315979581580902400000000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo0_38 : atomPrice 0 38 = 523022617466601111760007224100074291200000000 := by norm_num [atomPrice,Nat.factorial]
theorem atom19Memo1_13 : atomPrice 1 13 = 2447219174400 := by rw [atomPrice,atom19Memo0_15,atom19Memo0_14];norm_num [Nat.factorial]
theorem atom19Memo1_14 : atomPrice 1 14 = 39317409331200 := by rw [atomPrice,atom19Memo0_16,atom19Memo0_15];norm_num [Nat.factorial]
theorem atom19Memo1_15 : atomPrice 1 15 = 670836950784000 := by rw [atomPrice,atom19Memo0_17,atom19Memo0_16];norm_num [Nat.factorial]
theorem atom19Memo1_16 : atomPrice 1 16 = 12114295345152000 := by rw [atomPrice,atom19Memo0_18,atom19Memo0_17];norm_num [Nat.factorial]
theorem atom19Memo1_17 : atomPrice 1 17 = 230841140834304000 := by rw [atomPrice,atom19Memo0_19,atom19Memo0_18];norm_num [Nat.factorial]
theorem atom19Memo1_18 : atomPrice 1 18 = 4628916189241344000 := by rw [atomPrice,atom19Memo0_20,atom19Memo0_19];norm_num [Nat.factorial]
theorem atom19Memo1_19 : atomPrice 1 19 = 97437725427474432000 := by rw [atomPrice,atom19Memo0_21,atom19Memo0_20];norm_num [Nat.factorial]
theorem atom19Memo1_20 : atomPrice 1 20 = 2148252473219973120000 := by rw [atomPrice,atom19Memo0_22,atom19Memo0_21];norm_num [Nat.factorial]
theorem atom19Memo1_21 : atomPrice 1 21 = 49507122964386447360000 := by rw [atomPrice,atom19Memo0_23,atom19Memo0_22];norm_num [Nat.factorial]
theorem atom19Memo1_22 : atomPrice 1 22 = 1190316770716486533120000 := by rw [atomPrice,atom19Memo0_24,atom19Memo0_23];norm_num [Nat.factorial]
theorem atom19Memo1_23 : atomPrice 1 23 = 29807375299934378065920000 := by rw [atomPrice,atom19Memo0_25,atom19Memo0_24];norm_num [Nat.factorial]
theorem atom19Memo1_24 : atomPrice 1 24 = 776180950568282538639360000 := by rw [atomPrice,atom19Memo0_26,atom19Memo0_25];norm_num [Nat.factorial]
theorem atom19Memo1_25 : atomPrice 1 25 = 20986667188626824036352000000 := by rw [atomPrice,atom19Memo0_27,atom19Memo0_26];norm_num [Nat.factorial]
theorem atom19Memo1_26 : atomPrice 1 26 = 588402241783717622317056000000 := by rw [atomPrice,atom19Memo0_28,atom19Memo0_27];norm_num [Nat.factorial]
theorem atom19Memo1_27 : atomPrice 1 27 = 17084636167706394540244992000000 := by rw [atomPrice,atom19Memo0_29,atom19Memo0_28];norm_num [Nat.factorial]
theorem atom19Memo1_28 : atomPrice 1 28 = 513127083981514427224031232000000 := by rw [atomPrice,atom19Memo0_30,atom19Memo0_29];norm_num [Nat.factorial]
theorem atom19Memo1_29 : atomPrice 1 29 = 15924013350725203220133052416000000 := by rw [atomPrice,atom19Memo0_31,atom19Memo0_30];norm_num [Nat.factorial]
theorem atom19Memo1_30 : atomPrice 1 30 = 510081249418843405757621207040000000 := by rw [atomPrice,atom19Memo0_32,atom19Memo0_31];norm_num [Nat.factorial]
theorem atom19Memo1_31 : atomPrice 1 31 = 16848596402410563853519678341120000000 := by rw [atomPrice,atom19Memo0_33,atom19Memo0_32];norm_num [Nat.factorial]
theorem atom19Memo1_32 : atomPrice 1 32 = 573362093678518202234368048496640000000 := by rw [atomPrice,atom19Memo0_34,atom19Memo0_33];norm_num [Nat.factorial]
theorem atom19Memo1_33 : atomPrice 1 33 = 20084513652311893464133583650160640000000 := by rw [atomPrice,atom19Memo0_35,atom19Memo0_34];norm_num [Nat.factorial]
theorem atom19Memo1_34 : atomPrice 1 34 = 723615590446069749217513212236267520000000 := by rw [atomPrice,atom19Memo0_36,atom19Memo0_35];norm_num [Nat.factorial]
theorem atom19Memo1_35 : atomPrice 1 35 = 26793852676839273802625626918197657600000000 := by rw [atomPrice,atom19Memo0_37,atom19Memo0_36];norm_num [Nat.factorial]
theorem atom19Memo1_36 : atomPrice 1 36 = 1018889722077539434644850488485137612800000000 := by rw [atomPrice,atom19Memo0_38,atom19Memo0_37];norm_num [Nat.factorial]
theorem atom19Memo2_12 : atomPrice 2 12 = 68684518425600 := by rw [atomPrice,atom19Memo1_14,atom19Memo1_13];norm_num [Nat.factorial]
theorem atom19Memo2_13 : atomPrice 2 13 = 1181969499110400 := by rw [atomPrice,atom19Memo1_15,atom19Memo1_14];norm_num [Nat.factorial]
theorem atom19Memo2_14 : atomPrice 2 14 = 21506099834419200 := by rw [atomPrice,atom19Memo1_16,atom19Memo1_15];norm_num [Nat.factorial]
theorem atom19Memo2_15 : atomPrice 2 15 = 412556878685952000 := by rw [atomPrice,atom19Memo1_17,atom19Memo1_16];norm_num [Nat.factorial]
theorem atom19Memo2_16 : atomPrice 2 16 = 8322395365380096000 := by rw [atomPrice,atom19Memo1_18,atom19Memo1_17];norm_num [Nat.factorial]
theorem atom19Memo2_17 : atomPrice 2 17 = 176129656332005376000 := by rw [atomPrice,atom19Memo1_19,atom19Memo1_18];norm_num [Nat.factorial]
theorem atom19Memo2_18 : atomPrice 2 18 = 3902137933288218624000 := by rw [atomPrice,atom19Memo1_20,atom19Memo1_19];norm_num [Nat.factorial]
theorem atom19Memo2_19 : atomPrice 2 19 = 90324041600666345472000 := by rw [atomPrice,atom19Memo1_21,atom19Memo1_20];norm_num [Nat.factorial]
theorem atom19Memo2_20 : atomPrice 2 20 = 2180461662906223656960000 := by rw [atomPrice,atom19Memo1_22,atom19Memo1_21];norm_num [Nat.factorial]
theorem atom19Memo2_21 : atomPrice 2 21 = 54804078575922766970880000 := by rw [atomPrice,atom19Memo1_23,atom19Memo1_22];norm_num [Nat.factorial]
theorem atom19Memo2_22 : atomPrice 2 22 = 1431944331167566633697280000 := by rw [atomPrice,atom19Memo1_24,atom19Memo1_23];norm_num [Nat.factorial]
theorem atom19Memo2_23 : atomPrice 2 23 = 38838854903714061310033920000 := by rw [atomPrice,atom19Memo1_25,atom19Memo1_24];norm_num [Nat.factorial]
theorem atom19Memo2_24 : atomPrice 2 24 = 1092082874759163132428943360000 := by rw [atomPrice,atom19Memo1_26,atom19Memo1_25];norm_num [Nat.factorial]
theorem atom19Memo2_25 : atomPrice 2 25 = 31794707723509378429157376000000 := by rw [atomPrice,atom19Memo1_27,atom19Memo1_26];norm_num [Nat.factorial]
theorem atom19Memo2_26 : atomPrice 2 26 = 957328027633341811876036608000000 := by rw [atomPrice,atom19Memo1_28,atom19Memo1_27];norm_num [Nat.factorial]
theorem atom19Memo2_27 : atomPrice 2 27 = 29778455507095543173534056448000000 := by rw [atomPrice,atom19Memo1_29,atom19Memo1_28];norm_num [Nat.factorial]
theorem atom19Memo2_28 : atomPrice 2 28 = 955953928127493707635207176192000000 := by rw [atomPrice,atom19Memo1_30,atom19Memo1_29];norm_num [Nat.factorial]
theorem atom19Memo2_29 : atomPrice 2 29 = 31640961477319016360192647888896000000 := by rw [atomPrice,atom19Memo1_31,atom19Memo1_30];norm_num [Nat.factorial]
theorem atom19Memo2_30 : atomPrice 2 30 = 1078820251003694930031017035038720000000 := by rw [atomPrice,atom19Memo1_32,atom19Memo1_31];norm_num [Nat.factorial]
theorem atom19Memo2_31 : atomPrice 2 31 = 37858746779184611911321810879119360000000 := by rw [atomPrice,atom19Memo1_33,atom19Memo1_32];norm_num [Nat.factorial]
theorem atom19Memo2_32 : atomPrice 2 32 = 1366320290450887273763318056259420160000000 := by rw [atomPrice,atom19Memo1_34,atom19Memo1_33];norm_num [Nat.factorial]
theorem atom19Memo2_33 : atomPrice 2 33 = 50673175844877194338690058440188887040000000 := by rw [atomPrice,atom19Memo1_35,atom19Memo1_34];norm_num [Nat.factorial]
theorem atom19Memo2_34 : atomPrice 2 34 = 1929881008322873783538262651322467614720000000 := by rw [atomPrice,atom19Memo1_36,atom19Memo1_35];norm_num [Nat.factorial]
theorem atom19Memo3_11 : atomPrice 3 11 = 1937499241708800 := by rw [atomPrice,atom19Memo2_13,atom19Memo2_12];norm_num [Nat.factorial]
theorem atom19Memo3_12 : atomPrice 3 12 = 35689734302745600 := by rw [atomPrice,atom19Memo2_14,atom19Memo2_13];norm_num [Nat.factorial]
theorem atom19Memo3_13 : atomPrice 3 13 = 692136182760422400 := by rw [atomPrice,atom19Memo2_15,atom19Memo2_14];norm_num [Nat.factorial]
theorem atom19Memo3_14 : atomPrice 3 14 = 14098191754161715200 := by rw [atomPrice,atom19Memo2_16,atom19Memo2_15];norm_num [Nat.factorial]
theorem atom19Memo3_15 : atomPrice 3 15 = 300965588120381184000 := by rw [atomPrice,atom19Memo2_17,atom19Memo2_16];norm_num [Nat.factorial]
theorem atom19Memo3_16 : atomPrice 3 16 = 6720212455523094528000 := by rw [atomPrice,atom19Memo2_18,atom19Memo2_17];norm_num [Nat.factorial]
theorem atom19Memo3_17 : atomPrice 3 17 = 156660386822253490176000 := by rw [atomPrice,atom19Memo2_19,atom19Memo2_18];norm_num [Nat.factorial]
theorem atom19Memo3_18 : atomPrice 3 18 = 3806294418120591581184000 := by rw [atomPrice,atom19Memo2_20,atom19Memo2_19];norm_num [Nat.factorial]
theorem atom19Memo3_19 : atomPrice 3 19 = 96232850292786116861952000 := by rw [atomPrice,atom19Memo2_21,atom19Memo2_20];norm_num [Nat.factorial]
theorem atom19Memo3_20 : atomPrice 3 20 = 2528025905118923981291520000 := by rw [atomPrice,atom19Memo2_22,atom19Memo2_21];norm_num [Nat.factorial]
theorem atom19Memo3_21 : atomPrice 3 21 = 68909685909323902789386240000 := by rw [atomPrice,atom19Memo2_23,atom19Memo2_22];norm_num [Nat.factorial]
theorem atom19Memo3_22 : atomPrice 3 22 = 1946537683764873209027297280000 := by rw [atomPrice,atom19Memo2_24,atom19Memo2_23];norm_num [Nat.factorial]
theorem atom19Memo3_23 : atomPrice 3 23 = 56912613868822147213908049920000 := by rw [atomPrice,atom19Memo2_25,atom19Memo2_24];norm_num [Nat.factorial]
theorem atom19Memo3_24 : atomPrice 3 24 = 1720401013618015295909053071360000 := by rw [atomPrice,atom19Memo2_26,atom19Memo2_25];norm_num [Nat.factorial]
theorem atom19Memo3_25 : atomPrice 3 25 = 53711656213440298513765957632000000 := by rw [atomPrice,atom19Memo2_27,atom19Memo2_26];norm_num [Nat.factorial]
theorem atom19Memo3_26 : atomPrice 3 26 = 1730193771715269291273698279424000000 := by rw [atomPrice,atom19Memo2_28,atom19Memo2_27];norm_num [Nat.factorial]
theorem atom19Memo3_27 : atomPrice 3 27 = 57451717547650215916761593806848000000 := by rw [atomPrice,atom19Memo2_29,atom19Memo2_28];norm_num [Nat.factorial]
theorem atom19Memo3_28 : atomPrice 3 28 = 1964767172673515732728125036429312000000 := by rw [atomPrice,atom19Memo2_30,atom19Memo2_29];norm_num [Nat.factorial]
theorem atom19Memo3_29 : atomPrice 3 29 = 69144534067133526875961006849785856000000 := by rw [atomPrice,atom19Memo2_31,atom19Memo2_30];norm_num [Nat.factorial]
theorem atom19Memo3_30 : atomPrice 3 30 = 2502082694091678490915163441269309440000000 := by rw [atomPrice,atom19Memo2_32,atom19Memo2_31];norm_num [Nat.factorial]
theorem atom19Memo3_31 : atomPrice 3 31 = 93029104857077538479530841001956474880000000 := by rw [atomPrice,atom19Memo2_33,atom19Memo2_32];norm_num [Nat.factorial]
theorem atom19Memo3_32 : atomPrice 3 32 = 3551422635622074839310038051575730012160000000 := by rw [atomPrice,atom19Memo2_34,atom19Memo2_33];norm_num [Nat.factorial]
theorem atom19Memo4_10 : atomPrice 4 10 = 55064726723462400 := by rw [atomPrice,atom19Memo3_12,atom19Memo3_11];norm_num [Nat.factorial]
theorem atom19Memo4_11 : atomPrice 4 11 = 1084723260130540800 := by rw [atomPrice,atom19Memo3_13,atom19Memo3_12];norm_num [Nat.factorial]
theorem atom19Memo4_12 : atomPrice 4 12 = 22403825947765785600 := by rw [atomPrice,atom19Memo3_14,atom19Memo3_13];norm_num [Nat.factorial]
theorem atom19Memo4_13 : atomPrice 4 13 = 484242080930710502400 := by rw [atomPrice,atom19Memo3_15,atom19Memo3_14];norm_num [Nat.factorial]
theorem atom19Memo4_14 : atomPrice 4 14 = 10933730689295609395200 := by rw [atomPrice,atom19Memo3_16,atom19Memo3_15];norm_num [Nat.factorial]
theorem atom19Memo4_15 : atomPrice 4 15 = 257463573656407582464000 := by rw [atomPrice,atom19Memo3_17,atom19Memo3_16];norm_num [Nat.factorial]
theorem atom19Memo4_16 : atomPrice 4 16 = 6312860607297570213888000 := by rw [atomPrice,atom19Memo3_18,atom19Memo3_17];norm_num [Nat.factorial]
theorem atom19Memo4_17 : atomPrice 4 17 = 160939855401191861170176000 := by rw [atomPrice,atom19Memo3_19,atom19Memo3_18];norm_num [Nat.factorial]
theorem atom19Memo4_18 : atomPrice 4 18 = 4260217210395476458512384000 := by rw [atomPrice,atom19Memo3_20,atom19Memo3_19];norm_num [Nat.factorial]
theorem atom19Memo4_19 : atomPrice 4 19 = 116942178106705103534333952000 := by rw [atomPrice,atom19Memo3_21,atom19Memo3_20];norm_num [Nat.factorial]
theorem atom19Memo4_20 : atomPrice 4 20 = 3324731401953784166823198720000 := by rw [atomPrice,atom19Memo3_22,atom19Memo3_21];norm_num [Nat.factorial]
theorem atom19Memo4_21 : atomPrice 4 21 = 97789905227935575545653002240000 := by rw [atomPrice,atom19Memo3_23,atom19Memo3_22];norm_num [Nat.factorial]
theorem atom19Memo4_22 : atomPrice 4 22 = 2972478518733226535342807777280000 := by rw [atomPrice,atom19Memo3_24,atom19Memo3_23];norm_num [Nat.factorial]
theorem atom19Memo4_23 : atomPrice 4 23 = 93280879526680502336413063249920000 := by rw [atomPrice,atom19Memo3_25,atom19Memo3_24];norm_num [Nat.factorial]
theorem atom19Memo4_24 : atomPrice 4 24 = 3019273520838456904005814502031360000 := by rw [atomPrice,atom19Memo3_26,atom19Memo3_25];norm_num [Nat.factorial]
theorem atom19Memo4_25 : atomPrice 4 25 = 100706561840547459408647381778432000000 := by rw [atomPrice,atom19Memo3_27,atom19Memo3_26];norm_num [Nat.factorial]
theorem atom19Memo4_26 : atomPrice 4 26 = 3458511828912824638025053081042944000000 := by rw [atomPrice,atom19Memo3_28,atom19Memo3_27];norm_num [Nat.factorial]
theorem atom19Memo4_27 : atomPrice 4 27 = 122193247729329340529070801185538048000000 := by rw [atomPrice,atom19Memo3_29,atom19Memo3_28];norm_num [Nat.factorial]
theorem atom19Memo4_28 : atomPrice 4 28 = 4438129647971722131786683346923814912000000 := by rw [atomPrice,atom19Memo3_30,atom19Memo3_29];norm_num [Nat.factorial]
theorem atom19Memo4_29 : atomPrice 4 29 = 165589502985745056478064320500720992256000000 := by rw [atomPrice,atom19Memo3_31,atom19Memo3_30];norm_num [Nat.factorial]
theorem atom19Memo4_30 : atomPrice 4 30 = 6342295781334666246555775472693060567040000000 := by rw [atomPrice,atom19Memo3_32,atom19Memo3_31];norm_num [Nat.factorial]
theorem atom19Memo5_9 : atomPrice 5 9 = 1580305800642065280 := by rw [atomPrice,atom19Memo4_11,atom19Memo4_10];norm_num [Nat.factorial]
theorem atom19Memo5_10 : atomPrice 5 10 = 33251058549074822400 := by rw [atomPrice,atom19Memo4_12,atom19Memo4_11];norm_num [Nat.factorial]
theorem atom19Memo5_11 : atomPrice 5 11 = 730684166356174060800 := by rw [atomPrice,atom19Memo4_13,atom19Memo4_12];norm_num [Nat.factorial]
theorem atom19Memo5_12 : atomPrice 5 12 = 16744635660464614425600 := by rw [atomPrice,atom19Memo4_14,atom19Memo4_13];norm_num [Nat.factorial]
theorem atom19Memo5_13 : atomPrice 5 13 = 399602072617256731622400 := by rw [atomPrice,atom19Memo4_15,atom19Memo4_14];norm_num [Nat.factorial]
theorem atom19Memo5_14 : atomPrice 5 14 = 9917350638487363546675200 := by rw [atomPrice,atom19Memo4_16,atom19Memo4_15];norm_num [Nat.factorial]
theorem atom19Memo5_15 : atomPrice 5 15 = 255632764510656722052864000 := by rw [atomPrice,atom19Memo4_17,atom19Memo4_16];norm_num [Nat.factorial]
theorem atom19Memo5_16 : atomPrice 5 16 = 6835254896814567160025088000 := by rw [atomPrice,atom19Memo4_18,atom19Memo4_17];norm_num [Nat.factorial]
theorem atom19Memo5_17 : atomPrice 5 17 = 189365870683428559016472576000 := by rw [atomPrice,atom19Memo4_19,atom19Memo4_18];norm_num [Nat.factorial]
theorem atom19Memo5_18 : atomPrice 5 18 = 5429690607874482432814915584000 := by rw [atomPrice,atom19Memo4_20,atom19Memo4_19];norm_num [Nat.factorial]
theorem atom19Memo5_19 : atomPrice 5 19 = 160959801865057596360394186752000 := by rw [atomPrice,atom19Memo4_21,atom19Memo4_20];norm_num [Nat.factorial]
theorem atom19Memo5_20 : atomPrice 5 20 = 4928276623291940479157875998720000 := by rw [atomPrice,atom19Memo4_22,atom19Memo4_21];norm_num [Nat.factorial]
theorem atom19Memo5_21 : atomPrice 5 21 = 155702928420078310669554198282240000 := by rw [atomPrice,atom19Memo4_23,atom19Memo4_22];norm_num [Nat.factorial]
theorem atom19Memo5_22 : atomPrice 5 22 = 5071452870425429079407629671137280000 := by rw [atomPrice,atom19Memo4_24,atom19Memo4_23];norm_num [Nat.factorial]
theorem atom19Memo5_23 : atomPrice 5 23 = 170149852819831994052797854210129920000 := by rw [atomPrice,atom19Memo4_25,atom19Memo4_24];norm_num [Nat.factorial]
theorem atom19Memo5_24 : atomPrice 5 24 = 5875469313085964284280991976964751360000 := by rw [atomPrice,atom19Memo4_26,atom19Memo4_25];norm_num [Nat.factorial]
theorem atom19Memo5_25 : atomPrice 5 25 = 208656043452149971990907171542597632000000 := by rw [atomPrice,atom19Memo4_27,atom19Memo4_26];norm_num [Nat.factorial]
theorem atom19Memo5_26 : atomPrice 5 26 = 7615154088934285388833985304353439744000000 := by rw [atomPrice,atom19Memo4_28,atom19Memo4_27];norm_num [Nat.factorial]
theorem atom19Memo5_27 : atomPrice 5 27 = 285419003480981564925174221286016155648000000 := by rw [atomPrice,atom19Memo4_29,atom19Memo4_28];norm_num [Nat.factorial]
theorem atom19Memo5_28 : atomPrice 5 28 = 10978801864935528132829921058427108851712000000 := by rw [atomPrice,atom19Memo4_30,atom19Memo4_29];norm_num [Nat.factorial]
theorem atom19Memo6_8 : atomPrice 6 8 = 45893504954211384960 := by rw [atomPrice,atom19Memo5_10,atom19Memo5_9];norm_num [Nat.factorial]
theorem atom19Memo6_9 : atomPrice 6 9 = 1029943693297847825280 := by rw [atomPrice,atom19Memo5_11,atom19Memo5_10];norm_num [Nat.factorial]
theorem atom19Memo6_10 : atomPrice 6 10 = 24051477324026358662400 := by rw [atomPrice,atom19Memo5_12,atom19Memo5_11];norm_num [Nat.factorial]
theorem atom19Memo6_11 : atomPrice 6 11 = 583793064882367530220800 := by rw [atomPrice,atom19Memo5_13,atom19Memo5_12];norm_num [Nat.factorial]
theorem atom19Memo6_12 : atomPrice 6 12 = 14712575509894444805145600 := by rw [atomPrice,atom19Memo5_14,atom19Memo5_13];norm_num [Nat.factorial]
theorem atom19Memo6_13 : atomPrice 6 13 = 384558322810992454386662400 := by rw [atomPrice,atom19Memo5_15,atom19Memo5_14];norm_num [Nat.factorial]
theorem atom19Memo6_14 : atomPrice 6 14 = 10414113599963761355943475200 := by rw [atomPrice,atom19Memo5_16,atom19Memo5_15];norm_num [Nat.factorial]
theorem atom19Memo6_15 : atomPrice 6 15 = 291894694135647067724523264000 := by rw [atomPrice,atom19Memo5_17,atom19Memo5_16];norm_num [Nat.factorial]
theorem atom19Memo6_16 : atomPrice 6 16 = 8459544538809339398001266688000 := by rw [atomPrice,atom19Memo5_18,atom19Memo5_17];norm_num [Nat.factorial]
theorem atom19Memo6_17 : atomPrice 6 17 = 253264542198923798073935179776000 := by rw [atomPrice,atom19Memo5_19,atom19Memo5_18];norm_num [Nat.factorial]
theorem atom19Memo6_18 : atomPrice 6 18 = 7825553056862977220047345065984000 := by rw [atomPrice,atom19Memo5_20,atom19Memo5_19];norm_num [Nat.factorial]
theorem atom19Memo6_19 : atomPrice 6 19 = 249340184262625179895198942666752000 := by rw [atomPrice,atom19Memo5_21,atom19Memo5_20];norm_num [Nat.factorial]
theorem atom19Memo6_20 : atomPrice 6 20 = 8185511438826995295231615644958720000 := by rw [atomPrice,atom19Memo5_22,atom19Memo5_21];norm_num [Nat.factorial]
theorem atom19Memo6_21 : atomPrice 6 21 = 276650363098766004771449019475722240000 := by rw [atomPrice,atom19Memo5_23,atom19Memo5_22];norm_num [Nat.factorial]
theorem atom19Memo6_22 : atomPrice 6 22 = 9618766075122268154566545497365217280000 := by rw [atomPrice,atom19Memo5_24,atom19Memo5_23];norm_num [Nat.factorial]
theorem atom19Memo6_23 : atomPrice 6 23 = 343791837653127150555222003751671889920000 := by rw [atomPrice,atom19Memo5_25,atom19Memo5_24];norm_num [Nat.factorial]
theorem atom19Memo6_24 : atomPrice 6 24 = 12622899131785884717236205823109022351360000 := by rw [atomPrice,atom19Memo5_26,atom19Memo5_25];norm_num [Nat.factorial]
theorem atom19Memo6_25 : atomPrice 6 25 = 475797855704338699661535063938183135232000000 := by rw [atomPrice,atom19Memo5_27,atom19Memo5_26];norm_num [Nat.factorial]
theorem atom19Memo6_26 : atomPrice 6 26 = 18399695955441048821287742272990134534144000000 := by rw [atomPrice,atom19Memo5_28,atom19Memo5_27];norm_num [Nat.factorial]
theorem atom19Memo7_7 : atomPrice 7 7 = 1351198227977327525040 := by rw [atomPrice,atom19Memo6_9,atom19Memo6_8];norm_num [Nat.factorial]
theorem atom19Memo7_8 : atomPrice 7 8 = 32291026870409141304960 := by rw [atomPrice,atom19Memo6_10,atom19Memo6_9];norm_num [Nat.factorial]
theorem atom19Memo7_9 : atomPrice 7 9 = 800256360798604758545280 := by rw [atomPrice,atom19Memo6_11,atom19Memo6_10];norm_num [Nat.factorial]
theorem atom19Memo7_10 : atomPrice 7 10 = 20550506158718120110982400 := by rw [atomPrice,atom19Memo6_12,atom19Memo6_11];norm_num [Nat.factorial]
theorem atom19Memo7_11 : atomPrice 7 11 = 546396653419831347283180800 := by rw [atomPrice,atom19Memo6_13,atom19Memo6_12];norm_num [Nat.factorial]
theorem atom19Memo7_12 : atomPrice 7 12 = 15028813473695670809062425600 := by rw [atomPrice,atom19Memo6_14,atom19Memo6_13];norm_num [Nat.factorial]
theorem atom19Memo7_13 : atomPrice 7 13 = 427278170935175965358015462400 := by rw [atomPrice,atom19Memo6_15,atom19Memo6_14];norm_num [Nat.factorial]
theorem atom19Memo7_14 : atomPrice 7 14 = 12546070256708398346231770675200 := by rw [atomPrice,atom19Memo6_16,atom19Memo6_15];norm_num [Nat.factorial]
theorem atom19Memo7_15 : atomPrice 7 15 = 380157710281063889045261854464000 := by rw [atomPrice,atom19Memo6_17,atom19Memo6_16];norm_num [Nat.factorial]
theorem atom19Memo7_16 : atomPrice 7 16 = 11877785732045757989251230732288000 := by rw [atomPrice,atom19Memo6_18,atom19Memo6_17];norm_num [Nat.factorial]
theorem atom19Memo7_17 : atomPrice 7 17 = 382374586229295792636359496216576000 := by rw [atomPrice,atom19Memo6_19,atom19Memo6_18];norm_num [Nat.factorial]
theorem atom19Memo7_18 : atomPrice 7 18 = 12673634755554248533351598986665984000 := by rw [atomPrice,atom19Memo6_20,atom19Memo6_19];norm_num [Nat.factorial]
theorem atom19Memo7_19 : atomPrice 7 19 = 432175080436478915380971361830346752000 := by rw [atomPrice,atom19Memo6_21,atom19Memo6_20];norm_num [Nat.factorial]
theorem atom19Memo7_20 : atomPrice 7 20 = 15151773337097588249997958788887838720000 := by rw [atomPrice,atom19Memo6_22,atom19Memo6_21];norm_num [Nat.factorial]
theorem atom19Memo7_21 : atomPrice 7 21 = 545785925230694781801170550138513162240000 := by rw [atomPrice,atom19Memo6_23,atom19Memo6_22];norm_num [Nat.factorial]
theorem atom19Memo7_22 : atomPrice 7 22 = 20186319560154682029452213906373581537280000 := by rw [atomPrice,atom19Memo6_24,atom19Memo6_23];norm_num [Nat.factorial]
theorem atom19Memo7_23 : atomPrice 7 23 = 766124535735414048157993649886429534289920000 := by rw [atomPrice,atom19Memo6_25,atom19Memo6_24];norm_num [Nat.factorial]
theorem atom19Memo7_24 : atomPrice 7 24 = 29818844492345177613165204255908263019151360000 := by rw [atomPrice,atom19Memo6_26,atom19Memo6_25];norm_num [Nat.factorial]
theorem atom19Memo8_6 : atomPrice 8 6 = 40398216238273106455920 := by rw [atomPrice,atom19Memo7_8,atom19Memo7_7];norm_num [Nat.factorial]
theorem atom19Memo8_7 : atomPrice 8 7 = 1026293548891468747685040 := by rw [atomPrice,atom19Memo7_9,atom19Memo7_8];norm_num [Nat.factorial]
theorem atom19Memo8_8 : atomPrice 8 8 = 26952557045106958179384960 := by rw [atomPrice,atom19Memo7_10,atom19Memo7_9];norm_num [Nat.factorial]
theorem atom19Memo8_9 : atomPrice 8 9 = 731351208848294428282385280 := by rw [atomPrice,atom19Memo7_11,atom19Memo7_10];norm_num [Nat.factorial]
theorem atom19Memo8_10 : atomPrice 8 10 = 20492780007893984281897862400 := by rw [atomPrice,atom19Memo7_12,atom19Memo7_11];norm_num [Nat.factorial]
theorem atom19Memo8_11 : atomPrice 8 11 = 592595119145828344257742060800 := by rw [atomPrice,atom19Memo7_13,atom19Memo7_12];norm_num [Nat.factorial]
theorem atom19Memo8_12 : atomPrice 8 12 = 17673408307930509930528435225600 := by rw [atomPrice,atom19Memo7_14,atom19Memo7_13];norm_num [Nat.factorial]
theorem atom19Memo8_13 : atomPrice 8 13 = 543256623618273067546281100262400 := by rw [atomPrice,atom19Memo7_15,atom19Memo7_14];norm_num [Nat.factorial]
theorem atom19Memo8_14 : atomPrice 8 14 = 17199993675980652435884983873075200 := by rw [atomPrice,atom19Memo7_16,atom19Memo7_15];norm_num [Nat.factorial]
theorem atom19Memo8_15 : atomPrice 8 15 = 560541372209982162475129264875264000 := by rw [atomPrice,atom19Memo7_17,atom19Memo7_16];norm_num [Nat.factorial]
theorem atom19Memo8_16 : atomPrice 8 16 = 18791628135222981215533371848921088000 := by rw [atomPrice,atom19Memo7_18,atom19Memo7_17];norm_num [Nat.factorial]
theorem atom19Memo8_17 : atomPrice 8 17 = 647626871280901140447948900291096576000 := by rw [atomPrice,atom19Memo7_19,atom19Memo7_18];norm_num [Nat.factorial]
theorem atom19Memo8_18 : atomPrice 8 18 = 22930924784954208726855449704207785984000 := by rw [atomPrice,atom19Memo7_20,atom19Memo7_19];norm_num [Nat.factorial]
theorem atom19Memo8_19 : atomPrice 8 19 = 833669618635548958551131888772482506752000 := by rw [atomPrice,atom19Memo7_21,atom19Memo7_20];norm_num [Nat.factorial]
theorem atom19Memo8_20 : atomPrice 8 20 = 31102038064768577665475627342045852958720000 := by rw [atomPrice,atom19Memo7_22,atom19Memo7_21];norm_num [Nat.factorial]
theorem atom19Memo8_21 : atomPrice 8 21 = 1190037246498662370776490193011216918282240000 := by rw [atomPrice,atom19Memo7_23,atom19Memo7_22];norm_num [Nat.factorial]
theorem atom19Memo8_22 : atomPrice 8 22 = 46673584278524286672641065677410440551137280000 := by rw [atomPrice,atom19Memo7_24,atom19Memo7_23];norm_num [Nat.factorial]
theorem atom19Memo9_5 : atomPrice 9 5 = 1228284630082834279964760 := by rw [atomPrice,atom19Memo8_7,atom19Memo8_6];norm_num [Nat.factorial]
theorem atom19Memo9_6 : atomPrice 9 6 = 33110318338455770665495920 := by rw [atomPrice,atom19Memo8_8,atom19Memo8_7];norm_num [Nat.factorial]
theorem atom19Memo9_7 : atomPrice 9 7 = 920019108164043135538085040 := by rw [atomPrice,atom19Memo8_9,atom19Memo8_8];norm_num [Nat.factorial]
theorem atom19Memo9_8 : atomPrice 9 8 = 26343589678680339708156984960 := by rw [atomPrice,atom19Memo8_10,atom19Memo8_9];norm_num [Nat.factorial]
theorem atom19Memo9_9 : atomPrice 9 9 = 777030139216874202794823185280 := by rw [atomPrice,atom19Memo8_11,atom19Memo8_10];norm_num [Nat.factorial]
theorem atom19Memo9_10 : atomPrice 9 10 = 23599359499388793373105859462400 := by rw [atomPrice,atom19Memo8_12,atom19Memo8_11];norm_num [Nat.factorial]
theorem atom19Memo9_11 : atomPrice 9 11 = 737664115005508676782093927660800 := by rw [atomPrice,atom19Memo8_13,atom19Memo8_12];norm_num [Nat.factorial]
theorem atom19Memo9_12 : atomPrice 9 12 = 23719073159399929246440357555225600 := by rw [atomPrice,atom19Memo8_14,atom19Memo8_13];norm_num [Nat.factorial]
theorem atom19Memo9_13 : atomPrice 9 13 = 784141289997730644141634061452262400 := by rw [atomPrice,atom19Memo8_15,atom19Memo8_14];norm_num [Nat.factorial]
theorem atom19Memo9_14 : atomPrice 9 14 = 26639207346162731490185181644353075200 := by rw [atomPrice,atom19Memo8_16,atom19Memo8_15];norm_num [Nat.factorial]
theorem atom19Memo9_15 : atomPrice 9 15 = 929501293309245858680949479332587264000 := by rw [atomPrice,atom19Memo8_17,atom19Memo8_16];norm_num [Nat.factorial]
theorem atom19Memo9_16 : atomPrice 9 16 = 33292954725448626974022632129788121088000 := by rw [atomPrice,atom19Memo8_18,atom19Memo8_17];norm_num [Nat.factorial]
theorem atom19Memo9_17 : atomPrice 9 17 = 1223495339979770506907674534099702296576000 := by rw [atomPrice,atom19Memo8_19,atom19Memo8_18];norm_num [Nat.factorial]
theorem atom19Memo9_18 : atomPrice 9 18 = 46108091200208458919396001346352911785984000 := by rw [atomPrice,atom19Memo8_20,atom19Memo8_19];norm_num [Nat.factorial]
theorem atom19Memo9_19 : atomPrice 9 19 = 1780975969729265346420527112631733224906752000 := by rw [atomPrice,atom19Memo8_21,atom19Memo8_20];norm_num [Nat.factorial]
theorem atom19Memo9_20 : atomPrice 9 20 = 70474329208497534088170869540067680924958720000 := by rw [atomPrice,atom19Memo8_22,atom19Memo8_21];norm_num [Nat.factorial]
theorem atom19Memo10_4 : atomPrice 10 4 = 38023456858787107785354984 := by rw [atomPrice,atom19Memo9_6,atom19Memo9_5];norm_num [Nat.factorial]
theorem atom19Memo10_5 : atomPrice 10 5 = 1085570699856321988865564760 := by rw [atomPrice,atom19Memo9_7,atom19Memo9_6];norm_num [Nat.factorial]
theorem atom19Memo10_6 : atomPrice 10 6 = 31863704327664598521385495920 := by rw [atomPrice,atom19Memo9_8,atom19Memo9_7];norm_num [Nat.factorial]
theorem atom19Memo10_7 : atomPrice 10 7 = 961435266967636580751922085040 := by rw [atomPrice,atom19Memo9_9,atom19Memo9_8];norm_num [Nat.factorial]
theorem atom19Memo10_8 : atomPrice 10 8 = 29815600613123786995464444984960 := by rw [atomPrice,atom19Memo9_10,atom19Memo9_9];norm_num [Nat.factorial]
theorem atom19Memo10_9 : atomPrice 10 9 = 950058350500007817140046663185280 := by rw [atomPrice,atom19Memo9_11,atom19Memo9_10];norm_num [Nat.factorial]
theorem atom19Memo10_10 : atomPrice 10 10 = 31095714309455016014261296835462400 := by rw [atomPrice,atom19Memo9_12,atom19Memo9_11];norm_num [Nat.factorial]
theorem atom19Memo10_11 : atomPrice 10 11 = 1045051094751129865852477994599660800 := by rw [atomPrice,atom19Memo9_13,atom19Memo9_12];norm_num [Nat.factorial]
theorem atom19Memo10_12 : atomPrice 10 12 = 36048902826135499219884790382259225600 := by rw [atomPrice,atom19Memo9_14,atom19Memo9_13];norm_num [Nat.factorial]
theorem atom19Memo10_13 : atomPrice 10 13 = 1275810988809361368053356840715404262400 := by rw [atomPrice,atom19Memo9_15,atom19Memo9_14];norm_num [Nat.factorial]
theorem atom19Memo10_14 : atomPrice 10 14 = 46305972831778068995555924840531521075200 := by rw [atomPrice,atom19Memo9_16,atom19Memo9_15];norm_num [Nat.factorial]
theorem atom19Memo10_15 : atomPrice 10 15 = 1722889660861499911518014016047831787264000 := by rw [atomPrice,atom19Memo9_17,atom19Memo9_16];norm_num [Nat.factorial]
theorem atom19Memo10_16 : atomPrice 10 16 = 65684016639884787029918793891969071321088000 := by rw [atomPrice,atom19Memo9_18,atom19Memo9_17];norm_num [Nat.factorial]
theorem atom19Memo10_17 : atomPrice 10 17 = 2564813520132809148050259135520088412696576000 := by rw [atomPrice,atom19Memo9_19,atom19Memo9_18];norm_num [Nat.factorial]
theorem atom19Memo10_18 : atomPrice 10 18 = 102531896663624310323740357567445281346985984000 := by rw [atomPrice,atom19Memo9_20,atom19Memo9_19];norm_num [Nat.factorial]
theorem atom19Memo11_3 : atomPrice 11 3 = 1199641070432683312221629718 := by rw [atomPrice,atom19Memo10_5,atom19Memo10_4];norm_num [Nat.factorial]
theorem atom19Memo11_4 : atomPrice 11 4 = 36205987127089886476847754984 := by rw [atomPrice,atom19Memo10_6,atom19Memo10_5];norm_num [Nat.factorial]
theorem atom19Memo11_5 : atomPrice 11 5 = 1120753788605959573358849564760 := by rw [atomPrice,atom19Memo10_7,atom19Memo10_6];norm_num [Nat.factorial]
theorem atom19Memo11_6 : atomPrice 11 6 = 35584212214929606479975977495920 := by rw [atomPrice,atom19Memo10_8,atom19Memo10_7];norm_num [Nat.factorial]
theorem atom19Memo11_7 : atomPrice 11 7 = 1158767554791874326108297778085040 := by rw [atomPrice,atom19Memo10_9,atom19Memo10_8];norm_num [Nat.factorial]
theorem atom19Memo11_8 : atomPrice 11 8 = 38696181113455078551381670140984960 := by rw [atomPrice,atom19Memo10_10,atom19Memo10_9];norm_num [Nat.factorial]
theorem atom19Memo11_9 : atomPrice 11 9 = 1324912523536225009980829666119185280 := by rw [atomPrice,atom19Memo10_11,atom19Memo10_10];norm_num [Nat.factorial]
theorem atom19Memo11_10 : atomPrice 11 10 = 46499413773646797878409570328259462400 := by rw [atomPrice,atom19Memo10_12,atom19Memo10_11];norm_num [Nat.factorial]
theorem atom19Memo11_11 : atomPrice 11 11 = 1672348919896851859472089534920295660800 := by rw [atomPrice,atom19Memo10_13,atom19Memo10_12];norm_num [Nat.factorial]
theorem atom19Memo11_12 : atomPrice 11 12 = 61615704697490405412196206929116851225600 := by rw [atomPrice,atom19Memo10_14,atom19Memo10_13];norm_num [Nat.factorial]
theorem atom19Memo11_13 : atomPrice 11 13 = 2324867307674614808460241038974747788262400 := by rw [atomPrice,atom19Memo10_15,atom19Memo10_14];norm_num [Nat.factorial]
theorem atom19Memo11_14 : atomPrice 11 14 = 89804471891945785791170990116638803521075200 := by rw [atomPrice,atom19Memo10_16,atom19Memo10_15];norm_num [Nat.factorial]
theorem atom19Memo11_15 : atomPrice 11 15 = 3550073769731080953499041043899625790187264000 := by rw [atomPrice,atom19Memo10_17,atom19Memo10_16];norm_num [Nat.factorial]
theorem atom19Memo11_16 : atomPrice 11 16 = 143568912985749256692544503735766716872921088000 := by rw [atomPrice,atom19Memo10_18,atom19Memo10_17];norm_num [Nat.factorial]
theorem atom19Memo12_2 : atomPrice 12 2 = 38605269267955253101291014422 := by rw [atomPrice,atom19Memo11_4,atom19Memo11_3];norm_num [Nat.factorial]
theorem atom19Memo12_3 : atomPrice 12 3 = 1229371749987229232789392829718 := by rw [atomPrice,atom19Memo11_5,atom19Memo11_4];norm_num [Nat.factorial]
theorem atom19Memo12_4 : atomPrice 12 4 = 40067227369353444773411375754984 := by rw [atomPrice,atom19Memo11_6,atom19Memo11_5];norm_num [Nat.factorial]
theorem atom19Memo12_5 : atomPrice 12 5 = 1336688615866522358508177665564760 := by rw [atomPrice,atom19Memo11_7,atom19Memo11_6];norm_num [Nat.factorial]
theorem atom19Memo12_6 : atomPrice 12 6 = 45648786442206324508031456809495920 := by rw [atomPrice,atom19Memo11_8,atom19Memo11_7];norm_num [Nat.factorial]
theorem atom19Memo12_7 : atomPrice 12 7 = 1595785791330410559840501357106085040 := by rw [atomPrice,atom19Memo11_9,atom19Memo11_8];norm_num [Nat.factorial]
theorem atom19Memo12_8 : atomPrice 12 8 = 57098713961936597958256207657212984960 := by rw [atomPrice,atom19Memo11_10,atom19Memo11_9];norm_num [Nat.factorial]
theorem atom19Memo12_9 : atomPrice 12 9 = 2090843643859673040377775667874631185280 := by rw [atomPrice,atom19Memo11_11,atom19Memo11_10];norm_num [Nat.factorial]
theorem atom19Memo12_10 : atomPrice 12 10 = 78339193896458924006917102278319811462400 := by rw [atomPrice,atom19Memo11_12,atom19Memo11_11];norm_num [Nat.factorial]
theorem atom19Memo12_11 : atomPrice 12 11 = 3002640059347009267994399315195033191660800 := by rw [atomPrice,atom19Memo11_13,atom19Memo11_12];norm_num [Nat.factorial]
theorem atom19Memo12_12 : atomPrice 12 12 = 117702879584041163492693882584335777459225600 := by rw [atomPrice,atom19Memo11_14,atom19Memo11_13];norm_num [Nat.factorial]
theorem atom19Memo12_13 : atomPrice 12 13 = 4717531904326376168784263915415930242188262400 := by rw [atomPrice,atom19Memo11_15,atom19Memo11_14];norm_num [Nat.factorial]
theorem atom19Memo12_14 : atomPrice 12 14 = 193269945761984390041531078350361478022721075200 := by rw [atomPrice,atom19Memo11_16,atom19Memo11_15];norm_num [Nat.factorial]
theorem atom19Memo13_1 : atomPrice 13 1 = 1267977019255184485890683844141 := by rw [atomPrice,atom19Memo12_3,atom19Memo12_2];norm_num [Nat.factorial]
theorem atom19Memo13_2 : atomPrice 13 2 = 42525970869327903238990161414422 := by rw [atomPrice,atom19Memo12_4,atom19Memo12_3];norm_num [Nat.factorial]
theorem atom19Memo13_3 : atomPrice 13 3 = 1456890297974582692828411792829718 := by rw [atomPrice,atom19Memo12_5,atom19Memo12_4];norm_num [Nat.factorial]
theorem atom19Memo13_4 : atomPrice 13 4 = 50995540905672413942064167471754984 := by rw [atomPrice,atom19Memo12_6,atom19Memo12_5];norm_num [Nat.factorial]
theorem atom19Memo13_5 : atomPrice 13 5 = 1824029723541442182380658641153564760 := by rw [atomPrice,atom19Memo12_7,atom19Memo12_6];norm_num [Nat.factorial]
theorem atom19Memo13_6 : atomPrice 13 6 = 66673428709919061317299215799849495920 := by rw [atomPrice,atom19Memo12_8,atom19Memo12_7];norm_num [Nat.factorial]
theorem atom19Memo13_7 : atomPrice 13 7 = 2490534641593229226085569121475122085040 := by rw [atomPrice,atom19Memo12_9,atom19Memo12_8];norm_num [Nat.factorial]
theorem atom19Memo13_8 : atomPrice 13 8 = 95065943047336308329939307621316860984960 := by rw [atomPrice,atom19Memo12_10,atom19Memo12_9];norm_num [Nat.factorial]
theorem atom19Memo13_9 : atomPrice 13 9 = 3707692804415139584056653235699911495185280 := by rw [atomPrice,atom19Memo12_11,atom19Memo12_10];norm_num [Nat.factorial]
theorem atom19Memo13_10 : atomPrice 13 10 = 147729280177511256172637875736286109379462400 := by rw [atomPrice,atom19Memo12_12,atom19Memo12_11];norm_num [Nat.factorial]
theorem atom19Memo13_11 : atomPrice 13 11 = 6012263579750828967203896623843623794279660800 := by rw [atomPrice,atom19Memo12_13,atom19Memo12_12];norm_num [Nat.factorial]
theorem atom19Memo13_12 : atomPrice 13 12 = 249880328613900904066942245335352640929459225600 := by rw [atomPrice,atom19Memo12_14,atom19Memo12_13];norm_num [Nat.factorial]
theorem atom19Memo14_0 : atomPrice 14 0 = 42525970869327903238990161414423 := by rw [atomPrice,atom19Memo13_2,atom19Memo13_1];norm_num [Nat.factorial]
theorem atom19Memo14_1 : atomPrice 14 1 = 1499416268843910596067401954244141 := by rw [atomPrice,atom19Memo13_3,atom19Memo13_2];norm_num [Nat.factorial]
theorem atom19Memo14_2 : atomPrice 14 2 = 53909321501621579327720991057414422 := by rw [atomPrice,atom19Memo13_4,atom19Memo13_3];norm_num [Nat.factorial]
theorem atom19Memo14_3 : atomPrice 14 3 = 1977016346258459424206851143568829718 := by rw [atomPrice,atom19Memo13_5,atom19Memo13_4];norm_num [Nat.factorial]
theorem atom19Memo14_4 : atomPrice 14 4 = 73969547604084830046821850364463754984 := by rw [atomPrice,atom19Memo13_6,atom19Memo13_5];norm_num [Nat.factorial]
theorem atom19Memo14_5 : atomPrice 14 5 = 2823901785142824532672065200474369564760 := by rw [atomPrice,atom19Memo13_7,atom19Memo13_6];norm_num [Nat.factorial]
theorem atom19Memo14_6 : atomPrice 14 6 = 110009150896895683686452722350167593495920 := by rw [atomPrice,atom19Memo13_8,atom19Memo13_7];norm_num [Nat.factorial]
theorem atom19Memo14_7 : atomPrice 14 7 = 4373154405746493742366228389049129522085040 := by rw [atomPrice,atom19Memo13_9,atom19Memo13_8];norm_num [Nat.factorial]
theorem atom19Memo14_8 : atomPrice 14 8 = 177390822612832372845091101621885401340984960 := by rw [atomPrice,atom19Memo13_10,atom19Memo13_9];norm_num [Nat.factorial]
theorem atom19Memo14_9 : atomPrice 14 9 = 7341827101348430272757637505470198778695185280 := by rw [atomPrice,atom19Memo13_11,atom19Memo13_10];norm_num [Nat.factorial]
theorem atom19Memo14_10 : atomPrice 14 10 = 310002964411409193738981211573788878872259462400 := by rw [atomPrice,atom19Memo13_12,atom19Memo13_11];norm_num [Nat.factorial]
theorem atom19Memo15_0 : atomPrice 15 0 = 53909321501621579327720991057414423 := by rw [atomPrice,atom19Memo14_2,atom19Memo14_1];norm_num [Nat.factorial]
theorem atom19Memo15_1 : atomPrice 15 1 = 2030925667760081003534572134626244141 := by rw [atomPrice,atom19Memo14_3,atom19Memo14_2];norm_num [Nat.factorial]
theorem atom19Memo15_2 : atomPrice 15 2 = 77923580296601748895235552651601414422 := by rw [atomPrice,atom19Memo14_4,atom19Memo14_3];norm_num [Nat.factorial]
theorem atom19Memo15_3 : atomPrice 15 3 = 3045810427955079022812530751567760829718 := by rw [atomPrice,atom19Memo14_5,atom19Memo14_4];norm_num [Nat.factorial]
theorem atom19Memo15_4 : atomPrice 15 4 = 121304758037466981817140983152065071754984 := by rw [atomPrice,atom19Memo14_6,atom19Memo14_5];norm_num [Nat.factorial]
theorem atom19Memo15_5 : atomPrice 15 5 = 4923200160230972160798492000799967489564760 := by rw [atomPrice,atom19Memo14_7,atom19Memo14_6];norm_num [Nat.factorial]
theorem atom19Memo15_6 : atomPrice 15 6 = 203629749047311335299288471956180178473495920 := by rw [atomPrice,atom19Memo14_8,atom19Memo14_7];norm_num [Nat.factorial]
theorem atom19Memo15_7 : atomPrice 15 7 = 8583562859638256882673275216823396588082085040 := by rw [atomPrice,atom19Memo14_9,atom19Memo14_8];norm_num [Nat.factorial]
theorem atom19Memo15_8 : atomPrice 15 8 = 368737581222196635921042311617550469101820984960 := by rw [atomPrice,atom19Memo14_10,atom19Memo14_9];norm_num [Nat.factorial]
theorem atom19Memo16_0 : atomPrice 16 0 = 77923580296601748895235552651601414423 := by rw [atomPrice,atom19Memo15_2,atom19Memo15_1];norm_num [Nat.factorial]
theorem atom19Memo16_1 : atomPrice 16 1 = 3123734008251680771707766304219362244141 := by rw [atomPrice,atom19Memo15_3,atom19Memo15_2];norm_num [Nat.factorial]
theorem atom19Memo16_2 : atomPrice 16 2 = 127396378893377139862766044655200593414422 := by rw [atomPrice,atom19Memo15_4,atom19Memo15_3];norm_num [Nat.factorial]
theorem atom19Memo16_3 : atomPrice 16 3 = 5287114434343373106249914950256162704829718 := by rw [atomPrice,atom19Memo15_5,atom19Memo15_4];norm_num [Nat.factorial]
theorem atom19Memo16_4 : atomPrice 16 4 = 223322549688235223942482439959380048431754984 := by rw [atomPrice,atom19Memo15_6,atom19Memo15_5];norm_num [Nat.factorial]
theorem atom19Memo16_5 : atomPrice 16 5 = 9601711604874813559169717576604297480449564760 := by rw [atomPrice,atom19Memo15_7,atom19Memo15_6];norm_num [Nat.factorial]
theorem atom19Memo16_6 : atomPrice 16 6 = 420238958380026177217081962918490848630313495920 := by rw [atomPrice,atom19Memo15_8,atom19Memo15_7];norm_num [Nat.factorial]
theorem atom19Memo17_0 : atomPrice 17 0 = 127396378893377139862766044655200593414423 := by rw [atomPrice,atom19Memo16_2,atom19Memo16_1];norm_num [Nat.factorial]
theorem atom19Memo17_1 : atomPrice 17 1 = 5414510813236750246112680994911363298244141 := by rw [atomPrice,atom19Memo16_3,atom19Memo16_2];norm_num [Nat.factorial]
theorem atom19Memo17_2 : atomPrice 17 2 = 233896778556921970154982269859892373841414422 := by rw [atomPrice,atom19Memo16_4,atom19Memo16_3];norm_num [Nat.factorial]
theorem atom19Memo17_3 : atomPrice 17 3 = 10271679253939519230997164896482437625744829718 := by rw [atomPrice,atom19Memo16_5,atom19Memo16_4];norm_num [Nat.factorial]
theorem atom19Memo17_4 : atomPrice 17 4 = 458645804799525431453760833224908038552111754984 := by rw [atomPrice,atom19Memo16_6,atom19Memo16_5];norm_num [Nat.factorial]
theorem atom19Memo18_0 : atomPrice 18 0 = 233896778556921970154982269859892373841414423 := by rw [atomPrice,atom19Memo17_2,atom19Memo17_1];norm_num [Nat.factorial]
theorem atom19Memo18_1 : atomPrice 18 1 = 10505576032496441201152147166342329999586244141 := by rw [atomPrice,atom19Memo17_3,atom19Memo17_2];norm_num [Nat.factorial]
theorem atom19Memo18_2 : atomPrice 18 2 = 479189163307404469915755163017872913803601414422 := by rw [atomPrice,atom19Memo17_4,atom19Memo17_3];norm_num [Nat.factorial]
theorem atom19Memo19_0 : atomPrice 19 0 = 479189163307404469915755163017872913803601414423 := by rw [atomPrice,atom19Memo18_2,atom19Memo18_1];norm_num [Nat.factorial]

def caps19 : ℕ → ℝ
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
  | 13 => 726349851639824776858150749015
  | 14 => 777416017114006813760862550085565
  | 15 => 964035423069632532186444323537508495
  | 16 => 1369661187404982831471901691838684523005
  | 17 => 2208522143132529911213231476111242460252695
  | 18 => 4009077499094159520251664781837947451204506765
  | _ => 8135787066837062454232857719608955263146092959215
theorem row19Memo0_1_13 : row denCap caps19 0 1 13 = 1452699703279649553716301498030 := by norm_num [row,denCap,atomCap,caps19]
theorem row19Memo0_1_14 : row denCap caps19 0 1 14 = 1554832034228013627521725100171130 := by norm_num [row,denCap,atomCap,caps19]
theorem row19Memo0_1_15 : row denCap caps19 0 1 15 = 1928070846139265064372888647075016990 := by norm_num [row,denCap,atomCap,caps19]
theorem row19Memo0_1_16 : row denCap caps19 0 1 16 = 2739322374809965662943803383677369046010 := by norm_num [row,denCap,atomCap,caps19]
theorem row19Memo0_1_17 : row denCap caps19 0 1 17 = 4417044286265059822426462952222484920505390 := by norm_num [row,denCap,atomCap,caps19]
theorem row19Memo0_1_18 : row denCap caps19 0 1 18 = 8018154998188319040503329563675894902409013530 := by norm_num [row,denCap,atomCap,caps19]
theorem row19Memo0_2_12 : row denCap caps19 0 2 12 = 7966557087481568825470440450 := by norm_num [row,denCap,atomCap,caps19]
theorem row19Memo0_2_13 : row denCap caps19 0 2 13 = 7263498516398247768581507490150 := by norm_num [row,denCap,atomCap,caps19]
theorem row19Memo0_2_14 : row denCap caps19 0 2 14 = 7774160171140068137608625500855650 := by norm_num [row,denCap,atomCap,caps19]
theorem row19Memo0_2_15 : row denCap caps19 0 2 15 = 9640354230696325321864443235375084950 := by norm_num [row,denCap,atomCap,caps19]
theorem row19Memo0_2_16 : row denCap caps19 0 2 16 = 13696611874049828314719016918386845230050 := by norm_num [row,denCap,atomCap,caps19]
theorem row19Memo0_2_17 : row denCap caps19 0 2 17 = 22085221431325299112132314761112424602526950 := by norm_num [row,denCap,atomCap,caps19]
theorem row19Memo0_3_11 : row denCap caps19 0 3 11 = 3379849742593235176354511730 := by norm_num [row,denCap,atomCap,caps19,atom_eq3]
theorem row19Memo0_3_12 : row denCap caps19 0 3 12 = 2585944430596517240747704970070 := by norm_num [row,denCap,atomCap,caps19,atom_eq3]
theorem row19Memo0_3_13 : row denCap caps19 0 3 13 = 2357731618422871225681557331302690 := by norm_num [row,denCap,atomCap,caps19,atom_eq3]
theorem row19Memo0_3_14 : row denCap caps19 0 3 14 = 2523492391552066117467759837577743990 := by norm_num [row,denCap,atomCap,caps19,atom_eq3]
theorem row19Memo0_3_15 : row denCap caps19 0 3 15 = 3129258983284027199477198274202752574770 := by norm_num [row,denCap,atomCap,caps19,atom_eq3]
theorem row19Memo0_3_16 : row denCap caps19 0 3 16 = 4445920214316574270957792891708369961674230 := by norm_num [row,denCap,atomCap,caps19,atom_eq3]
theorem row19Memo0_4_10 : row denCap caps19 0 4 10 = 432548887797547891267797270 := by norm_num [row,denCap,atomCap,caps19,atom_eq4]
theorem row19Memo0_4_11 : row denCap caps19 0 4 11 = 273268036212145471070097407730 := by norm_num [row,denCap,atomCap,caps19,atom_eq4]
theorem row19Memo0_4_12 : row denCap caps19 0 4 12 = 209079104138118781196941521434070 := by norm_num [row,denCap,atomCap,caps19,atom_eq4]
theorem row19Memo0_4_13 : row denCap caps19 0 4 13 = 190627613163465453387314231475990690 := by norm_num [row,denCap,atomCap,caps19,atom_eq4]
theorem row19Memo0_4_14 : row denCap caps19 0 4 14 = 204029724027502632244283332819756191990 := by norm_num [row,denCap,atomCap,caps19,atom_eq4]
theorem row19Memo0_4_15 : row denCap caps19 0 4 15 = 253007240642932779542203566935124954478770 := by norm_num [row,denCap,atomCap,caps19,atom_eq4]
theorem row19Memo0_5_9 : row denCap caps19 0 5 9 = 110100640307393018486550690 := by norm_num [row,denCap,atomCap,caps19,atom_eq5]
theorem row19Memo0_5_10 : row denCap caps19 0 5 10 = 56538019037272130454468789270 := by norm_num [row,denCap,atomCap,caps19,atom_eq5]
theorem row19Memo0_5_11 : row denCap caps19 0 5 11 = 35718583192546672451781664415730 := by norm_num [row,denCap,atomCap,caps19,atom_eq5]
theorem row19Memo0_5_12 : row denCap caps19 0 5 12 = 27328514079059376114110396083706070 := by norm_num [row,denCap,atomCap,caps19,atom_eq5]
theorem row19Memo0_5_13 : row denCap caps19 0 5 13 = 24916738722745724577281738769145014690 := by norm_num [row,denCap,atomCap,caps19,atom_eq5]
theorem row19Memo0_5_14 : row denCap caps19 0 5 14 = 26668514812215676983566061917812525695990 := by norm_num [row,denCap,atomCap,caps19,atom_eq5]
theorem row19Memo0_6_8 : row denCap caps19 0 6 8 = 51347302457598278831972790 := by norm_num [row,denCap,atomCap,caps19,atom_eq6]
theorem row19Memo0_6_9 : row denCap caps19 0 6 9 = 21144265694969657072822742690 := by norm_num [row,denCap,atomCap,caps19,atom_eq6]
theorem row19Memo0_6_10 : row denCap caps19 0 6 10 = 10857837820504140243611630325270 := by norm_num [row,denCap,atomCap,caps19,atom_eq6]
theorem row19Memo0_6_11 : row denCap caps19 0 6 11 = 6859571489888705404789177046879730 := by norm_num [row,denCap,atomCap,caps19,atom_eq6]
theorem row19Memo0_6_12 : row denCap caps19 0 6 12 = 5248301564124052297982514851559482070 := by norm_num [row,denCap,atomCap,caps19,atom_eq6]
theorem row19Memo0_6_13 : row denCap caps19 0 6 13 = 4785132423707602371952002271843436406690 := by norm_num [row,denCap,atomCap,caps19,atom_eq6]
theorem row19Memo0_7_7 : row denCap caps19 0 7 7 = 41562756734991597690517170 := by norm_num [row,denCap,atomCap,caps19,atom_eq7]
theorem row19Memo0_7_8 : row denCap caps19 0 7 8 = 13606139563318012406664548790 := by norm_num [row,denCap,atomCap,caps19,atom_eq7]
theorem row19Memo0_7_9 : row denCap caps19 0 7 9 = 5602861615704261309073105878690 := by norm_num [row,denCap,atomCap,caps19,atom_eq7]
theorem row19Memo0_7_10 : row denCap caps19 0 7 10 = 2877137642501231498767611271413270 := by norm_num [row,denCap,atomCap,caps19,atom_eq7]
theorem row19Memo0_7_11 : row denCap caps19 0 7 11 = 1817666801738128284671252112957791730 := by norm_num [row,denCap,atomCap,caps19,atom_eq7]
theorem row19Memo0_7_12 : row denCap caps19 0 7 12 = 1390708374813272871688674152989906490070 := by norm_num [row,denCap,atomCap,caps19,atom_eq7]
theorem row19Memo0_8_6 : row denCap caps19 0 8 6 = 55953420014439979531618230 := by norm_num [row,denCap,atomCap,caps19,atom_eq8]
theorem row19Memo0_8_7 : row denCap caps19 0 8 7 = 14528268991692929343557269170 := by norm_num [row,denCap,atomCap,caps19,atom_eq8]
theorem row19Memo0_8_8 : row denCap caps19 0 8 8 = 4756028498657751886938479972790 := by norm_num [row,denCap,atomCap,caps19,atom_eq8]
theorem row19Memo0_8_9 : row denCap caps19 0 8 9 = 1958481271952117090251119350742690 := by norm_num [row,denCap,atomCap,caps19,atom_eq8]
theorem row19Memo0_8_10 : row denCap caps19 0 8 10 = 1005703973461220139079241031854325270 := by norm_num [row,denCap,atomCap,caps19,atom_eq8]
theorem row19Memo0_8_11 : row denCap caps19 0 8 11 = 635365753077905102148074990252822879730 := by norm_num [row,denCap,atomCap,caps19,atom_eq8]
theorem row19Memo0_9_5 : row denCap caps19 0 9 5 = 124403917692822496828607970 := by norm_num [row,denCap,atomCap,caps19,atom_eq9]
theorem row19Memo0_9_6 : row denCap caps19 0 9 6 = 24941750506295928107982178230 := by norm_num [row,denCap,atomCap,caps19,atom_eq9]
theorem row19Memo0_9_7 : row denCap caps19 0 9 7 = 6476109242038210863727439509170 := by norm_num [row,denCap,atomCap,caps19,atom_eq9]
theorem row19Memo0_9_8 : row denCap caps19 0 9 8 = 2120043353627740061813193194852790 := by norm_num [row,denCap,atomCap,caps19,atom_eq9]
theorem row19Memo0_9_9 : row denCap caps19 0 9 9 = 873011001716723458641177061438422690 := by norm_num [row,denCap,atomCap,caps19,atom_eq9]
theorem row19Memo0_9_10 : row denCap caps19 0 9 10 = 448301776420221419420251678707435765270 := by norm_num [row,denCap,atomCap,caps19,atom_eq9]
theorem row19Memo0_10_4 : row denCap caps19 0 10 4 = 482699700126590058114620310 := by norm_num [row,denCap,atomCap,caps19,atom_eq10]
theorem row19Memo0_10_5 : row denCap caps19 0 10 5 = 68871908720892101182627007970 := by norm_num [row,denCap,atomCap,caps19,atom_eq10]
theorem row19Memo0_10_6 : row denCap caps19 0 10 6 = 13808133988596931755455847778230 := by norm_num [row,denCap,atomCap,caps19,atom_eq10]
theorem row19Memo0_10_7 : row denCap caps19 0 10 7 = 3585272978986856281692299701909170 := by norm_num [row,denCap,atomCap,caps19,atom_eq10]
theorem row19Memo0_10_8 : row denCap caps19 0 10 8 = 1173688377691724732823149309623652790 := by norm_num [row,denCap,atomCap,caps19,atom_eq10]
theorem row19Memo0_10_9 : row denCap caps19 0 10 9 = 483312223100814215774286231088395222690 := by norm_num [row,denCap,atomCap,caps19,atom_eq10]
theorem row19Memo0_11_3 : row denCap caps19 0 11 3 = 2744386718303568345871005450 := by norm_num [row,denCap,atomCap,caps19,atom_eq11]
theorem row19Memo0_11_4 : row denCap caps19 0 11 4 = 324915621781027286395727420310 := by norm_num [row,denCap,atomCap,caps19,atom_eq11]
theorem row19Memo0_11_5 : row denCap caps19 0 11 5 = 46359173290197201833705020607970 := by norm_num [row,denCap,atomCap,caps19,atom_eq11]
theorem row19Memo0_11_6 : row denCap caps19 0 11 6 = 9294554024715802154388700110178230 := by norm_num [row,denCap,atomCap,caps19,atom_eq11]
theorem row19Memo0_11_7 : row denCap caps19 0 11 7 = 2413324886915669199060452399951509170 := by norm_num [row,denCap,atomCap,caps19,atom_eq11]
theorem row19Memo0_11_8 : row denCap caps19 0 11 8 = 790035065103337234361332164149738852790 := by norm_num [row,denCap,atomCap,caps19,atom_eq11]
theorem row19Memo0_12_2 : row denCap caps19 0 12 2 = 6603425393882310573199376526 := by norm_num [row,denCap,atomCap,caps19,atomMemo12_0]
theorem row19Memo0_12_3 : row denCap caps19 0 12 3 = 2207256080732883441597199005450 := by norm_num [row,denCap,atomCap,caps19,atomMemo12_0]
theorem row19Memo0_12_4 : row denCap caps19 0 12 4 = 261323222823565905033728437820310 := by norm_num [row,denCap,atomCap,caps19,atomMemo12_0]
theorem row19Memo0_12_5 : row denCap caps19 0 12 5 = 37285768241069905085979200265407970 := by norm_num [row,denCap,atomCap,caps19,atomMemo12_0]
theorem row19Memo0_12_6 : row denCap caps19 0 12 6 = 7475426386495486054989524758273378230 := by norm_num [row,denCap,atomCap,caps19,atomMemo12_0]
theorem row19Memo0_12_7 : row denCap caps19 0 12 7 = 1940989582809730730777949230770204309170 := by norm_num [row,denCap,atomCap,caps19,atomMemo12_0]
theorem row19Memo0_13_1 : row denCap caps19 0 13 1 = 154421077071821012405164057692 := by norm_num [row,denCap,atomCap,caps19,atomMemo13_0]
theorem row19Memo0_13_2 : row denCap caps19 0 13 2 = 6254053621408751002409144336526 := by norm_num [row,denCap,atomCap,caps19,atomMemo13_0]
theorem row19Memo0_13_3 : row denCap caps19 0 13 3 = 2090475330859776955434908431005450 := by norm_num [row,denCap,atomCap,caps19,atomMemo13_0]
theorem row19Memo0_13_4 : row denCap caps19 0 13 4 = 247497223118783088974783654735420310 := by norm_num [row,denCap,atomCap,caps19,atomMemo13_0]
theorem row19Memo0_13_5 : row denCap caps19 0 13 5 = 35313065566108311574614727507516607970 := by norm_num [row,denCap,atomCap,caps19,atomMemo13_0]
theorem row19Memo0_13_6 : row denCap caps19 0 13 6 = 7079919083715153988462744768461774178230 := by norm_num [row,denCap,atomCap,caps19,atomMemo13_0]
theorem row19Memo0_14_0 : row denCap caps19 0 14 0 = 85051941738655806477980322828846 := by norm_num [row,denCap,atomCap,caps19,atom19Memo14_0]
theorem row19Memo0_14_1 : row denCap caps19 0 14 1 = 170103883477311612955960645657692 := by norm_num [row,denCap,atomCap,caps19,atom19Memo14_0]
theorem row19Memo0_14_2 : row denCap caps19 0 14 2 = 6889207280831120324716406149136526 := by norm_num [row,denCap,atomCap,caps19,atom19Memo14_0]
theorem row19Memo0_14_3 : row denCap caps19 0 14 3 = 2302781322574105960391317240591005450 := by norm_num [row,denCap,atomCap,caps19,atom19Memo14_0]
theorem row19Memo0_14_4 : row denCap caps19 0 14 4 = 272632723464135107828068755123023420310 := by norm_num [row,denCap,atomCap,caps19,atom19Memo14_0]
theorem row19Memo0_14_5 : row denCap caps19 0 14 5 = 38899415184691128016554582645325372607970 := by norm_num [row,denCap,atomCap,caps19,atom19Memo14_0]
theorem row19Memo0_15_0 : row denCap caps19 0 15 0 = 107818643003243158655441982114828846 := by norm_num [row,denCap,atomCap,caps19,atom19Memo15_0]
theorem row19Memo0_15_1 : row denCap caps19 0 15 1 = 215637286006486317310883964229657692 := by norm_num [row,denCap,atomCap,caps19,atom19Memo15_0]
theorem row19Memo0_15_2 : row denCap caps19 0 15 2 = 8733310083262695851090800551301136526 := by norm_num [row,denCap,atomCap,caps19,atom19Memo15_0]
theorem row19Memo0_15_3 : row denCap caps19 0 15 3 = 2919189759312808520596091665758991005450 := by norm_num [row,denCap,atomCap,caps19,atom19Memo15_0]
theorem row19Memo0_15_4 : row denCap caps19 0 15 4 = 345611042867250896422639442039352143420310 := by norm_num [row,denCap,atomCap,caps19,atom19Memo15_0]
theorem row19Memo0_16_0 : row denCap caps19 0 16 0 = 155847160593203497790471105303202828846 := by norm_num [row,denCap,atomCap,caps19,atom19Memo16_0]
theorem row19Memo0_16_1 : row denCap caps19 0 16 1 = 311694321186406995580942210606405657692 := by norm_num [row,denCap,atomCap,caps19,atom19Memo16_0]
theorem row19Memo0_16_2 : row denCap caps19 0 16 2 = 12623620008049483321028159529559429136526 := by norm_num [row,denCap,atomCap,caps19,atom19Memo16_0]
theorem row19Memo0_16_3 : row denCap caps19 0 16 3 = 4219561873060984702677005176084216591005450 := by norm_num [row,denCap,atomCap,caps19,atom19Memo16_0]
theorem row19Memo0_17_0 : row denCap caps19 0 17 0 = 254792757786754279725532089310401186828846 := by norm_num [row,denCap,atomCap,caps19,atom19Memo17_0]
theorem row19Memo0_17_1 : row denCap caps19 0 17 1 = 509585515573508559451064178620802373657692 := by norm_num [row,denCap,atomCap,caps19,atom19Memo17_0]
theorem row19Memo0_17_2 : row denCap caps19 0 17 2 = 20638213380727096657768099234142496133136526 := by norm_num [row,denCap,atomCap,caps19,atom19Memo17_0]
theorem row19Memo0_18_0 : row denCap caps19 0 18 0 = 467793557113843940309964539719784747682828846 := by norm_num [row,denCap,atomCap,caps19,atom19Memo18_0]
theorem row19Memo0_18_1 : row denCap caps19 0 18 1 = 935587114227687880619929079439569495365657692 := by norm_num [row,denCap,atomCap,caps19,atom19Memo18_0]
theorem row19Memo0_19_0 : row denCap caps19 0 19 0 = 958378326614808939831510326035745827607202828846 := by norm_num [row,denCap,atomCap,caps19,atom19Memo19_0]
theorem row19Memo1_1_12 : row denCap caps19 1 1 12 = 1460666260367131122541771938480 := by rw [row,row19Memo0_2_12,row19Memo0_1_13];norm_num
theorem row19Memo1_1_13 : row denCap caps19 1 1 13 = 1562095532744411875290306607661280 := by rw [row,row19Memo0_2_13,row19Memo0_1_14];norm_num
theorem row19Memo1_1_14 : row denCap caps19 1 1 14 = 1935845006310405132510497272575872640 := by rw [row,row19Memo0_2_14,row19Memo0_1_15];norm_num
theorem row19Memo1_1_15 : row denCap caps19 1 1 15 = 2748962729040661988265667826912744130960 := by rw [row,row19Memo0_2_15,row19Memo0_1_16];norm_num
theorem row19Memo1_1_16 : row denCap caps19 1 1 16 = 4430740898139109650741181969140871765735440 := by rw [row,row19Memo0_2_16,row19Memo0_1_17];norm_num
theorem row19Memo1_1_17 : row denCap caps19 1 1 17 = 8040240219619644339615461878437007327011540480 := by rw [row,row19Memo0_2_17,row19Memo0_1_18];norm_num
theorem row19Memo1_2_11 : row denCap caps19 1 2 11 = 11346406830074804001824952180 := by rw [row,row19Memo0_3_11,row19Memo0_2_12];norm_num
theorem row19Memo1_2_12 : row denCap caps19 1 2 12 = 9849442946994765009329212460220 := by rw [row,row19Memo0_3_12,row19Memo0_2_13];norm_num
theorem row19Memo1_2_13 : row denCap caps19 1 2 13 = 10131891789562939363290182832158340 := by rw [row,row19Memo0_3_13,row19Memo0_2_14];norm_num
theorem row19Memo1_2_14 : row denCap caps19 1 2 14 = 12163846622248391439332203072952828940 := by rw [row,row19Memo0_3_14,row19Memo0_2_15];norm_num
theorem row19Memo1_2_15 : row denCap caps19 1 2 15 = 16825870857333855514196215192589597804820 := by rw [row,row19Memo0_3_15,row19Memo0_2_16];norm_num
theorem row19Memo1_2_16 : row denCap caps19 1 2 16 = 26531141645641873383090107652820794564201180 := by rw [row,row19Memo0_3_16,row19Memo0_2_17];norm_num
theorem row19Memo1_3_10 : row denCap caps19 1 3 10 = 3812398630390783067622309000 := by rw [row,row19Memo0_4_10,row19Memo0_3_11];norm_num
theorem row19Memo1_3_11 : row denCap caps19 1 3 11 = 2859212466808662711817802377800 := by rw [row,row19Memo0_4_11,row19Memo0_3_12];norm_num
theorem row19Memo1_3_12 : row denCap caps19 1 3 12 = 2566810722560990006878498852736760 := by rw [row,row19Memo0_4_12,row19Memo0_3_13];norm_num
theorem row19Memo1_3_13 : row denCap caps19 1 3 13 = 2714120004715531570855074069053734680 := by rw [row,row19Memo0_4_13,row19Memo0_3_14];norm_num
theorem row19Memo1_3_14 : row denCap caps19 1 3 14 = 3333288707311529831721481607022508766760 := by rw [row,row19Memo0_4_14,row19Memo0_3_15];norm_num
theorem row19Memo1_3_15 : row denCap caps19 1 3 15 = 4698927454959507050499996458643494916153000 := by rw [row,row19Memo0_4_15,row19Memo0_3_16];norm_num
theorem row19Memo1_4_9 : row denCap caps19 1 4 9 = 542649528104940909754347960 := by rw [row,row19Memo0_5_9,row19Memo0_4_10];norm_num
theorem row19Memo1_4_10 : row denCap caps19 1 4 10 = 329806055249417601524566197000 := by rw [row,row19Memo0_5_10,row19Memo0_4_11];norm_num
theorem row19Memo1_4_11 : row denCap caps19 1 4 11 = 244797687330665453648723185849800 := by rw [row,row19Memo0_5_11,row19Memo0_4_12];norm_num
theorem row19Memo1_4_12 : row denCap caps19 1 4 12 = 217956127242524829501424627559696760 := by rw [row,row19Memo0_5_12,row19Memo0_4_13];norm_num
theorem row19Memo1_4_13 : row denCap caps19 1 4 13 = 228946462750248356821565071588901206680 := by rw [row,row19Memo0_5_13,row19Memo0_4_14];norm_num
theorem row19Memo1_4_14 : row denCap caps19 1 4 14 = 279675755455148456525769628852937480174760 := by rw [row,row19Memo0_5_14,row19Memo0_4_15];norm_num
theorem row19Memo1_5_8 : row denCap caps19 1 5 8 = 161447942764991297318523480 := by rw [row,row19Memo0_6_8,row19Memo0_5_9];norm_num
theorem row19Memo1_5_9 : row denCap caps19 1 5 9 = 77682284732241787527291531960 := by rw [row,row19Memo0_6_9,row19Memo0_5_10];norm_num
theorem row19Memo1_5_10 : row denCap caps19 1 5 10 = 46576421013050812695393294741000 := by rw [row,row19Memo0_6_10,row19Memo0_5_11];norm_num
theorem row19Memo1_5_11 : row denCap caps19 1 5 11 = 34188085568948081518899573130585800 := by rw [row,row19Memo0_6_11,row19Memo0_5_12];norm_num
theorem row19Memo1_5_12 : row denCap caps19 1 5 12 = 30165040286869776875264253620704496760 := by rw [row,row19Memo0_6_12,row19Memo0_5_13];norm_num
theorem row19Memo1_5_13 : row denCap caps19 1 5 13 = 31453647235923279355518064189655962102680 := by rw [row,row19Memo0_6_13,row19Memo0_5_14];norm_num
theorem row19Memo1_6_7 : row denCap caps19 1 6 7 = 92910059192589876522489960 := by rw [row,row19Memo0_7_7,row19Memo0_6_8];norm_num
theorem row19Memo1_6_8 : row denCap caps19 1 6 8 = 34750405258287669479487291480 := by rw [row,row19Memo0_7_8,row19Memo0_6_9];norm_num
theorem row19Memo1_6_9 : row denCap caps19 1 6 9 = 16460699436208401552684736203960 := by rw [row,row19Memo0_7_9,row19Memo0_6_10];norm_num
theorem row19Memo1_6_10 : row denCap caps19 1 6 10 = 9736709132389936903556788318293000 := by rw [row,row19Memo0_7_10,row19Memo0_6_11];norm_num
theorem row19Memo1_6_11 : row denCap caps19 1 6 11 = 7065968365862180582653766964517273800 := by rw [row,row19Memo0_7_11,row19Memo0_6_12];norm_num
theorem row19Memo1_6_12 : row denCap caps19 1 6 12 = 6175840798520875243640676424833342896760 := by rw [row,row19Memo0_7_12,row19Memo0_6_13];norm_num
theorem row19Memo1_7_6 : row denCap caps19 1 7 6 = 97516176749431577222135400 := by rw [row,row19Memo0_8_6,row19Memo0_7_7];norm_num
theorem row19Memo1_7_7 : row denCap caps19 1 7 7 = 28134408555010941750221817960 := by rw [row,row19Memo0_8_7,row19Memo0_7_8];norm_num
theorem row19Memo1_7_8 : row denCap caps19 1 7 8 = 10358890114362013196011585851480 := by rw [row,row19Memo0_8_8,row19Memo0_7_9];norm_num
theorem row19Memo1_7_9 : row denCap caps19 1 7 9 = 4835618914453348589018730622155960 := by rw [row,row19Memo0_8_9,row19Memo0_7_10];norm_num
theorem row19Memo1_7_10 : row denCap caps19 1 7 10 = 2823370775199348423750493144812117000 := by rw [row,row19Memo0_8_10,row19Memo0_7_11];norm_num
theorem row19Memo1_7_11 : row denCap caps19 1 7 11 = 2026074127891177973836749143242729369800 := by rw [row,row19Memo0_8_11,row19Memo0_7_12];norm_num
theorem row19Memo1_8_5 : row denCap caps19 1 8 5 = 180357337707262476360226200 := by rw [row,row19Memo0_9_5,row19Memo0_8_6];norm_num
theorem row19Memo1_8_6 : row denCap caps19 1 8 6 = 39470019497988857451539447400 := by rw [row,row19Memo0_9_6,row19Memo0_8_7];norm_num
theorem row19Memo1_8_7 : row denCap caps19 1 8 7 = 11232137740695962750665919481960 := by rw [row,row19Memo0_9_7,row19Memo0_8_8];norm_num
theorem row19Memo1_8_8 : row denCap caps19 1 8 8 = 4078524625579857152064312545595480 := by rw [row,row19Memo0_9_8,row19Memo0_8_9];norm_num
theorem row19Memo1_8_9 : row denCap caps19 1 8 9 = 1878714975177943597720418093292747960 := by rw [row,row19Memo0_9_9,row19Memo0_8_10];norm_num
theorem row19Memo1_8_10 : row denCap caps19 1 8 10 = 1083667529498126521568326668960258645000 := by rw [row,row19Memo0_9_10,row19Memo0_8_11];norm_num
theorem row19Memo1_9_4 : row denCap caps19 1 9 4 = 607103617819412554943228280 := by rw [row,row19Memo0_10_4,row19Memo0_9_5];norm_num
theorem row19Memo1_9_5 : row denCap caps19 1 9 5 = 93813659227188029290609186200 := by rw [row,row19Memo0_10_5,row19Memo0_9_6];norm_num
theorem row19Memo1_9_6 : row denCap caps19 1 9 6 = 20284243230635142619183287287400 := by rw [row,row19Memo0_10_6,row19Memo0_9_7];norm_num
theorem row19Memo1_9_7 : row denCap caps19 1 9 7 = 5705316332614596343505492896761960 := by rw [row,row19Memo0_10_7,row19Memo0_9_8];norm_num
theorem row19Memo1_9_8 : row denCap caps19 1 9 8 = 2046699379408448191464326371062075480 := by rw [row,row19Memo0_10_8,row19Memo0_9_9];norm_num
theorem row19Memo1_9_9 : row denCap caps19 1 9 9 = 931613999521035635194537909795830987960 := by rw [row,row19Memo0_10_9,row19Memo0_9_10];norm_num
theorem row19Memo1_10_3 : row denCap caps19 1 10 3 = 3227086418430158403985625760 := by rw [row,row19Memo0_11_3,row19Memo0_10_4];norm_num
theorem row19Memo1_10_4 : row denCap caps19 1 10 4 = 393787530501919387578354428280 := by rw [row,row19Memo0_11_4,row19Memo0_10_5];norm_num
theorem row19Memo1_10_5 : row denCap caps19 1 10 5 = 60167307278794133589160868386200 := by rw [row,row19Memo0_11_5,row19Memo0_10_6];norm_num
theorem row19Memo1_10_6 : row denCap caps19 1 10 6 = 12879827003702658436080999812087400 := by rw [row,row19Memo0_11_6,row19Memo0_10_7];norm_num
theorem row19Memo1_10_7 : row denCap caps19 1 10 7 = 3587013264607393931883601709575161960 := by rw [row,row19Memo0_11_7,row19Memo0_10_8];norm_num
theorem row19Memo1_10_8 : row denCap caps19 1 10 8 = 1273347288204151450135618395238134075480 := by rw [row,row19Memo0_11_8,row19Memo0_10_9];norm_num
theorem row19Memo1_11_2 : row denCap caps19 1 11 2 = 9347812112185878919070381976 := by rw [row,row19Memo0_12_2,row19Memo0_11_3];norm_num
theorem row19Memo1_11_3 : row denCap caps19 1 11 3 = 2532171702513910727992926425760 := by rw [row,row19Memo0_12_3,row19Memo0_11_4];norm_num
theorem row19Memo1_11_4 : row denCap caps19 1 11 4 = 307682396113763106867433458428280 := by rw [row,row19Memo0_12_4,row19Memo0_11_5];norm_num
theorem row19Memo1_11_5 : row denCap caps19 1 11 5 = 46580322265785707240367900375586200 := by rw [row,row19Memo0_12_5,row19Memo0_11_6];norm_num
theorem row19Memo1_11_6 : row denCap caps19 1 11 6 = 9888751273411155254049977158224887400 := by rw [row,row19Memo0_12_6,row19Memo0_11_7];norm_num
theorem row19Memo1_11_7 : row denCap caps19 1 11 7 = 2731024647913067965139281394919943161960 := by rw [row,row19Memo0_12_7,row19Memo0_11_8];norm_num
theorem row19Memo1_12_1 : row denCap caps19 1 12 1 = 161024502465703322978363434218 := by rw [row,row19Memo0_13_1,row19Memo0_12_2];norm_num
theorem row19Memo1_12_2 : row denCap caps19 1 12 2 = 8461309702141634444006343341976 := by rw [row,row19Memo0_13_2,row19Memo0_12_3];norm_num
theorem row19Memo1_12_3 : row denCap caps19 1 12 3 = 2351798553683342860468636868825760 := by rw [row,row19Memo0_13_3,row19Memo0_12_4];norm_num
theorem row19Memo1_12_4 : row denCap caps19 1 12 4 = 284782991359852994060762855000828280 := by rw [row,row19Memo0_13_4,row19Memo0_12_5];norm_num
theorem row19Memo1_12_5 : row denCap caps19 1 12 5 = 42788491952603797629604252265789986200 := by rw [row,row19Memo0_13_5,row19Memo0_12_6];norm_num
theorem row19Memo1_12_6 : row denCap caps19 1 12 6 = 9020908666524884719240693999231978487400 := by rw [row,row19Memo0_13_6,row19Memo0_12_7];norm_num
theorem row19Memo1_13_0 : row denCap caps19 1 13 0 = 85206362815727627490385486886538 := by rw [row,row19Memo0_14_0,row19Memo0_13_1];norm_num
theorem row19Memo1_13_1 : row denCap caps19 1 13 1 = 176357937098720363958369789994218 := by rw [row,row19Memo0_14_1,row19Memo0_13_2];norm_num
theorem row19Memo1_13_2 : row denCap caps19 1 13 2 = 8979682611690897280151314580141976 := by rw [row,row19Memo0_14_2,row19Memo0_13_3];norm_num
theorem row19Memo1_13_3 : row denCap caps19 1 13 3 = 2550278545692889049366100895326425760 := by rw [row,row19Memo0_14_3,row19Memo0_13_4];norm_num
theorem row19Memo1_13_4 : row denCap caps19 1 13 4 = 307945789030243419402683482630540028280 := by rw [row,row19Memo0_14_4,row19Memo0_13_5];norm_num
theorem row19Memo1_13_5 : row denCap caps19 1 13 5 = 45979334268406282005017327413787146786200 := by rw [row,row19Memo0_14_5,row19Memo0_13_6];norm_num
theorem row19Memo1_14_0 : row denCap caps19 1 14 0 = 107988746886720470268397942760486538 := by rw [row,row19Memo0_15_0,row19Memo0_14_1];norm_num
theorem row19Memo1_14_1 : row denCap caps19 1 14 1 = 222526493287317437635600370378794218 := by rw [row,row19Memo0_15_1,row19Memo0_14_2];norm_num
theorem row19Memo1_14_2 : row denCap caps19 1 14 2 = 11036091405836801811482117791892141976 := by rw [row,row19Memo0_15_2,row19Memo0_14_3];norm_num
theorem row19Memo1_14_3 : row denCap caps19 1 14 3 = 3191822482776943628424160420882014425760 := by rw [row,row19Memo0_15_3,row19Memo0_14_4];norm_num
theorem row19Memo1_14_4 : row denCap caps19 1 14 4 = 384510458051942024439194024684677516028280 := by rw [row,row19Memo0_15_4,row19Memo0_14_5];norm_num
theorem row19Memo1_15_0 : row denCap caps19 1 15 0 = 156062797879209984107781989267432486538 := by rw [row,row19Memo0_16_0,row19Memo0_15_1];norm_num
theorem row19Memo1_15_1 : row denCap caps19 1 15 1 = 320427631269669691432033011157706794218 := by rw [row,row19Memo0_16_1,row19Memo0_15_2];norm_num
theorem row19Memo1_15_2 : row denCap caps19 1 15 2 = 15542809767362291841624251195318420141976 := by rw [row,row19Memo0_16_2,row19Memo0_15_3];norm_num
theorem row19Memo1_15_3 : row denCap caps19 1 15 3 = 4565172915928235599099644618123568734425760 := by rw [row,row19Memo0_16_3,row19Memo0_15_4];norm_num
theorem row19Memo1_16_0 : row denCap caps19 1 16 0 = 255104452107940686721113031521007592486538 := by rw [row,row19Memo0_17_0,row19Memo0_16_1];norm_num
theorem row19Memo1_16_1 : row denCap caps19 1 16 1 = 522209135581558042772092338150361802794218 := by rw [row,row19Memo0_17_1,row19Memo0_16_2];norm_num
theorem row19Memo1_16_2 : row denCap caps19 1 16 2 = 24857775253788081360445104410226712724141976 := by rw [row,row19Memo0_17_2,row19Memo0_16_3];norm_num
theorem row19Memo1_17_0 : row denCap caps19 1 17 0 = 468303142629417448869415603898405550056486538 := by rw [row,row19Memo0_18_0,row19Memo0_17_1];norm_num
theorem row19Memo1_17_1 : row denCap caps19 1 17 1 = 956225327608414977277697178673711991498794218 := by rw [row,row19Memo0_18_1,row19Memo0_17_2];norm_num
theorem row19Memo1_18_0 : row denCap caps19 1 18 0 = 959313913729036627712130255115185397102568486538 := by rw [row,row19Memo0_19_0,row19Memo0_18_1];norm_num
theorem row19Memo2_1_11 : row denCap caps19 2 1 11 = 1472012667197205926543596890660 := by rw [row,row19Memo1_2_11,row19Memo1_1_12];norm_num
theorem row19Memo2_1_12 : row denCap caps19 2 1 12 = 1571944975691406640299635820121500 := by rw [row,row19Memo1_2_12,row19Memo1_1_13];norm_num
theorem row19Memo2_1_13 : row denCap caps19 2 1 13 = 1945976898099968071873787455408030980 := by rw [row,row19Memo1_2_13,row19Memo1_1_14];norm_num
theorem row19Memo2_1_14 : row denCap caps19 2 1 14 = 2761126575662910379705000029985696959900 := by rw [row,row19Memo1_2_14,row19Memo1_1_15];norm_num
theorem row19Memo2_1_15 : row denCap caps19 2 1 15 = 4447566768996443506255378184333461363540260 := by rw [row,row19Memo1_2_15,row19Memo1_1_16];norm_num
theorem row19Memo2_1_16 : row denCap caps19 2 1 16 = 8066771361265286212998551986089828121575741660 := by rw [row,row19Memo1_2_16,row19Memo1_1_17];norm_num
theorem row19Memo2_2_10 : row denCap caps19 2 2 10 = 15158805460465587069447261180 := by rw [row,row19Memo1_3_10,row19Memo1_2_11];norm_num
theorem row19Memo2_2_11 : row denCap caps19 2 2 11 = 12708655413803427721147014838020 := by rw [row,row19Memo1_3_11,row19Memo1_2_12];norm_num
theorem row19Memo2_2_12 : row denCap caps19 2 2 12 = 12698702512123929370168681684895100 := by rw [row,row19Memo1_3_12,row19Memo1_2_13];norm_num
theorem row19Memo2_2_13 : row denCap caps19 2 2 13 = 14877966626963923010187277142006563620 := by rw [row,row19Memo1_3_13,row19Memo1_2_14];norm_num
theorem row19Memo2_2_14 : row denCap caps19 2 2 14 = 20159159564645385345917696799612106571580 := by rw [row,row19Memo1_3_14,row19Memo1_2_15];norm_num
theorem row19Memo2_2_15 : row denCap caps19 2 2 15 = 31230069100601380433590104111464289480354180 := by rw [row,row19Memo1_3_15,row19Memo1_2_16];norm_num
theorem row19Memo2_3_9 : row denCap caps19 2 3 9 = 4355048158495723977376656960 := by rw [row,row19Memo1_4_9,row19Memo1_3_10];norm_num
theorem row19Memo2_3_10 : row denCap caps19 2 3 10 = 3189018522058080313342368574800 := by rw [row,row19Memo1_4_10,row19Memo1_3_11];norm_num
theorem row19Memo2_3_11 : row denCap caps19 2 3 11 = 2811608409891655460527222038586560 := by rw [row,row19Memo1_4_11,row19Memo1_3_12];norm_num
theorem row19Memo2_3_12 : row denCap caps19 2 3 12 = 2932076131958056400356498696613431440 := by rw [row,row19Memo1_4_12,row19Memo1_3_13];norm_num
theorem row19Memo2_3_13 : row denCap caps19 2 3 13 = 3562235170061778188543046678611409973440 := by rw [row,row19Memo1_4_13,row19Memo1_3_14];norm_num
theorem row19Memo2_3_14 : row denCap caps19 2 3 14 = 4978603210414655507025766087496432396327760 := by rw [row,row19Memo1_4_14,row19Memo1_3_15];norm_num
theorem row19Memo2_4_8 : row denCap caps19 2 4 8 = 704097470869932207072871440 := by rw [row,row19Memo1_5_8,row19Memo1_4_9];norm_num
theorem row19Memo2_4_9 : row denCap caps19 2 4 9 = 407488339981659389051857728960 := by rw [row,row19Memo1_5_9,row19Memo1_4_10];norm_num
theorem row19Memo2_4_10 : row denCap caps19 2 4 10 = 291374108343716266344116480590800 := by rw [row,row19Memo1_5_10,row19Memo1_4_11];norm_num
theorem row19Memo2_4_11 : row denCap caps19 2 4 11 = 252144212811472911020324200690282560 := by rw [row,row19Memo1_5_11,row19Memo1_4_12];norm_num
theorem row19Memo2_4_12 : row denCap caps19 2 4 12 = 259111503037118133696829325209605703440 := by rw [row,row19Memo1_5_12,row19Memo1_4_13];norm_num
theorem row19Memo2_4_13 : row denCap caps19 2 4 13 = 311129402691071735881287693042593442277440 := by rw [row,row19Memo1_5_13,row19Memo1_4_14];norm_num
theorem row19Memo2_5_7 : row denCap caps19 2 5 7 = 254358001957581173841013440 := by rw [row,row19Memo1_6_7,row19Memo1_5_8];norm_num
theorem row19Memo2_5_8 : row denCap caps19 2 5 8 = 112432689990529457006778823440 := by rw [row,row19Memo1_6_8,row19Memo1_5_9];norm_num
theorem row19Memo2_5_9 : row denCap caps19 2 5 9 = 63037120449259214248078030944960 := by rw [row,row19Memo1_6_9,row19Memo1_5_10];norm_num
theorem row19Memo2_5_10 : row denCap caps19 2 5 10 = 43924794701338018422456361448878800 := by rw [row,row19Memo1_6_10,row19Memo1_5_11];norm_num
theorem row19Memo2_5_11 : row denCap caps19 2 5 11 = 37231008652731957457918020585221770560 := by rw [row,row19Memo1_6_11,row19Memo1_5_12];norm_num
theorem row19Memo2_5_12 : row denCap caps19 2 5 12 = 37629488034444154599158740614489304999440 := by rw [row,row19Memo1_6_12,row19Memo1_5_13];norm_num
theorem row19Memo2_6_6 : row denCap caps19 2 6 6 = 190426235942021453744625360 := by rw [row,row19Memo1_7_6,row19Memo1_6_7];norm_num
theorem row19Memo2_6_7 : row denCap caps19 2 6 7 = 62884813813298611229709109440 := by rw [row,row19Memo1_7_7,row19Memo1_6_8];norm_num
theorem row19Memo2_6_8 : row denCap caps19 2 6 8 = 26819589550570414748696322055440 := by rw [row,row19Memo1_7_8,row19Memo1_6_9];norm_num
theorem row19Memo2_6_9 : row denCap caps19 2 6 9 = 14572328046843285492575518940448960 := by rw [row,row19Memo1_7_9,row19Memo1_6_10];norm_num
theorem row19Memo2_6_10 : row denCap caps19 2 6 10 = 9889339141061529006404260109329390800 := by rw [row,row19Memo1_7_10,row19Memo1_6_11];norm_num
theorem row19Memo2_6_11 : row denCap caps19 2 6 11 = 8201914926412053217477425568076072266560 := by rw [row,row19Memo1_7_11,row19Memo1_6_12];norm_num
theorem row19Memo2_7_5 : row denCap caps19 2 7 5 = 277873514456694053582361600 := by rw [row,row19Memo1_8_5,row19Memo1_7_6];norm_num
theorem row19Memo2_7_6 : row denCap caps19 2 7 6 = 67604428052999799201761265360 := by rw [row,row19Memo1_8_6,row19Memo1_7_7];norm_num
theorem row19Memo2_7_7 : row denCap caps19 2 7 7 = 21591027855057975946677505333440 := by rw [row,row19Memo1_8_7,row19Memo1_7_8];norm_num
theorem row19Memo2_7_8 : row denCap caps19 2 7 8 = 8914143540033205741083043167751440 := by rw [row,row19Memo1_8_8,row19Memo1_7_9];norm_num
theorem row19Memo2_7_9 : row denCap caps19 2 7 9 = 4702085750377292021470911238104864960 := by rw [row,row19Memo1_8_9,row19Memo1_7_10];norm_num
theorem row19Memo2_7_10 : row denCap caps19 2 7 10 = 3109741657389304495405075812202988014800 := by rw [row,row19Memo1_8_10,row19Memo1_7_11];norm_num
theorem row19Memo2_8_4 : row denCap caps19 2 8 4 = 787460955526675031303454480 := by rw [row,row19Memo1_9_4,row19Memo1_8_5];norm_num
theorem row19Memo2_8_5 : row denCap caps19 2 8 5 = 133283678725176886742148633600 := by rw [row,row19Memo1_9_5,row19Memo1_8_6];norm_num
theorem row19Memo2_8_6 : row denCap caps19 2 8 6 = 31516380971331105369849206769360 := by rw [row,row19Memo1_9_6,row19Memo1_8_7];norm_num
theorem row19Memo2_8_7 : row denCap caps19 2 8 7 = 9783840958194453495569805442357440 := by rw [row,row19Memo1_9_7,row19Memo1_8_8];norm_num
theorem row19Memo2_8_8 : row denCap caps19 2 8 8 = 3925414354586391789184744464354823440 := by rw [row,row19Memo1_9_8,row19Memo1_8_9];norm_num
theorem row19Memo2_8_9 : row denCap caps19 2 8 9 = 2015281529019162156762864578756089632960 := by rw [row,row19Memo1_9_9,row19Memo1_8_10];norm_num
theorem row19Memo2_9_3 : row denCap caps19 2 9 3 = 3834190036249570958928854040 := by rw [row,row19Memo1_10_3,row19Memo1_9_4];norm_num
theorem row19Memo2_9_4 : row denCap caps19 2 9 4 = 487601189729107416868963614480 := by rw [row,row19Memo1_10_4,row19Memo1_9_5];norm_num
theorem row19Memo2_9_5 : row denCap caps19 2 9 5 = 80451550509429276208344155673600 := by rw [row,row19Memo1_10_5,row19Memo1_9_6];norm_num
theorem row19Memo2_9_6 : row denCap caps19 2 9 6 = 18585143336317254779586492708849360 := by rw [row,row19Memo1_10_6,row19Memo1_9_7];norm_num
theorem row19Memo2_9_7 : row denCap caps19 2 9 7 = 5633712644015842123347928080637237440 := by rw [row,row19Memo1_10_7,row19Memo1_9_8];norm_num
theorem row19Memo2_9_8 : row denCap caps19 2 9 8 = 2204961287725187085330156305033965063440 := by rw [row,row19Memo1_10_8,row19Memo1_9_9];norm_num
theorem row19Memo2_10_2 : row denCap caps19 2 10 2 = 12574898530616037323056007736 := by rw [row,row19Memo1_11_2,row19Memo1_10_3];norm_num
theorem row19Memo2_10_3 : row denCap caps19 2 10 3 = 2925959233015830115571280854040 := by rw [row,row19Memo1_11_3,row19Memo1_10_4];norm_num
theorem row19Memo2_10_4 : row denCap caps19 2 10 4 = 367849703392557240456594326814480 := by rw [row,row19Memo1_11_4,row19Memo1_10_5];norm_num
theorem row19Memo2_10_5 : row denCap caps19 2 10 5 = 59460149269488365676448900187673600 := by rw [row,row19Memo1_11_5,row19Memo1_10_6];norm_num
theorem row19Memo2_10_6 : row denCap caps19 2 10 6 = 13475764538018549185933578867800049360 := by rw [row,row19Memo1_11_6,row19Memo1_10_7];norm_num
theorem row19Memo2_10_7 : row denCap caps19 2 10 7 = 4004371936117219415274899790158077237440 := by rw [row,row19Memo1_11_7,row19Memo1_10_8];norm_num
theorem row19Memo2_11_1 : row denCap caps19 2 11 1 = 170372314577889201897433816194 := by rw [row,row19Memo1_12_1,row19Memo1_11_2];norm_num
theorem row19Memo2_11_2 : row denCap caps19 2 11 2 = 10993481404655545171999269767736 := by rw [row,row19Memo1_12_2,row19Memo1_11_3];norm_num
theorem row19Memo2_11_3 : row denCap caps19 2 11 3 = 2659480949797105967336070327254040 := by rw [row,row19Memo1_12_3,row19Memo1_11_4];norm_num
theorem row19Memo2_11_4 : row denCap caps19 2 11 4 = 331363313625638701301130755376414480 := by rw [row,row19Memo1_12_4,row19Memo1_11_5];norm_num
theorem row19Memo2_11_5 : row denCap caps19 2 11 5 = 52677243226014952883654229424014873600 := by rw [row,row19Memo1_12_5,row19Memo1_11_6];norm_num
theorem row19Memo2_11_6 : row denCap caps19 2 11 6 = 11751933314437952684379975394151921649360 := by rw [row,row19Memo1_12_6,row19Memo1_11_7];norm_num
theorem row19Memo2_12_0 : row denCap caps19 2 12 0 = 85367387318193330813363850320756 := by rw [row,row19Memo1_13_0,row19Memo1_12_1];norm_num
theorem row19Memo2_12_1 : row denCap caps19 2 12 1 = 184819246800861998402376133336194 := by rw [row,row19Memo1_13_1,row19Memo1_12_2];norm_num
theorem row19Memo2_12_2 : row denCap caps19 2 12 2 = 11331481165374240140619951448967736 := by rw [row,row19Memo1_13_2,row19Memo1_12_3];norm_num
theorem row19Memo2_12_3 : row denCap caps19 2 12 3 = 2835061537052742043426863750327254040 := by rw [row,row19Memo1_13_3,row19Memo1_12_4];norm_num
theorem row19Memo2_12_4 : row denCap caps19 2 12 4 = 350734280982847217032287734896330014480 := by rw [row,row19Memo1_13_4,row19Memo1_12_5];norm_num
theorem row19Memo2_12_5 : row denCap caps19 2 12 5 = 55000242934931166724258021413019125273600 := by rw [row,row19Memo1_13_5,row19Memo1_12_6];norm_num
theorem row19Memo2_13_0 : row denCap caps19 2 13 0 = 108165104823819190632356312550480756 := by rw [row,row19Memo1_14_0,row19Memo1_13_1];norm_num
theorem row19Memo2_13_1 : row denCap caps19 2 13 1 = 231506175899008334915751684958936194 := by rw [row,row19Memo1_14_1,row19Memo1_13_2];norm_num
theorem row19Memo2_13_2 : row denCap caps19 2 13 2 = 13586369951529690860848218687218567736 := by rw [row,row19Memo1_14_2,row19Memo1_13_3];norm_num
theorem row19Memo2_13_3 : row denCap caps19 2 13 3 = 3499768271807187047826843903512554454040 := by rw [row,row19Memo1_14_3,row19Memo1_13_4];norm_num
theorem row19Memo2_13_4 : row denCap caps19 2 13 4 = 430489792320348306444211352098464662814480 := by rw [row,row19Memo1_14_4,row19Memo1_13_5];norm_num
theorem row19Memo2_14_0 : row denCap caps19 2 14 0 = 156285324372497301545417589637811280756 := by rw [row,row19Memo1_15_0,row19Memo1_14_1];norm_num
theorem row19Memo2_14_1 : row denCap caps19 2 14 1 = 331463722675506493243515128949598936194 := by rw [row,row19Memo1_15_1,row19Memo1_14_2];norm_num
theorem row19Memo2_14_2 : row denCap caps19 2 14 2 = 18734632250139235470048411616200434567736 := by rw [row,row19Memo1_15_2,row19Memo1_14_3];norm_num
theorem row19Memo2_14_3 : row denCap caps19 2 14 3 = 4949683373980177623538838642808246250454040 := by rw [row,row19Memo1_15_3,row19Memo1_14_4];norm_num
theorem row19Memo2_15_0 : row denCap caps19 2 15 0 = 255424879739210356412545064532165299280756 := by rw [row,row19Memo1_16_0,row19Memo1_15_1];norm_num
theorem row19Memo2_15_1 : row denCap caps19 2 15 1 = 537751945348920334613716589345680222936194 := by rw [row,row19Memo1_16_1,row19Memo1_15_2];norm_num
theorem row19Memo2_15_2 : row denCap caps19 2 15 2 = 29422948169716316959544749028350281458567736 := by rw [row,row19Memo1_16_2,row19Memo1_15_3];norm_num
theorem row19Memo2_16_0 : row denCap caps19 2 16 0 = 468825351764999006912187696236555911859280756 := by rw [row,row19Memo1_17_0,row19Memo1_16_1];norm_num
theorem row19Memo2_16_1 : row denCap caps19 2 16 1 = 981083102862203058638142283083938704222936194 := by rw [row,row19Memo1_17_1,row19Memo1_16_2];norm_num
theorem row19Memo2_17_0 : row denCap caps19 2 17 0 = 960270139056645042689407952293859109094067280756 := by rw [row,row19Memo1_18_0,row19Memo1_17_1];norm_num
theorem row19Memo3_1_10 : row denCap caps19 3 1 10 = 1487171472657671513613044151840 := by rw [row,row19Memo2_2_10,row19Memo2_1_11];norm_num
theorem row19Memo3_1_11 : row denCap caps19 3 1 11 = 1584653631105210068020782834959520 := by rw [row,row19Memo2_2_11,row19Memo2_1_12];norm_num
theorem row19Memo3_1_12 : row denCap caps19 3 1 12 = 1958675600612092001243956137092926080 := by rw [row,row19Memo2_2_12,row19Memo2_1_13];norm_num
theorem row19Memo3_1_13 : row denCap caps19 3 1 13 = 2776004542289874302715187307127703523520 := by rw [row,row19Memo2_2_13,row19Memo2_1_14];norm_num
theorem row19Memo3_1_14 : row denCap caps19 3 1 14 = 4467725928561088891601295881133073470111840 := by rw [row,row19Memo2_2_14,row19Memo2_1_15];norm_num
theorem row19Memo3_1_15 : row denCap caps19 3 1 15 = 8098001430365887593432142090201292411056095840 := by rw [row,row19Memo2_2_15,row19Memo2_1_16];norm_num
theorem row19Memo3_2_9 : row denCap caps19 3 2 9 = 19513853618961311046823918140 := by rw [row,row19Memo2_3_9,row19Memo2_2_10];norm_num
theorem row19Memo3_2_10 : row denCap caps19 3 2 10 = 15897673935861508034489383412820 := by rw [row,row19Memo2_3_10,row19Memo2_2_11];norm_num
theorem row19Memo3_2_11 : row denCap caps19 3 2 11 = 15510310922015584830695903723481660 := by rw [row,row19Memo2_3_11,row19Memo2_2_12];norm_num
theorem row19Memo3_2_12 : row denCap caps19 3 2 12 = 17810042758921979410543775838619995060 := by rw [row,row19Memo2_3_12,row19Memo2_2_13];norm_num
theorem row19Memo3_2_13 : row denCap caps19 3 2 13 = 23721394734707163534460743478223516545020 := by rw [row,row19Memo2_3_13,row19Memo2_2_14];norm_num
theorem row19Memo3_2_14 : row denCap caps19 3 2 14 = 36208672311016035940615870198960721876681940 := by rw [row,row19Memo2_3_14,row19Memo2_2_15];norm_num
theorem row19Memo3_3_8 : row denCap caps19 3 3 8 = 5059145629365656184449528400 := by rw [row,row19Memo2_4_8,row19Memo2_3_9];norm_num
theorem row19Memo3_3_9 : row denCap caps19 3 3 9 = 3596506862039739702394226303760 := by rw [row,row19Memo2_4_9,row19Memo2_3_10];norm_num
theorem row19Memo3_3_10 : row denCap caps19 3 3 10 = 3102982518235371726871338519177360 := by rw [row,row19Memo2_4_10,row19Memo2_3_11];norm_num
theorem row19Memo3_3_11 : row denCap caps19 3 3 11 = 3184220344769529311376822897303714000 := by rw [row,row19Memo2_4_11,row19Memo2_3_12];norm_num
theorem row19Memo3_3_12 : row denCap caps19 3 3 12 = 3821346673098896322239876003821015676880 := by rw [row,row19Memo2_4_12,row19Memo2_3_13];norm_num
theorem row19Memo3_3_13 : row denCap caps19 3 3 13 = 5289732613105727242907053780539025838605200 := by rw [row,row19Memo2_4_13,row19Memo2_3_14];norm_num
theorem row19Memo3_4_7 : row denCap caps19 3 4 7 = 958455472827513380913884880 := by rw [row,row19Memo2_5_7,row19Memo2_4_8];norm_num
theorem row19Memo3_4_8 : row denCap caps19 3 4 8 = 519921029972188846058636552400 := by rw [row,row19Memo2_5_8,row19Memo2_4_9];norm_num
theorem row19Memo3_4_9 : row denCap caps19 3 4 9 = 354411228792975480592194511535760 := by rw [row,row19Memo2_5_9,row19Memo2_4_10];norm_num
theorem row19Memo3_4_10 : row denCap caps19 3 4 10 = 296069007512810929442780562139161360 := by rw [row,row19Memo2_5_10,row19Memo2_4_11];norm_num
theorem row19Memo3_4_11 : row denCap caps19 3 4 11 = 296342511689850091154747345794827474000 := by rw [row,row19Memo2_5_11,row19Memo2_4_12];norm_num
theorem row19Memo3_4_12 : row denCap caps19 3 4 12 = 348758890725515890480446433657082747276880 := by rw [row,row19Memo2_5_12,row19Memo2_4_13];norm_num
theorem row19Memo3_5_6 : row denCap caps19 3 5 6 = 444784237899602627585638800 := by rw [row,row19Memo2_6_6,row19Memo2_5_7];norm_num
theorem row19Memo3_5_7 : row denCap caps19 3 5 7 = 175317503803828068236487932880 := by rw [row,row19Memo2_6_7,row19Memo2_5_8];norm_num
theorem row19Memo3_5_8 : row denCap caps19 3 5 8 = 89856709999829628996774353000400 := by rw [row,row19Memo2_6_8,row19Memo2_5_9];norm_num
theorem row19Memo3_5_9 : row denCap caps19 3 5 9 = 58497122748181303915031880389327760 := by rw [row,row19Memo2_6_9,row19Memo2_5_10];norm_num
theorem row19Memo3_5_10 : row denCap caps19 3 5 10 = 47120347793793486464322280694551161360 := by rw [row,row19Memo2_6_10,row19Memo2_5_11];norm_num
theorem row19Memo3_5_11 : row denCap caps19 3 5 11 = 45831402960856207816636166182565377266000 := by rw [row,row19Memo2_6_11,row19Memo2_5_12];norm_num
theorem row19Memo3_6_5 : row denCap caps19 3 6 5 = 468299750398715507326986960 := by rw [row,row19Memo2_7_5,row19Memo2_6_6];norm_num
theorem row19Memo3_6_6 : row denCap caps19 3 6 6 = 130489241866298410431470374800 := by rw [row,row19Memo2_7_6,row19Memo2_6_7];norm_num
theorem row19Memo3_6_7 : row denCap caps19 3 6 7 = 48410617405628390695373827388880 := by rw [row,row19Memo2_7_7,row19Memo2_6_8];norm_num
theorem row19Memo3_6_8 : row denCap caps19 3 6 8 = 23486471586876491233658562108200400 := by rw [row,row19Memo2_7_8,row19Memo2_6_9];norm_num
theorem row19Memo3_6_9 : row denCap caps19 3 6 9 = 14591424891438821027875171347434255760 := by rw [row,row19Memo2_7_9,row19Memo2_6_10];norm_num
theorem row19Memo3_6_10 : row denCap caps19 3 6 10 = 11311656583801357712882501380279060281360 := by rw [row,row19Memo2_7_10,row19Memo2_6_11];norm_num
theorem row19Memo3_7_4 : row denCap caps19 3 7 4 = 1065334469983369084885816080 := by rw [row,row19Memo2_8_4,row19Memo2_7_5];norm_num
theorem row19Memo3_7_5 : row denCap caps19 3 7 5 = 200888106778176685943909898960 := by rw [row,row19Memo2_8_5,row19Memo2_7_6];norm_num
theorem row19Memo3_7_6 : row denCap caps19 3 7 6 = 53107408826389081316526712102800 := by rw [row,row19Memo2_8_6,row19Memo2_7_7];norm_num
theorem row19Memo3_7_7 : row denCap caps19 3 7 7 = 18697984498227659236652848610108880 := by rw [row,row19Memo2_8_7,row19Memo2_7_8];norm_num
theorem row19Memo3_7_8 : row denCap caps19 3 7 8 = 8627500104963683810655655702459688400 := by rw [row,row19Memo2_8_8,row19Memo2_7_9];norm_num
theorem row19Memo3_7_9 : row denCap caps19 3 7 9 = 5125023186408466652167940390959077647760 := by rw [row,row19Memo2_8_9,row19Memo2_7_10];norm_num
theorem row19Memo3_8_3 : row denCap caps19 3 8 3 = 4621650991776245990232308520 := by rw [row,row19Memo2_9_3,row19Memo2_8_4];norm_num
theorem row19Memo3_8_4 : row denCap caps19 3 8 4 = 620884868454284303611112248080 := by rw [row,row19Memo2_9_4,row19Memo2_8_5];norm_num
theorem row19Memo3_8_5 : row denCap caps19 3 8 5 = 111967931480760381578193362442960 := by rw [row,row19Memo2_9_5,row19Memo2_8_6];norm_num
theorem row19Memo3_8_6 : row denCap caps19 3 8 6 = 28368984294511708275156298151206800 := by rw [row,row19Memo2_9_6,row19Memo2_8_7];norm_num
theorem row19Memo3_8_7 : row denCap caps19 3 8 7 = 9559126998602233912532672544992060880 := by rw [row,row19Memo2_9_7,row19Memo2_8_8];norm_num
theorem row19Memo3_8_8 : row denCap caps19 3 8 8 = 4220242816744349242093020883790054696400 := by rw [row,row19Memo2_9_8,row19Memo2_8_9];norm_num
theorem row19Memo3_9_2 : row denCap caps19 3 9 2 = 16409088566865608281984861776 := by rw [row,row19Memo2_10_2,row19Memo2_9_3];norm_num
theorem row19Memo3_9_3 : row denCap caps19 3 9 3 = 3413560422744937532440244468520 := by rw [row,row19Memo2_10_3,row19Memo2_9_4];norm_num
theorem row19Memo3_9_4 : row denCap caps19 3 9 4 = 448301253901986516664938482488080 := by rw [row,row19Memo2_10_4,row19Memo2_9_5];norm_num
theorem row19Memo3_9_5 : row denCap caps19 3 9 5 = 78045292605805620456035392896522960 := by rw [row,row19Memo2_10_5,row19Memo2_9_6];norm_num
theorem row19Memo3_9_6 : row denCap caps19 3 9 6 = 19109477182034391309281506948437286800 := by rw [row,row19Memo2_10_6,row19Memo2_9_7];norm_num
theorem row19Memo3_9_7 : row denCap caps19 3 9 7 = 6209333223842406500605056095192042300880 := by rw [row,row19Memo2_10_7,row19Memo2_9_8];norm_num
theorem row19Memo3_10_1 : row denCap caps19 3 10 1 = 182947213108505239220489823930 := by rw [row,row19Memo2_11_1,row19Memo2_10_2];norm_num
theorem row19Memo3_10_2 : row denCap caps19 3 10 2 = 13919440637671375287570550621776 := by rw [row,row19Memo2_11_2,row19Memo2_10_3];norm_num
theorem row19Memo3_10_3 : row denCap caps19 3 10 3 = 3027330653189663207792664654068520 := by rw [row,row19Memo2_11_3,row19Memo2_10_4];norm_num
theorem row19Memo3_10_4 : row denCap caps19 3 10 4 = 390823462895127066977579655564088080 := by rw [row,row19Memo2_11_4,row19Memo2_10_5];norm_num
theorem row19Memo3_10_5 : row denCap caps19 3 10 5 = 66153007764033502069587808291814922960 := by rw [row,row19Memo2_11_5,row19Memo2_10_6];norm_num
theorem row19Memo3_10_6 : row denCap caps19 3 10 6 = 15756305250555172099654875184309998886800 := by rw [row,row19Memo2_11_6,row19Memo2_10_7];norm_num
theorem row19Memo3_11_0 : row denCap caps19 3 11 0 = 85537759632771220015261284136950 := by rw [row,row19Memo2_12_0,row19Memo2_11_1];norm_num
theorem row19Memo3_11_1 : row denCap caps19 3 11 1 = 195812728205517543574375403103930 := by rw [row,row19Memo2_12_1,row19Memo2_11_2];norm_num
theorem row19Memo3_11_2 : row denCap caps19 3 11 2 = 13990962115171346107956021776221776 := by rw [row,row19Memo2_12_2,row19Memo2_11_3];norm_num
theorem row19Memo3_11_3 : row denCap caps19 3 11 3 = 3166424850678380744727994505703668520 := by rw [row,row19Memo2_12_3,row19Memo2_11_4];norm_num
theorem row19Memo3_11_4 : row denCap caps19 3 11 4 = 403411524208862169915941964320344888080 := by rw [row,row19Memo2_12_4,row19Memo2_11_5];norm_num
theorem row19Memo3_11_5 : row denCap caps19 3 11 5 = 66752176249369119408637996807171046922960 := by rw [row,row19Memo2_12_5,row19Memo2_11_6];norm_num
theorem row19Memo3_12_0 : row denCap caps19 3 12 0 = 108349924070620052630758688683816950 := by rw [row,row19Memo2_13_0,row19Memo2_12_1];norm_num
theorem row19Memo3_12_1 : row denCap caps19 3 12 1 = 242837657064382575056371636407903930 := by rw [row,row19Memo2_13_1,row19Memo2_12_2];norm_num
theorem row19Memo3_12_2 : row denCap caps19 3 12 2 = 16421431488582432904275082437545821776 := by rw [row,row19Memo2_13_2,row19Memo2_12_3];norm_num
theorem row19Memo3_12_3 : row denCap caps19 3 12 3 = 3850502552790034264859131638408884468520 := by rw [row,row19Memo2_13_3,row19Memo2_12_4];norm_num
theorem row19Memo3_12_4 : row denCap caps19 3 12 4 = 485490035255279473168469373511483788088080 := by rw [row,row19Memo2_13_4,row19Memo2_12_5];norm_num
theorem row19Memo3_13_0 : row denCap caps19 3 13 0 = 156516830548396309880333341322770216950 := by rw [row,row19Memo2_14_0,row19Memo2_13_1];norm_num
theorem row19Memo3_13_1 : row denCap caps19 3 13 1 = 345050092627036184104363347636817503930 := by rw [row,row19Memo2_14_1,row19Memo2_13_2];norm_num
theorem row19Memo3_13_2 : row denCap caps19 3 13 2 = 22234400521946422517875255519712989021776 := by rw [row,row19Memo2_14_2,row19Memo2_13_3];norm_num
theorem row19Memo3_13_3 : row denCap caps19 3 13 3 = 5380173166300525929983049994906710913268520 := by rw [row,row19Memo2_14_3,row19Memo2_13_4];norm_num
theorem row19Memo3_14_0 : row denCap caps19 3 14 0 = 255756343461885862905788579661114898216950 := by rw [row,row19Memo2_15_0,row19Memo2_14_1];norm_num
theorem row19Memo3_14_1 : row denCap caps19 3 14 1 = 556486577599059570083765000961880657503930 := by rw [row,row19Memo2_15_1,row19Memo2_14_2];norm_num
theorem row19Memo3_14_2 : row denCap caps19 3 14 2 = 34372631543696494583083587671158527709021776 := by rw [row,row19Memo2_15_2,row19Memo2_14_3];norm_num
theorem row19Memo3_15_0 : row denCap caps19 3 15 0 = 469363103710347927246801412825901592082216950 := by rw [row,row19Memo2_16_0,row19Memo2_15_1];norm_num
theorem row19Memo3_15_1 : row denCap caps19 3 15 1 = 1010506051031919375597687032112288985681503930 := by rw [row,row19Memo2_16_1,row19Memo2_15_2];norm_num
theorem row19Memo3_16_0 : row denCap caps19 3 16 0 = 961251222159507245748046094576943047798290216950 := by rw [row,row19Memo2_17_0,row19Memo2_16_1];norm_num
theorem row19Memo4_1_9 : row denCap caps19 4 1 9 = 1506685326276632824659868069980 := by rw [row,row19Memo3_2_9,row19Memo3_1_10];norm_num
theorem row19Memo4_1_10 : row denCap caps19 4 1 10 = 1600551305041071576055272218372340 := by rw [row,row19Memo3_2_10,row19Memo3_1_11];norm_num
theorem row19Memo4_1_11 : row denCap caps19 4 1 11 = 1974185911534107586074652040816407740 := by rw [row,row19Memo3_2_11,row19Memo3_1_12];norm_num
theorem row19Memo4_1_12 : row denCap caps19 4 1 12 = 2793814585048796282125731082966323518580 := by rw [row,row19Memo3_2_12,row19Memo3_1_13];norm_num
theorem row19Memo4_1_13 : row denCap caps19 4 1 13 = 4491447323295796055135756624611296986656860 := by rw [row,row19Memo3_2_13,row19Memo3_1_14];norm_num
theorem row19Memo4_1_14 : row denCap caps19 4 1 14 = 8134210102676903629372757960400253132932777780 := by rw [row,row19Memo3_2_14,row19Memo3_1_15];norm_num
theorem row19Memo4_2_8 : row denCap caps19 4 2 8 = 24572999248326967231273446540 := by rw [row,row19Memo3_3_8,row19Memo3_2_9];norm_num
theorem row19Memo4_2_9 : row denCap caps19 4 2 9 = 19494180797901247736883609716580 := by rw [row,row19Memo3_3_9,row19Memo3_2_10];norm_num
theorem row19Memo4_2_10 : row denCap caps19 4 2 10 = 18613293440250956557567242242659020 := by rw [row,row19Memo3_3_10,row19Memo3_2_11];norm_num
theorem row19Memo4_2_11 : row denCap caps19 4 2 11 = 20994263103691508721920598735923709060 := by rw [row,row19Memo3_3_11,row19Memo3_2_12];norm_num
theorem row19Memo4_2_12 : row denCap caps19 4 2 12 = 27542741407806059856700619482044532221900 := by rw [row,row19Memo3_3_12,row19Memo3_2_13];norm_num
theorem row19Memo4_2_13 : row denCap caps19 4 2 13 = 41498404924121763183522923979499747715287140 := by rw [row,row19Memo3_3_13,row19Memo3_2_14];norm_num
theorem row19Memo4_3_7 : row denCap caps19 4 3 7 = 6017601102193169565363413280 := by rw [row,row19Memo3_4_7,row19Memo3_3_8];norm_num
theorem row19Memo4_3_8 : row denCap caps19 4 3 8 = 4116427892011928548452862856160 := by rw [row,row19Memo3_4_8,row19Memo3_3_9];norm_num
theorem row19Memo4_3_9 : row denCap caps19 4 3 9 = 3457393747028347207463533030713120 := by rw [row,row19Memo3_4_9,row19Memo3_3_10];norm_num
theorem row19Memo4_3_10 : row denCap caps19 4 3 10 = 3480289352282340240819603459442875360 := by rw [row,row19Memo3_4_10,row19Memo3_3_11];norm_num
theorem row19Memo4_3_11 : row denCap caps19 4 3 11 = 4117689184788746413394623349615843150880 := by rw [row,row19Memo3_4_11,row19Memo3_3_12];norm_num
theorem row19Memo4_3_12 : row denCap caps19 4 3 12 = 5638491503831243133387500214196108585882080 := by rw [row,row19Memo3_4_12,row19Memo3_3_13];norm_num
theorem row19Memo4_4_6 : row denCap caps19 4 4 6 = 1403239710727116008499523680 := by rw [row,row19Memo3_5_6,row19Memo3_4_7];norm_num
theorem row19Memo4_4_7 : row denCap caps19 4 4 7 = 695238533776016914295124485280 := by rw [row,row19Memo3_5_7,row19Memo3_4_8];norm_num
theorem row19Memo4_4_8 : row denCap caps19 4 4 8 = 444267938792805109588968864536160 := by rw [row,row19Memo3_5_8,row19Memo3_4_9];norm_num
theorem row19Memo4_4_9 : row denCap caps19 4 4 9 = 354566130260992233357812442528489120 := by rw [row,row19Memo3_5_9,row19Memo3_4_10];norm_num
theorem row19Memo4_4_10 : row denCap caps19 4 4 10 = 343462859483643577619069626489378635360 := by rw [row,row19Memo3_5_10,row19Memo3_4_11];norm_num
theorem row19Memo4_4_11 : row denCap caps19 4 4 11 = 394590293686372098297082599839648124542880 := by rw [row,row19Memo3_5_11,row19Memo3_4_12];norm_num
theorem row19Memo4_5_5 : row denCap caps19 4 5 5 = 913083988298318134912625760 := by rw [row,row19Memo3_6_5,row19Memo3_5_6];norm_num
theorem row19Memo4_5_6 : row denCap caps19 4 5 6 = 305806745670126478667958307680 := by rw [row,row19Memo3_6_6,row19Memo3_5_7];norm_num
theorem row19Memo4_5_7 : row denCap caps19 4 5 7 = 138267327405458019692148180389280 := by rw [row,row19Memo3_6_7,row19Memo3_5_8];norm_num
theorem row19Memo4_5_8 : row denCap caps19 4 5 8 = 81983594335057795148690442497528160 := by rw [row,row19Memo3_6_8,row19Memo3_5_9];norm_num
theorem row19Memo4_5_9 : row denCap caps19 4 5 9 = 61711772685232307492197452041985417120 := by rw [row,row19Memo3_6_9,row19Memo3_5_10];norm_num
theorem row19Memo4_5_10 : row denCap caps19 4 5 10 = 57143059544657565529518667562844437547360 := by rw [row,row19Memo3_6_10,row19Memo3_5_11];norm_num
theorem row19Memo4_6_4 : row denCap caps19 4 6 4 = 1533634220382084592212803040 := by rw [row,row19Memo3_7_4,row19Memo3_6_5];norm_num
theorem row19Memo4_6_5 : row denCap caps19 4 6 5 = 331377348644475096375380273760 := by rw [row,row19Memo3_7_5,row19Memo3_6_6];norm_num
theorem row19Memo4_6_6 : row denCap caps19 4 6 6 = 101518026232017472011900539491680 := by rw [row,row19Memo3_7_6,row19Memo3_6_7];norm_num
theorem row19Memo4_6_7 : row denCap caps19 4 6 7 = 42184456085104150470311410718309280 := by rw [row,row19Memo3_7_7,row19Memo3_6_8];norm_num
theorem row19Memo4_6_8 : row denCap caps19 4 6 8 = 23218924996402504838530827049893944160 := by rw [row,row19Memo3_7_8,row19Memo3_6_9];norm_num
theorem row19Memo4_6_9 : row denCap caps19 4 6 9 = 16436679770209824365050441771238137929120 := by rw [row,row19Memo3_7_9,row19Memo3_6_10];norm_num
theorem row19Memo4_7_3 : row denCap caps19 4 7 3 = 5686985461759615075118124600 := by rw [row,row19Memo3_8_3,row19Memo3_7_4];norm_num
theorem row19Memo4_7_4 : row denCap caps19 4 7 4 = 821772975232460989555022147040 := by rw [row,row19Memo3_8_4,row19Memo3_7_5];norm_num
theorem row19Memo4_7_5 : row denCap caps19 4 7 5 = 165075340307149462894720074545760 := by rw [row,row19Memo3_8_5,row19Memo3_7_6];norm_num
theorem row19Memo4_7_6 : row denCap caps19 4 7 6 = 47066968792739367511809146761315680 := by rw [row,row19Memo3_8_6,row19Memo3_7_7];norm_num
theorem row19Memo4_7_7 : row denCap caps19 4 7 7 = 18186627103565917723188328247451749280 := by rw [row,row19Memo3_8_7,row19Memo3_7_8];norm_num
theorem row19Memo4_7_8 : row denCap caps19 4 7 8 = 9345266003152815894260961274749132344160 := by rw [row,row19Memo3_8_8,row19Memo3_7_9];norm_num
theorem row19Memo4_8_2 : row denCap caps19 4 8 2 = 21030739558641854272217170296 := by rw [row,row19Memo3_9_2,row19Memo3_8_3];norm_num
theorem row19Memo4_8_3 : row denCap caps19 4 8 3 = 4034445291199221836051356716600 := by rw [row,row19Memo3_9_3,row19Memo3_8_4];norm_num
theorem row19Memo4_8_4 : row denCap caps19 4 8 4 = 560269185382746898243131844931040 := by rw [row,row19Memo3_9_4,row19Memo3_8_5];norm_num
theorem row19Memo4_8_5 : row denCap caps19 4 8 5 = 106414276900317328731191691047729760 := by rw [row,row19Memo3_9_5,row19Memo3_8_6];norm_num
theorem row19Memo4_8_6 : row denCap caps19 4 8 6 = 28668604180636625221814179493429347680 := by rw [row,row19Memo3_9_6,row19Memo3_8_7];norm_num
theorem row19Memo4_8_7 : row denCap caps19 4 8 7 = 10429576040586755742698076978982096997280 := by rw [row,row19Memo3_9_7,row19Memo3_8_8];norm_num
theorem row19Memo4_9_1 : row denCap caps19 4 9 1 = 199356301675370847502474685706 := by rw [row,row19Memo3_10_1,row19Memo3_9_2];norm_num
theorem row19Memo4_9_2 : row denCap caps19 4 9 2 = 17333001060416312820010795090296 := by rw [row,row19Memo3_10_2,row19Memo3_9_3];norm_num
theorem row19Memo4_9_3 : row denCap caps19 4 9 3 = 3475631907091649724457603136556600 := by rw [row,row19Memo3_10_3,row19Memo3_9_4];norm_num
theorem row19Memo4_9_4 : row denCap caps19 4 9 4 = 468868755500932687433615048460611040 := by rw [row,row19Memo3_10_4,row19Memo3_9_5];norm_num
theorem row19Memo4_9_5 : row denCap caps19 4 9 5 = 85262484946067893378869315240252209760 := by rw [row,row19Memo3_10_5,row19Memo3_9_6];norm_num
theorem row19Memo4_9_6 : row denCap caps19 4 9 6 = 21965638474397578600259931279502041187680 := by rw [row,row19Memo3_10_6,row19Memo3_9_7];norm_num
theorem row19Memo4_10_0 : row denCap caps19 4 10 0 = 85720706845879725254481773960880 := by rw [row,row19Memo3_11_0,row19Memo3_10_1];norm_num
theorem row19Memo4_10_1 : row denCap caps19 4 10 1 = 209732168843188918861945953725706 := by rw [row,row19Memo3_11_1,row19Memo3_10_2];norm_num
theorem row19Memo4_10_2 : row denCap caps19 4 10 2 = 17018292768361009315748686430290296 := by rw [row,row19Memo3_11_2,row19Memo3_10_3];norm_num
theorem row19Memo4_10_3 : row denCap caps19 4 10 3 = 3557248313573507811705574161267756600 := by rw [row,row19Memo3_11_3,row19Memo3_10_4];norm_num
theorem row19Memo4_10_4 : row denCap caps19 4 10 4 = 469564531972895671985529772612159811040 := by rw [row,row19Memo3_11_4,row19Memo3_10_5];norm_num
theorem row19Memo4_10_5 : row denCap caps19 4 10 5 = 82508481499924291508292871991481045809760 := by rw [row,row19Memo3_11_5,row19Memo3_10_6];norm_num
theorem row19Memo4_11_0 : row denCap caps19 4 11 0 = 108545736798825570174333064086920880 := by rw [row,row19Memo3_12_0,row19Memo3_11_1];norm_num
theorem row19Memo4_11_1 : row denCap caps19 4 11 1 = 256828619179553921164327658184125706 := by rw [row,row19Memo3_12_1,row19Memo3_11_2];norm_num
theorem row19Memo4_11_2 : row denCap caps19 4 11 2 = 19587856339260813649003076943249490296 := by rw [row,row19Memo3_12_2,row19Memo3_11_3];norm_num
theorem row19Memo4_11_3 : row denCap caps19 4 11 3 = 4253914076998896434775073602729229356600 := by rw [row,row19Memo3_12_3,row19Memo3_11_4];norm_num
theorem row19Memo4_11_4 : row denCap caps19 4 11 4 = 552242211504648592577107370318654835011040 := by rw [row,row19Memo3_12_4,row19Memo3_11_5];norm_num
theorem row19Memo4_12_0 : row denCap caps19 4 12 0 = 156759668205460692455389712959178120880 := by rw [row,row19Memo3_13_0,row19Memo3_12_1];norm_num
theorem row19Memo4_12_1 : row denCap caps19 4 12 1 = 361471524115618617008638430074363325706 := by rw [row,row19Memo3_13_1,row19Memo3_12_2];norm_num
theorem row19Memo4_12_2 : row denCap caps19 4 12 2 = 26084903074736456782734387158121873490296 := by rw [row,row19Memo3_13_2,row19Memo3_12_3];norm_num
theorem row19Memo4_12_3 : row denCap caps19 4 12 3 = 5865663201555805403151519368418194701356600 := by rw [row,row19Memo3_13_3,row19Memo3_12_4];norm_num
theorem row19Memo4_13_0 : row denCap caps19 4 13 0 = 256101393554512899089892943008751715720880 := by rw [row,row19Memo3_14_0,row19Memo3_13_1];norm_num
theorem row19Memo4_13_1 : row denCap caps19 4 13 1 = 578720978121005992601640256481593646525706 := by rw [row,row19Memo3_14_1,row19Memo3_13_2];norm_num
theorem row19Memo4_13_2 : row denCap caps19 4 13 2 = 39752804709997020513066637666065238622290296 := by rw [row,row19Memo3_14_2,row19Memo3_13_3];norm_num
theorem row19Memo4_14_0 : row denCap caps19 4 14 0 = 469919590287946986816885177826863472739720880 := by rw [row,row19Memo3_15_0,row19Memo3_14_1];norm_num
theorem row19Memo4_14_1 : row denCap caps19 4 14 1 = 1044878682575615870180770619783447513390525706 := by rw [row,row19Memo3_15_1,row19Memo3_14_2];norm_num
theorem row19Memo4_15_0 : row denCap caps19 4 15 0 = 962261728210539165123643781609055336783971720880 := by rw [row,row19Memo3_16_0,row19Memo3_15_1];norm_num
theorem row19Memo5_1_8 : row denCap caps19 5 1 8 = 1531258325524959791891141516520 := by rw [row,row19Memo4_2_8,row19Memo4_1_9];norm_num
theorem row19Memo5_1_9 : row denCap caps19 5 1 9 = 1620045485838972823792155828088920 := by rw [row,row19Memo4_2_9,row19Memo4_1_10];norm_num
theorem row19Memo5_1_10 : row denCap caps19 5 1 10 = 1992799204974358542632219283059066760 := by rw [row,row19Memo4_2_10,row19Memo4_1_11];norm_num
theorem row19Memo5_1_11 : row denCap caps19 5 1 11 = 2814808848152487790847651681702247227640 := by rw [row,row19Memo4_2_11,row19Memo4_1_12];norm_num
theorem row19Memo5_1_12 : row denCap caps19 5 1 12 = 4518990064703602114992457244093341518878760 := by rw [row,row19Memo4_2_12,row19Memo4_1_13];norm_num
theorem row19Memo5_1_13 : row denCap caps19 5 1 13 = 8175708507601025392556280884379752880648064920 := by rw [row,row19Memo4_2_13,row19Memo4_1_14];norm_num
theorem row19Memo5_2_7 : row denCap caps19 5 2 7 = 30590600350520136796636859820 := by rw [row,row19Memo4_3_7,row19Memo4_2_8];norm_num
theorem row19Memo5_2_8 : row denCap caps19 5 2 8 = 23610608689913176285336472572740 := by rw [row,row19Memo4_3_8,row19Memo4_2_9];norm_num
theorem row19Memo5_2_9 : row denCap caps19 5 2 9 = 22070687187279303765030775273372140 := by rw [row,row19Memo4_3_9,row19Memo4_2_10];norm_num
theorem row19Memo5_2_10 : row denCap caps19 5 2 10 = 24474552455973848962740202195366584420 := by rw [row,row19Memo4_3_10,row19Memo4_2_11];norm_num
theorem row19Memo5_2_11 : row denCap caps19 5 2 11 = 31660430592594806270095242831660375372780 := by rw [row,row19Memo4_3_11,row19Memo4_2_12];norm_num
theorem row19Memo5_2_12 : row denCap caps19 5 2 12 = 47136896427953006316910424193695856301169220 := by rw [row,row19Memo4_3_12,row19Memo4_2_13];norm_num
theorem row19Memo5_3_6 : row denCap caps19 5 3 6 = 7420840812920285573862936960 := by rw [row,row19Memo4_4_6,row19Memo4_3_7];norm_num
theorem row19Memo5_3_7 : row denCap caps19 5 3 7 = 4811666425787945462747987341440 := by rw [row,row19Memo4_4_7,row19Memo4_3_8];norm_num
theorem row19Memo5_3_8 : row denCap caps19 5 3 8 = 3901661685821152317052501895249280 := by rw [row,row19Memo4_4_8,row19Memo4_3_9];norm_num
theorem row19Memo5_3_9 : row denCap caps19 5 3 9 = 3834855482543332474177415901971364480 := by rw [row,row19Memo4_4_9,row19Memo4_3_10];norm_num
theorem row19Memo5_3_10 : row denCap caps19 5 3 10 = 4461152044272389991013692976105221786240 := by rw [row,row19Memo4_4_10,row19Memo4_3_11];norm_num
theorem row19Memo5_3_11 : row denCap caps19 5 3 11 = 6033081797517615231684582814035756710424960 := by rw [row,row19Memo4_4_11,row19Memo4_3_12];norm_num
theorem row19Memo5_4_5 : row denCap caps19 5 4 5 = 2316323699025434143412149440 := by rw [row,row19Memo4_5_5,row19Memo4_4_6];norm_num
theorem row19Memo5_4_6 : row denCap caps19 5 4 6 = 1001045279446143392963082792960 := by rw [row,row19Memo4_5_6,row19Memo4_4_7];norm_num
theorem row19Memo5_4_7 : row denCap caps19 5 4 7 = 582535266198263129281117044925440 := by rw [row,row19Memo4_5_7,row19Memo4_4_8];norm_num
theorem row19Memo5_4_8 : row denCap caps19 5 4 8 = 436549724596050028506502885026017280 := by rw [row,row19Memo4_5_8,row19Memo4_4_9];norm_num
theorem row19Memo5_4_9 : row denCap caps19 5 4 9 = 405174632168875885111267078531364052480 := by rw [row,row19Memo4_5_9,row19Memo4_4_10];norm_num
theorem row19Memo5_4_10 : row denCap caps19 5 4 10 = 451733353231029663826601267402492562090240 := by rw [row,row19Memo4_5_10,row19Memo4_4_11];norm_num
theorem row19Memo5_5_4 : row denCap caps19 5 5 4 = 2446718208680402727125428800 := by rw [row,row19Memo4_6_4,row19Memo4_5_5];norm_num
theorem row19Memo5_5_5 : row denCap caps19 5 5 5 = 637184094314601575043338581440 := by rw [row,row19Memo4_6_5,row19Memo4_5_6];norm_num
theorem row19Memo5_5_6 : row denCap caps19 5 5 6 = 239785353637475491704048719880960 := by rw [row,row19Memo4_6_6,row19Memo4_5_7];norm_num
theorem row19Memo5_5_7 : row denCap caps19 5 5 7 = 124168050420161945619001853215837440 := by rw [row,row19Memo4_6_7,row19Memo4_5_8];norm_num
theorem row19Memo5_5_8 : row denCap caps19 5 5 8 = 84930697681634812330728279091879361280 := by rw [row,row19Memo4_6_8,row19Memo4_5_9];norm_num
theorem row19Memo5_5_9 : row denCap caps19 5 5 9 = 73579739314867389894569109334082575476480 := by rw [row,row19Memo4_6_9,row19Memo4_5_10];norm_num
theorem row19Memo5_6_3 : row denCap caps19 5 6 3 = 7220619682141699667330927640 := by rw [row,row19Memo4_7_3,row19Memo4_6_4];norm_num
theorem row19Memo5_6_4 : row denCap caps19 5 6 4 = 1153150323876936085930402420800 := by rw [row,row19Memo4_7_4,row19Memo4_6_5];norm_num
theorem row19Memo5_6_5 : row denCap caps19 5 6 5 = 266593366539166934906620614037440 := by rw [row,row19Memo4_7_5,row19Memo4_6_6];norm_num
theorem row19Memo5_6_6 : row denCap caps19 5 6 6 = 89251424877843517982120557479624960 := by rw [row,row19Memo4_7_6,row19Memo4_6_7];norm_num
theorem row19Memo5_6_7 : row denCap caps19 5 6 7 = 41405552099968422561719155297345693440 := by rw [row,row19Memo4_7_7,row19Memo4_6_8];norm_num
theorem row19Memo5_6_8 : row denCap caps19 5 6 8 = 25781945773362640259311403045987270273280 := by rw [row,row19Memo4_7_8,row19Memo4_6_9];norm_num
theorem row19Memo5_7_2 : row denCap caps19 5 7 2 = 26717725020401469347335294896 := by rw [row,row19Memo4_8_2,row19Memo4_7_3];norm_num
theorem row19Memo5_7_3 : row denCap caps19 5 7 3 = 4856218266431682825606378863640 := by rw [row,row19Memo4_8_3,row19Memo4_7_4];norm_num
theorem row19Memo5_7_4 : row denCap caps19 5 7 4 = 725344525689896361137851919476800 := by rw [row,row19Memo4_8_4,row19Memo4_7_5];norm_num
theorem row19Memo5_7_5 : row denCap caps19 5 7 5 = 153481245693056696243000837809045440 := by rw [row,row19Memo4_8_5,row19Memo4_7_6];norm_num
theorem row19Memo5_7_6 : row denCap caps19 5 7 6 = 46855231284202542945002507740881096960 := by rw [row,row19Memo4_8_6,row19Memo4_7_7];norm_num
theorem row19Memo5_7_7 : row denCap caps19 5 7 7 = 19774842043739571636959038253731229341440 := by rw [row,row19Memo4_8_7,row19Memo4_7_8];norm_num
theorem row19Memo5_8_1 : row denCap caps19 5 8 1 = 220387041234012701774691856002 := by rw [row,row19Memo4_9_1,row19Memo4_8_2];norm_num
theorem row19Memo5_8_2 : row denCap caps19 5 8 2 = 21367446351615534656062151806896 := by rw [row,row19Memo4_9_2,row19Memo4_8_3];norm_num
theorem row19Memo5_8_3 : row denCap caps19 5 8 3 = 4035901092474396622700734981487640 := by rw [row,row19Memo4_9_3,row19Memo4_8_4];norm_num
theorem row19Memo5_8_4 : row denCap caps19 5 8 4 = 575283032401250016164806739508340800 := by rw [row,row19Memo4_9_4,row19Memo4_8_5];norm_num
theorem row19Memo5_8_5 : row denCap caps19 5 8 5 = 113931089126704518600683494733681557440 := by rw [row,row19Memo4_9_5,row19Memo4_8_6];norm_num
theorem row19Memo5_8_6 : row denCap caps19 5 8 6 = 32395214514984334342958008258484138184960 := by rw [row,row19Memo4_9_6,row19Memo4_8_7];norm_num
theorem row19Memo5_9_0 : row denCap caps19 5 9 0 = 85920063147555096101984248646586 := by rw [row,row19Memo4_10_0,row19Memo4_9_1];norm_num
theorem row19Memo5_9_1 : row denCap caps19 5 9 1 = 227065169903605231681956748816002 := by rw [row,row19Memo4_10_1,row19Memo4_9_2];norm_num
theorem row19Memo5_9_2 : row denCap caps19 5 9 2 = 20493924675452659040206289566846896 := by rw [row,row19Memo4_10_2,row19Memo4_9_3];norm_num
theorem row19Memo5_9_3 : row denCap caps19 5 9 3 = 4026117069074440499139189209728367640 := by rw [row,row19Memo4_10_3,row19Memo4_9_4];norm_num
theorem row19Memo5_9_4 : row denCap caps19 5 9 4 = 554827016918963565364399087852412020800 := by rw [row,row19Memo4_10_4,row19Memo4_9_5];norm_num
theorem row19Memo5_9_5 : row denCap caps19 5 9 5 = 104474119974321870108552803270983086997440 := by rw [row,row19Memo4_10_5,row19Memo4_9_6];norm_num
theorem row19Memo5_10_0 : row denCap caps19 5 10 0 = 108755468967668759093195010040646586 := by rw [row,row19Memo4_11_0,row19Memo4_10_1];norm_num
theorem row19Memo5_10_1 : row denCap caps19 5 10 1 = 273846911947914930480076344614416002 := by rw [row,row19Memo4_11_1,row19Memo4_10_2];norm_num
theorem row19Memo5_10_2 : row denCap caps19 5 10 2 = 23145104652834321460708651104517246896 := by rw [row,row19Memo4_11_2,row19Memo4_10_3];norm_num
theorem row19Memo5_10_3 : row denCap caps19 5 10 3 = 4723478608971792106760603375341389167640 := by rw [row,row19Memo4_11_3,row19Memo4_10_4];norm_num
theorem row19Memo5_10_4 : row denCap caps19 5 10 4 = 634750693004572884085400242310135880820800 := by rw [row,row19Memo4_11_4,row19Memo4_10_5];norm_num
theorem row19Memo5_11_0 : row denCap caps19 5 11 0 = 157016496824640246376554040617362246586 := by rw [row,row19Memo4_12_0,row19Memo4_11_1];norm_num
theorem row19Memo5_11_1 : row denCap caps19 5 11 1 = 381059380454879430657641507017612816002 := by rw [row,row19Memo4_12_1,row19Memo4_11_2];norm_num
theorem row19Memo5_11_2 : row denCap caps19 5 11 2 = 30338817151735353217509460760851102846896 := by rw [row,row19Memo4_12_2,row19Memo4_11_3];norm_num
theorem row19Memo5_11_3 : row denCap caps19 5 11 3 = 6417905413060453995728626738736849536367640 := by rw [row,row19Memo4_12_3,row19Memo4_11_4];norm_num
theorem row19Memo5_12_0 : row denCap caps19 5 12 0 = 256462865078628517706901581438826079046586 := by rw [row,row19Memo4_13_0,row19Memo4_12_1];norm_num
theorem row19Memo5_12_1 : row denCap caps19 5 12 1 = 604805881195742449384374643639715520016002 := by rw [row,row19Memo4_13_1,row19Memo4_12_2];norm_num
theorem row19Memo5_12_2 : row denCap caps19 5 12 2 = 45618467911552825916218157034483433323646896 := by rw [row,row19Memo4_13_2,row19Memo4_12_3];norm_num
theorem row19Memo5_13_0 : row denCap caps19 5 13 0 = 470498311266067992809486818083345066386246586 := by rw [row,row19Memo4_14_0,row19Memo4_13_1];norm_num
theorem row19Memo5_13_1 : row denCap caps19 5 13 1 = 1084631487285612890693837257449512752012816002 := by rw [row,row19Memo4_14_1,row19Memo4_13_2];norm_num
theorem row19Memo5_14_0 : row denCap caps19 5 14 0 = 963306606893114780993824552228838784297362246586 := by rw [row,row19Memo4_15_0,row19Memo4_14_1];norm_num
theorem row19Memo6_1_7 : row denCap caps19 6 1 7 = 1561848925875479928687778376340 := by rw [row,row19Memo5_2_7,row19Memo5_1_8];norm_num
theorem row19Memo6_1_8 : row denCap caps19 6 1 8 = 1643656094528886000077492300661660 := by rw [row,row19Memo5_2_8,row19Memo5_1_9];norm_num
theorem row19Memo6_1_9 : row denCap caps19 6 1 9 = 2014869892161637846397250058332438900 := by rw [row,row19Memo5_2_9,row19Memo5_1_10];norm_num
theorem row19Memo6_1_10 : row denCap caps19 6 1 10 = 2839283400608461639810391883897613812060 := by rw [row,row19Memo5_2_10,row19Memo5_1_11];norm_num
theorem row19Memo6_1_11 : row denCap caps19 6 1 11 = 4550650495296196921262552486925001894251540 := by rw [row,row19Memo5_2_11,row19Memo5_1_12];norm_num
theorem row19Memo6_1_12 : row denCap caps19 6 1 12 = 8222845404028978398873191308573448736949234140 := by rw [row,row19Memo5_2_12,row19Memo5_1_13];norm_num
theorem row19Memo6_2_6 : row denCap caps19 6 2 6 = 38011441163440422370499796780 := by rw [row,row19Memo5_3_6,row19Memo5_2_7];norm_num
theorem row19Memo6_2_7 : row denCap caps19 6 2 7 = 28422275115701121748084459914180 := by rw [row,row19Memo5_3_7,row19Memo5_2_8];norm_num
theorem row19Memo6_2_8 : row denCap caps19 6 2 8 = 25972348873100456082083277168621420 := by rw [row,row19Memo5_3_8,row19Memo5_2_9];norm_num
theorem row19Memo6_2_9 : row denCap caps19 6 2 9 = 28309407938517181436917618097337948900 := by rw [row,row19Memo5_3_9,row19Memo5_2_10];norm_num
theorem row19Memo6_2_10 : row denCap caps19 6 2 10 = 36121582636867196261108935807765597159020 := by rw [row,row19Memo5_3_10,row19Memo5_2_11];norm_num
theorem row19Memo6_2_11 : row denCap caps19 6 2 11 = 53169978225470621548595007007731613011594180 := by rw [row,row19Memo5_3_11,row19Memo5_2_12];norm_num
theorem row19Memo6_3_5 : row denCap caps19 6 3 5 = 9737164511945719717275086400 := by rw [row,row19Memo5_4_5,row19Memo5_3_6];norm_num
theorem row19Memo6_3_6 : row denCap caps19 6 3 6 = 5812711705234088855711070134400 := by rw [row,row19Memo5_4_6,row19Memo5_3_7];norm_num
theorem row19Memo6_3_7 : row denCap caps19 6 3 7 = 4484196952019415446333618940174720 := by rw [row,row19Memo5_4_7,row19Memo5_3_8];norm_num
theorem row19Memo6_3_8 : row denCap caps19 6 3 8 = 4271405207139382502683918786997381760 := by rw [row,row19Memo5_4_8,row19Memo5_3_9];norm_num
theorem row19Memo6_3_9 : row denCap caps19 6 3 9 = 4866326676441265876124960054636585838720 := by rw [row,row19Memo5_4_9,row19Memo5_3_10];norm_num
theorem row19Memo6_3_10 : row denCap caps19 6 3 10 = 6484815150748644895511184081438249272515200 := by rw [row,row19Memo5_4_10,row19Memo5_3_11];norm_num
theorem row19Memo6_4_4 : row denCap caps19 6 4 4 = 4763041907705836870537578240 := by rw [row,row19Memo5_5_4,row19Memo5_4_5];norm_num
theorem row19Memo6_4_5 : row denCap caps19 6 4 5 = 1638229373760744968006421374400 := by rw [row,row19Memo5_5_5,row19Memo5_4_6];norm_num
theorem row19Memo6_4_6 : row denCap caps19 6 4 6 = 822320619835738620985165764806400 := by rw [row,row19Memo5_5_6,row19Memo5_4_7];norm_num
theorem row19Memo6_4_7 : row denCap caps19 6 4 7 = 560717775016211974125504738241854720 := by rw [row,row19Memo5_5_7,row19Memo5_4_8];norm_num
theorem row19Memo6_4_8 : row denCap caps19 6 4 8 = 490105329850510697441995357623243413760 := by rw [row,row19Memo5_5_8,row19Memo5_4_9];norm_num
theorem row19Memo6_4_9 : row denCap caps19 6 4 9 = 525313092545897053721170376736575137566720 := by rw [row,row19Memo5_5_9,row19Memo5_4_10];norm_num
theorem row19Memo6_5_3 : row denCap caps19 6 5 3 = 9667337890822102394456356440 := by rw [row,row19Memo5_6_3,row19Memo5_5_4];norm_num
theorem row19Memo6_5_4 : row denCap caps19 6 5 4 = 1790334418191537660973741002240 := by rw [row,row19Memo5_6_4,row19Memo5_5_5];norm_num
theorem row19Memo6_5_5 : row denCap caps19 6 5 5 = 506378720176642426610669333918400 := by rw [row,row19Memo5_6_5,row19Memo5_5_6];norm_num
theorem row19Memo6_5_6 : row denCap caps19 6 5 6 = 213419475298005463601122410695462400 := by rw [row,row19Memo5_6_6,row19Memo5_5_7];norm_num
theorem row19Memo6_5_7 : row denCap caps19 6 5 7 = 126336249781603234892447434389225054720 := by rw [row,row19Memo5_6_7,row19Memo5_5_8];norm_num
theorem row19Memo6_5_8 : row denCap caps19 6 5 8 = 99361685088230030153880512380069845749760 := by rw [row,row19Memo5_6_8,row19Memo5_5_9];norm_num
theorem row19Memo6_6_2 : row denCap caps19 6 6 2 = 33938344702543169014666222536 := by rw [row,row19Memo5_7_2,row19Memo5_6_3];norm_num
theorem row19Memo6_6_3 : row denCap caps19 6 6 3 = 6009368590308618911536781284440 := by rw [row,row19Memo5_7_3,row19Memo5_6_4];norm_num
theorem row19Memo6_6_4 : row denCap caps19 6 6 4 = 991937892229063296044472533514240 := by rw [row,row19Memo5_7_4,row19Memo5_6_5];norm_num
theorem row19Memo6_6_5 : row denCap caps19 6 6 5 = 242732670570900214225121395288670400 := by rw [row,row19Memo5_7_5,row19Memo5_6_6];norm_num
theorem row19Memo6_6_6 : row denCap caps19 6 6 6 = 88260783384170965506721663038226790400 := by rw [row,row19Memo5_7_6,row19Memo5_6_7];norm_num
theorem row19Memo6_6_7 : row denCap caps19 6 6 7 = 45556787817102211896270441299718499614720 := by rw [row,row19Memo5_7_7,row19Memo5_6_8];norm_num
theorem row19Memo6_7_1 : row denCap caps19 6 7 1 = 247104766254414171122027150898 := by rw [row,row19Memo5_8_1,row19Memo5_7_2];norm_num
theorem row19Memo6_7_2 : row denCap caps19 6 7 2 = 26223664618047217481668530670536 := by rw [row,row19Memo5_8_2,row19Memo5_7_3];norm_num
theorem row19Memo6_7_3 : row denCap caps19 6 7 3 = 4761245618164292983838586900964440 := by rw [row,row19Memo5_8_3,row19Memo5_7_4];norm_num
theorem row19Memo6_7_4 : row denCap caps19 6 7 4 = 728764278094306712407807577317386240 := by rw [row,row19Memo5_8_4,row19Memo5_7_5];norm_num
theorem row19Memo6_7_5 : row denCap caps19 6 7 5 = 160786320410907061545686002474562654400 := by rw [row,row19Memo5_8_5,row19Memo5_7_6];norm_num
theorem row19Memo6_7_6 : row denCap caps19 6 7 6 = 52170056558723905979917046512215367526400 := by rw [row,row19Memo5_8_6,row19Memo5_7_7];norm_num
theorem row19Memo6_8_0 : row denCap caps19 6 8 0 = 86140450188789108803758940502588 := by rw [row,row19Memo5_9_0,row19Memo5_8_1];norm_num
theorem row19Memo6_8_1 : row denCap caps19 6 8 1 = 248432616255220766338018900622898 := by rw [row,row19Memo5_9_1,row19Memo5_8_2];norm_num
theorem row19Memo6_8_2 : row denCap caps19 6 8 2 = 24529825767927055662907024548334536 := by rw [row,row19Memo5_9_2,row19Memo5_8_3];norm_num
theorem row19Memo6_8_3 : row denCap caps19 6 8 3 = 4601400101475690515303995949236708440 := by rw [row,row19Memo5_9_3,row19Memo5_8_4];norm_num
theorem row19Memo6_8_4 : row denCap caps19 6 8 4 = 668758106045668083965082582586093578240 := by rw [row,row19Memo5_9_4,row19Memo5_8_5];norm_num
theorem row19Memo6_8_5 : row denCap caps19 6 8 5 = 136869334489306204451510811529467225182400 := by rw [row,row19Memo5_9_5,row19Memo5_8_6];norm_num
theorem row19Memo6_9_0 : row denCap caps19 6 9 0 = 108982534137572364324876966789462588 := by rw [row,row19Memo5_10_0,row19Memo5_9_1];norm_num
theorem row19Memo6_9_1 : row denCap caps19 6 9 1 = 294340836623367589520282634181262898 := by rw [row,row19Memo5_10_1,row19Memo5_9_2];norm_num
theorem row19Memo6_9_2 : row denCap caps19 6 9 2 = 27171221721908761959847840314245614536 := by rw [row,row19Memo5_10_2,row19Memo5_9_3];norm_num
theorem row19Memo6_9_3 : row denCap caps19 6 9 3 = 5278305625890755672125002463193801188440 := by rw [row,row19Memo5_10_3,row19Memo5_9_4];norm_num
theorem row19Memo6_9_4 : row denCap caps19 6 9 4 = 739224812978894754193953045581118967818240 := by rw [row,row19Memo5_10_4,row19Memo5_9_5];norm_num
theorem row19Memo6_10_0 : row denCap caps19 6 10 0 = 157290343736588161307034116961976662588 := by rw [row,row19Memo5_11_0,row19Memo5_10_1];norm_num
theorem row19Memo6_10_1 : row denCap caps19 6 10 1 = 404204485107713752118350158122130062898 := by rw [row,row19Memo5_11_1,row19Memo5_10_2];norm_num
theorem row19Memo6_10_2 : row denCap caps19 6 10 2 = 35062295760707145324270064136192492014536 := by rw [row,row19Memo5_11_2,row19Memo5_10_3];norm_num
theorem row19Memo6_10_3 : row denCap caps19 6 10 3 = 7052656106065026879814026981046985417188440 := by rw [row,row19Memo5_11_3,row19Memo5_10_4];norm_num
theorem row19Memo6_11_0 : row denCap caps19 6 11 0 = 256843924459083397137559222945843691862588 := by rw [row,row19Memo5_12_0,row19Memo5_11_1];norm_num
theorem row19Memo6_11_1 : row denCap caps19 6 11 1 = 635144698347477802601884104400566622862898 := by rw [row,row19Memo5_12_1,row19Memo5_11_2];norm_num
theorem row19Memo6_11_2 : row denCap caps19 6 11 2 = 52036373324613279911946783773220282860014536 := by rw [row,row19Memo5_12_2,row19Memo5_11_3];norm_num
theorem row19Memo6_12_0 : row denCap caps19 6 12 0 = 471103117147263735258871192726984781906262588 := by rw [row,row19Memo5_13_0,row19Memo5_12_1];norm_num
theorem row19Memo6_12_1 : row denCap caps19 6 12 1 = 1130249955197165716610055414483996185336462898 := by rw [row,row19Memo5_13_1,row19Memo5_12_2];norm_num
theorem row19Memo6_13_0 : row denCap caps19 6 13 0 = 964391238380400393884518389486288297049375062588 := by rw [row,row19Memo5_14_0,row19Memo5_13_1];norm_num
theorem row19Memo7_1_6 : row denCap caps19 7 1 6 = 1599860367038920351058278173120 := by rw [row,row19Memo6_2_6,row19Memo6_1_7];norm_num
theorem row19Memo7_1_7 : row denCap caps19 7 1 7 = 1672078369644587121825576760575840 := by rw [row,row19Memo6_2_7,row19Memo6_1_8];norm_num
theorem row19Memo7_1_8 : row denCap caps19 7 1 8 = 2040842241034738302479333335501060320 := by rw [row,row19Memo6_2_8,row19Memo6_1_9];norm_num
theorem row19Memo7_1_9 : row denCap caps19 7 1 9 = 2867592808546978821247309501994951760960 := by rw [row,row19Memo6_2_9,row19Memo6_1_10];norm_num
theorem row19Memo7_1_10 : row denCap caps19 7 1 10 = 4586772077933064117523661422732767491410560 := by rw [row,row19Memo6_2_10,row19Memo6_1_11];norm_num
theorem row19Memo7_1_11 : row denCap caps19 7 1 11 = 8276015382254449020421786315581180349960828320 := by rw [row,row19Memo6_2_11,row19Memo6_1_12];norm_num
theorem row19Memo7_2_5 : row denCap caps19 7 2 5 = 47748605675386142087774883180 := by rw [row,row19Memo6_3_5,row19Memo6_2_6];norm_num
theorem row19Memo7_2_6 : row denCap caps19 7 2 6 = 34234986820935210603795530048580 := by rw [row,row19Memo6_3_6,row19Memo6_2_7];norm_num
theorem row19Memo7_2_7 : row denCap caps19 7 2 7 = 30456545825119871528416896108796140 := by rw [row,row19Memo6_3_7,row19Memo6_2_8];norm_num
theorem row19Memo7_2_8 : row denCap caps19 7 2 8 = 32580813145656563939601536884335330660 := by rw [row,row19Memo6_3_8,row19Memo6_2_9];norm_num
theorem row19Memo7_2_9 : row denCap caps19 7 2 9 = 40987909313308462137233895862402182997740 := by rw [row,row19Memo6_3_9,row19Memo6_2_10];norm_num
theorem row19Memo7_2_10 : row denCap caps19 7 2 10 = 59654793376219266444106191089169862284109380 := by rw [row,row19Memo6_3_10,row19Memo6_2_11];norm_num
theorem row19Memo7_3_4 : row denCap caps19 7 3 4 = 14500206419651556587812664640 := by rw [row,row19Memo6_4_4,row19Memo6_3_5];norm_num
theorem row19Memo7_3_5 : row denCap caps19 7 3 5 = 7450941078994833823717491508800 := by rw [row,row19Memo6_4_5,row19Memo6_3_6];norm_num
theorem row19Memo7_3_6 : row denCap caps19 7 3 6 = 5306517571855154067318784704981120 := by rw [row,row19Memo6_4_6,row19Memo6_3_7];norm_num
theorem row19Memo7_3_7 : row denCap caps19 7 3 7 = 4832122982155594476809423525239236480 := by rw [row,row19Memo6_4_7,row19Memo6_3_8];norm_num
theorem row19Memo7_3_8 : row denCap caps19 7 3 8 = 5356432006291776573566955412259829252480 := by rw [row,row19Memo6_4_8,row19Memo6_3_9];norm_num
theorem row19Memo7_3_9 : row denCap caps19 7 3 9 = 7010128243294541949232354458174824410081920 := by rw [row,row19Memo6_4_9,row19Memo6_3_10];norm_num
theorem row19Memo7_4_3 : row denCap caps19 7 4 3 = 14430379798527939264993934680 := by rw [row,row19Memo6_5_3,row19Memo6_4_4];norm_num
theorem row19Memo7_4_4 : row denCap caps19 7 4 4 = 3428563791952282628980162376640 := by rw [row,row19Memo6_5_4,row19Memo6_4_5];norm_num
theorem row19Memo7_4_5 : row denCap caps19 7 4 5 = 1328699340012381047595835098724800 := by rw [row,row19Memo6_5_5,row19Memo6_4_6];norm_num
theorem row19Memo7_4_6 : row denCap caps19 7 4 6 = 774137250314217437726627148937317120 := by rw [row,row19Memo6_5_6,row19Memo6_4_7];norm_num
theorem row19Memo7_4_7 : row denCap caps19 7 4 7 = 616441579632113932334442792012468468480 := by rw [row,row19Memo6_5_7,row19Memo6_4_8];norm_num
theorem row19Memo7_4_8 : row denCap caps19 7 4 8 = 624674777634127083875050889116644983316480 := by rw [row,row19Memo6_5_8,row19Memo6_4_9];norm_num
theorem row19Memo7_5_2 : row denCap caps19 7 5 2 = 43605682593365271409122578976 := by rw [row,row19Memo6_6_2,row19Memo6_5_3];norm_num
theorem row19Memo7_5_3 : row denCap caps19 7 5 3 = 7799703008500156572510522286680 := by rw [row,row19Memo6_6_3,row19Memo6_5_4];norm_num
theorem row19Memo7_5_4 : row denCap caps19 7 5 4 = 1498316612405705722655141867432640 := by rw [row,row19Memo6_6_4,row19Memo6_5_5];norm_num
theorem row19Memo7_5_5 : row denCap caps19 7 5 5 = 456152145868905677826243805984132800 := by rw [row,row19Memo6_6_5,row19Memo6_5_6];norm_num
theorem row19Memo7_5_6 : row denCap caps19 7 5 6 = 214597033165774200399169097427451845120 := by rw [row,row19Memo6_6_6,row19Memo6_5_7];norm_num
theorem row19Memo7_5_7 : row denCap caps19 7 5 7 = 144918472905332242050150953679788345364480 := by rw [row,row19Memo6_6_7,row19Memo6_5_8];norm_num
theorem row19Memo7_6_1 : row denCap caps19 7 6 1 = 281043110956957340136693373434 := by rw [row,row19Memo6_7_1,row19Memo6_6_2];norm_num
theorem row19Memo7_6_2 : row denCap caps19 7 6 2 = 32233033208355836393205311954976 := by rw [row,row19Memo6_7_2,row19Memo6_6_3];norm_num
theorem row19Memo7_6_3 : row denCap caps19 7 6 3 = 5753183510393356279883059434478680 := by rw [row,row19Memo6_7_3,row19Memo6_6_4];norm_num
theorem row19Memo7_6_4 : row denCap caps19 7 6 4 = 971496948665206926632928972606056640 := by rw [row,row19Memo6_7_4,row19Memo6_6_5];norm_num
theorem row19Memo7_6_5 : row denCap caps19 7 6 5 = 249047103795078027052407665512789444800 := by rw [row,row19Memo6_7_5,row19Memo6_6_6];norm_num
theorem row19Memo7_6_6 : row denCap caps19 7 6 6 = 97726844375826117876187487811933867141120 := by rw [row,row19Memo6_7_6,row19Memo6_6_7];norm_num
theorem row19Memo7_7_0 : row denCap caps19 7 7 0 = 86387554955043522974880967653486 := by rw [row,row19Memo6_8_0,row19Memo6_7_1];norm_num
theorem row19Memo7_7_1 : row denCap caps19 7 7 1 = 274656280873267983819687431293434 := by rw [row,row19Memo6_8_1,row19Memo6_7_2];norm_num
theorem row19Memo7_7_2 : row denCap caps19 7 7 2 = 29291071386091348646745611449298976 := by rw [row,row19Memo6_8_2,row19Memo6_7_3];norm_num
theorem row19Memo7_7_3 : row denCap caps19 7 7 3 = 5330164379569997227711803526554094680 := by rw [row,row19Memo6_8_3,row19Memo6_7_4];norm_num
theorem row19Memo7_7_4 : row denCap caps19 7 7 4 = 829544426456575145510768585060656232640 := by rw [row,row19Memo6_8_4,row19Memo6_7_5];norm_num
theorem row19Memo7_7_5 : row denCap caps19 7 7 5 = 189039391048030110431427858041682592708800 := by rw [row,row19Memo6_8_5,row19Memo6_7_6];norm_num
theorem row19Memo7_8_0 : row denCap caps19 7 8 0 = 109230966753827585091214985690085486 := by rw [row,row19Memo6_9_0,row19Memo6_8_1];norm_num
theorem row19Memo7_8_1 : row denCap caps19 7 8 1 = 318870662391294645183189658729597434 := by rw [row,row19Memo6_9_1,row19Memo6_8_2];norm_num
theorem row19Memo7_8_2 : row denCap caps19 7 8 2 = 31772621823384452475151836263482322976 := by rw [row,row19Memo6_9_2,row19Memo6_8_3];norm_num
theorem row19Memo7_8_3 : row denCap caps19 7 8 3 = 5947063731936423756090085045779894766680 := by rw [row,row19Memo6_9_3,row19Memo6_8_4];norm_num
theorem row19Memo7_8_4 : row denCap caps19 7 8 4 = 876094147468200958645463857110586193000640 := by rw [row,row19Memo6_9_4,row19Memo6_8_5];norm_num
theorem row19Memo7_9_0 : row denCap caps19 7 9 0 = 157584684573211528896554399596157925486 := by rw [row,row19Memo6_10_0,row19Memo6_9_1];norm_num
theorem row19Memo7_9_1 : row denCap caps19 7 9 1 = 431375706829622514078197998436375677434 := by rw [row,row19Memo6_10_1,row19Memo6_9_2];norm_num
theorem row19Memo7_9_2 : row denCap caps19 7 9 2 = 40340601386597900996395066599386293202976 := by rw [row,row19Memo6_10_2,row19Memo6_9_3];norm_num
theorem row19Memo7_9_3 : row denCap caps19 7 9 3 = 7791880919043921634007980026628104385006680 := by rw [row,row19Memo6_10_3,row19Memo6_9_4];norm_num
theorem row19Memo7_10_0 : row denCap caps19 7 10 0 = 257248128944191110889677573103965821925486 := by rw [row,row19Memo6_11_0,row19Memo6_10_1];norm_num
theorem row19Memo7_10_1 : row denCap caps19 7 10 1 = 670206994108184947926154168536759114877434 := by rw [row,row19Memo6_11_1,row19Memo6_10_2];norm_num
theorem row19Memo7_10_2 : row denCap caps19 7 10 2 = 59089029430678306791760810754267268277202976 := by rw [row,row19Memo6_11_2,row19Memo6_10_3];norm_num
theorem row19Memo7_11_0 : row denCap caps19 7 11 0 = 471738261845611213061473076831385348529125486 := by rw [row,row19Memo6_12_0,row19Memo6_11_1];norm_num
theorem row19Memo7_11_1 : row denCap caps19 7 11 1 = 1182286328521778996522002198257216468196477434 := by rw [row,row19Memo6_12_1,row19Memo6_11_2];norm_num
theorem row19Memo7_12_0 : row denCap caps19 7 12 0 = 965521488335597559601128444900772293234711525486 := by rw [row,row19Memo6_13_0,row19Memo6_12_1];norm_num
theorem row19Memo8_1_5 : row denCap caps19 8 1 5 = 1647608972714306493146053056300 := by rw [row,row19Memo7_2_5,row19Memo7_1_6];norm_num
theorem row19Memo8_1_6 : row denCap caps19 8 1 6 = 1706313356465522332429372290624420 := by rw [row,row19Memo7_2_6,row19Memo7_1_7];norm_num
theorem row19Memo8_1_7 : row denCap caps19 8 1 7 = 2071298786859858174007750231609856460 := by rw [row,row19Memo7_2_7,row19Memo7_1_8];norm_num
theorem row19Memo8_1_8 : row denCap caps19 8 1 8 = 2900173621692635385186911038879287091620 := by rw [row,row19Memo7_2_8,row19Memo7_1_9];norm_num
theorem row19Memo8_1_9 : row denCap caps19 8 1 9 = 4627759987246372579660895318595169674408300 := by rw [row,row19Memo7_2_9,row19Memo7_1_10];norm_num
theorem row19Memo8_1_10 : row denCap caps19 8 1 10 = 8335670175630668286865892506670350212244937700 := by rw [row,row19Memo7_2_10,row19Memo7_1_11];norm_num
theorem row19Memo8_2_4 : row denCap caps19 8 2 4 = 62248812095037698675587547820 := by rw [row,row19Memo7_3_4,row19Memo7_2_5];norm_num
theorem row19Memo8_2_5 : row denCap caps19 8 2 5 = 41685927899930044427513021557380 := by rw [row,row19Memo7_3_5,row19Memo7_2_6];norm_num
theorem row19Memo8_2_6 : row denCap caps19 8 2 6 = 35763063396975025595735680813777260 := by rw [row,row19Memo7_3_6,row19Memo7_2_7];norm_num
theorem row19Memo8_2_7 : row denCap caps19 8 2 7 = 37412936127812158416410960409574567140 := by rw [row,row19Memo7_3_7,row19Memo7_2_8];norm_num
theorem row19Memo8_2_8 : row denCap caps19 8 2 8 = 46344341319600238710800851274662012250220 := by rw [row,row19Memo7_3_8,row19Memo7_2_9];norm_num
theorem row19Memo8_2_9 : row denCap caps19 8 2 9 = 66664921619513808393338545547344686694191300 := by rw [row,row19Memo7_3_9,row19Memo7_2_10];norm_num
theorem row19Memo8_3_3 : row denCap caps19 8 3 3 = 28930586218179495852806599320 := by rw [row,row19Memo7_4_3,row19Memo7_3_4];norm_num
theorem row19Memo8_3_4 : row denCap caps19 8 3 4 = 10879504870947116452697653885440 := by rw [row,row19Memo7_4_4,row19Memo7_3_5];norm_num
theorem row19Memo8_3_5 : row denCap caps19 8 3 5 = 6635216911867535114914619803705920 := by rw [row,row19Memo7_4_5,row19Memo7_3_6];norm_num
theorem row19Memo8_3_6 : row denCap caps19 8 3 6 = 5606260232469811914536050674176553600 := by rw [row,row19Memo7_4_6,row19Memo7_3_7];norm_num
theorem row19Memo8_3_7 : row denCap caps19 8 3 7 = 5972873585923890505901398204272297720960 := by rw [row,row19Memo7_4_7,row19Memo7_3_8];norm_num
theorem row19Memo8_3_8 : row denCap caps19 8 3 8 = 7634803020928669033107405347291469393398400 := by rw [row,row19Memo7_4_8,row19Memo7_3_9];norm_num
theorem row19Memo8_4_2 : row denCap caps19 8 4 2 = 58036062391893210674116513656 := by rw [row,row19Memo7_5_2,row19Memo7_4_3];norm_num
theorem row19Memo8_4_3 : row denCap caps19 8 4 3 = 11228266800452439201490684663320 := by rw [row,row19Memo7_5_3,row19Memo7_4_4];norm_num
theorem row19Memo8_4_4 : row denCap caps19 8 4 4 = 2827015952418086770250976966157440 := by rw [row,row19Memo7_5_4,row19Memo7_4_5];norm_num
theorem row19Memo8_4_5 : row denCap caps19 8 4 5 = 1230289396183123115552870954921449920 := by rw [row,row19Memo7_5_5,row19Memo7_4_6];norm_num
theorem row19Memo8_4_6 : row denCap caps19 8 4 6 = 831038612797888132733611889439920313600 := by rw [row,row19Memo7_5_6,row19Memo7_4_7];norm_num
theorem row19Memo8_4_7 : row denCap caps19 8 4 7 = 769593250539459325925201842796433328680960 := by rw [row,row19Memo7_5_7,row19Memo7_4_8];norm_num
theorem row19Memo8_5_1 : row denCap caps19 8 5 1 = 324648793550322611545815952410 := by rw [row,row19Memo7_6_1,row19Memo7_5_2];norm_num
theorem row19Memo8_5_2 : row denCap caps19 8 5 2 = 40032736216855992965715834241656 := by rw [row,row19Memo7_6_2,row19Memo7_5_3];norm_num
theorem row19Memo8_5_3 : row denCap caps19 8 5 3 = 7251500122799062002538201301911320 := by rw [row,row19Memo7_6_3,row19Memo7_5_4];norm_num
theorem row19Memo8_5_4 : row denCap caps19 8 5 4 = 1427649094534112604459172778590189440 := by rw [row,row19Memo7_6_4,row19Memo7_5_5];norm_num
theorem row19Memo8_5_5 : row denCap caps19 8 5 5 = 463644136960852227451576762940241289920 := by rw [row,row19Memo7_6_5,row19Memo7_5_6];norm_num
theorem row19Memo8_5_6 : row denCap caps19 8 5 6 = 242645317281158359926338441491722212505600 := by rw [row,row19Memo7_6_6,row19Memo7_5_7];norm_num
theorem row19Memo8_6_0 : row denCap caps19 8 6 0 = 86668598066000480315017661026920 := by rw [row,row19Memo7_7_0,row19Memo7_6_1];norm_num
theorem row19Memo8_6_1 : row denCap caps19 8 6 1 = 306889314081623820212892743248410 := by rw [row,row19Memo7_7_1,row19Memo7_6_2];norm_num
theorem row19Memo8_6_2 : row denCap caps19 8 6 2 = 35044254896484704926628670883777656 := by rw [row,row19Memo7_7_2,row19Memo7_6_3];norm_num
theorem row19Memo8_6_3 : row denCap caps19 8 6 3 = 6301661328235204154344732499160151320 := by rw [row,row19Memo7_7_3,row19Memo7_6_4];norm_num
theorem row19Memo8_6_4 : row denCap caps19 8 6 4 = 1078591530251653172563176250573445677440 := by rw [row,row19Memo7_7_4,row19Memo7_6_5];norm_num
theorem row19Memo8_6_5 : row denCap caps19 8 6 5 = 286766235423856228307615345853616459849920 := by rw [row,row19Memo7_7_5,row19Memo7_6_6];norm_num
theorem row19Memo8_7_0 : row denCap caps19 8 7 0 = 109505623034700853075034673121378920 := by rw [row,row19Memo7_8_0,row19Memo7_7_1];norm_num
theorem row19Memo8_7_1 : row denCap caps19 8 7 1 = 348161733777385993829935270178896410 := by rw [row,row19Memo7_8_1,row19Memo7_7_2];norm_num
theorem row19Memo8_7_2 : row denCap caps19 8 7 2 = 37102786202954449702863639790036417656 := by rw [row,row19Memo7_8_2,row19Memo7_7_3];norm_num
theorem row19Memo8_7_3 : row denCap caps19 8 7 3 = 6776608158392998901600853630840550999320 := by rw [row,row19Memo7_8_3,row19Memo7_7_4];norm_num
theorem row19Memo8_7_4 : row denCap caps19 8 7 4 = 1065133538516231069076891715152268785709440 := by rw [row,row19Memo7_8_4,row19Memo7_7_5];norm_num
theorem row19Memo8_8_0 : row denCap caps19 8 8 0 = 157903555235602823541737589254887522920 := by rw [row,row19Memo7_9_0,row19Memo7_8_1];norm_num
theorem row19Memo8_8_1 : row denCap caps19 8 8 1 = 463148328653006966553349834699858000410 := by rw [row,row19Memo7_9_1,row19Memo7_8_2];norm_num
theorem row19Memo8_8_2 : row denCap caps19 8 8 2 = 46287665118534324752485151645166187969656 := by rw [row,row19Memo7_9_2,row19Memo7_8_3];norm_num
theorem row19Memo8_8_3 : row denCap caps19 8 8 3 = 8667975066512122592653443883738690578007320 := by rw [row,row19Memo7_9_3,row19Memo7_8_4];norm_num
theorem row19Memo8_9_0 : row denCap caps19 8 9 0 = 257679504651020733403755771102402197602920 := by rw [row,row19Memo7_10_0,row19Memo7_9_1];norm_num
theorem row19Memo8_9_1 : row denCap caps19 8 9 1 = 710547595494782848922549235136145408080410 := by rw [row,row19Memo7_10_1,row19Memo7_9_2];norm_num
theorem row19Memo8_9_2 : row denCap caps19 8 9 2 = 66880910349722228425768790780895372662209656 := by rw [row,row19Memo7_10_2,row19Memo7_9_3];norm_num
theorem row19Memo8_10_0 : row denCap caps19 8 10 0 = 472408468839719398009399230999922107644002920 := by rw [row,row19Memo7_11_0,row19Memo7_10_1];norm_num
theorem row19Memo8_10_1 : row denCap caps19 8 10 1 = 1241375357952457303313763009011483736473680410 := by rw [row,row19Memo7_11_1,row19Memo7_10_2];norm_num
theorem row19Memo8_11_0 : row denCap caps19 8 11 0 = 966703774664119338597650447099029509702908002920 := by rw [row,row19Memo7_12_0,row19Memo7_11_1];norm_num
theorem row19Memo9_1_4 : row denCap caps19 9 1 4 = 1709857784809344191821640604120 := by rw [row,row19Memo8_2_4,row19Memo8_1_5];norm_num
theorem row19Memo9_1_5 : row denCap caps19 9 1 5 = 1747999284365452376856885312181800 := by rw [row,row19Memo8_2_5,row19Memo8_1_6];norm_num
theorem row19Memo9_1_6 : row denCap caps19 9 1 6 = 2107061850256833199603485912423633720 := by rw [row,row19Memo8_2_6,row19Memo8_1_7];norm_num
theorem row19Memo9_1_7 : row denCap caps19 9 1 7 = 2937586557820447543603321999288861658760 := by rw [row,row19Memo8_2_7,row19Memo8_1_8];norm_num
theorem row19Memo9_1_8 : row denCap caps19 9 1 8 = 4674104328565972818371696169869831686658520 := by rw [row,row19Memo8_2_8,row19Memo8_1_9];norm_num
theorem row19Memo9_1_9 : row denCap caps19 9 1 9 = 8402335097250182095259231052217694898939129000 := by rw [row,row19Memo8_2_9,row19Memo8_1_10];norm_num
theorem row19Memo9_2_3 : row denCap caps19 9 2 3 = 91179398313217194528394147140 := by rw [row,row19Memo8_3_3,row19Memo8_2_4];norm_num
theorem row19Memo9_2_4 : row denCap caps19 9 2 4 = 52565432770877160880210675442820 := by rw [row,row19Memo8_3_4,row19Memo8_2_5];norm_num
theorem row19Memo9_2_5 : row denCap caps19 9 2 5 = 42398280308842560710650300617483180 := by rw [row,row19Memo8_3_5,row19Memo8_2_6];norm_num
theorem row19Memo9_2_6 : row denCap caps19 9 2 6 = 43019196360281970330947011083751120740 := by rw [row,row19Memo8_3_6,row19Memo8_2_7];norm_num
theorem row19Memo9_2_7 : row denCap caps19 9 2 7 = 52317214905524129216702249478934309971180 := by rw [row,row19Memo8_3_7,row19Memo8_2_8];norm_num
theorem row19Memo9_2_8 : row denCap caps19 9 2 8 = 74299724640442477426445950894636156087589700 := by rw [row,row19Memo8_3_8,row19Memo8_2_9];norm_num
theorem row19Memo9_3_2 : row denCap caps19 9 3 2 = 86966648610072706526923112976 := by rw [row,row19Memo8_4_2,row19Memo8_3_3];norm_num
theorem row19Memo9_3_3 : row denCap caps19 9 3 3 = 22107771671399555654188338548760 := by rw [row,row19Memo8_4_3,row19Memo8_3_4];norm_num
theorem row19Memo9_3_4 : row denCap caps19 9 3 4 = 9462232864285621885165596769863360 := by rw [row,row19Memo8_4_4,row19Memo8_3_5];norm_num
theorem row19Memo9_3_5 : row denCap caps19 9 3 5 = 6836549628652935030088921629098003520 := by rw [row,row19Memo8_4_5,row19Memo8_3_6];norm_num
theorem row19Memo9_3_6 : row denCap caps19 9 3 6 = 6803912198721778638635010093712218034560 := by rw [row,row19Memo8_4_6,row19Memo8_3_7];norm_num
theorem row19Memo9_3_7 : row denCap caps19 9 3 7 = 8404396271468128359032607190087902722079360 := by rw [row,row19Memo8_4_7,row19Memo8_3_8];norm_num
theorem row19Memo9_4_1 : row denCap caps19 9 4 1 = 382684855942215822219932466066 := by rw [row,row19Memo8_5_1,row19Memo8_4_2];norm_num
theorem row19Memo9_4_2 : row denCap caps19 9 4 2 = 51261003017308432167206518904976 := by rw [row,row19Memo8_5_2,row19Memo8_4_3];norm_num
theorem row19Memo9_4_3 : row denCap caps19 9 4 3 = 10078516075217148772789178268068760 := by rw [row,row19Memo8_5_3,row19Memo8_4_4];norm_num
theorem row19Memo9_4_4 : row denCap caps19 9 4 4 = 2657938490717235720012043733511639360 := by rw [row,row19Memo8_5_4,row19Memo8_4_5];norm_num
theorem row19Memo9_4_5 : row denCap caps19 9 4 5 = 1294682749758740360185188652380161603520 := by rw [row,row19Memo8_5_5,row19Memo8_4_6];norm_num
theorem row19Memo9_4_6 : row denCap caps19 9 4 6 = 1012238567820617685851540284288155541186560 := by rw [row,row19Memo8_5_6,row19Memo8_4_7];norm_num
theorem row19Memo9_5_0 : row denCap caps19 9 5 0 = 86993246859550802926563476979330 := by rw [row,row19Memo8_6_0,row19Memo8_5_1];norm_num
theorem row19Memo9_5_1 : row denCap caps19 9 5 1 = 346922050298479813178608577490066 := by rw [row,row19Memo8_6_1,row19Memo8_5_2];norm_num
theorem row19Memo9_5_2 : row denCap caps19 9 5 2 = 42295755019283766929166872185688976 := by rw [row,row19Memo8_6_2,row19Memo8_5_3];norm_num
theorem row19Memo9_5_3 : row denCap caps19 9 5 3 = 7729310422769316758803905277750340760 := by rw [row,row19Memo8_6_3,row19Memo8_5_4];norm_num
theorem row19Memo9_5_4 : row denCap caps19 9 5 4 = 1542235667212505400014753013513686967360 := by rw [row,row19Memo8_6_4,row19Memo8_5_5];norm_num
theorem row19Memo9_5_5 : row denCap caps19 9 5 5 = 529411552705014588233953787345338672355520 := by rw [row,row19Memo8_6_5,row19Memo8_5_6];norm_num
theorem row19Memo9_6_0 : row denCap caps19 9 6 0 = 109812512348782476895247565864627330 := by rw [row,row19Memo8_7_0,row19Memo8_6_1];norm_num
theorem row19Memo9_6_1 : row denCap caps19 9 6 1 = 383205988673870698756563941062674066 := by rw [row,row19Memo8_7_1,row19Memo8_6_2];norm_num
theorem row19Memo9_6_2 : row denCap caps19 9 6 2 = 43404447531189653857208372289196568976 := by rw [row,row19Memo8_7_2,row19Memo8_6_3];norm_num
theorem row19Memo9_6_3 : row denCap caps19 9 6 3 = 7855199688644652074164029881413996676760 := by rw [row,row19Memo8_7_3,row19Memo8_6_4];norm_num
theorem row19Memo9_6_4 : row denCap caps19 9 6 4 = 1351899773940087297384507061005885245559360 := by rw [row,row19Memo8_7_4,row19Memo8_6_5];norm_num
theorem row19Memo9_7_0 : row denCap caps19 9 7 0 = 158251716969380209535567524525066419330 := by rw [row,row19Memo8_8_0,row19Memo8_7_1];norm_num
theorem row19Memo9_7_1 : row denCap caps19 9 7 1 = 500251114855961416256213474489894418066 := by rw [row,row19Memo8_8_1,row19Memo8_7_2];norm_num
theorem row19Memo9_7_2 : row denCap caps19 9 7 2 = 53064273276927323654086005276006738968976 := by rw [row,row19Memo8_8_2,row19Memo8_7_3];norm_num
theorem row19Memo9_7_3 : row denCap caps19 9 7 3 = 9733108605028353661730335598890959363716760 := by rw [row,row19Memo8_8_3,row19Memo8_7_4];norm_num
theorem row19Memo9_8_0 : row denCap caps19 9 8 0 = 258142652979673740370309120937102055603330 := by rw [row,row19Memo8_9_0,row19Memo8_8_1];norm_num
theorem row19Memo9_8_1 : row denCap caps19 9 8 1 = 756835260613317173675034386781311596050066 := by rw [row,row19Memo8_9_1,row19Memo8_8_2];norm_num
theorem row19Memo9_8_2 : row denCap caps19 9 8 2 = 75548885416234351018422234664634063240216976 := by rw [row,row19Memo8_9_2,row19Memo8_8_3];norm_num
theorem row19Memo9_9_0 : row denCap caps19 9 9 0 = 473119016435214180858321780235058253052083330 := by rw [row,row19Memo8_10_0,row19Memo8_9_1];norm_num
theorem row19Memo9_9_1 : row denCap caps19 9 9 1 = 1308256268302179531739531799792379109135890066 := by rw [row,row19Memo8_10_1,row19Memo8_9_2];norm_num
theorem row19Memo9_10_0 : row denCap caps19 9 10 0 = 967945150022071795900964210108040993439381683330 := by rw [row,row19Memo8_11_0,row19Memo8_10_1];norm_num
theorem row19Memo10_1_3 : row denCap caps19 10 1 3 = 1801037183122561386350034751260 := by rw [row,row19Memo9_2_3,row19Memo9_1_4];norm_num
theorem row19Memo10_1_4 : row denCap caps19 10 1 4 = 1800564717136329537737095987624620 := by rw [row,row19Memo9_2_4,row19Memo9_1_5];norm_num
theorem row19Memo10_1_5 : row denCap caps19 10 1 5 = 2149460130565675760314136213041116900 := by rw [row,row19Memo9_2_5,row19Memo9_1_6];norm_num
theorem row19Memo10_1_6 : row denCap caps19 10 1 6 = 2980605754180729513934269010372612779500 := by rw [row,row19Memo9_2_6,row19Memo9_1_7];norm_num
theorem row19Memo10_1_7 : row denCap caps19 10 1 7 = 4726421543471496947588398419348765996629700 := by rw [row,row19Memo9_2_7,row19Memo9_1_8];norm_num
theorem row19Memo10_1_8 : row denCap caps19 10 1 8 = 8476634821890624572685677003112331055026718700 := by rw [row,row19Memo9_2_8,row19Memo9_1_9];norm_num
theorem row19Memo10_2_2 : row denCap caps19 10 2 2 = 178146046923289901055317260116 := by rw [row,row19Memo9_3_2,row19Memo9_2_3];norm_num
theorem row19Memo10_2_3 : row denCap caps19 10 2 3 = 74673204442276716534399013991580 := by rw [row,row19Memo9_3_3,row19Memo9_2_4];norm_num
theorem row19Memo10_2_4 : row denCap caps19 10 2 4 = 51860513173128182595815897387346540 := by rw [row,row19Memo9_3_4,row19Memo9_2_5];norm_num
theorem row19Memo10_2_5 : row denCap caps19 10 2 5 = 49855745988934905361035932712849124260 := by rw [row,row19Memo9_3_5,row19Memo9_2_6];norm_num
theorem row19Memo10_2_6 : row denCap caps19 10 2 6 = 59121127104245907855337259572646528005740 := by rw [row,row19Memo9_3_6,row19Memo9_2_7];norm_num
theorem row19Memo10_2_7 : row denCap caps19 10 2 7 = 82704120911910605785478558084724058809669060 := by rw [row,row19Memo9_3_7,row19Memo9_2_8];norm_num
theorem row19Memo10_3_1 : row denCap caps19 10 3 1 = 469651504552288528746855579042 := by rw [row,row19Memo9_4_1,row19Memo9_3_2];norm_num
theorem row19Memo10_3_2 : row denCap caps19 10 3 2 = 73368774688707987821394857453736 := by rw [row,row19Memo9_4_2,row19Memo9_3_3];norm_num
theorem row19Memo10_3_3 : row denCap caps19 10 3 3 = 19540748939502770657954775037932120 := by rw [row,row19Memo9_4_3,row19Memo9_3_4];norm_num
theorem row19Memo10_3_4 : row denCap caps19 10 3 4 = 9494488119370170750100965362609642880 := by rw [row,row19Memo9_4_4,row19Memo9_3_5];norm_num
theorem row19Memo10_3_5 : row denCap caps19 10 3 5 = 8098594948480518998820198746092379638080 := by rw [row,row19Memo9_4_5,row19Memo9_3_6];norm_num
theorem row19Memo10_3_6 : row denCap caps19 10 3 6 = 9416634839288746044884147474376058263265920 := by rw [row,row19Memo9_4_6,row19Memo9_3_7];norm_num
theorem row19Memo10_4_0 : row denCap caps19 10 4 0 = 87375931715493018748783409445396 := by rw [row,row19Memo9_5_0,row19Memo9_4_1];norm_num
theorem row19Memo10_4_1 : row denCap caps19 10 4 1 = 398183053315788245345815096395042 := by rw [row,row19Memo9_5_1,row19Memo9_4_2];norm_num
theorem row19Memo10_4_2 : row denCap caps19 10 4 2 = 52374271094500915701956050453757736 := by rw [row,row19Memo9_5_2,row19Memo9_4_3];norm_num
theorem row19Memo10_4_3 : row denCap caps19 10 4 3 = 10387248913486552478815949011261980120 := by rw [row,row19Memo9_5_3,row19Memo9_4_4];norm_num
theorem row19Memo10_4_4 : row denCap caps19 10 4 4 = 2836918416971245760199941665893848570880 := by rw [row,row19Memo9_5_4,row19Memo9_4_5];norm_num
theorem row19Memo10_4_5 : row denCap caps19 10 4 5 = 1541650120525632274085494071633494213542080 := by rw [row,row19Memo9_5_5,row19Memo9_4_6];norm_num
theorem row19Memo10_5_0 : row denCap caps19 10 5 0 = 110159434399080956708426174442117396 := by rw [row,row19Memo9_6_0,row19Memo9_5_1];norm_num
theorem row19Memo10_5_1 : row denCap caps19 10 5 1 = 425501743693154465685730813248363042 := by rw [row,row19Memo9_6_1,row19Memo9_5_2];norm_num
theorem row19Memo10_5_2 : row denCap caps19 10 5 2 = 51133757953958970616012277566946909736 := by rw [row,row19Memo9_6_2,row19Memo9_5_3];norm_num
theorem row19Memo10_5_3 : row denCap caps19 10 5 3 = 9397435355857157474178782894927683644120 := by rw [row,row19Memo9_6_3,row19Memo9_5_4];norm_num
theorem row19Memo10_5_4 : row denCap caps19 10 5 4 = 1881311326645101885618460848351223917914880 := by rw [row,row19Memo9_6_4,row19Memo9_5_5];norm_num
theorem row19Memo10_6_0 : row denCap caps19 10 6 0 = 158634922958054080234324088466129093396 := by rw [row,row19Memo9_7_0,row19Memo9_6_1];norm_num
theorem row19Memo10_6_1 : row denCap caps19 10 6 1 = 543655562387151070113421846779090987042 := by rw [row,row19Memo9_7_1,row19Memo9_6_2];norm_num
theorem row19Memo10_6_2 : row denCap caps19 10 6 2 = 60919472965571975728250035157420735645736 := by rw [row,row19Memo9_7_2,row19Memo9_6_3];norm_num
theorem row19Memo10_6_3 : row denCap caps19 10 6 3 = 11085008378968440959114842659896844609276120 := by rw [row,row19Memo9_7_3,row19Memo9_6_4];norm_num
theorem row19Memo10_7_0 : row denCap caps19 10 7 0 = 258642904094529701786565334411591950021396 := by rw [row,row19Memo9_8_0,row19Memo9_7_1];norm_num
theorem row19Memo10_7_1 : row denCap caps19 10 7 1 = 809899533890244497329120392057318335019042 := by rw [row,row19Memo9_8_1,row19Memo9_7_2];norm_num
theorem row19Memo10_7_2 : row denCap caps19 10 7 2 = 85281994021262704680152570263525022603933736 := by rw [row,row19Memo9_8_2,row19Memo9_7_3];norm_num
theorem row19Memo10_8_0 : row denCap caps19 10 8 0 = 473875851695827498031996814621839564648133396 := by rw [row,row19Memo9_9_0,row19Memo9_8_1];norm_num
theorem row19Memo10_8_1 : row denCap caps19 10 8 1 = 1383805153718413882757954034457013172376107042 := by rw [row,row19Memo9_9_1,row19Memo9_8_2];norm_num
theorem row19Memo10_9_0 : row denCap caps19 10 9 0 = 969253406290373975432703741907833372548517573396 := by rw [row,row19Memo9_10_0,row19Memo9_9_1];norm_num
theorem row19Memo11_1_2 : row denCap caps19 11 1 2 = 1979183230045851287405352011376 := by rw [row,row19Memo10_2_2,row19Memo10_1_3];norm_num
theorem row19Memo11_1_3 : row denCap caps19 11 1 3 = 1875237921578606254271495001616200 := by rw [row,row19Memo10_2_3,row19Memo10_1_4];norm_num
theorem row19Memo11_1_4 : row denCap caps19 11 1 4 = 2201320643738803942909952110428463440 := by rw [row,row19Memo10_2_4,row19Memo10_1_5];norm_num
theorem row19Memo11_1_5 : row denCap caps19 11 1 5 = 3030461500169664419295304943085461903760 := by rw [row,row19Memo10_2_5,row19Memo10_1_6];norm_num
theorem row19Memo11_1_6 : row denCap caps19 11 1 6 = 4785542670575742855443735678921412524635440 := by rw [row,row19Memo10_2_6,row19Memo10_1_7];norm_num
theorem row19Memo11_1_7 : row denCap caps19 11 1 7 = 8559338942802535178471155561197055113836387760 := by rw [row,row19Memo10_2_7,row19Memo10_1_8];norm_num
theorem row19Memo11_2_1 : row denCap caps19 11 2 1 = 647797551475578429802172839158 := by rw [row,row19Memo10_3_1,row19Memo10_2_2];norm_num
theorem row19Memo11_2_2 : row denCap caps19 11 2 2 = 148041979130984704355793871445316 := by rw [row,row19Memo10_3_2,row19Memo10_2_3];norm_num
theorem row19Memo11_2_3 : row denCap caps19 11 2 3 = 71401262112630953253770672425278660 := by rw [row,row19Memo10_3_3,row19Memo10_2_4];norm_num
theorem row19Memo11_2_4 : row denCap caps19 11 2 4 = 59350234108305076111136898075458767140 := by rw [row,row19Memo10_3_4,row19Memo10_2_5];norm_num
theorem row19Memo11_2_5 : row denCap caps19 11 2 5 = 67219722052726426854157458318738907643820 := by rw [row,row19Memo10_3_5,row19Memo10_2_6];norm_num
theorem row19Memo11_2_6 : row denCap caps19 11 2 6 = 92120755751199351830362705559100117072934980 := by rw [row,row19Memo10_3_6,row19Memo10_2_7];norm_num
theorem row19Memo11_3_0 : row denCap caps19 11 3 0 = 87845583220045307277530265024438 := by rw [row,row19Memo10_4_0,row19Memo10_3_1];norm_num
theorem row19Memo11_3_1 : row denCap caps19 11 3 1 = 471551828004496233167209953848778 := by rw [row,row19Memo10_4_1,row19Memo10_3_2];norm_num
theorem row19Memo11_3_2 : row denCap caps19 11 3 2 = 71915020034003686359910825491689856 := by rw [row,row19Memo10_4_2,row19Memo10_3_3];norm_num
theorem row19Memo11_3_3 : row denCap caps19 11 3 3 = 19881737032856723228916914373871623000 := by rw [row,row19Memo10_4_3,row19Memo10_3_4];norm_num
theorem row19Memo11_3_4 : row denCap caps19 11 3 4 = 10935513365451764759020140411986228208960 := by rw [row,row19Memo10_4_4,row19Memo10_3_5];norm_num
theorem row19Memo11_3_5 : row denCap caps19 11 3 5 = 10958284959814378318969641546009552476808000 := by rw [row,row19Memo10_4_5,row19Memo10_3_6];norm_num
theorem row19Memo11_4_0 : row denCap caps19 11 4 0 = 110557617452396744953771989538512438 := by rw [row,row19Memo10_5_0,row19Memo10_4_1];norm_num
theorem row19Memo11_4_1 : row denCap caps19 11 4 1 = 477876014787655381387686863702120778 := by rw [row,row19Memo10_5_1,row19Memo10_4_2];norm_num
theorem row19Memo11_4_2 : row denCap caps19 11 4 2 = 61521006867445523094828226578208889856 := by rw [row,row19Memo10_5_2,row19Memo10_4_3];norm_num
theorem row19Memo11_4_3 : row denCap caps19 11 4 3 = 12234353772828403234378724560821532215000 := by rw [row,row19Memo10_5_3,row19Memo10_4_4];norm_num
theorem row19Memo11_4_4 : row denCap caps19 11 4 4 = 3422961447170734159703954919984718131456960 := by rw [row,row19Memo10_5_4,row19Memo10_4_5];norm_num
theorem row19Memo11_5_0 : row denCap caps19 11 5 0 = 159060424701747234700009819279377456438 := by rw [row,row19Memo10_6_0,row19Memo10_5_1];norm_num
theorem row19Memo11_5_1 : row denCap caps19 11 5 1 = 594789320341110040729434124346037896778 := by rw [row,row19Memo10_6_1,row19Memo10_5_2];norm_num
theorem row19Memo11_5_2 : row denCap caps19 11 5 2 = 70316908321429133202428818052348419289856 := by rw [row,row19Memo10_6_2,row19Memo10_5_3];norm_num
theorem row19Memo11_5_3 : row denCap caps19 11 5 3 = 12966319705613542844733303508248068527191000 := by rw [row,row19Memo10_6_3,row19Memo10_5_4];norm_num
theorem row19Memo11_6_0 : row denCap caps19 11 6 0 = 259186559656916852856678756258371041008438 := by rw [row,row19Memo10_7_0,row19Memo10_6_1];norm_num
theorem row19Memo11_6_1 : row denCap caps19 11 6 1 = 870819006855816473057370427214739070664778 := by rw [row,row19Memo10_7_1,row19Memo10_6_2];norm_num
theorem row19Memo11_6_2 : row denCap caps19 11 6 2 = 96367002400231145639267412923421867213209856 := by rw [row,row19Memo10_7_2,row19Memo10_6_3];norm_num
theorem row19Memo11_7_0 : row denCap caps19 11 7 0 = 474685751229717742529325935013896882983152438 := by rw [row,row19Memo10_8_0,row19Memo10_7_1];norm_num
theorem row19Memo11_7_1 : row denCap caps19 11 7 1 = 1469087147739676587438106604720538194980040778 := by rw [row,row19Memo10_8_1,row19Memo10_7_2];norm_num
theorem row19Memo11_8_0 : row denCap caps19 11 8 0 = 970637211444092389315461695942290385720893680438 := by rw [row,row19Memo10_9_0,row19Memo10_8_1];norm_num
theorem row19Memo12_1_1 : row denCap caps19 12 1 1 = 2626980781521429717207524850534 := by rw [row,row19Memo11_2_1,row19Memo11_1_2];norm_num
theorem row19Memo12_1_2 : row denCap caps19 12 1 2 = 2023279900709590958627288873061516 := by rw [row,row19Memo11_2_2,row19Memo11_1_3];norm_num
theorem row19Memo12_1_3 : row denCap caps19 12 1 3 = 2272721905851434896163722782853742100 := by rw [row,row19Memo11_2_3,row19Memo11_1_4];norm_num
theorem row19Memo12_1_4 : row denCap caps19 12 1 4 = 3089811734277969495406441841160920670900 := by rw [row,row19Memo11_2_4,row19Memo11_1_5];norm_num
theorem row19Memo12_1_5 : row denCap caps19 12 1 5 = 4852762392628469282297893137240151432279260 := by rw [row,row19Memo11_2_5,row19Memo11_1_6];norm_num
theorem row19Memo12_1_6 : row denCap caps19 12 1 6 = 8651459698553734530301518266756155230909322740 := by rw [row,row19Memo11_2_6,row19Memo11_1_7];norm_num
theorem row19Memo12_2_0 : row denCap caps19 12 2 0 = 88493380771520885707332437863596 := by rw [row,row19Memo11_3_0,row19Memo11_2_1];norm_num
theorem row19Memo12_2_1 : row denCap caps19 12 2 1 = 619593807135480937523003825294094 := by rw [row,row19Memo11_3_1,row19Memo11_2_2];norm_num
theorem row19Memo12_2_2 : row denCap caps19 12 2 2 = 143316282146634639613681497916968516 := by rw [row,row19Memo11_3_2,row19Memo11_2_3];norm_num
theorem row19Memo12_2_3 : row denCap caps19 12 2 3 = 79231971141161799340053812449330390140 := by rw [row,row19Memo11_3_3,row19Memo11_2_4];norm_num
theorem row19Memo12_2_4 : row denCap caps19 12 2 4 = 78155235418178191613177598730725135852780 := by rw [row,row19Memo11_3_4,row19Memo11_2_5];norm_num
theorem row19Memo12_2_5 : row denCap caps19 12 2 5 = 103079040711013730149332347105109669549742980 := by rw [row,row19Memo11_3_5,row19Memo11_2_6];norm_num
theorem row19Memo12_3_0 : row denCap caps19 12 3 0 = 111029169280401241186939199492361216 := by rw [row,row19Memo11_4_0,row19Memo11_3_1];norm_num
theorem row19Memo12_3_1 : row denCap caps19 12 3 1 = 549791034821659067747597689193810634 := by rw [row,row19Memo11_4_1,row19Memo11_3_2];norm_num
theorem row19Memo12_3_2 : row denCap caps19 12 3 2 = 81402743900302246323745140952080512856 := by rw [row,row19Memo11_4_2,row19Memo11_3_3];norm_num
theorem row19Memo12_3_3 : row denCap caps19 12 3 3 = 23169867138280167993398864972807760423960 := by rw [row,row19Memo11_4_3,row19Memo11_3_4];norm_num
theorem row19Memo12_3_4 : row denCap caps19 12 3 4 = 14381246406985112478673596465994270608264960 := by rw [row,row19Memo11_4_4,row19Memo11_3_5];norm_num
theorem row19Memo12_4_0 : row denCap caps19 12 4 0 = 159538300716534890081397506143079577216 := by rw [row,row19Memo11_5_0,row19Memo11_4_1];norm_num
theorem row19Memo12_4_1 : row denCap caps19 12 4 1 = 656310327208555563824262350924246786634 := by rw [row,row19Memo11_5_1,row19Memo11_4_2];norm_num
theorem row19Memo12_4_2 : row denCap caps19 12 4 2 = 82551262094257536436807542613169951504856 := by rw [row,row19Memo11_5_2,row19Memo11_4_3];norm_num
theorem row19Memo12_4_3 : row denCap caps19 12 4 3 = 16389281152784277004437258428232786658647960 := by rw [row,row19Memo11_5_3,row19Memo11_4_4];norm_num
theorem row19Memo12_5_0 : row denCap caps19 12 5 0 = 259781348977257962897408190382717078905216 := by rw [row,row19Memo11_6_0,row19Memo11_5_1];norm_num
theorem row19Memo12_5_1 : row denCap caps19 12 5 1 = 941135915177245606259799245267087489954634 := by rw [row,row19Memo11_6_1,row19Memo11_5_2];norm_num
theorem row19Memo12_5_2 : row denCap caps19 12 5 2 = 109333322105844688484000716431669935740400856 := by rw [row,row19Memo11_6_2,row19Memo11_5_3];norm_num
theorem row19Memo12_6_0 : row denCap caps19 12 6 0 = 475556570236573559002383305441111622053817216 := by rw [row,row19Memo11_7_0,row19Memo11_6_1];norm_num
theorem row19Memo12_6_1 : row denCap caps19 12 6 1 = 1565454150139907733077374017643960062193250634 := by rw [row,row19Memo11_7_1,row19Memo11_6_2];norm_num
theorem row19Memo12_7_0 : row denCap caps19 12 7 0 = 972106298591832065902899802547010923915873721216 := by rw [row,row19Memo11_8_0,row19Memo11_7_1];norm_num
theorem row19Memo13_1_0 : row denCap caps19 13 1 0 = 91120361553042315424539962714130 := by rw [row,row19Memo12_2_0,row19Memo12_1_1];norm_num
theorem row19Memo13_1_1 : row denCap caps19 13 1 1 = 2642873707845071896150292698355610 := by rw [row,row19Memo12_2_1,row19Memo12_1_2];norm_num
theorem row19Memo13_1_2 : row denCap caps19 13 1 2 = 2416038187998069535777404280770710616 := by rw [row,row19Memo12_2_2,row19Memo12_1_3];norm_num
theorem row19Memo13_1_3 : row denCap caps19 13 1 3 = 3169043705419131294746495653610251061040 := by rw [row,row19Memo12_2_3,row19Memo12_1_4];norm_num
theorem row19Memo13_1_4 : row denCap caps19 13 1 4 = 4930917628046647473911070735970876568132040 := by rw [row,row19Memo12_2_4,row19Memo12_1_5];norm_num
theorem row19Memo13_1_5 : row denCap caps19 13 1 5 = 8754538739264748260450850613861264900459065720 := by rw [row,row19Memo12_2_5,row19Memo12_1_6];norm_num
theorem row19Memo13_2_0 : row denCap caps19 13 2 0 = 111648763087536722124462203317655310 := by rw [row,row19Memo12_3_0,row19Memo12_2_1];norm_num
theorem row19Memo13_2_1 : row denCap caps19 13 2 1 = 693107316968293707361279187110779150 := by rw [row,row19Memo12_3_1,row19Memo12_2_2];norm_num
theorem row19Memo13_2_2 : row denCap caps19 13 2 2 = 160634715041464045663798953401410902996 := by rw [row,row19Memo12_3_2,row19Memo12_2_3];norm_num
theorem row19Memo13_2_3 : row denCap caps19 13 2 3 = 101325102556458359606576463703532896276740 := by rw [row,row19Memo12_3_3,row19Memo12_2_4];norm_num
theorem row19Memo13_2_4 : row denCap caps19 13 2 4 = 117460287117998842628005943571103940158007940 := by rw [row,row19Memo12_3_4,row19Memo12_2_5];norm_num
theorem row19Memo13_3_0 : row denCap caps19 13 3 0 = 160088091751356549149145103832273387850 := by rw [row,row19Memo12_4_0,row19Memo12_3_1];norm_num
theorem row19Memo13_3_1 : row denCap caps19 13 3 1 = 737713071108857810148007491876327299490 := by rw [row,row19Memo12_4_1,row19Memo12_3_2];norm_num
theorem row19Memo13_3_2 : row denCap caps19 13 3 2 = 105721129232537704430206407585977711928816 := by rw [row,row19Memo12_4_2,row19Memo12_3_3];norm_num
theorem row19Memo13_3_3 : row denCap caps19 13 3 3 = 30770527559769389483110854894227057266912920 := by rw [row,row19Memo12_4_3,row19Memo12_3_4];norm_num
theorem row19Memo13_4_0 : row denCap caps19 13 4 0 = 260437659304466518461232452733641325691850 := by rw [row,row19Memo12_5_0,row19Memo12_4_1];norm_num
theorem row19Memo13_4_1 : row denCap caps19 13 4 1 = 1023687177271503142696606787880257441459490 := by rw [row,row19Memo12_5_1,row19Memo12_4_2];norm_num
theorem row19Memo13_4_2 : row denCap caps19 13 4 2 = 125722603258628965488437974859902722399048816 := by rw [row,row19Memo12_5_2,row19Memo12_4_3];norm_num
theorem row19Memo13_5_0 : row denCap caps19 13 5 0 = 476497706151750804608643104686378709543771850 := by rw [row,row19Memo12_6_0,row19Memo12_5_1];norm_num
theorem row19Memo13_5_1 : row denCap caps19 13 5 1 = 1674787472245752421561374734075629997933651490 := by rw [row,row19Memo12_6_1,row19Memo12_5_2];norm_num
theorem row19Memo13_6_0 : row denCap caps19 13 6 0 = 973671752741971973635977176564654883978066971850 := by rw [row,row19Memo12_7_0,row19Memo12_6_1];norm_num
theorem row19Memo14_1_0 : row denCap caps19 14 1 0 = 114291636795381794020612496016010920 := by rw [row,row19Memo13_2_0,row19Memo13_1_1];norm_num
theorem row19Memo14_1_1 : row denCap caps19 14 1 1 = 3109145504966363243138683467881489766 := by rw [row,row19Memo13_2_1,row19Memo13_1_2];norm_num
theorem row19Memo14_1_2 : row denCap caps19 14 1 2 = 3329678420460595340410294607011661964036 := by rw [row,row19Memo13_2_2,row19Memo13_1_3];norm_num
theorem row19Memo14_1_3 : row denCap caps19 14 1 3 = 5032242730603105833517647199674409464408780 := by rw [row,row19Memo13_2_3,row19Memo13_1_4];norm_num
theorem row19Memo14_1_4 : row denCap caps19 14 1 4 = 8871999026382747103078856557432368840617073660 := by rw [row,row19Memo13_2_4,row19Memo13_1_5];norm_num
theorem row19Memo14_2_0 : row denCap caps19 14 2 0 = 160781199068324842856506383019384167000 := by rw [row,row19Memo13_3_0,row19Memo13_2_1];norm_num
theorem row19Memo14_2_1 : row denCap caps19 14 2 1 = 898347786150321855811806445277738202486 := by rw [row,row19Memo13_3_1,row19Memo13_2_2];norm_num
theorem row19Memo14_2_2 : row denCap caps19 14 2 2 = 207046231788996064036782871289510608205556 := by rw [row,row19Memo13_3_2,row19Memo13_2_3];norm_num
theorem row19Memo14_2_3 : row denCap caps19 14 2 3 = 148230814677768232111116798465330997424920860 := by rw [row,row19Memo13_3_3,row19Memo13_2_4];norm_num
theorem row19Memo14_3_0 : row denCap caps19 14 3 0 = 261175372375575376271380460225517652991340 := by rw [row,row19Memo13_4_0,row19Memo13_3_1];norm_num
theorem row19Memo14_3_1 : row denCap caps19 14 3 1 = 1129408306504040847126813195466235153388306 := by rw [row,row19Memo13_4_1,row19Memo13_3_2];norm_num
theorem row19Memo14_3_2 : row denCap caps19 14 3 2 = 156493130818398354971548829754129779665961736 := by rw [row,row19Memo13_4_2,row19Memo13_3_3];norm_num
theorem row19Memo14_4_0 : row denCap caps19 14 4 0 = 477521393329022307751339711474258966985231340 := by rw [row,row19Memo13_5_0,row19Memo13_4_1];norm_num
theorem row19Memo14_4_1 : row denCap caps19 14 4 1 = 1800510075504381387049812708935532720332700306 := by rw [row,row19Memo13_5_1,row19Memo13_4_2];norm_num
theorem row19Memo14_5_0 : row denCap caps19 14 5 0 = 975346540214217726057538551298730513976000623340 := by rw [row,row19Memo13_6_0,row19Memo13_5_1];norm_num
theorem row19Memo15_1_0 : row denCap caps19 15 1 0 = 163890344573291206099645066487265656766 := by rw [row,row19Memo14_2_0,row19Memo14_1_1];norm_num
theorem row19Memo15_1_1 : row denCap caps19 15 1 1 = 4228026206610917196222101052289400166522 := by rw [row,row19Memo14_2_1,row19Memo14_1_2];norm_num
theorem row19Memo15_1_2 : row denCap caps19 15 1 2 = 5239288962392101897554430070963920072614336 := by rw [row,row19Memo14_2_2,row19Memo14_1_3];norm_num
theorem row19Memo15_1_3 : row denCap caps19 15 1 3 = 9020229841060515335189973355897699838041994520 := by rw [row,row19Memo14_2_3,row19Memo14_1_4];norm_num
theorem row19Memo15_2_0 : row denCap caps19 15 2 0 = 262073720161725698127192266670795391193826 := by rw [row,row19Memo14_3_0,row19Memo14_2_1];norm_num
theorem row19Memo15_2_1 : row denCap caps19 15 2 1 = 1336454538293036911163596066755745761593862 := by rw [row,row19Memo14_3_1,row19Memo14_2_2];norm_num
theorem row19Memo15_2_2 : row denCap caps19 15 2 2 = 304723945496166587082665628219460777090882596 := by rw [row,row19Memo14_3_2,row19Memo14_2_3];norm_num
theorem row19Memo15_3_0 : row denCap caps19 15 3 0 = 478650801635526348598466524669725202138619646 := by rw [row,row19Memo14_4_0,row19Memo14_3_1];norm_num
theorem row19Memo15_3_1 : row denCap caps19 15 3 1 = 1957003206322779742021361538689662499998662042 := by rw [row,row19Memo14_4_1,row19Memo14_3_2];norm_num
theorem row19Memo15_4_0 : row denCap caps19 15 4 0 = 977147050289722107444588364007666046696333323646 := by rw [row,row19Memo14_5_0,row19Memo14_4_1];norm_num
theorem row19Memo16_1_0 : row denCap caps19 16 1 0 = 266301746368336615323414367723084791360348 := by rw [row,row19Memo15_2_0,row19Memo15_1_1];norm_num
theorem row19Memo16_1_1 : row denCap caps19 16 1 1 = 6575743500685138808718026137719665834208198 := by rw [row,row19Memo15_2_1,row19Memo15_1_2];norm_num
theorem row19Memo16_1_2 : row denCap caps19 16 1 2 = 9324953786556681922272638984117160615132877116 := by rw [row,row19Memo15_2_2,row19Memo15_1_3];norm_num
theorem row19Memo16_2_0 : row denCap caps19 16 2 0 = 479987256173819385509630120736480947900213508 := by rw [row,row19Memo15_3_0,row19Memo15_2_1];norm_num
theorem row19Memo16_2_1 : row denCap caps19 16 2 1 = 2261727151818946329104027166909123277089544638 := by rw [row,row19Memo15_3_1,row19Memo15_2_2];norm_num
theorem row19Memo16_3_0 : row denCap caps19 16 3 0 = 979104053496044887186609725546355709196331985688 := by rw [row,row19Memo15_4_0,row19Memo15_3_1];norm_num
theorem row19Memo17_1_0 : row denCap caps19 17 1 0 = 486562999674504524318348146874200613734421706 := by rw [row,row19Memo16_2_0,row19Memo16_1_1];norm_num
theorem row19Memo17_1_1 : row denCap caps19 17 1 1 = 11586680938375628251376666151026283892222421754 := by rw [row,row19Memo16_2_1,row19Memo16_1_2];norm_num
theorem row19Memo17_2_0 : row denCap caps19 17 2 0 = 981365780647863833515713752713264832473421530326 := by rw [row,row19Memo16_3_0,row19Memo16_2_1];norm_num
theorem row19Memo18_1_0 : row denCap caps19 18 1 0 = 992952461586239461767090418864291116365643952080 := by rw [row,row19Memo17_2_0,row19Memo17_1_1];norm_num
theorem tail19Memo0_14 : tail denCap caps19 0 14 = 0 := by simp [tail]
theorem tail19Memo0_15 : tail denCap caps19 0 15 = 0 := by simp [tail]
theorem tail19Memo0_16 : tail denCap caps19 0 16 = 0 := by simp [tail]
theorem tail19Memo0_17 : tail denCap caps19 0 17 = 0 := by simp [tail]
theorem tail19Memo0_18 : tail denCap caps19 0 18 = 0 := by simp [tail]
theorem tail19Memo0_19 : tail denCap caps19 0 19 = 0 := by simp [tail]
theorem tail19Memo1_13 : tail denCap caps19 1 13 = 1452699703279649553716301498030 := by rw [tail,row19Memo0_1_13,tail19Memo0_14];norm_num
theorem tail19Memo1_14 : tail denCap caps19 1 14 = 1554832034228013627521725100171130 := by rw [tail,row19Memo0_1_14,tail19Memo0_15];norm_num
theorem tail19Memo1_15 : tail denCap caps19 1 15 = 1928070846139265064372888647075016990 := by rw [tail,row19Memo0_1_15,tail19Memo0_16];norm_num
theorem tail19Memo1_16 : tail denCap caps19 1 16 = 2739322374809965662943803383677369046010 := by rw [tail,row19Memo0_1_16,tail19Memo0_17];norm_num
theorem tail19Memo1_17 : tail denCap caps19 1 17 = 4417044286265059822426462952222484920505390 := by rw [tail,row19Memo0_1_17,tail19Memo0_18];norm_num
theorem tail19Memo1_18 : tail denCap caps19 1 18 = 8018154998188319040503329563675894902409013530 := by rw [tail,row19Memo0_1_18,tail19Memo0_19];norm_num
theorem tail19Memo2_12 : tail denCap caps19 2 12 = 2913365963646780676258073436510 := by rw [tail,row19Memo1_1_12,tail19Memo1_13];norm_num
theorem tail19Memo2_13 : tail denCap caps19 2 13 = 3116927566972425502812031707832410 := by rw [tail,row19Memo1_1_13,tail19Memo1_14];norm_num
theorem tail19Memo2_14 : tail denCap caps19 2 14 = 3863915852449670196883385919650889630 := by rw [tail,row19Memo1_1_14,tail19Memo1_15];norm_num
theorem tail19Memo2_15 : tail denCap caps19 2 15 = 5488285103850627651209471210590113176970 := by rw [tail,row19Memo1_1_15,tail19Memo1_16];norm_num
theorem tail19Memo2_16 : tail denCap caps19 2 16 = 8847785184404169473167644921363356686240830 := by rw [tail,row19Memo1_1_16,tail19Memo1_17];norm_num
theorem tail19Memo2_17 : tail denCap caps19 2 17 = 16058395217807963380118791442112902229420554010 := by rw [tail,row19Memo1_1_17,tail19Memo1_18];norm_num
theorem tail19Memo3_11 : tail denCap caps19 3 11 = 4385378630843986602801670327170 := by rw [tail,row19Memo2_1_11,tail19Memo2_12];norm_num
theorem tail19Memo3_12 : tail denCap caps19 3 12 = 4688872542663832143111667527953910 := by rw [tail,row19Memo2_1_12,tail19Memo2_13];norm_num
theorem tail19Memo3_13 : tail denCap caps19 3 13 = 5809892750549638268757173375058920610 := by rw [tail,row19Memo2_1_13,tail19Memo2_14];norm_num
theorem tail19Memo3_14 : tail denCap caps19 3 14 = 8249411679513538030914471240575810136870 := by rw [tail,row19Memo2_1_14,tail19Memo2_15];norm_num
theorem tail19Memo3_15 : tail denCap caps19 3 15 = 13295351953400612979423023105696818049781090 := by rw [tail,row19Memo2_1_15,tail19Memo2_16];norm_num
theorem tail19Memo3_16 : tail denCap caps19 3 16 = 24125166579073249593117343428202730350996295670 := by rw [tail,row19Memo2_1_16,tail19Memo2_17];norm_num
theorem tail19Memo4_10 : tail denCap caps19 4 10 = 5872550103501658116414714479010 := by rw [tail,row19Memo3_1_10,tail19Memo3_11];norm_num
theorem tail19Memo4_11 : tail denCap caps19 4 11 = 6273526173769042211132450362913430 := by rw [tail,row19Memo3_1_11,tail19Memo3_12];norm_num
theorem tail19Memo4_12 : tail denCap caps19 4 12 = 7768568351161730270001129512151846690 := by rw [tail,row19Memo3_1_12,tail19Memo3_13];norm_num
theorem tail19Memo4_13 : tail denCap caps19 4 13 = 11025416221803412333629658547703513660390 := by rw [tail,row19Memo3_1_13,tail19Memo3_14];norm_num
theorem tail19Memo4_14 : tail denCap caps19 4 14 = 17763077881961701871024318986829891519892930 := by rw [tail,row19Memo3_1_14,tail19Memo3_15];norm_num
theorem tail19Memo4_15 : tail denCap caps19 4 15 = 32223168009439137186549485518404022762052391510 := by rw [tail,row19Memo3_1_15,tail19Memo3_16];norm_num
theorem tail19Memo5_9 : tail denCap caps19 5 9 = 7379235429778290941074582548990 := by rw [tail,row19Memo4_1_9,tail19Memo4_10];norm_num
theorem tail19Memo5_10 : tail denCap caps19 5 10 = 7874077478810113787187722581285770 := by rw [tail,row19Memo4_1_10,tail19Memo4_11];norm_num
theorem tail19Memo5_11 : tail denCap caps19 5 11 = 9742754262695837856075781552968254430 := by rw [tail,row19Memo4_1_11,tail19Memo4_12];norm_num
theorem tail19Memo5_12 : tail denCap caps19 5 12 = 13819230806852208615755389630669837178970 := by rw [tail,row19Memo4_1_12,tail19Memo4_13];norm_num
theorem tail19Memo5_13 : tail denCap caps19 5 13 = 22254525205257497926160075611441188506549790 := by rw [tail,row19Memo4_1_13,tail19Memo4_14];norm_num
theorem tail19Memo5_14 : tail denCap caps19 5 14 = 40357378112116040815922243478804275894985169290 := by rw [tail,row19Memo4_1_14,tail19Memo4_15];norm_num
theorem tail19Memo6_8 : tail denCap caps19 6 8 = 8910493755303250732965724065510 := by rw [tail,row19Memo5_1_8,tail19Memo5_9];norm_num
theorem tail19Memo6_9 : tail denCap caps19 6 9 = 9494122964649086610979878409374690 := by rw [tail,row19Memo5_1_9,tail19Memo5_10];norm_num
theorem tail19Memo6_10 : tail denCap caps19 6 10 = 11735553467670196398708000836027321190 := by rw [tail,row19Memo5_1_10,tail19Memo5_11];norm_num
theorem tail19Memo6_11 : tail denCap caps19 6 11 = 16634039655004696406603041312372084406610 := by rw [tail,row19Memo5_1_11,tail19Memo5_12];norm_num
theorem tail19Memo6_12 : tail denCap caps19 6 12 = 26773515269961100041152532855534530025428550 := by rw [tail,row19Memo5_1_12,tail19Memo5_13];norm_num
theorem tail19Memo6_13 : tail denCap caps19 6 13 = 48533086619717066208478524363184028775633234210 := by rw [tail,row19Memo5_1_13,tail19Memo5_14];norm_num
theorem tail19Memo7_7 : tail denCap caps19 7 7 = 10472342681178730661653502441850 := by rw [tail,row19Memo6_1_7,tail19Memo6_8];norm_num
theorem tail19Memo7_8 : tail denCap caps19 7 8 = 11137779059177972611057370710036350 := by rw [tail,row19Memo6_1_8,tail19Memo6_9];norm_num
theorem tail19Memo7_9 : tail denCap caps19 7 9 = 13750423359831834245105250894359760090 := by rw [tail,row19Memo6_1_9,tail19Memo6_10];norm_num
theorem tail19Memo7_10 : tail denCap caps19 7 10 = 19473323055613158046413433196269698218670 := by rw [tail,row19Memo6_1_10,tail19Memo6_11];norm_num
theorem tail19Memo7_11 : tail denCap caps19 7 11 = 31324165765257296962415085342459531919680090 := by rw [tail,row19Memo6_1_11,tail19Memo6_12];norm_num
theorem tail19Memo7_12 : tail denCap caps19 7 12 = 56755932023746044607351715671757477512582468350 := by rw [tail,row19Memo6_1_12,tail19Memo6_13];norm_num
theorem tail19Memo8_6 : tail denCap caps19 8 6 = 12072203048217651012711780614970 := by rw [tail,row19Memo7_1_6,tail19Memo7_7];norm_num
theorem tail19Memo8_7 : tail denCap caps19 8 7 = 12809857428822559732882947470612190 := by rw [tail,row19Memo7_1_7,tail19Memo7_8];norm_num
theorem tail19Memo8_8 : tail denCap caps19 8 8 = 15791265600866572547584584229860820410 := by rw [tail,row19Memo7_1_8,tail19Memo7_9];norm_num
theorem tail19Memo8_9 : tail denCap caps19 8 9 = 22340915864160136867660742698264649979630 := by rw [tail,row19Memo7_1_9,tail19Memo7_10];norm_num
theorem tail19Memo8_10 : tail denCap caps19 8 10 = 35910937843190361079938746765192299411090650 := by rw [tail,row19Memo7_1_10,tail19Memo7_11];norm_num
theorem tail19Memo8_11 : tail denCap caps19 8 11 = 65031947406000493627773501987338657862543296670 := by rw [tail,row19Memo7_1_11,tail19Memo7_12];norm_num
theorem tail19Memo9_5 : tail denCap caps19 9 5 = 13719812020931957505857833671270 := by rw [tail,row19Memo8_1_5,tail19Memo8_6];norm_num
theorem tail19Memo9_6 : tail denCap caps19 9 6 = 14516170785288082065312319761236610 := by rw [tail,row19Memo8_1_6,tail19Memo8_7];norm_num
theorem tail19Memo9_7 : tail denCap caps19 9 7 = 17862564387726430721592334461470676870 := by rw [tail,row19Memo8_1_7,tail19Memo8_8];norm_num
theorem tail19Memo9_8 : tail denCap caps19 9 8 = 25241089485852772252847653737143937071250 := by rw [tail,row19Memo8_1_8,tail19Memo8_9];norm_num
theorem tail19Memo9_9 : tail denCap caps19 9 9 = 40538697830436733659599642083787469085498950 := by rw [tail,row19Memo8_1_9,tail19Memo8_10];norm_num
theorem tail19Memo9_10 : tail denCap caps19 9 10 = 73367617581631161914639394494009008074788234370 := by rw [tail,row19Memo8_1_10,tail19Memo8_11];norm_num
theorem tail19Memo10_4 : tail denCap caps19 10 4 = 15429669805741301697679474275390 := by rw [tail,row19Memo9_1_4,tail19Memo9_5];norm_num
theorem tail19Memo10_5 : tail denCap caps19 10 5 = 16264170069653534442169205073418410 := by rw [tail,row19Memo9_1_5,tail19Memo9_6];norm_num
theorem tail19Memo10_6 : tail denCap caps19 10 6 = 19969626237983263921195820373894310590 := by rw [tail,row19Memo9_1_6,tail19Memo9_7];norm_num
theorem tail19Memo10_7 : tail denCap caps19 10 7 = 28178676043673219796450975736432798730010 := by rw [tail,row19Memo9_1_7,tail19Memo9_8];norm_num
theorem tail19Memo10_8 : tail denCap caps19 10 8 = 45212802159002706477971338253657300772157470 := by rw [tail,row19Memo9_1_8,tail19Memo9_9];norm_num
theorem tail19Memo10_9 : tail denCap caps19 10 9 = 81769952678881344009898625546226702973727363370 := by rw [tail,row19Memo9_1_9,tail19Memo9_10];norm_num
theorem tail19Memo11_3 : tail denCap caps19 11 3 = 17230706988863863084029509026650 := by rw [tail,row19Memo10_1_3,tail19Memo10_4];norm_num
theorem tail19Memo11_4 : tail denCap caps19 11 4 = 18064734786789863979906301061043030 := by rw [tail,row19Memo10_1_4,tail19Memo10_5];norm_num
theorem tail19Memo11_5 : tail denCap caps19 11 5 = 22119086368548939681509956586935427490 := by rw [tail,row19Memo10_1_5,tail19Memo10_6];norm_num
theorem tail19Memo11_6 : tail denCap caps19 11 6 = 31159281797853949310385244746805411509510 := by rw [tail,row19Memo10_1_6,tail19Memo10_7];norm_num
theorem tail19Memo11_7 : tail denCap caps19 11 7 = 49939223702474203425559736673006066768787170 := by rw [tail,row19Memo10_1_7,tail19Memo10_8];norm_num
theorem tail19Memo11_8 : tail denCap caps19 11 8 = 90246587500771968582584302549339034028754082070 := by rw [tail,row19Memo10_1_8,tail19Memo10_9];norm_num
theorem tail19Memo12_2 : tail denCap caps19 12 2 = 19209890218909714371434861038026 := by rw [tail,row19Memo11_1_2,tail19Memo11_3];norm_num
theorem tail19Memo12_3 : tail denCap caps19 12 3 = 19939972708368470234177796062659230 := by rw [tail,row19Memo11_1_3,tail19Memo11_4];norm_num
theorem tail19Memo12_4 : tail denCap caps19 12 4 = 24320407012287743624419908697363890930 := by rw [tail,row19Memo11_1_4,tail19Memo11_5];norm_num
theorem tail19Memo12_5 : tail denCap caps19 12 5 = 34189743298023613729680549689890873413270 := by rw [tail,row19Memo11_1_5,tail19Memo11_6];norm_num
theorem tail19Memo12_6 : tail denCap caps19 12 6 = 54724766373049946281003472351927479293422610 := by rw [tail,row19Memo11_1_6,tail19Memo11_7];norm_num
theorem tail19Memo12_7 : tail denCap caps19 12 7 = 98805926443574503761055458110536089142590469830 := by rw [tail,row19Memo11_1_7,tail19Memo11_8];norm_num
theorem tail19Memo13_1 : tail denCap caps19 13 1 = 21836871000431144088642385888560 := by rw [tail,row19Memo12_1_1,tail19Memo12_2];norm_num
theorem tail19Memo13_2 : tail denCap caps19 13 2 = 21963252609078061192805084935720746 := by rw [tail,row19Memo12_1_2,tail19Memo12_3];norm_num
theorem tail19Memo13_3 : tail denCap caps19 13 3 = 26593128918139178520583631480217633030 := by rw [tail,row19Memo12_1_3,tail19Memo12_4];norm_num
theorem tail19Memo13_4 : tail denCap caps19 13 4 = 37279555032301583225086991531051794084170 := by rw [tail,row19Memo12_1_4,tail19Memo12_5];norm_num
theorem tail19Memo13_5 : tail denCap caps19 13 5 = 59577528765678415563301365489167630725701870 := by rw [tail,row19Memo12_1_5,tail19Memo12_6];norm_num
theorem tail19Memo13_6 : tail denCap caps19 13 6 = 107457386142128238291356976377292244373499792570 := by rw [tail,row19Memo12_1_6,tail19Memo12_7];norm_num
theorem tail19Memo14_0 : tail denCap caps19 14 0 = 112957232553473459513182348602690 := by rw [tail,row19Memo13_1_0,tail19Memo13_1];norm_num
theorem tail19Memo14_1 : tail denCap caps19 14 1 = 24606126316923133088955377634076356 := by rw [tail,row19Memo13_1_1,tail19Memo13_2];norm_num
theorem tail19Memo14_2 : tail denCap caps19 14 2 = 29009167106137248056361035760988343646 := by rw [tail,row19Memo13_1_2,tail19Memo13_3];norm_num
theorem tail19Memo14_3 : tail denCap caps19 14 3 = 40448598737720714519833487184662045145210 := by rw [tail,row19Memo13_1_3,tail19Memo13_4];norm_num
theorem tail19Memo14_4 : tail denCap caps19 14 4 = 64508446393725063037212436225138507293833910 := by rw [tail,row19Memo13_1_4,tail19Memo13_5];norm_num
theorem tail19Memo14_5 : tail denCap caps19 14 5 = 116211924881392986551807826991153509273958858290 := by rw [tail,row19Memo13_1_5,tail19Memo13_6];norm_num
theorem tail19Memo15_0 : tail denCap caps19 15 0 = 138897763112304927109567873650087276 := by rw [tail,row19Memo14_1_0,tail19Memo14_1];norm_num
theorem tail19Memo15_1 : tail denCap caps19 15 1 = 32118312611103611299499719228869833412 := by rw [tail,row19Memo14_1_1,tail19Memo14_2];norm_num
theorem tail19Memo15_2 : tail denCap caps19 15 2 = 43778277158181309860243781791673707109246 := by rw [tail,row19Memo14_1_2,tail19Memo14_3];norm_num
theorem tail19Memo15_3 : tail denCap caps19 15 3 = 69540689124328168870730083424812916758242690 := by rw [tail,row19Memo14_1_3,tail19Memo14_4];norm_num
theorem tail19Memo15_4 : tail denCap caps19 15 4 = 125083923907775733654886683548585878114575931950 := by rw [tail,row19Memo14_1_4,tail19Memo14_5];norm_num
theorem tail19Memo16_0 : tail denCap caps19 16 0 = 196008657184394817399144785716135490178 := by rw [tail,row19Memo15_1_0,tail19Memo15_1];norm_num
theorem tail19Memo16_1 : tail denCap caps19 16 1 = 48006303364792227056465882843963107275768 := by rw [tail,row19Memo15_1_1,tail19Memo15_2];norm_num
theorem tail19Memo16_2 : tail denCap caps19 16 2 = 74779978086720270768284513495776836830857026 := by rw [tail,row19Memo15_1_2,tail19Memo15_3];norm_num
theorem tail19Memo16_3 : tail denCap caps19 16 3 = 134104153748836248990076656904483577952617926470 := by rw [tail,row19Memo15_1_3,tail19Memo15_4];norm_num
theorem tail19Memo17_0 : tail denCap caps19 17 0 = 314308049733128842379880250567047898636116 := by rw [tail,row19Memo16_1_0,tail19Memo16_1];norm_num
theorem tail19Memo17_1 : tail denCap caps19 17 1 = 81355721587405409577002539633496502665065224 := by rw [tail,row19Memo16_1_1,tail19Memo16_2];norm_num
theorem tail19Memo17_2 : tail denCap caps19 17 2 = 143429107535392930912349295888600738567750803586 := by rw [tail,row19Memo16_1_2,tail19Memo16_3];norm_num
theorem tail19Memo18_0 : tail denCap caps19 18 0 = 567918721261909933895350686507697116399486930 := by rw [tail,row19Memo17_1_0,tail19Memo17_1];norm_num
theorem tail19Memo18_1 : tail denCap caps19 18 1 = 155015788473768559163725962039627022459973225340 := by rw [tail,row19Memo17_1_1,tail19Memo17_2];norm_num
theorem tail19Memo19_0 : tail denCap caps19 19 0 = 1147968250060008020930816380903918138825617177420 := by rw [tail,row19Memo18_1_0,tail19Memo18_1];norm_num

theorem cap19_sufficient {i : ℕ} (hl : 14 ≤ i) (hi : i ≤ 19) :
    (atomCap i+tail denCap caps19 i 0)*5 ≤ caps19 i := by
  interval_cases i <;> norm_num [atomCap,atom19Memo14_0,atom19Memo15_0,atom19Memo16_0,atom19Memo17_0,atom19Memo18_0,atom19Memo19_0,caps19,tail19Memo14_0,tail19Memo15_0,tail19Memo16_0,tail19Memo17_0,tail19Memo18_0,tail19Memo19_0]
theorem transition19_derivative (i : ℕ) (hi : i ≤ 19) (x : ℝ) :
    |D i Real.smoothTransition x| ≤ caps19 i := by
  induction i using Nat.strong_induction_on generalizing x with
  | h i ih =>
    by_cases h : i≤13
    · exact (transition13_derivative i h x).trans_eq (by interval_cases i <;> norm_num [caps13,caps19])
    have he : (fun t => Sharp.den t*Real.smoothTransition t) = expNegInvGlue := by
      funext t
      rw [mul_comm]
      exact div_mul_cancel₀ _ (Sharp.den_pos t).ne'
    exact divideStepFive (tower fun n => ⟨_,denomJet n⟩) smoothTower he
      (fun t => (Sharp.den_pos t).ne') (fun t => denom_inv_five t) denD atomD
      (fun i' hi' y => ih i' hi' (by omega) y) (cap19_sufficient (by omega) hi) x
theorem turnHigherBound19 (n : ℕ) (hn : 1≤n) (hi : n+1≤19) (x : ℝ) :
    |D (n+1) turn x| ≤ (3/2:ℝ)*caps19 (n+1) + ((n:ℝ)+1)*caps19 n := by
  have h0 := transition19_derivative n (by omega) (x-1/2)
  have h1 := transition19_derivative (n+1) hi (x-1/2)
  rw [turnDerivative]
  rcases lt_or_ge x (1/2) with hl|hl
  · have hL := transition_flatL n (x-1/2) (by linarith)
    have hL' := transition_flatL (n-1) (x-1/2) (by linarith)
    rw [show n-1+1=n by omega] at hL'
    rw [hL,hL',mul_zero,mul_zero,add_zero,abs_zero]
    exact add_nonneg (mul_nonneg (by norm_num) ( (abs_nonneg _).trans h1)) (mul_nonneg (by positivity) ((abs_nonneg _).trans h0))
  rcases le_or_gt x (3/2) with hu|hu
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤(n:ℝ)+1)]
    exact add_le_add (mul_le_mul (by rw [abs_of_nonneg (by linarith)];exact hu) h1
      (abs_nonneg _) (by norm_num)) (mul_le_mul_of_nonneg_left h0 (by positivity))
  · have hR := transition_flatR n (x-1/2) (by linarith)
    have hR' := transition_flatR (n-1) (x-1/2) (by linarith)
    rw [show n-1+1=n by omega] at hR'
    rw [hR,hR',mul_zero,mul_zero,add_zero,abs_zero]
    exact add_nonneg (mul_nonneg (by norm_num) ( (abs_nonneg _).trans h1)) (mul_nonneg (by positivity) ((abs_nonneg _).trans h0))

theorem approx_high_bound19 (j n : ℕ) (hj : j≤2) (hn : 1≤n) (hi : n+1≤19) (x : ℝ) :
    |D (n+1) (approximant j) x| ≤
     (64:ℝ)^n*((3/2:ℝ)*caps19 (n+1)+((n:ℝ)+1)*caps19 n) := by
  rw [approx_affine,D_scaleLeft (affineCompTower turnTower _ _),D_affineComp turnTower]
  simp only [abs_mul,abs_pow]
  have hp := width_pos j
  rw [abs_of_pos hp,abs_div,abs_neg,abs_one,abs_of_pos hp,pow_succ',← mul_assoc]
  have he : width j*(1/width j)=1 := by field_simp
  rw [← mul_assoc,he,one_mul]
  have hx : 1/width j≤64 := by interval_cases j <;>norm_num [width,dy]
  have ht := turnHigherBound19 n hn hi ((-1/width j)*x+(1/2)/width j)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hx _) ht (abs_nonneg _) (by positivity)

theorem approxSharp14 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 14 (2^188) (approximant j) := by
  apply uniformOn (approxTower j) (by norm_num)
  intro i hi x hx
  cases i with
  | zero => exact (approx_zero_bound j x hx).trans (by norm_num)
  | succ k =>
    by_cases hk : k=0
    · subst k;exact (approx_first_bound j x).trans (by norm_num)
    have hh := approx_high_bound19 j k hj (by omega) (by omega) x
    refine hh.trans ?_
    have hk1 : 1≤k := by omega
    have hk2 : k≤13 := by omega
    interval_cases k <;>norm_num [caps19]

theorem mirrorSharp14 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 14 (2^189) (sym j) := by
  have h := approxSharp14 j hj
  have hg : Jet (Icc 0 1) 14 (2^188) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  have hline : Jet (Icc 0 1) 14 1 (fun x => 1/2-x) := by
    have h := Jet.affine (c:=1/2) (Icc 0 1) 14 (by norm_num : |(-1:ℝ)| ≤ 1)
      (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
    simpa only [neg_one_mul,neg_add_eq_sub] using h
  rw [hsym]
  exact ((h.add (hline.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])

theorem approxSharp16 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 16 (2^221) (approximant j) := by
  apply uniformOn (approxTower j) (by norm_num)
  intro i hi x hx
  cases i with
  | zero => exact (approx_zero_bound j x hx).trans (by norm_num)
  | succ k =>
    by_cases hk : k=0
    · subst k;exact (approx_first_bound j x).trans (by norm_num)
    have hh := approx_high_bound19 j k hj (by omega) (by omega) x
    refine hh.trans ?_
    have hk1 : 1≤k := by omega
    have hk2 : k≤15 := by omega
    interval_cases k <;>norm_num [caps19]

theorem mirrorSharp16 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 16 (2^222) (sym j) := by
  have h := approxSharp16 j hj
  have hg : Jet (Icc 0 1) 16 (2^221) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  have hline : Jet (Icc 0 1) 16 1 (fun x => 1/2-x) := by
    have h := Jet.affine (c:=1/2) (Icc 0 1) 16 (by norm_num : |(-1:ℝ)| ≤ 1)
      (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
    simpa only [neg_one_mul,neg_add_eq_sub] using h
  rw [hsym]
  exact ((h.add (hline.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])

theorem approxSharp18 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 18 (2^255) (approximant j) := by
  apply uniformOn (approxTower j) (by norm_num)
  intro i hi x hx
  cases i with
  | zero => exact (approx_zero_bound j x hx).trans (by norm_num)
  | succ k =>
    by_cases hk : k=0
    · subst k;exact (approx_first_bound j x).trans (by norm_num)
    have hh := approx_high_bound19 j k hj (by omega) (by omega) x
    refine hh.trans ?_
    have hk1 : 1≤k := by omega
    have hk2 : k≤17 := by omega
    interval_cases k <;>norm_num [caps19]

theorem mirrorSharp18 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 18 (2^256) (sym j) := by
  have h := approxSharp18 j hj
  have hg : Jet (Icc 0 1) 18 (2^255) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  have hline : Jet (Icc 0 1) 18 1 (fun x => 1/2-x) := by
    have h := Jet.affine (c:=1/2) (Icc 0 1) 18 (by norm_num : |(-1:ℝ)| ≤ 1)
      (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
    simpa only [neg_one_mul,neg_add_eq_sub] using h
  rw [hsym]
  exact ((h.add (hline.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])

theorem approxSharp19 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 19 (2^272) (approximant j) := by
  apply uniformOn (approxTower j) (by norm_num)
  intro i hi x hx
  cases i with
  | zero => exact (approx_zero_bound j x hx).trans (by norm_num)
  | succ k =>
    by_cases hk : k=0
    · subst k;exact (approx_first_bound j x).trans (by norm_num)
    have hh := approx_high_bound19 j k hj (by omega) (by omega) x
    refine hh.trans ?_
    have hk1 : 1≤k := by omega
    have hk2 : k≤18 := by omega
    interval_cases k <;>norm_num [caps19]

theorem mirrorSharp19 (j : ℕ) (hj : j≤2) : Jet (Icc 0 1) 19 (2^273) (sym j) := by
  have h := approxSharp19 j hj
  have hg : Jet (Icc 0 1) 19 (2^272) (fun x => approximant j (1-x)) := by
    have hb := h.affine_comp (le_refl 1) (b:=1) (by norm_num : |(-1:ℝ)| ≤ 1)
      (S:=Icc 0 1) (fun x hx => by constructor <;> linarith only [hx.1,hx.2])
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hb
  have hsym : sym j = fun x => (approximant j x+(1/2-x+approximant j (1-x)))*(1/2:ℝ) :=
    funext fun x => mul_comm _ _
  have hline : Jet (Icc 0 1) 19 1 (fun x => 1/2-x) := by
    have h := Jet.affine (c:=1/2) (Icc 0 1) 19 (by norm_num : |(-1:ℝ)| ≤ 1)
      (fun x hx => abs_le.mpr (by constructor <;> linarith only [hx.1,hx.2]))
    simpa only [neg_one_mul,neg_add_eq_sub] using h
  rw [hsym]
  exact ((h.add (hline.add hg)).scale (1/2)).mono (subset_refl _) (by norm_num [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)])


#print axioms transition19_derivative
#print axioms mirrorSharp19
end EHReflect.Resolution.Radius
