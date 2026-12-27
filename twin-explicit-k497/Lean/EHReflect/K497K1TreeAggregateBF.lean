import EHReflect.K497K1TreeRowsBF0
import EHReflect.K497K1TreeRowsBF16
import EHReflect.K497K1TreeRowsBF32
import EHReflect.K497K1TreeRowsBF48
import EHReflect.K497K1TreeRowsBF64
import EHReflect.K497K1TreeRowsBF80
import EHReflect.K497K1TreeRowsBF96
import EHReflect.K497K1TreeRowsBF112
import EHReflect.K497K1TreeRowsBF128
import EHReflect.K497K1TreeRowsBF144
import EHReflect.K497K1TreeRowsBF160
import EHReflect.K497K1TreeRowsBF176
import EHReflect.K497K1TreeRowsBF192
namespace EHReflect.Resolution.K497
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem chunkBF0 (i : ℕ) (hl : 0 ≤ i) (hu : i < 16) : fastRowRecBF i=rowsBF i := by
  interval_cases i
  · exact rowBF0
  · exact rowBF1
  · exact rowBF2
  · exact rowBF3
  · exact rowBF4
  · exact rowBF5
  · exact rowBF6
  · exact rowBF7
  · exact rowBF8
  · exact rowBF9
  · exact rowBF10
  · exact rowBF11
  · exact rowBF12
  · exact rowBF13
  · exact rowBF14
  · exact rowBF15
theorem chunkBF16 (i : ℕ) (hl : 16 ≤ i) (hu : i < 32) : fastRowRecBF i=rowsBF i := by
  interval_cases i
  · exact rowBF16
  · exact rowBF17
  · exact rowBF18
  · exact rowBF19
  · exact rowBF20
  · exact rowBF21
  · exact rowBF22
  · exact rowBF23
  · exact rowBF24
  · exact rowBF25
  · exact rowBF26
  · exact rowBF27
  · exact rowBF28
  · exact rowBF29
  · exact rowBF30
  · exact rowBF31
theorem chunkBF32 (i : ℕ) (hl : 32 ≤ i) (hu : i < 48) : fastRowRecBF i=rowsBF i := by
  interval_cases i
  · exact rowBF32
  · exact rowBF33
  · exact rowBF34
  · exact rowBF35
  · exact rowBF36
  · exact rowBF37
  · exact rowBF38
  · exact rowBF39
  · exact rowBF40
  · exact rowBF41
  · exact rowBF42
  · exact rowBF43
  · exact rowBF44
  · exact rowBF45
  · exact rowBF46
  · exact rowBF47
theorem chunkBF48 (i : ℕ) (hl : 48 ≤ i) (hu : i < 64) : fastRowRecBF i=rowsBF i := by
  interval_cases i
  · exact rowBF48
  · exact rowBF49
  · exact rowBF50
  · exact rowBF51
  · exact rowBF52
  · exact rowBF53
  · exact rowBF54
  · exact rowBF55
  · exact rowBF56
  · exact rowBF57
  · exact rowBF58
  · exact rowBF59
  · exact rowBF60
  · exact rowBF61
  · exact rowBF62
  · exact rowBF63
theorem chunkBF64 (i : ℕ) (hl : 64 ≤ i) (hu : i < 80) : fastRowRecBF i=rowsBF i := by
  interval_cases i
  · exact rowBF64
  · exact rowBF65
  · exact rowBF66
  · exact rowBF67
  · exact rowBF68
  · exact rowBF69
  · exact rowBF70
  · exact rowBF71
  · exact rowBF72
  · exact rowBF73
  · exact rowBF74
  · exact rowBF75
  · exact rowBF76
  · exact rowBF77
  · exact rowBF78
  · exact rowBF79
theorem chunkBF80 (i : ℕ) (hl : 80 ≤ i) (hu : i < 96) : fastRowRecBF i=rowsBF i := by
  interval_cases i
  · exact rowBF80
  · exact rowBF81
  · exact rowBF82
  · exact rowBF83
  · exact rowBF84
  · exact rowBF85
  · exact rowBF86
  · exact rowBF87
  · exact rowBF88
  · exact rowBF89
  · exact rowBF90
  · exact rowBF91
  · exact rowBF92
  · exact rowBF93
  · exact rowBF94
  · exact rowBF95
theorem chunkBF96 (i : ℕ) (hl : 96 ≤ i) (hu : i < 112) : fastRowRecBF i=rowsBF i := by
  interval_cases i
  · exact rowBF96
  · exact rowBF97
  · exact rowBF98
  · exact rowBF99
  · exact rowBF100
  · exact rowBF101
  · exact rowBF102
  · exact rowBF103
  · exact rowBF104
  · exact rowBF105
  · exact rowBF106
  · exact rowBF107
  · exact rowBF108
  · exact rowBF109
  · exact rowBF110
  · exact rowBF111
theorem chunkBF112 (i : ℕ) (hl : 112 ≤ i) (hu : i < 128) : fastRowRecBF i=rowsBF i := by
  interval_cases i
  · exact rowBF112
  · exact rowBF113
  · exact rowBF114
  · exact rowBF115
  · exact rowBF116
  · exact rowBF117
  · exact rowBF118
  · exact rowBF119
  · exact rowBF120
  · exact rowBF121
  · exact rowBF122
  · exact rowBF123
  · exact rowBF124
  · exact rowBF125
  · exact rowBF126
  · exact rowBF127
theorem chunkBF128 (i : ℕ) (hl : 128 ≤ i) (hu : i < 144) : fastRowRecBF i=rowsBF i := by
  interval_cases i
  · exact rowBF128
  · exact rowBF129
  · exact rowBF130
  · exact rowBF131
  · exact rowBF132
  · exact rowBF133
  · exact rowBF134
  · exact rowBF135
  · exact rowBF136
  · exact rowBF137
  · exact rowBF138
  · exact rowBF139
  · exact rowBF140
  · exact rowBF141
  · exact rowBF142
  · exact rowBF143
theorem chunkBF144 (i : ℕ) (hl : 144 ≤ i) (hu : i < 160) : fastRowRecBF i=rowsBF i := by
  interval_cases i
  · exact rowBF144
  · exact rowBF145
  · exact rowBF146
  · exact rowBF147
  · exact rowBF148
  · exact rowBF149
  · exact rowBF150
  · exact rowBF151
  · exact rowBF152
  · exact rowBF153
  · exact rowBF154
  · exact rowBF155
  · exact rowBF156
  · exact rowBF157
  · exact rowBF158
  · exact rowBF159
theorem chunkBF160 (i : ℕ) (hl : 160 ≤ i) (hu : i < 176) : fastRowRecBF i=rowsBF i := by
  interval_cases i
  · exact rowBF160
  · exact rowBF161
  · exact rowBF162
  · exact rowBF163
  · exact rowBF164
  · exact rowBF165
  · exact rowBF166
  · exact rowBF167
  · exact rowBF168
  · exact rowBF169
  · exact rowBF170
  · exact rowBF171
  · exact rowBF172
  · exact rowBF173
  · exact rowBF174
  · exact rowBF175
theorem chunkBF176 (i : ℕ) (hl : 176 ≤ i) (hu : i < 192) : fastRowRecBF i=rowsBF i := by
  interval_cases i
  · exact rowBF176
  · exact rowBF177
  · exact rowBF178
  · exact rowBF179
  · exact rowBF180
  · exact rowBF181
  · exact rowBF182
  · exact rowBF183
  · exact rowBF184
  · exact rowBF185
  · exact rowBF186
  · exact rowBF187
  · exact rowBF188
  · exact rowBF189
  · exact rowBF190
  · exact rowBF191
theorem chunkBF192 (i : ℕ) (hl : 192 ≤ i) (hu : i < 200) : fastRowRecBF i=rowsBF i := by
  interval_cases i
  · exact rowBF192
  · exact rowBF193
  · exact rowBF194
  · exact rowBF195
  · exact rowBF196
  · exact rowBF197
  · exact rowBF198
  · exact rowBF199
theorem rows_allBF : ∀ i : Fin 200,fastRowRecBF i=rowsBF i := by
  intro i
  have hi := i.isLt
  by_cases h96 : i.val < 96
  · by_cases h48 : i.val < 48
    · by_cases h16 : i.val < 16
      · exact chunkBF0 i (by omega) (by omega)
      · by_cases h32 : i.val < 32
        · exact chunkBF16 i (by omega) (by omega)
        · exact chunkBF32 i (by omega) (by omega)
    · by_cases h64 : i.val < 64
      · exact chunkBF48 i (by omega) (by omega)
      · by_cases h80 : i.val < 80
        · exact chunkBF64 i (by omega) (by omega)
        · exact chunkBF80 i (by omega) (by omega)
  · by_cases h144 : i.val < 144
    · by_cases h112 : i.val < 112
      · exact chunkBF96 i (by omega) (by omega)
      · by_cases h128 : i.val < 128
        · exact chunkBF112 i (by omega) (by omega)
        · exact chunkBF128 i (by omega) (by omega)
    · by_cases h176 : i.val < 176
      · by_cases h160 : i.val < 160
        · exact chunkBF144 i (by omega) (by omega)
        · exact chunkBF160 i (by omega) (by omega)
      · by_cases h192 : i.val < 192
        · exact chunkBF176 i (by omega) (by omega)
        · exact chunkBF192 i (by omega) (by omega)
theorem bill_BF_closed : billFast 200 lowBF highBF=7339813151400358004688 := bill_BF_of_rows rows_allBF (by rfl)
#print axioms bill_BF_closed
end EHReflect.Resolution.K497
