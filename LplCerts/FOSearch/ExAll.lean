/-
A first-order proof found by `tools/fo_search.py`:

    (exists x. forall y. R(x,y)) -> forall y. exists x. R(x,y)

A proof for people, following the proof the search found (the derivation
below is a Hilbert proof of the same formula):

    Assume ∃x ∀y R(x, y).
    Let a be arbitrary.
    We show ∃x R(x, a). Suppose ∀x ¬R(x, a).
    From ∃x ∀y R(x, y), take b with ∀x R(b, x).
    Taking b in ∀x ¬R(x, a): ¬R(b, a).
    Taking a in ∀x R(b, x): R(b, a).
    This contradicts ¬R(b, a).
    This proves (∃x ∀y R(x, y)) → ∀x ∃y R(y, x).

The derivation is for the checker of `Lpl/FOL.lean`; the kernel checks it in chunks
(`checkDeriv_append`). By `provable_iff_ant` (`Lpl/FOLAnt.lean`) the ant accepts it.
Generated: do not edit.
-/
import Lpl.FOL

namespace Ant.FOL
-- (exists x. forall y. R(x,y)) -> forall y. exists x. R(x,y)
-- found by tools/fo_search.py: 234 lines, 304 formulas, checked in 3 chunks

def searchExAllF0 : Formula := .atom 1 [0, 1]
def searchExAllF1 : Formula := .neg searchExAllF0
def searchExAllF2 : Formula := .atom 0 []
def searchExAllF3 : Formula := .imp searchExAllF2 searchExAllF2
def searchExAllF4 : Formula := .neg searchExAllF3
def searchExAllF5 : Formula := .neg searchExAllF4
def searchExAllF6 : Formula := .imp searchExAllF5 searchExAllF1
def searchExAllF7 : Formula := .imp searchExAllF1 searchExAllF6
def searchExAllF8 : Formula := .imp searchExAllF0 searchExAllF4
def searchExAllF9 : Formula := .imp searchExAllF6 searchExAllF8
def searchExAllF10 : Formula := .imp searchExAllF1 searchExAllF9
def searchExAllF11 : Formula := .imp searchExAllF9 searchExAllF10
def searchExAllF12 : Formula := .imp searchExAllF1 searchExAllF8
def searchExAllF13 : Formula := .imp searchExAllF7 searchExAllF12
def searchExAllF14 : Formula := .imp searchExAllF10 searchExAllF13
def searchExAllF15 : Formula := .atom 1 [1, 0]
def searchExAllF16 : Formula := .all searchExAllF15
def searchExAllF17 : Formula := .imp searchExAllF16 searchExAllF12
def searchExAllF18 : Formula := .imp searchExAllF12 searchExAllF17
def searchExAllF19 : Formula := .atom 1 [0, 2]
def searchExAllF20 : Formula := .neg searchExAllF19
def searchExAllF21 : Formula := .all searchExAllF20
def searchExAllF22 : Formula := .imp searchExAllF21 searchExAllF17
def searchExAllF23 : Formula := .imp searchExAllF17 searchExAllF22
def searchExAllF24 : Formula := .imp searchExAllF16 searchExAllF0
def searchExAllF25 : Formula := .imp searchExAllF1 searchExAllF24
def searchExAllF26 : Formula := .imp searchExAllF24 searchExAllF25
def searchExAllF27 : Formula := .imp searchExAllF16 searchExAllF25
def searchExAllF28 : Formula := .imp searchExAllF25 searchExAllF27
def searchExAllF29 : Formula := .imp searchExAllF21 searchExAllF27
def searchExAllF30 : Formula := .imp searchExAllF27 searchExAllF29
def searchExAllF31 : Formula := .imp searchExAllF1 searchExAllF16
def searchExAllF32 : Formula := .imp searchExAllF16 searchExAllF31
def searchExAllF33 : Formula := .imp searchExAllF21 searchExAllF32
def searchExAllF34 : Formula := .imp searchExAllF32 searchExAllF33
def searchExAllF35 : Formula := .imp searchExAllF1 searchExAllF0
def searchExAllF36 : Formula := .imp searchExAllF31 searchExAllF35
def searchExAllF37 : Formula := .imp searchExAllF25 searchExAllF36
def searchExAllF38 : Formula := .imp searchExAllF16 searchExAllF37
def searchExAllF39 : Formula := .imp searchExAllF37 searchExAllF38
def searchExAllF40 : Formula := .imp searchExAllF16 searchExAllF36
def searchExAllF41 : Formula := .imp searchExAllF27 searchExAllF40
def searchExAllF42 : Formula := .imp searchExAllF38 searchExAllF41
def searchExAllF43 : Formula := .imp searchExAllF16 searchExAllF35
def searchExAllF44 : Formula := .imp searchExAllF32 searchExAllF43
def searchExAllF45 : Formula := .imp searchExAllF40 searchExAllF44
def searchExAllF46 : Formula := .imp searchExAllF27 searchExAllF45
def searchExAllF47 : Formula := .imp searchExAllF45 searchExAllF46
def searchExAllF48 : Formula := .imp searchExAllF27 searchExAllF44
def searchExAllF49 : Formula := .imp searchExAllF41 searchExAllF48
def searchExAllF50 : Formula := .imp searchExAllF46 searchExAllF49
def searchExAllF51 : Formula := .imp searchExAllF21 searchExAllF48
def searchExAllF52 : Formula := .imp searchExAllF48 searchExAllF51
def searchExAllF53 : Formula := .imp searchExAllF21 searchExAllF44
def searchExAllF54 : Formula := .imp searchExAllF29 searchExAllF53
def searchExAllF55 : Formula := .imp searchExAllF51 searchExAllF54
def searchExAllF56 : Formula := .imp searchExAllF21 searchExAllF43
def searchExAllF57 : Formula := .imp searchExAllF33 searchExAllF56
def searchExAllF58 : Formula := .imp searchExAllF53 searchExAllF57
def searchExAllF59 : Formula := .imp searchExAllF1 searchExAllF4
def searchExAllF60 : Formula := .imp searchExAllF35 searchExAllF59
def searchExAllF61 : Formula := .imp searchExAllF12 searchExAllF60
def searchExAllF62 : Formula := .imp searchExAllF16 searchExAllF61
def searchExAllF63 : Formula := .imp searchExAllF61 searchExAllF62
def searchExAllF64 : Formula := .imp searchExAllF16 searchExAllF60
def searchExAllF65 : Formula := .imp searchExAllF17 searchExAllF64
def searchExAllF66 : Formula := .imp searchExAllF62 searchExAllF65
def searchExAllF67 : Formula := .imp searchExAllF16 searchExAllF59
def searchExAllF68 : Formula := .imp searchExAllF43 searchExAllF67
def searchExAllF69 : Formula := .imp searchExAllF64 searchExAllF68
def searchExAllF70 : Formula := .imp searchExAllF17 searchExAllF69
def searchExAllF71 : Formula := .imp searchExAllF69 searchExAllF70
def searchExAllF72 : Formula := .imp searchExAllF17 searchExAllF68
def searchExAllF73 : Formula := .imp searchExAllF65 searchExAllF72
def searchExAllF74 : Formula := .imp searchExAllF70 searchExAllF73
def searchExAllF75 : Formula := .imp searchExAllF21 searchExAllF72
def searchExAllF76 : Formula := .imp searchExAllF72 searchExAllF75
def searchExAllF77 : Formula := .imp searchExAllF21 searchExAllF68
def searchExAllF78 : Formula := .imp searchExAllF22 searchExAllF77
def searchExAllF79 : Formula := .imp searchExAllF75 searchExAllF78
def searchExAllF80 : Formula := .imp searchExAllF21 searchExAllF67
def searchExAllF81 : Formula := .imp searchExAllF56 searchExAllF80
def searchExAllF82 : Formula := .imp searchExAllF77 searchExAllF81
def searchExAllF83 : Formula := .imp searchExAllF21 searchExAllF1
def searchExAllF84 : Formula := .imp searchExAllF16 searchExAllF83
def searchExAllF85 : Formula := .imp searchExAllF83 searchExAllF84
def searchExAllF86 : Formula := .imp searchExAllF21 searchExAllF84
def searchExAllF87 : Formula := .imp searchExAllF84 searchExAllF86
def searchExAllF88 : Formula := .imp searchExAllF16 searchExAllF21
def searchExAllF89 : Formula := .imp searchExAllF21 searchExAllF88
def searchExAllF90 : Formula := .imp searchExAllF16 searchExAllF1
def searchExAllF91 : Formula := .imp searchExAllF88 searchExAllF90
def searchExAllF92 : Formula := .imp searchExAllF84 searchExAllF91
def searchExAllF93 : Formula := .imp searchExAllF21 searchExAllF92
def searchExAllF94 : Formula := .imp searchExAllF92 searchExAllF93
def searchExAllF95 : Formula := .imp searchExAllF21 searchExAllF91
def searchExAllF96 : Formula := .imp searchExAllF86 searchExAllF95
def searchExAllF97 : Formula := .imp searchExAllF93 searchExAllF96
def searchExAllF98 : Formula := .imp searchExAllF21 searchExAllF90
def searchExAllF99 : Formula := .imp searchExAllF89 searchExAllF98
def searchExAllF100 : Formula := .imp searchExAllF95 searchExAllF99
def searchExAllF101 : Formula := .imp searchExAllF16 searchExAllF4
def searchExAllF102 : Formula := .imp searchExAllF90 searchExAllF101
def searchExAllF103 : Formula := .imp searchExAllF67 searchExAllF102
def searchExAllF104 : Formula := .imp searchExAllF21 searchExAllF103
def searchExAllF105 : Formula := .imp searchExAllF103 searchExAllF104
def searchExAllF106 : Formula := .imp searchExAllF21 searchExAllF102
def searchExAllF107 : Formula := .imp searchExAllF80 searchExAllF106
def searchExAllF108 : Formula := .imp searchExAllF104 searchExAllF107
def searchExAllF109 : Formula := .imp searchExAllF21 searchExAllF101
def searchExAllF110 : Formula := .imp searchExAllF98 searchExAllF109
def searchExAllF111 : Formula := .imp searchExAllF106 searchExAllF110
def searchExAllF112 : Formula := .neg searchExAllF16
def searchExAllF113 : Formula := .neg searchExAllF112
def searchExAllF114 : Formula := .imp searchExAllF113 searchExAllF101
def searchExAllF115 : Formula := .imp searchExAllF101 searchExAllF114
def searchExAllF116 : Formula := .imp searchExAllF21 searchExAllF115
def searchExAllF117 : Formula := .imp searchExAllF115 searchExAllF116
def searchExAllF118 : Formula := .imp searchExAllF21 searchExAllF114
def searchExAllF119 : Formula := .imp searchExAllF109 searchExAllF118
def searchExAllF120 : Formula := .imp searchExAllF116 searchExAllF119
def searchExAllF121 : Formula := .imp searchExAllF16 searchExAllF113
def searchExAllF122 : Formula := .imp searchExAllF113 searchExAllF121
def searchExAllF123 : Formula := .neg searchExAllF121
def searchExAllF124 : Formula := .neg searchExAllF123
def searchExAllF125 : Formula := .imp searchExAllF124 searchExAllF113
def searchExAllF126 : Formula := .imp searchExAllF113 searchExAllF125
def searchExAllF127 : Formula := .imp searchExAllF112 searchExAllF123
def searchExAllF128 : Formula := .imp searchExAllF125 searchExAllF127
def searchExAllF129 : Formula := .imp searchExAllF113 searchExAllF128
def searchExAllF130 : Formula := .imp searchExAllF128 searchExAllF129
def searchExAllF131 : Formula := .imp searchExAllF113 searchExAllF127
def searchExAllF132 : Formula := .imp searchExAllF126 searchExAllF131
def searchExAllF133 : Formula := .imp searchExAllF129 searchExAllF132
def searchExAllF134 : Formula := .imp searchExAllF121 searchExAllF16
def searchExAllF135 : Formula := .imp searchExAllF127 searchExAllF134
def searchExAllF136 : Formula := .imp searchExAllF113 searchExAllF135
def searchExAllF137 : Formula := .imp searchExAllF135 searchExAllF136
def searchExAllF138 : Formula := .imp searchExAllF113 searchExAllF134
def searchExAllF139 : Formula := .imp searchExAllF131 searchExAllF138
def searchExAllF140 : Formula := .imp searchExAllF136 searchExAllF139
def searchExAllF141 : Formula := .imp searchExAllF113 searchExAllF16
def searchExAllF142 : Formula := .imp searchExAllF122 searchExAllF141
def searchExAllF143 : Formula := .imp searchExAllF138 searchExAllF142
def searchExAllF144 : Formula := .imp searchExAllF21 searchExAllF141
def searchExAllF145 : Formula := .imp searchExAllF141 searchExAllF144
def searchExAllF146 : Formula := .imp searchExAllF113 searchExAllF4
def searchExAllF147 : Formula := .imp searchExAllF141 searchExAllF146
def searchExAllF148 : Formula := .imp searchExAllF114 searchExAllF147
def searchExAllF149 : Formula := .imp searchExAllF21 searchExAllF148
def searchExAllF150 : Formula := .imp searchExAllF148 searchExAllF149
def searchExAllF151 : Formula := .imp searchExAllF21 searchExAllF147
def searchExAllF152 : Formula := .imp searchExAllF118 searchExAllF151
def searchExAllF153 : Formula := .imp searchExAllF149 searchExAllF152
def searchExAllF154 : Formula := .imp searchExAllF21 searchExAllF146
def searchExAllF155 : Formula := .imp searchExAllF144 searchExAllF154
def searchExAllF156 : Formula := .imp searchExAllF151 searchExAllF155
def searchExAllF157 : Formula := .all searchExAllF112
def searchExAllF158 : Formula := .neg searchExAllF157
def searchExAllF159 : Formula := .imp searchExAllF158 searchExAllF154
def searchExAllF160 : Formula := .imp searchExAllF154 searchExAllF159
def searchExAllF161 : Formula := .imp searchExAllF112 searchExAllF2
def searchExAllF162 : Formula := .imp searchExAllF2 searchExAllF161
def searchExAllF163 : Formula := .imp searchExAllF161 searchExAllF2
def searchExAllF164 : Formula := .imp searchExAllF2 searchExAllF163
def searchExAllF165 : Formula := .imp searchExAllF162 searchExAllF3
def searchExAllF166 : Formula := .imp searchExAllF164 searchExAllF165
def searchExAllF167 : Formula := .imp searchExAllF146 searchExAllF3
def searchExAllF168 : Formula := .imp searchExAllF3 searchExAllF167
def searchExAllF169 : Formula := .imp searchExAllF3 searchExAllF112
def searchExAllF170 : Formula := .imp searchExAllF146 searchExAllF169
def searchExAllF171 : Formula := .imp searchExAllF146 searchExAllF112
def searchExAllF172 : Formula := .imp searchExAllF167 searchExAllF171
def searchExAllF173 : Formula := .imp searchExAllF170 searchExAllF172
def searchExAllF174 : Formula := .imp searchExAllF21 searchExAllF171
def searchExAllF175 : Formula := .imp searchExAllF171 searchExAllF174
def searchExAllF176 : Formula := .imp searchExAllF158 searchExAllF174
def searchExAllF177 : Formula := .imp searchExAllF174 searchExAllF176
def searchExAllF178 : Formula := .imp searchExAllF21 searchExAllF112
def searchExAllF179 : Formula := .imp searchExAllF154 searchExAllF178
def searchExAllF180 : Formula := .imp searchExAllF174 searchExAllF179
def searchExAllF181 : Formula := .imp searchExAllF158 searchExAllF180
def searchExAllF182 : Formula := .imp searchExAllF180 searchExAllF181
def searchExAllF183 : Formula := .imp searchExAllF158 searchExAllF179
def searchExAllF184 : Formula := .imp searchExAllF176 searchExAllF183
def searchExAllF185 : Formula := .imp searchExAllF181 searchExAllF184
def searchExAllF186 : Formula := .imp searchExAllF158 searchExAllF178
def searchExAllF187 : Formula := .imp searchExAllF159 searchExAllF186
def searchExAllF188 : Formula := .imp searchExAllF183 searchExAllF187
def searchExAllF189 : Formula := .all searchExAllF186
def searchExAllF190 : Formula := .all searchExAllF178
def searchExAllF191 : Formula := .imp searchExAllF158 searchExAllF190
def searchExAllF192 : Formula := .imp searchExAllF189 searchExAllF191
def searchExAllF193 : Formula := .all searchExAllF1
def searchExAllF194 : Formula := .imp searchExAllF193 searchExAllF157
def searchExAllF195 : Formula := .imp searchExAllF190 searchExAllF194
def searchExAllF196 : Formula := .imp searchExAllF158 searchExAllF195
def searchExAllF197 : Formula := .imp searchExAllF195 searchExAllF196
def searchExAllF198 : Formula := .imp searchExAllF158 searchExAllF194
def searchExAllF199 : Formula := .imp searchExAllF191 searchExAllF198
def searchExAllF200 : Formula := .imp searchExAllF196 searchExAllF199
def searchExAllF201 : Formula := .imp searchExAllF189 searchExAllF199
def searchExAllF202 : Formula := .imp searchExAllF199 searchExAllF201
def searchExAllF203 : Formula := .imp searchExAllF189 searchExAllF198
def searchExAllF204 : Formula := .imp searchExAllF192 searchExAllF203
def searchExAllF205 : Formula := .imp searchExAllF201 searchExAllF204
def searchExAllF206 : Formula := .imp searchExAllF193 searchExAllF158
def searchExAllF207 : Formula := .imp searchExAllF158 searchExAllF206
def searchExAllF208 : Formula := .imp searchExAllF5 searchExAllF158
def searchExAllF209 : Formula := .imp searchExAllF158 searchExAllF208
def searchExAllF210 : Formula := .imp searchExAllF157 searchExAllF4
def searchExAllF211 : Formula := .imp searchExAllF208 searchExAllF210
def searchExAllF212 : Formula := .imp searchExAllF158 searchExAllF211
def searchExAllF213 : Formula := .imp searchExAllF211 searchExAllF212
def searchExAllF214 : Formula := .imp searchExAllF158 searchExAllF210
def searchExAllF215 : Formula := .imp searchExAllF209 searchExAllF214
def searchExAllF216 : Formula := .imp searchExAllF212 searchExAllF215
def searchExAllF217 : Formula := .imp searchExAllF193 searchExAllF214
def searchExAllF218 : Formula := .imp searchExAllF214 searchExAllF217
def searchExAllF219 : Formula := .imp searchExAllF158 searchExAllF217
def searchExAllF220 : Formula := .imp searchExAllF217 searchExAllF219
def searchExAllF221 : Formula := .imp searchExAllF193 searchExAllF210
def searchExAllF222 : Formula := .imp searchExAllF206 searchExAllF221
def searchExAllF223 : Formula := .imp searchExAllF217 searchExAllF222
def searchExAllF224 : Formula := .imp searchExAllF158 searchExAllF223
def searchExAllF225 : Formula := .imp searchExAllF223 searchExAllF224
def searchExAllF226 : Formula := .imp searchExAllF158 searchExAllF222
def searchExAllF227 : Formula := .imp searchExAllF219 searchExAllF226
def searchExAllF228 : Formula := .imp searchExAllF224 searchExAllF227
def searchExAllF229 : Formula := .imp searchExAllF158 searchExAllF221
def searchExAllF230 : Formula := .imp searchExAllF207 searchExAllF229
def searchExAllF231 : Formula := .imp searchExAllF226 searchExAllF230
def searchExAllF232 : Formula := .imp searchExAllF193 searchExAllF4
def searchExAllF233 : Formula := .imp searchExAllF194 searchExAllF232
def searchExAllF234 : Formula := .imp searchExAllF221 searchExAllF233
def searchExAllF235 : Formula := .imp searchExAllF158 searchExAllF234
def searchExAllF236 : Formula := .imp searchExAllF234 searchExAllF235
def searchExAllF237 : Formula := .imp searchExAllF158 searchExAllF233
def searchExAllF238 : Formula := .imp searchExAllF229 searchExAllF237
def searchExAllF239 : Formula := .imp searchExAllF235 searchExAllF238
def searchExAllF240 : Formula := .imp searchExAllF158 searchExAllF232
def searchExAllF241 : Formula := .imp searchExAllF198 searchExAllF240
def searchExAllF242 : Formula := .imp searchExAllF237 searchExAllF241
def searchExAllF243 : Formula := .neg searchExAllF193
def searchExAllF244 : Formula := .neg searchExAllF243
def searchExAllF245 : Formula := .imp searchExAllF244 searchExAllF232
def searchExAllF246 : Formula := .imp searchExAllF232 searchExAllF245
def searchExAllF247 : Formula := .imp searchExAllF158 searchExAllF246
def searchExAllF248 : Formula := .imp searchExAllF246 searchExAllF247
def searchExAllF249 : Formula := .imp searchExAllF158 searchExAllF245
def searchExAllF250 : Formula := .imp searchExAllF240 searchExAllF249
def searchExAllF251 : Formula := .imp searchExAllF247 searchExAllF250
def searchExAllF252 : Formula := .imp searchExAllF193 searchExAllF244
def searchExAllF253 : Formula := .imp searchExAllF244 searchExAllF252
def searchExAllF254 : Formula := .neg searchExAllF252
def searchExAllF255 : Formula := .neg searchExAllF254
def searchExAllF256 : Formula := .imp searchExAllF255 searchExAllF244
def searchExAllF257 : Formula := .imp searchExAllF244 searchExAllF256
def searchExAllF258 : Formula := .imp searchExAllF243 searchExAllF254
def searchExAllF259 : Formula := .imp searchExAllF256 searchExAllF258
def searchExAllF260 : Formula := .imp searchExAllF244 searchExAllF259
def searchExAllF261 : Formula := .imp searchExAllF259 searchExAllF260
def searchExAllF262 : Formula := .imp searchExAllF244 searchExAllF258
def searchExAllF263 : Formula := .imp searchExAllF257 searchExAllF262
def searchExAllF264 : Formula := .imp searchExAllF260 searchExAllF263
def searchExAllF265 : Formula := .imp searchExAllF252 searchExAllF193
def searchExAllF266 : Formula := .imp searchExAllF258 searchExAllF265
def searchExAllF267 : Formula := .imp searchExAllF244 searchExAllF266
def searchExAllF268 : Formula := .imp searchExAllF266 searchExAllF267
def searchExAllF269 : Formula := .imp searchExAllF244 searchExAllF265
def searchExAllF270 : Formula := .imp searchExAllF262 searchExAllF269
def searchExAllF271 : Formula := .imp searchExAllF267 searchExAllF270
def searchExAllF272 : Formula := .imp searchExAllF244 searchExAllF193
def searchExAllF273 : Formula := .imp searchExAllF253 searchExAllF272
def searchExAllF274 : Formula := .imp searchExAllF269 searchExAllF273
def searchExAllF275 : Formula := .imp searchExAllF158 searchExAllF272
def searchExAllF276 : Formula := .imp searchExAllF272 searchExAllF275
def searchExAllF277 : Formula := .imp searchExAllF244 searchExAllF4
def searchExAllF278 : Formula := .imp searchExAllF272 searchExAllF277
def searchExAllF279 : Formula := .imp searchExAllF245 searchExAllF278
def searchExAllF280 : Formula := .imp searchExAllF158 searchExAllF279
def searchExAllF281 : Formula := .imp searchExAllF279 searchExAllF280
def searchExAllF282 : Formula := .imp searchExAllF158 searchExAllF278
def searchExAllF283 : Formula := .imp searchExAllF249 searchExAllF282
def searchExAllF284 : Formula := .imp searchExAllF280 searchExAllF283
def searchExAllF285 : Formula := .imp searchExAllF158 searchExAllF277
def searchExAllF286 : Formula := .imp searchExAllF275 searchExAllF285
def searchExAllF287 : Formula := .imp searchExAllF282 searchExAllF286
def searchExAllF288 : Formula := .imp searchExAllF277 searchExAllF3
def searchExAllF289 : Formula := .imp searchExAllF3 searchExAllF288
def searchExAllF290 : Formula := .imp searchExAllF3 searchExAllF243
def searchExAllF291 : Formula := .imp searchExAllF277 searchExAllF290
def searchExAllF292 : Formula := .imp searchExAllF277 searchExAllF243
def searchExAllF293 : Formula := .imp searchExAllF288 searchExAllF292
def searchExAllF294 : Formula := .imp searchExAllF291 searchExAllF293
def searchExAllF295 : Formula := .imp searchExAllF158 searchExAllF292
def searchExAllF296 : Formula := .imp searchExAllF292 searchExAllF295
def searchExAllF297 : Formula := .imp searchExAllF158 searchExAllF243
def searchExAllF298 : Formula := .imp searchExAllF285 searchExAllF297
def searchExAllF299 : Formula := .imp searchExAllF295 searchExAllF298
def searchExAllF300 : Formula := .all searchExAllF297
def searchExAllF301 : Formula := .all searchExAllF243
def searchExAllF302 : Formula := .imp searchExAllF158 searchExAllF301
def searchExAllF303 : Formula := .imp searchExAllF300 searchExAllF302

set_option maxRecDepth 100000 in
def searchExAllC0 : List (Formula × Just) := [
  (searchExAllF7, .prop 0 searchExAllF1 searchExAllF5 searchExAllF0),
  (searchExAllF9, .prop 2 searchExAllF0 searchExAllF4 searchExAllF0),
  (searchExAllF11, .prop 0 searchExAllF9 searchExAllF1 searchExAllF0),
  (searchExAllF10, .mp 1 2),
  (searchExAllF14, .prop 1 searchExAllF1 searchExAllF6 searchExAllF8),
  (searchExAllF13, .mp 3 4),
  (searchExAllF12, .mp 0 5),
  (searchExAllF18, .prop 0 searchExAllF12 searchExAllF16 searchExAllF12),
  (searchExAllF17, .mp 6 7),
  (searchExAllF23, .prop 0 searchExAllF17 searchExAllF21 searchExAllF17),
  (searchExAllF22, .mp 8 9),
  (searchExAllF24, .allE searchExAllF15 1),
  (searchExAllF26, .prop 0 searchExAllF24 searchExAllF1 searchExAllF24),
  (searchExAllF25, .mp 11 12),
  (searchExAllF28, .prop 0 searchExAllF25 searchExAllF16 searchExAllF25),
  (searchExAllF27, .mp 13 14),
  (searchExAllF30, .prop 0 searchExAllF27 searchExAllF21 searchExAllF27),
  (searchExAllF29, .mp 15 16),
  (searchExAllF32, .prop 0 searchExAllF16 searchExAllF1 searchExAllF16),
  (searchExAllF34, .prop 0 searchExAllF32 searchExAllF21 searchExAllF32),
  (searchExAllF33, .mp 18 19),
  (searchExAllF37, .prop 1 searchExAllF1 searchExAllF16 searchExAllF0),
  (searchExAllF39, .prop 0 searchExAllF37 searchExAllF16 searchExAllF37),
  (searchExAllF38, .mp 21 22),
  (searchExAllF42, .prop 1 searchExAllF16 searchExAllF25 searchExAllF36),
  (searchExAllF41, .mp 23 24),
  (searchExAllF45, .prop 1 searchExAllF16 searchExAllF31 searchExAllF35),
  (searchExAllF47, .prop 0 searchExAllF45 searchExAllF27 searchExAllF45),
  (searchExAllF46, .mp 26 27),
  (searchExAllF50, .prop 1 searchExAllF27 searchExAllF40 searchExAllF44),
  (searchExAllF49, .mp 28 29),
  (searchExAllF48, .mp 25 30),
  (searchExAllF52, .prop 0 searchExAllF48 searchExAllF21 searchExAllF48),
  (searchExAllF51, .mp 31 32),
  (searchExAllF55, .prop 1 searchExAllF21 searchExAllF27 searchExAllF44),
  (searchExAllF54, .mp 33 34),
  (searchExAllF53, .mp 17 35),
  (searchExAllF58, .prop 1 searchExAllF21 searchExAllF32 searchExAllF43),
  (searchExAllF57, .mp 36 37),
  (searchExAllF56, .mp 20 38),
  (searchExAllF61, .prop 1 searchExAllF1 searchExAllF0 searchExAllF4),
  (searchExAllF63, .prop 0 searchExAllF61 searchExAllF16 searchExAllF61),
  (searchExAllF62, .mp 40 41),
  (searchExAllF66, .prop 1 searchExAllF16 searchExAllF12 searchExAllF60),
  (searchExAllF65, .mp 42 43),
  (searchExAllF69, .prop 1 searchExAllF16 searchExAllF35 searchExAllF59),
  (searchExAllF71, .prop 0 searchExAllF69 searchExAllF17 searchExAllF69),
  (searchExAllF70, .mp 45 46),
  (searchExAllF74, .prop 1 searchExAllF17 searchExAllF64 searchExAllF68),
  (searchExAllF73, .mp 47 48),
  (searchExAllF72, .mp 44 49),
  (searchExAllF76, .prop 0 searchExAllF72 searchExAllF21 searchExAllF72),
  (searchExAllF75, .mp 50 51),
  (searchExAllF79, .prop 1 searchExAllF21 searchExAllF17 searchExAllF68),
  (searchExAllF78, .mp 52 53),
  (searchExAllF77, .mp 10 54),
  (searchExAllF82, .prop 1 searchExAllF21 searchExAllF43 searchExAllF67),
  (searchExAllF81, .mp 55 56),
  (searchExAllF80, .mp 39 57),
  (searchExAllF83, .allE searchExAllF20 0),
  (searchExAllF85, .prop 0 searchExAllF83 searchExAllF16 searchExAllF83),
  (searchExAllF84, .mp 59 60),
  (searchExAllF87, .prop 0 searchExAllF84 searchExAllF21 searchExAllF84),
  (searchExAllF86, .mp 61 62),
  (searchExAllF89, .prop 0 searchExAllF21 searchExAllF16 searchExAllF21),
  (searchExAllF92, .prop 1 searchExAllF16 searchExAllF21 searchExAllF1),
  (searchExAllF94, .prop 0 searchExAllF92 searchExAllF21 searchExAllF92),
  (searchExAllF93, .mp 65 66),
  (searchExAllF97, .prop 1 searchExAllF21 searchExAllF84 searchExAllF91),
  (searchExAllF96, .mp 67 68),
  (searchExAllF95, .mp 63 69),
  (searchExAllF100, .prop 1 searchExAllF21 searchExAllF88 searchExAllF90),
  (searchExAllF99, .mp 70 71),
  (searchExAllF98, .mp 64 72),
  (searchExAllF103, .prop 1 searchExAllF16 searchExAllF1 searchExAllF4),
  (searchExAllF105, .prop 0 searchExAllF103 searchExAllF21 searchExAllF103),
  (searchExAllF104, .mp 74 75),
  (searchExAllF108, .prop 1 searchExAllF21 searchExAllF67 searchExAllF102),
  (searchExAllF107, .mp 76 77),
  (searchExAllF106, .mp 58 78),
  (searchExAllF111, .prop 1 searchExAllF21 searchExAllF90 searchExAllF101),
  (searchExAllF110, .mp 79 80),
  (searchExAllF109, .mp 73 81),
  (searchExAllF115, .prop 0 searchExAllF101 searchExAllF113 searchExAllF101),
  (searchExAllF117, .prop 0 searchExAllF115 searchExAllF21 searchExAllF115),
  (searchExAllF116, .mp 83 84),
  (searchExAllF120, .prop 1 searchExAllF21 searchExAllF101 searchExAllF114),
  (searchExAllF119, .mp 85 86),
  (searchExAllF118, .mp 82 87),
  (searchExAllF122, .prop 0 searchExAllF113 searchExAllF16 searchExAllF16),
  (searchExAllF126, .prop 0 searchExAllF113 searchExAllF124 searchExAllF16),
  (searchExAllF128, .prop 2 searchExAllF112 searchExAllF123 searchExAllF16),
  (searchExAllF130, .prop 0 searchExAllF128 searchExAllF113 searchExAllF16),
  (searchExAllF129, .mp 91 92),
  (searchExAllF133, .prop 1 searchExAllF113 searchExAllF125 searchExAllF127),
  (searchExAllF132, .mp 93 94),
  (searchExAllF131, .mp 90 95),
  (searchExAllF135, .prop 2 searchExAllF121 searchExAllF16 searchExAllF16),
  (searchExAllF137, .prop 0 searchExAllF135 searchExAllF113 searchExAllF16),
  (searchExAllF136, .mp 97 98)]

set_option maxRecDepth 100000 in
def searchExAllC1 : List (Formula × Just) := [
  (searchExAllF140, .prop 1 searchExAllF113 searchExAllF127 searchExAllF134),
  (searchExAllF139, .mp 99 100),
  (searchExAllF138, .mp 96 101),
  (searchExAllF143, .prop 1 searchExAllF113 searchExAllF121 searchExAllF16),
  (searchExAllF142, .mp 102 103),
  (searchExAllF141, .mp 89 104),
  (searchExAllF145, .prop 0 searchExAllF141 searchExAllF21 searchExAllF141),
  (searchExAllF144, .mp 105 106),
  (searchExAllF148, .prop 1 searchExAllF113 searchExAllF16 searchExAllF4),
  (searchExAllF150, .prop 0 searchExAllF148 searchExAllF21 searchExAllF148),
  (searchExAllF149, .mp 108 109),
  (searchExAllF153, .prop 1 searchExAllF21 searchExAllF114 searchExAllF147),
  (searchExAllF152, .mp 110 111),
  (searchExAllF151, .mp 88 112),
  (searchExAllF156, .prop 1 searchExAllF21 searchExAllF141 searchExAllF146),
  (searchExAllF155, .mp 113 114),
  (searchExAllF154, .mp 107 115),
  (searchExAllF160, .prop 0 searchExAllF154 searchExAllF158 searchExAllF154),
  (searchExAllF159, .mp 116 117),
  (searchExAllF162, .prop 0 searchExAllF2 searchExAllF112 searchExAllF112),
  (searchExAllF164, .prop 0 searchExAllF2 searchExAllF161 searchExAllF112),
  (searchExAllF166, .prop 1 searchExAllF2 searchExAllF161 searchExAllF2),
  (searchExAllF165, .mp 120 121),
  (searchExAllF3, .mp 119 122),
  (searchExAllF168, .prop 0 searchExAllF3 searchExAllF146 searchExAllF112),
  (searchExAllF167, .mp 123 124),
  (searchExAllF170, .prop 2 searchExAllF3 searchExAllF112 searchExAllF112),
  (searchExAllF173, .prop 1 searchExAllF146 searchExAllF3 searchExAllF112),
  (searchExAllF172, .mp 126 127),
  (searchExAllF171, .mp 125 128),
  (searchExAllF175, .prop 0 searchExAllF171 searchExAllF21 searchExAllF171),
  (searchExAllF174, .mp 129 130),
  (searchExAllF177, .prop 0 searchExAllF174 searchExAllF158 searchExAllF174),
  (searchExAllF176, .mp 131 132),
  (searchExAllF180, .prop 1 searchExAllF21 searchExAllF146 searchExAllF112),
  (searchExAllF182, .prop 0 searchExAllF180 searchExAllF158 searchExAllF180),
  (searchExAllF181, .mp 134 135),
  (searchExAllF185, .prop 1 searchExAllF158 searchExAllF174 searchExAllF179),
  (searchExAllF184, .mp 136 137),
  (searchExAllF183, .mp 133 138),
  (searchExAllF188, .prop 1 searchExAllF158 searchExAllF154 searchExAllF178),
  (searchExAllF187, .mp 139 140),
  (searchExAllF186, .mp 118 141),
  (searchExAllF189, .gen 142),
  (searchExAllF192, .allD searchExAllF158 searchExAllF178),
  (searchExAllF195, .allD searchExAllF193 searchExAllF112),
  (searchExAllF197, .prop 0 searchExAllF195 searchExAllF158 searchExAllF195),
  (searchExAllF196, .mp 145 146),
  (searchExAllF200, .prop 1 searchExAllF158 searchExAllF190 searchExAllF194),
  (searchExAllF199, .mp 147 148),
  (searchExAllF202, .prop 0 searchExAllF199 searchExAllF189 searchExAllF199),
  (searchExAllF201, .mp 149 150),
  (searchExAllF205, .prop 1 searchExAllF189 searchExAllF191 searchExAllF198),
  (searchExAllF204, .mp 151 152),
  (searchExAllF203, .mp 144 153),
  (searchExAllF198, .mp 143 154),
  (searchExAllF207, .prop 0 searchExAllF158 searchExAllF193 searchExAllF158),
  (searchExAllF209, .prop 0 searchExAllF158 searchExAllF5 searchExAllF157),
  (searchExAllF211, .prop 2 searchExAllF157 searchExAllF4 searchExAllF157),
  (searchExAllF213, .prop 0 searchExAllF211 searchExAllF158 searchExAllF157),
  (searchExAllF212, .mp 158 159),
  (searchExAllF216, .prop 1 searchExAllF158 searchExAllF208 searchExAllF210),
  (searchExAllF215, .mp 160 161),
  (searchExAllF214, .mp 157 162),
  (searchExAllF218, .prop 0 searchExAllF214 searchExAllF193 searchExAllF214),
  (searchExAllF217, .mp 163 164),
  (searchExAllF220, .prop 0 searchExAllF217 searchExAllF158 searchExAllF217),
  (searchExAllF219, .mp 165 166),
  (searchExAllF223, .prop 1 searchExAllF193 searchExAllF158 searchExAllF210),
  (searchExAllF225, .prop 0 searchExAllF223 searchExAllF158 searchExAllF223),
  (searchExAllF224, .mp 168 169),
  (searchExAllF228, .prop 1 searchExAllF158 searchExAllF217 searchExAllF222),
  (searchExAllF227, .mp 170 171),
  (searchExAllF226, .mp 167 172),
  (searchExAllF231, .prop 1 searchExAllF158 searchExAllF206 searchExAllF221),
  (searchExAllF230, .mp 173 174),
  (searchExAllF229, .mp 156 175),
  (searchExAllF234, .prop 1 searchExAllF193 searchExAllF157 searchExAllF4),
  (searchExAllF236, .prop 0 searchExAllF234 searchExAllF158 searchExAllF234),
  (searchExAllF235, .mp 177 178),
  (searchExAllF239, .prop 1 searchExAllF158 searchExAllF221 searchExAllF233),
  (searchExAllF238, .mp 179 180),
  (searchExAllF237, .mp 176 181),
  (searchExAllF242, .prop 1 searchExAllF158 searchExAllF194 searchExAllF232),
  (searchExAllF241, .mp 182 183),
  (searchExAllF240, .mp 155 184),
  (searchExAllF246, .prop 0 searchExAllF232 searchExAllF244 searchExAllF232),
  (searchExAllF248, .prop 0 searchExAllF246 searchExAllF158 searchExAllF246),
  (searchExAllF247, .mp 186 187),
  (searchExAllF251, .prop 1 searchExAllF158 searchExAllF232 searchExAllF245),
  (searchExAllF250, .mp 188 189),
  (searchExAllF249, .mp 185 190),
  (searchExAllF253, .prop 0 searchExAllF244 searchExAllF193 searchExAllF193),
  (searchExAllF257, .prop 0 searchExAllF244 searchExAllF255 searchExAllF193),
  (searchExAllF259, .prop 2 searchExAllF243 searchExAllF254 searchExAllF193),
  (searchExAllF261, .prop 0 searchExAllF259 searchExAllF244 searchExAllF193),
  (searchExAllF260, .mp 194 195),
  (searchExAllF264, .prop 1 searchExAllF244 searchExAllF256 searchExAllF258),
  (searchExAllF263, .mp 196 197),
  (searchExAllF262, .mp 193 198)]

set_option maxRecDepth 100000 in
def searchExAllC2 : List (Formula × Just) := [
  (searchExAllF266, .prop 2 searchExAllF252 searchExAllF193 searchExAllF193),
  (searchExAllF268, .prop 0 searchExAllF266 searchExAllF244 searchExAllF193),
  (searchExAllF267, .mp 200 201),
  (searchExAllF271, .prop 1 searchExAllF244 searchExAllF258 searchExAllF265),
  (searchExAllF270, .mp 202 203),
  (searchExAllF269, .mp 199 204),
  (searchExAllF274, .prop 1 searchExAllF244 searchExAllF252 searchExAllF193),
  (searchExAllF273, .mp 205 206),
  (searchExAllF272, .mp 192 207),
  (searchExAllF276, .prop 0 searchExAllF272 searchExAllF158 searchExAllF272),
  (searchExAllF275, .mp 208 209),
  (searchExAllF279, .prop 1 searchExAllF244 searchExAllF193 searchExAllF4),
  (searchExAllF281, .prop 0 searchExAllF279 searchExAllF158 searchExAllF279),
  (searchExAllF280, .mp 211 212),
  (searchExAllF284, .prop 1 searchExAllF158 searchExAllF245 searchExAllF278),
  (searchExAllF283, .mp 213 214),
  (searchExAllF282, .mp 191 215),
  (searchExAllF287, .prop 1 searchExAllF158 searchExAllF272 searchExAllF277),
  (searchExAllF286, .mp 216 217),
  (searchExAllF285, .mp 210 218),
  (searchExAllF289, .prop 0 searchExAllF3 searchExAllF277 searchExAllF243),
  (searchExAllF288, .mp 123 220),
  (searchExAllF291, .prop 2 searchExAllF3 searchExAllF243 searchExAllF243),
  (searchExAllF294, .prop 1 searchExAllF277 searchExAllF3 searchExAllF243),
  (searchExAllF293, .mp 222 223),
  (searchExAllF292, .mp 221 224),
  (searchExAllF296, .prop 0 searchExAllF292 searchExAllF158 searchExAllF292),
  (searchExAllF295, .mp 225 226),
  (searchExAllF299, .prop 1 searchExAllF158 searchExAllF277 searchExAllF243),
  (searchExAllF298, .mp 227 228),
  (searchExAllF297, .mp 219 229),
  (searchExAllF300, .gen 230),
  (searchExAllF303, .allD searchExAllF158 searchExAllF243),
  (searchExAllF302, .mp 231 232)]

def searchExAllP0 : List Formula := []
def searchExAllP1 : List Formula := searchExAllP0 ++ searchExAllC0.map Prod.fst
def searchExAllP2 : List Formula := searchExAllP1 ++ searchExAllC1.map Prod.fst

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchExAll_ok0 : checkDeriv searchExAllP0 searchExAllC0 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchExAll_ok1 : checkDeriv searchExAllP1 searchExAllC1 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 34 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchExAll_ok2 : checkDeriv searchExAllP2 searchExAllC2 = true := by decide +kernel

def searchExAllT2 : List (Formula × Just) := searchExAllC2
def searchExAllT1 : List (Formula × Just) := searchExAllC1 ++ searchExAllT2
def searchExAllT0 : List (Formula × Just) := searchExAllC0 ++ searchExAllT1

theorem searchExAll_tail2 : checkDeriv searchExAllP2 searchExAllT2 = true := searchExAll_ok2
theorem searchExAll_tail1 : checkDeriv searchExAllP1 searchExAllT1 = true := by
  rw [searchExAllT1, checkDeriv_append, searchExAll_ok1, Bool.true_and]
  exact searchExAll_tail2
theorem searchExAll_tail0 : checkDeriv searchExAllP0 searchExAllT0 = true := by
  rw [searchExAllT0, checkDeriv_append, searchExAll_ok0, Bool.true_and]
  exact searchExAll_tail1

set_option maxRecDepth 100000 in
/-- The formula above, found by the search and checked by the kernel. -/
theorem searchExAll_checks : Derives searchExAllT0 searchExAllF302 :=
  ⟨searchExAll_tail0, by decide +kernel⟩

end Ant.FOL
