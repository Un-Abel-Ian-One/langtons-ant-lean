/-
A first-order proof found by `tools/fo_search.py`:

    (forall x. R(x,x)) -> (forall x. forall y. forall z. ((R(x,y) & R(x,z)) -> R(y,z))) -> ((forall
        x. forall y. (R(x,y) -> R(y,x))) & (forall x. forall y. forall z. ((R(x,y) & R(y,z)) ->
        R(x,z))))

A proof for people, following the proof the search found (the derivation
below is a Hilbert proof of the same formula):

    Assume ∀x R(x, x).
    Assume ∀x ∀y ∀z ((R(x, y) ∧ R(x, z)) → R(y, z)).
    We show ∀x ∀y (R(x, y) → R(y, x)) and ∀x ∀y ∀z ((R(x, y) ∧ R(y, z)) → R(x, z)).
      Let a be arbitrary.
      Let b be arbitrary.
      Assume R(a, b).
      R(b, a): by ∀x ∀y ∀z ((R(x, y) ∧ R(x, z)) → R(y, z)) at a, b, a, from R(a, b) ∧ R(a, a).
        We show R(a, b) and R(a, a).
          R(a, b): assumed.
          R(a, a): by ∀x R(x, x) at a.
      Let a be arbitrary.
      Let b be arbitrary.
      Let c be arbitrary.
      Assume R(a, b) ∧ R(b, c).
      R(a, c): by ∀x ∀y ∀z ((R(x, y) ∧ R(x, z)) → R(y, z)) at b, a, c, from R(b, a) ∧ R(b, c).
        We show R(b, a) and R(b, c).
          R(b, a): by ∀x ∀y ∀z ((R(x, y) ∧ R(x, z)) → R(y, z)) at a, b, a, from R(a, b) ∧ R(a, a).
            We show R(a, b) and R(a, a).
              R(a, b): by R(a, b) ∧ R(b, c).
              R(a, a): by ∀x R(x, x) at a.
          R(b, c): by R(a, b) ∧ R(b, c).
    This proves (∀x R(x, x)) → (∀x ∀y ∀z ((R(x, y) ∧ R(x, z)) → R(y, z))) → (∀x ∀y (R(x, y) → R(y,
        x))) ∧ (∀x ∀y ∀z ((R(x, y) ∧ R(y, z)) → R(x, z))).

The derivation is for the checker of `Lpl/FOL.lean`; the kernel checks it in chunks
(`checkDeriv_append`). By `provable_iff_ant` (`Lpl/FOLAnt.lean`) the ant accepts it.
Generated: do not edit.
-/
import Lpl.FOL

namespace Ant.FOL
-- (forall x. R(x,x)) -> (forall x. forall y. forall z. ((R(x,y) & R(x,z)) -> R(y,z))) -> ((forall
-- x. forall y. (R(x,y) -> R(y,x))) & (forall x. forall y. forall z. ((R(x,y) & R(y,z)) ->
-- R(x,z))))
-- found by tools/fo_search.py: 1327 lines, 1695 formulas, checked in 14 chunks

def searchEquivF0 : Formula := .atom 1 [2, 1]
def searchEquivF1 : Formula := .atom 1 [2, 0]
def searchEquivF2 : Formula := .neg searchEquivF1
def searchEquivF3 : Formula := .imp searchEquivF0 searchEquivF2
def searchEquivF4 : Formula := .neg searchEquivF3
def searchEquivF5 : Formula := .atom 1 [1, 0]
def searchEquivF6 : Formula := .imp searchEquivF4 searchEquivF5
def searchEquivF7 : Formula := .all searchEquivF6
def searchEquivF8 : Formula := .all searchEquivF7
def searchEquivF9 : Formula := .all searchEquivF8
def searchEquivF10 : Formula := .imp searchEquivF5 searchEquivF9
def searchEquivF11 : Formula := .imp searchEquivF9 searchEquivF10
def searchEquivF12 : Formula := .atom 1 [0, 0]
def searchEquivF13 : Formula := .all searchEquivF12
def searchEquivF14 : Formula := .imp searchEquivF13 searchEquivF11
def searchEquivF15 : Formula := .imp searchEquivF11 searchEquivF14
def searchEquivF16 : Formula := .imp searchEquivF5 searchEquivF13
def searchEquivF17 : Formula := .imp searchEquivF13 searchEquivF16
def searchEquivF18 : Formula := .imp searchEquivF9 searchEquivF16
def searchEquivF19 : Formula := .imp searchEquivF16 searchEquivF18
def searchEquivF20 : Formula := .imp searchEquivF13 searchEquivF19
def searchEquivF21 : Formula := .imp searchEquivF19 searchEquivF20
def searchEquivF22 : Formula := .imp searchEquivF13 searchEquivF18
def searchEquivF23 : Formula := .imp searchEquivF17 searchEquivF22
def searchEquivF24 : Formula := .imp searchEquivF20 searchEquivF23
def searchEquivF25 : Formula := .atom 1 [3, 1]
def searchEquivF26 : Formula := .atom 1 [3, 0]
def searchEquivF27 : Formula := .neg searchEquivF26
def searchEquivF28 : Formula := .imp searchEquivF25 searchEquivF27
def searchEquivF29 : Formula := .neg searchEquivF28
def searchEquivF30 : Formula := .imp searchEquivF29 searchEquivF5
def searchEquivF31 : Formula := .all searchEquivF30
def searchEquivF32 : Formula := .all searchEquivF31
def searchEquivF33 : Formula := .imp searchEquivF9 searchEquivF32
def searchEquivF34 : Formula := .imp searchEquivF5 searchEquivF33
def searchEquivF35 : Formula := .imp searchEquivF33 searchEquivF34
def searchEquivF36 : Formula := .imp searchEquivF9 searchEquivF34
def searchEquivF37 : Formula := .imp searchEquivF34 searchEquivF36
def searchEquivF38 : Formula := .imp searchEquivF13 searchEquivF36
def searchEquivF39 : Formula := .imp searchEquivF36 searchEquivF38
def searchEquivF40 : Formula := .imp searchEquivF5 searchEquivF32
def searchEquivF41 : Formula := .imp searchEquivF10 searchEquivF40
def searchEquivF42 : Formula := .imp searchEquivF34 searchEquivF41
def searchEquivF43 : Formula := .imp searchEquivF9 searchEquivF42
def searchEquivF44 : Formula := .imp searchEquivF42 searchEquivF43
def searchEquivF45 : Formula := .imp searchEquivF9 searchEquivF41
def searchEquivF46 : Formula := .imp searchEquivF36 searchEquivF45
def searchEquivF47 : Formula := .imp searchEquivF43 searchEquivF46
def searchEquivF48 : Formula := .imp searchEquivF9 searchEquivF40
def searchEquivF49 : Formula := .imp searchEquivF11 searchEquivF48
def searchEquivF50 : Formula := .imp searchEquivF45 searchEquivF49
def searchEquivF51 : Formula := .imp searchEquivF36 searchEquivF50
def searchEquivF52 : Formula := .imp searchEquivF50 searchEquivF51
def searchEquivF53 : Formula := .imp searchEquivF36 searchEquivF49
def searchEquivF54 : Formula := .imp searchEquivF46 searchEquivF53
def searchEquivF55 : Formula := .imp searchEquivF51 searchEquivF54
def searchEquivF56 : Formula := .imp searchEquivF13 searchEquivF53
def searchEquivF57 : Formula := .imp searchEquivF53 searchEquivF56
def searchEquivF58 : Formula := .imp searchEquivF13 searchEquivF49
def searchEquivF59 : Formula := .imp searchEquivF38 searchEquivF58
def searchEquivF60 : Formula := .imp searchEquivF56 searchEquivF59
def searchEquivF61 : Formula := .imp searchEquivF13 searchEquivF48
def searchEquivF62 : Formula := .imp searchEquivF14 searchEquivF61
def searchEquivF63 : Formula := .imp searchEquivF58 searchEquivF62
def searchEquivF64 : Formula := .imp searchEquivF32 searchEquivF7
def searchEquivF65 : Formula := .imp searchEquivF5 searchEquivF64
def searchEquivF66 : Formula := .imp searchEquivF64 searchEquivF65
def searchEquivF67 : Formula := .imp searchEquivF9 searchEquivF65
def searchEquivF68 : Formula := .imp searchEquivF65 searchEquivF67
def searchEquivF69 : Formula := .imp searchEquivF13 searchEquivF67
def searchEquivF70 : Formula := .imp searchEquivF67 searchEquivF69
def searchEquivF71 : Formula := .imp searchEquivF5 searchEquivF7
def searchEquivF72 : Formula := .imp searchEquivF40 searchEquivF71
def searchEquivF73 : Formula := .imp searchEquivF65 searchEquivF72
def searchEquivF74 : Formula := .imp searchEquivF9 searchEquivF73
def searchEquivF75 : Formula := .imp searchEquivF73 searchEquivF74
def searchEquivF76 : Formula := .imp searchEquivF9 searchEquivF72
def searchEquivF77 : Formula := .imp searchEquivF67 searchEquivF76
def searchEquivF78 : Formula := .imp searchEquivF74 searchEquivF77
def searchEquivF79 : Formula := .imp searchEquivF9 searchEquivF71
def searchEquivF80 : Formula := .imp searchEquivF48 searchEquivF79
def searchEquivF81 : Formula := .imp searchEquivF76 searchEquivF80
def searchEquivF82 : Formula := .imp searchEquivF67 searchEquivF81
def searchEquivF83 : Formula := .imp searchEquivF81 searchEquivF82
def searchEquivF84 : Formula := .imp searchEquivF67 searchEquivF80
def searchEquivF85 : Formula := .imp searchEquivF77 searchEquivF84
def searchEquivF86 : Formula := .imp searchEquivF82 searchEquivF85
def searchEquivF87 : Formula := .imp searchEquivF13 searchEquivF84
def searchEquivF88 : Formula := .imp searchEquivF84 searchEquivF87
def searchEquivF89 : Formula := .imp searchEquivF13 searchEquivF80
def searchEquivF90 : Formula := .imp searchEquivF69 searchEquivF89
def searchEquivF91 : Formula := .imp searchEquivF87 searchEquivF90
def searchEquivF92 : Formula := .imp searchEquivF13 searchEquivF79
def searchEquivF93 : Formula := .imp searchEquivF61 searchEquivF92
def searchEquivF94 : Formula := .imp searchEquivF89 searchEquivF93
def searchEquivF95 : Formula := .atom 1 [1, 1]
def searchEquivF96 : Formula := .neg searchEquivF95
def searchEquivF97 : Formula := .imp searchEquivF5 searchEquivF96
def searchEquivF98 : Formula := .neg searchEquivF97
def searchEquivF99 : Formula := .atom 1 [0, 1]
def searchEquivF100 : Formula := .imp searchEquivF98 searchEquivF99
def searchEquivF101 : Formula := .imp searchEquivF7 searchEquivF100
def searchEquivF102 : Formula := .imp searchEquivF5 searchEquivF101
def searchEquivF103 : Formula := .imp searchEquivF101 searchEquivF102
def searchEquivF104 : Formula := .imp searchEquivF9 searchEquivF102
def searchEquivF105 : Formula := .imp searchEquivF102 searchEquivF104
def searchEquivF106 : Formula := .imp searchEquivF13 searchEquivF104
def searchEquivF107 : Formula := .imp searchEquivF104 searchEquivF106
def searchEquivF108 : Formula := .imp searchEquivF5 searchEquivF100
def searchEquivF109 : Formula := .imp searchEquivF71 searchEquivF108
def searchEquivF110 : Formula := .imp searchEquivF102 searchEquivF109
def searchEquivF111 : Formula := .imp searchEquivF9 searchEquivF110
def searchEquivF112 : Formula := .imp searchEquivF110 searchEquivF111
def searchEquivF113 : Formula := .imp searchEquivF9 searchEquivF109
def searchEquivF114 : Formula := .imp searchEquivF104 searchEquivF113
def searchEquivF115 : Formula := .imp searchEquivF111 searchEquivF114
def searchEquivF116 : Formula := .imp searchEquivF9 searchEquivF108
def searchEquivF117 : Formula := .imp searchEquivF79 searchEquivF116
def searchEquivF118 : Formula := .imp searchEquivF113 searchEquivF117
def searchEquivF119 : Formula := .imp searchEquivF104 searchEquivF118
def searchEquivF120 : Formula := .imp searchEquivF118 searchEquivF119
def searchEquivF121 : Formula := .imp searchEquivF104 searchEquivF117
def searchEquivF122 : Formula := .imp searchEquivF114 searchEquivF121
def searchEquivF123 : Formula := .imp searchEquivF119 searchEquivF122
def searchEquivF124 : Formula := .imp searchEquivF13 searchEquivF121
def searchEquivF125 : Formula := .imp searchEquivF121 searchEquivF124
def searchEquivF126 : Formula := .imp searchEquivF13 searchEquivF117
def searchEquivF127 : Formula := .imp searchEquivF106 searchEquivF126
def searchEquivF128 : Formula := .imp searchEquivF124 searchEquivF127
def searchEquivF129 : Formula := .imp searchEquivF13 searchEquivF116
def searchEquivF130 : Formula := .imp searchEquivF92 searchEquivF129
def searchEquivF131 : Formula := .imp searchEquivF126 searchEquivF130
def searchEquivF132 : Formula := .imp searchEquivF5 searchEquivF5
def searchEquivF133 : Formula := .imp searchEquivF5 searchEquivF132
def searchEquivF134 : Formula := .imp searchEquivF132 searchEquivF5
def searchEquivF135 : Formula := .imp searchEquivF5 searchEquivF134
def searchEquivF136 : Formula := .imp searchEquivF133 searchEquivF132
def searchEquivF137 : Formula := .imp searchEquivF135 searchEquivF136
def searchEquivF138 : Formula := .imp searchEquivF9 searchEquivF132
def searchEquivF139 : Formula := .imp searchEquivF132 searchEquivF138
def searchEquivF140 : Formula := .imp searchEquivF13 searchEquivF138
def searchEquivF141 : Formula := .imp searchEquivF138 searchEquivF140
def searchEquivF142 : Formula := .imp searchEquivF13 searchEquivF95
def searchEquivF143 : Formula := .imp searchEquivF5 searchEquivF142
def searchEquivF144 : Formula := .imp searchEquivF142 searchEquivF143
def searchEquivF145 : Formula := .imp searchEquivF9 searchEquivF143
def searchEquivF146 : Formula := .imp searchEquivF143 searchEquivF145
def searchEquivF147 : Formula := .imp searchEquivF13 searchEquivF145
def searchEquivF148 : Formula := .imp searchEquivF145 searchEquivF147
def searchEquivF149 : Formula := .imp searchEquivF5 searchEquivF95
def searchEquivF150 : Formula := .imp searchEquivF16 searchEquivF149
def searchEquivF151 : Formula := .imp searchEquivF143 searchEquivF150
def searchEquivF152 : Formula := .imp searchEquivF9 searchEquivF151
def searchEquivF153 : Formula := .imp searchEquivF151 searchEquivF152
def searchEquivF154 : Formula := .imp searchEquivF9 searchEquivF150
def searchEquivF155 : Formula := .imp searchEquivF145 searchEquivF154
def searchEquivF156 : Formula := .imp searchEquivF152 searchEquivF155
def searchEquivF157 : Formula := .imp searchEquivF9 searchEquivF149
def searchEquivF158 : Formula := .imp searchEquivF18 searchEquivF157
def searchEquivF159 : Formula := .imp searchEquivF154 searchEquivF158
def searchEquivF160 : Formula := .imp searchEquivF145 searchEquivF159
def searchEquivF161 : Formula := .imp searchEquivF159 searchEquivF160
def searchEquivF162 : Formula := .imp searchEquivF145 searchEquivF158
def searchEquivF163 : Formula := .imp searchEquivF155 searchEquivF162
def searchEquivF164 : Formula := .imp searchEquivF160 searchEquivF163
def searchEquivF165 : Formula := .imp searchEquivF13 searchEquivF162
def searchEquivF166 : Formula := .imp searchEquivF162 searchEquivF165
def searchEquivF167 : Formula := .imp searchEquivF13 searchEquivF158
def searchEquivF168 : Formula := .imp searchEquivF147 searchEquivF167
def searchEquivF169 : Formula := .imp searchEquivF165 searchEquivF168
def searchEquivF170 : Formula := .imp searchEquivF13 searchEquivF157
def searchEquivF171 : Formula := .imp searchEquivF22 searchEquivF170
def searchEquivF172 : Formula := .imp searchEquivF167 searchEquivF171
def searchEquivF173 : Formula := .imp searchEquivF97 searchEquivF97
def searchEquivF174 : Formula := .imp searchEquivF97 searchEquivF173
def searchEquivF175 : Formula := .imp searchEquivF173 searchEquivF97
def searchEquivF176 : Formula := .imp searchEquivF97 searchEquivF175
def searchEquivF177 : Formula := .imp searchEquivF174 searchEquivF173
def searchEquivF178 : Formula := .imp searchEquivF176 searchEquivF177
def searchEquivF179 : Formula := .imp searchEquivF95 searchEquivF173
def searchEquivF180 : Formula := .imp searchEquivF173 searchEquivF179
def searchEquivF181 : Formula := .imp searchEquivF5 searchEquivF179
def searchEquivF182 : Formula := .imp searchEquivF179 searchEquivF181
def searchEquivF183 : Formula := .imp searchEquivF97 searchEquivF5
def searchEquivF184 : Formula := .imp searchEquivF5 searchEquivF183
def searchEquivF185 : Formula := .imp searchEquivF95 searchEquivF183
def searchEquivF186 : Formula := .imp searchEquivF183 searchEquivF185
def searchEquivF187 : Formula := .imp searchEquivF5 searchEquivF186
def searchEquivF188 : Formula := .imp searchEquivF186 searchEquivF187
def searchEquivF189 : Formula := .imp searchEquivF5 searchEquivF185
def searchEquivF190 : Formula := .imp searchEquivF184 searchEquivF189
def searchEquivF191 : Formula := .imp searchEquivF187 searchEquivF190
def searchEquivF192 : Formula := .imp searchEquivF97 searchEquivF96
def searchEquivF193 : Formula := .imp searchEquivF183 searchEquivF192
def searchEquivF194 : Formula := .imp searchEquivF173 searchEquivF193
def searchEquivF195 : Formula := .imp searchEquivF95 searchEquivF194
def searchEquivF196 : Formula := .imp searchEquivF194 searchEquivF195
def searchEquivF197 : Formula := .imp searchEquivF95 searchEquivF193
def searchEquivF198 : Formula := .imp searchEquivF179 searchEquivF197
def searchEquivF199 : Formula := .imp searchEquivF195 searchEquivF198
def searchEquivF200 : Formula := .imp searchEquivF95 searchEquivF192
def searchEquivF201 : Formula := .imp searchEquivF185 searchEquivF200
def searchEquivF202 : Formula := .imp searchEquivF197 searchEquivF201
def searchEquivF203 : Formula := .imp searchEquivF179 searchEquivF202
def searchEquivF204 : Formula := .imp searchEquivF202 searchEquivF203
def searchEquivF205 : Formula := .imp searchEquivF179 searchEquivF201
def searchEquivF206 : Formula := .imp searchEquivF198 searchEquivF205
def searchEquivF207 : Formula := .imp searchEquivF203 searchEquivF206
def searchEquivF208 : Formula := .imp searchEquivF5 searchEquivF205
def searchEquivF209 : Formula := .imp searchEquivF205 searchEquivF208
def searchEquivF210 : Formula := .imp searchEquivF5 searchEquivF201
def searchEquivF211 : Formula := .imp searchEquivF181 searchEquivF210
def searchEquivF212 : Formula := .imp searchEquivF208 searchEquivF211
def searchEquivF213 : Formula := .imp searchEquivF5 searchEquivF200
def searchEquivF214 : Formula := .imp searchEquivF189 searchEquivF213
def searchEquivF215 : Formula := .imp searchEquivF210 searchEquivF214
def searchEquivF216 : Formula := .imp searchEquivF97 searchEquivF95
def searchEquivF217 : Formula := .imp searchEquivF95 searchEquivF216
def searchEquivF218 : Formula := .imp searchEquivF5 searchEquivF217
def searchEquivF219 : Formula := .imp searchEquivF217 searchEquivF218
def searchEquivF220 : Formula := .atom 0 []
def searchEquivF221 : Formula := .imp searchEquivF220 searchEquivF220
def searchEquivF222 : Formula := .neg searchEquivF221
def searchEquivF223 : Formula := .neg searchEquivF222
def searchEquivF224 : Formula := .imp searchEquivF223 searchEquivF96
def searchEquivF225 : Formula := .imp searchEquivF96 searchEquivF224
def searchEquivF226 : Formula := .imp searchEquivF95 searchEquivF222
def searchEquivF227 : Formula := .imp searchEquivF224 searchEquivF226
def searchEquivF228 : Formula := .imp searchEquivF96 searchEquivF227
def searchEquivF229 : Formula := .imp searchEquivF227 searchEquivF228
def searchEquivF230 : Formula := .imp searchEquivF96 searchEquivF226
def searchEquivF231 : Formula := .imp searchEquivF225 searchEquivF230
def searchEquivF232 : Formula := .imp searchEquivF228 searchEquivF231
def searchEquivF233 : Formula := .imp searchEquivF97 searchEquivF230
def searchEquivF234 : Formula := .imp searchEquivF230 searchEquivF233
def searchEquivF235 : Formula := .imp searchEquivF95 searchEquivF233
def searchEquivF236 : Formula := .imp searchEquivF233 searchEquivF235
def searchEquivF237 : Formula := .imp searchEquivF5 searchEquivF235
def searchEquivF238 : Formula := .imp searchEquivF235 searchEquivF237
def searchEquivF239 : Formula := .imp searchEquivF97 searchEquivF226
def searchEquivF240 : Formula := .imp searchEquivF192 searchEquivF239
def searchEquivF241 : Formula := .imp searchEquivF233 searchEquivF240
def searchEquivF242 : Formula := .imp searchEquivF95 searchEquivF241
def searchEquivF243 : Formula := .imp searchEquivF241 searchEquivF242
def searchEquivF244 : Formula := .imp searchEquivF95 searchEquivF240
def searchEquivF245 : Formula := .imp searchEquivF235 searchEquivF244
def searchEquivF246 : Formula := .imp searchEquivF242 searchEquivF245
def searchEquivF247 : Formula := .imp searchEquivF95 searchEquivF239
def searchEquivF248 : Formula := .imp searchEquivF200 searchEquivF247
def searchEquivF249 : Formula := .imp searchEquivF244 searchEquivF248
def searchEquivF250 : Formula := .imp searchEquivF235 searchEquivF249
def searchEquivF251 : Formula := .imp searchEquivF249 searchEquivF250
def searchEquivF252 : Formula := .imp searchEquivF235 searchEquivF248
def searchEquivF253 : Formula := .imp searchEquivF245 searchEquivF252
def searchEquivF254 : Formula := .imp searchEquivF250 searchEquivF253
def searchEquivF255 : Formula := .imp searchEquivF5 searchEquivF252
def searchEquivF256 : Formula := .imp searchEquivF252 searchEquivF255
def searchEquivF257 : Formula := .imp searchEquivF5 searchEquivF248
def searchEquivF258 : Formula := .imp searchEquivF237 searchEquivF257
def searchEquivF259 : Formula := .imp searchEquivF255 searchEquivF258
def searchEquivF260 : Formula := .imp searchEquivF5 searchEquivF247
def searchEquivF261 : Formula := .imp searchEquivF213 searchEquivF260
def searchEquivF262 : Formula := .imp searchEquivF257 searchEquivF261
def searchEquivF263 : Formula := .imp searchEquivF97 searchEquivF222
def searchEquivF264 : Formula := .imp searchEquivF216 searchEquivF263
def searchEquivF265 : Formula := .imp searchEquivF239 searchEquivF264
def searchEquivF266 : Formula := .imp searchEquivF95 searchEquivF265
def searchEquivF267 : Formula := .imp searchEquivF265 searchEquivF266
def searchEquivF268 : Formula := .imp searchEquivF95 searchEquivF264
def searchEquivF269 : Formula := .imp searchEquivF247 searchEquivF268
def searchEquivF270 : Formula := .imp searchEquivF266 searchEquivF269
def searchEquivF271 : Formula := .imp searchEquivF95 searchEquivF263
def searchEquivF272 : Formula := .imp searchEquivF217 searchEquivF271
def searchEquivF273 : Formula := .imp searchEquivF268 searchEquivF272
def searchEquivF274 : Formula := .imp searchEquivF247 searchEquivF273
def searchEquivF275 : Formula := .imp searchEquivF273 searchEquivF274
def searchEquivF276 : Formula := .imp searchEquivF247 searchEquivF272
def searchEquivF277 : Formula := .imp searchEquivF269 searchEquivF276
def searchEquivF278 : Formula := .imp searchEquivF274 searchEquivF277
def searchEquivF279 : Formula := .imp searchEquivF5 searchEquivF276
def searchEquivF280 : Formula := .imp searchEquivF276 searchEquivF279
def searchEquivF281 : Formula := .imp searchEquivF5 searchEquivF272
def searchEquivF282 : Formula := .imp searchEquivF260 searchEquivF281
def searchEquivF283 : Formula := .imp searchEquivF279 searchEquivF282
def searchEquivF284 : Formula := .imp searchEquivF5 searchEquivF271
def searchEquivF285 : Formula := .imp searchEquivF218 searchEquivF284
def searchEquivF286 : Formula := .imp searchEquivF281 searchEquivF285
def searchEquivF287 : Formula := .neg searchEquivF98
def searchEquivF288 : Formula := .imp searchEquivF287 searchEquivF263
def searchEquivF289 : Formula := .imp searchEquivF263 searchEquivF288
def searchEquivF290 : Formula := .imp searchEquivF97 searchEquivF287
def searchEquivF291 : Formula := .imp searchEquivF287 searchEquivF290
def searchEquivF292 : Formula := .neg searchEquivF290
def searchEquivF293 : Formula := .neg searchEquivF292
def searchEquivF294 : Formula := .imp searchEquivF293 searchEquivF287
def searchEquivF295 : Formula := .imp searchEquivF287 searchEquivF294
def searchEquivF296 : Formula := .imp searchEquivF98 searchEquivF292
def searchEquivF297 : Formula := .imp searchEquivF294 searchEquivF296
def searchEquivF298 : Formula := .imp searchEquivF287 searchEquivF297
def searchEquivF299 : Formula := .imp searchEquivF297 searchEquivF298
def searchEquivF300 : Formula := .imp searchEquivF287 searchEquivF296
def searchEquivF301 : Formula := .imp searchEquivF295 searchEquivF300
def searchEquivF302 : Formula := .imp searchEquivF298 searchEquivF301
def searchEquivF303 : Formula := .imp searchEquivF290 searchEquivF97
def searchEquivF304 : Formula := .imp searchEquivF296 searchEquivF303
def searchEquivF305 : Formula := .imp searchEquivF287 searchEquivF304
def searchEquivF306 : Formula := .imp searchEquivF304 searchEquivF305
def searchEquivF307 : Formula := .imp searchEquivF287 searchEquivF303
def searchEquivF308 : Formula := .imp searchEquivF300 searchEquivF307
def searchEquivF309 : Formula := .imp searchEquivF305 searchEquivF308
def searchEquivF310 : Formula := .imp searchEquivF287 searchEquivF97
def searchEquivF311 : Formula := .imp searchEquivF291 searchEquivF310
def searchEquivF312 : Formula := .imp searchEquivF307 searchEquivF311
def searchEquivF313 : Formula := .imp searchEquivF263 searchEquivF310
def searchEquivF314 : Formula := .imp searchEquivF310 searchEquivF313
def searchEquivF315 : Formula := .imp searchEquivF287 searchEquivF222
def searchEquivF316 : Formula := .imp searchEquivF310 searchEquivF315
def searchEquivF317 : Formula := .imp searchEquivF288 searchEquivF316
def searchEquivF318 : Formula := .imp searchEquivF263 searchEquivF317
def searchEquivF319 : Formula := .imp searchEquivF317 searchEquivF318
def searchEquivF320 : Formula := .imp searchEquivF263 searchEquivF316
def searchEquivF321 : Formula := .imp searchEquivF289 searchEquivF320
def searchEquivF322 : Formula := .imp searchEquivF318 searchEquivF321
def searchEquivF323 : Formula := .imp searchEquivF263 searchEquivF315
def searchEquivF324 : Formula := .imp searchEquivF313 searchEquivF323
def searchEquivF325 : Formula := .imp searchEquivF320 searchEquivF324
def searchEquivF326 : Formula := .imp searchEquivF98 searchEquivF220
def searchEquivF327 : Formula := .imp searchEquivF220 searchEquivF326
def searchEquivF328 : Formula := .imp searchEquivF326 searchEquivF220
def searchEquivF329 : Formula := .imp searchEquivF220 searchEquivF328
def searchEquivF330 : Formula := .imp searchEquivF327 searchEquivF221
def searchEquivF331 : Formula := .imp searchEquivF329 searchEquivF330
def searchEquivF332 : Formula := .imp searchEquivF315 searchEquivF221
def searchEquivF333 : Formula := .imp searchEquivF221 searchEquivF332
def searchEquivF334 : Formula := .imp searchEquivF221 searchEquivF98
def searchEquivF335 : Formula := .imp searchEquivF315 searchEquivF334
def searchEquivF336 : Formula := .imp searchEquivF315 searchEquivF98
def searchEquivF337 : Formula := .imp searchEquivF332 searchEquivF336
def searchEquivF338 : Formula := .imp searchEquivF335 searchEquivF337
def searchEquivF339 : Formula := .imp searchEquivF263 searchEquivF336
def searchEquivF340 : Formula := .imp searchEquivF336 searchEquivF339
def searchEquivF341 : Formula := .imp searchEquivF263 searchEquivF98
def searchEquivF342 : Formula := .imp searchEquivF323 searchEquivF341
def searchEquivF343 : Formula := .imp searchEquivF339 searchEquivF342
def searchEquivF344 : Formula := .imp searchEquivF95 searchEquivF341
def searchEquivF345 : Formula := .imp searchEquivF341 searchEquivF344
def searchEquivF346 : Formula := .imp searchEquivF5 searchEquivF344
def searchEquivF347 : Formula := .imp searchEquivF344 searchEquivF346
def searchEquivF348 : Formula := .imp searchEquivF95 searchEquivF98
def searchEquivF349 : Formula := .imp searchEquivF271 searchEquivF348
def searchEquivF350 : Formula := .imp searchEquivF344 searchEquivF349
def searchEquivF351 : Formula := .imp searchEquivF5 searchEquivF350
def searchEquivF352 : Formula := .imp searchEquivF350 searchEquivF351
def searchEquivF353 : Formula := .imp searchEquivF5 searchEquivF349
def searchEquivF354 : Formula := .imp searchEquivF346 searchEquivF353
def searchEquivF355 : Formula := .imp searchEquivF351 searchEquivF354
def searchEquivF356 : Formula := .imp searchEquivF5 searchEquivF348
def searchEquivF357 : Formula := .imp searchEquivF284 searchEquivF356
def searchEquivF358 : Formula := .imp searchEquivF353 searchEquivF357
def searchEquivF359 : Formula := .imp searchEquivF5 searchEquivF356
def searchEquivF360 : Formula := .imp searchEquivF356 searchEquivF359
def searchEquivF361 : Formula := .imp searchEquivF9 searchEquivF359
def searchEquivF362 : Formula := .imp searchEquivF359 searchEquivF361
def searchEquivF363 : Formula := .imp searchEquivF13 searchEquivF361
def searchEquivF364 : Formula := .imp searchEquivF361 searchEquivF363
def searchEquivF365 : Formula := .imp searchEquivF132 searchEquivF356
def searchEquivF366 : Formula := .imp searchEquivF359 searchEquivF365
def searchEquivF367 : Formula := .imp searchEquivF9 searchEquivF366
def searchEquivF368 : Formula := .imp searchEquivF366 searchEquivF367
def searchEquivF369 : Formula := .imp searchEquivF9 searchEquivF365
def searchEquivF370 : Formula := .imp searchEquivF361 searchEquivF369
def searchEquivF371 : Formula := .imp searchEquivF367 searchEquivF370
def searchEquivF372 : Formula := .imp searchEquivF9 searchEquivF356
def searchEquivF373 : Formula := .imp searchEquivF138 searchEquivF372
def searchEquivF374 : Formula := .imp searchEquivF369 searchEquivF373
def searchEquivF375 : Formula := .imp searchEquivF361 searchEquivF374
def searchEquivF376 : Formula := .imp searchEquivF374 searchEquivF375
def searchEquivF377 : Formula := .imp searchEquivF361 searchEquivF373
def searchEquivF378 : Formula := .imp searchEquivF370 searchEquivF377
def searchEquivF379 : Formula := .imp searchEquivF375 searchEquivF378
def searchEquivF380 : Formula := .imp searchEquivF13 searchEquivF377
def searchEquivF381 : Formula := .imp searchEquivF377 searchEquivF380
def searchEquivF382 : Formula := .imp searchEquivF13 searchEquivF373
def searchEquivF383 : Formula := .imp searchEquivF363 searchEquivF382
def searchEquivF384 : Formula := .imp searchEquivF380 searchEquivF383
def searchEquivF385 : Formula := .imp searchEquivF13 searchEquivF372
def searchEquivF386 : Formula := .imp searchEquivF140 searchEquivF385
def searchEquivF387 : Formula := .imp searchEquivF382 searchEquivF386
def searchEquivF388 : Formula := .imp searchEquivF5 searchEquivF98
def searchEquivF389 : Formula := .imp searchEquivF149 searchEquivF388
def searchEquivF390 : Formula := .imp searchEquivF356 searchEquivF389
def searchEquivF391 : Formula := .imp searchEquivF9 searchEquivF390
def searchEquivF392 : Formula := .imp searchEquivF390 searchEquivF391
def searchEquivF393 : Formula := .imp searchEquivF9 searchEquivF389
def searchEquivF394 : Formula := .imp searchEquivF372 searchEquivF393
def searchEquivF395 : Formula := .imp searchEquivF391 searchEquivF394
def searchEquivF396 : Formula := .imp searchEquivF9 searchEquivF388
def searchEquivF397 : Formula := .imp searchEquivF157 searchEquivF396
def searchEquivF398 : Formula := .imp searchEquivF393 searchEquivF397
def searchEquivF399 : Formula := .imp searchEquivF372 searchEquivF398
def searchEquivF400 : Formula := .imp searchEquivF398 searchEquivF399
def searchEquivF401 : Formula := .imp searchEquivF372 searchEquivF397
def searchEquivF402 : Formula := .imp searchEquivF394 searchEquivF401
def searchEquivF403 : Formula := .imp searchEquivF399 searchEquivF402
def searchEquivF404 : Formula := .imp searchEquivF13 searchEquivF401
def searchEquivF405 : Formula := .imp searchEquivF401 searchEquivF404
def searchEquivF406 : Formula := .imp searchEquivF13 searchEquivF397
def searchEquivF407 : Formula := .imp searchEquivF385 searchEquivF406
def searchEquivF408 : Formula := .imp searchEquivF404 searchEquivF407
def searchEquivF409 : Formula := .imp searchEquivF13 searchEquivF396
def searchEquivF410 : Formula := .imp searchEquivF170 searchEquivF409
def searchEquivF411 : Formula := .imp searchEquivF406 searchEquivF410
def searchEquivF412 : Formula := .imp searchEquivF5 searchEquivF99
def searchEquivF413 : Formula := .imp searchEquivF388 searchEquivF412
def searchEquivF414 : Formula := .imp searchEquivF108 searchEquivF413
def searchEquivF415 : Formula := .imp searchEquivF9 searchEquivF414
def searchEquivF416 : Formula := .imp searchEquivF414 searchEquivF415
def searchEquivF417 : Formula := .imp searchEquivF9 searchEquivF413
def searchEquivF418 : Formula := .imp searchEquivF116 searchEquivF417
def searchEquivF419 : Formula := .imp searchEquivF415 searchEquivF418
def searchEquivF420 : Formula := .imp searchEquivF9 searchEquivF412
def searchEquivF421 : Formula := .imp searchEquivF396 searchEquivF420
def searchEquivF422 : Formula := .imp searchEquivF417 searchEquivF421
def searchEquivF423 : Formula := .imp searchEquivF116 searchEquivF422
def searchEquivF424 : Formula := .imp searchEquivF422 searchEquivF423
def searchEquivF425 : Formula := .imp searchEquivF116 searchEquivF421
def searchEquivF426 : Formula := .imp searchEquivF418 searchEquivF425
def searchEquivF427 : Formula := .imp searchEquivF423 searchEquivF426
def searchEquivF428 : Formula := .imp searchEquivF13 searchEquivF425
def searchEquivF429 : Formula := .imp searchEquivF425 searchEquivF428
def searchEquivF430 : Formula := .imp searchEquivF13 searchEquivF421
def searchEquivF431 : Formula := .imp searchEquivF129 searchEquivF430
def searchEquivF432 : Formula := .imp searchEquivF428 searchEquivF431
def searchEquivF433 : Formula := .imp searchEquivF13 searchEquivF420
def searchEquivF434 : Formula := .imp searchEquivF409 searchEquivF433
def searchEquivF435 : Formula := .imp searchEquivF430 searchEquivF434
def searchEquivF436 : Formula := .all searchEquivF433
def searchEquivF437 : Formula := .all searchEquivF420
def searchEquivF438 : Formula := .imp searchEquivF13 searchEquivF437
def searchEquivF439 : Formula := .imp searchEquivF436 searchEquivF438
def searchEquivF440 : Formula := .all searchEquivF412
def searchEquivF441 : Formula := .imp searchEquivF9 searchEquivF440
def searchEquivF442 : Formula := .imp searchEquivF437 searchEquivF441
def searchEquivF443 : Formula := .imp searchEquivF13 searchEquivF442
def searchEquivF444 : Formula := .imp searchEquivF442 searchEquivF443
def searchEquivF445 : Formula := .imp searchEquivF13 searchEquivF441
def searchEquivF446 : Formula := .imp searchEquivF438 searchEquivF445
def searchEquivF447 : Formula := .imp searchEquivF443 searchEquivF446
def searchEquivF448 : Formula := .imp searchEquivF436 searchEquivF446
def searchEquivF449 : Formula := .imp searchEquivF446 searchEquivF448
def searchEquivF450 : Formula := .imp searchEquivF436 searchEquivF445
def searchEquivF451 : Formula := .imp searchEquivF439 searchEquivF450
def searchEquivF452 : Formula := .imp searchEquivF448 searchEquivF451
def searchEquivF453 : Formula := .all searchEquivF445
def searchEquivF454 : Formula := .all searchEquivF441
def searchEquivF455 : Formula := .imp searchEquivF13 searchEquivF454
def searchEquivF456 : Formula := .imp searchEquivF453 searchEquivF455
def searchEquivF457 : Formula := .all searchEquivF440
def searchEquivF458 : Formula := .imp searchEquivF9 searchEquivF457
def searchEquivF459 : Formula := .imp searchEquivF454 searchEquivF458
def searchEquivF460 : Formula := .imp searchEquivF13 searchEquivF459
def searchEquivF461 : Formula := .imp searchEquivF459 searchEquivF460
def searchEquivF462 : Formula := .imp searchEquivF13 searchEquivF458
def searchEquivF463 : Formula := .imp searchEquivF455 searchEquivF462
def searchEquivF464 : Formula := .imp searchEquivF460 searchEquivF463
def searchEquivF465 : Formula := .imp searchEquivF453 searchEquivF463
def searchEquivF466 : Formula := .imp searchEquivF463 searchEquivF465
def searchEquivF467 : Formula := .imp searchEquivF453 searchEquivF462
def searchEquivF468 : Formula := .imp searchEquivF456 searchEquivF467
def searchEquivF469 : Formula := .imp searchEquivF465 searchEquivF468
def searchEquivF470 : Formula := .neg searchEquivF5
def searchEquivF471 : Formula := .imp searchEquivF0 searchEquivF470
def searchEquivF472 : Formula := .neg searchEquivF471
def searchEquivF473 : Formula := .imp searchEquivF472 searchEquivF9
def searchEquivF474 : Formula := .imp searchEquivF9 searchEquivF473
def searchEquivF475 : Formula := .imp searchEquivF13 searchEquivF474
def searchEquivF476 : Formula := .imp searchEquivF474 searchEquivF475
def searchEquivF477 : Formula := .imp searchEquivF472 searchEquivF13
def searchEquivF478 : Formula := .imp searchEquivF13 searchEquivF477
def searchEquivF479 : Formula := .imp searchEquivF9 searchEquivF477
def searchEquivF480 : Formula := .imp searchEquivF477 searchEquivF479
def searchEquivF481 : Formula := .imp searchEquivF13 searchEquivF480
def searchEquivF482 : Formula := .imp searchEquivF480 searchEquivF481
def searchEquivF483 : Formula := .imp searchEquivF13 searchEquivF479
def searchEquivF484 : Formula := .imp searchEquivF478 searchEquivF483
def searchEquivF485 : Formula := .imp searchEquivF481 searchEquivF484
def searchEquivF486 : Formula := .imp searchEquivF472 searchEquivF33
def searchEquivF487 : Formula := .imp searchEquivF33 searchEquivF486
def searchEquivF488 : Formula := .imp searchEquivF9 searchEquivF486
def searchEquivF489 : Formula := .imp searchEquivF486 searchEquivF488
def searchEquivF490 : Formula := .imp searchEquivF13 searchEquivF488
def searchEquivF491 : Formula := .imp searchEquivF488 searchEquivF490
def searchEquivF492 : Formula := .imp searchEquivF472 searchEquivF32
def searchEquivF493 : Formula := .imp searchEquivF473 searchEquivF492
def searchEquivF494 : Formula := .imp searchEquivF486 searchEquivF493
def searchEquivF495 : Formula := .imp searchEquivF9 searchEquivF494
def searchEquivF496 : Formula := .imp searchEquivF494 searchEquivF495
def searchEquivF497 : Formula := .imp searchEquivF9 searchEquivF493
def searchEquivF498 : Formula := .imp searchEquivF488 searchEquivF497
def searchEquivF499 : Formula := .imp searchEquivF495 searchEquivF498
def searchEquivF500 : Formula := .imp searchEquivF9 searchEquivF492
def searchEquivF501 : Formula := .imp searchEquivF474 searchEquivF500
def searchEquivF502 : Formula := .imp searchEquivF497 searchEquivF501
def searchEquivF503 : Formula := .imp searchEquivF488 searchEquivF502
def searchEquivF504 : Formula := .imp searchEquivF502 searchEquivF503
def searchEquivF505 : Formula := .imp searchEquivF488 searchEquivF501
def searchEquivF506 : Formula := .imp searchEquivF498 searchEquivF505
def searchEquivF507 : Formula := .imp searchEquivF503 searchEquivF506
def searchEquivF508 : Formula := .imp searchEquivF13 searchEquivF505
def searchEquivF509 : Formula := .imp searchEquivF505 searchEquivF508
def searchEquivF510 : Formula := .imp searchEquivF13 searchEquivF501
def searchEquivF511 : Formula := .imp searchEquivF490 searchEquivF510
def searchEquivF512 : Formula := .imp searchEquivF508 searchEquivF511
def searchEquivF513 : Formula := .imp searchEquivF13 searchEquivF500
def searchEquivF514 : Formula := .imp searchEquivF475 searchEquivF513
def searchEquivF515 : Formula := .imp searchEquivF510 searchEquivF514
def searchEquivF516 : Formula := .atom 1 [4, 1]
def searchEquivF517 : Formula := .atom 1 [4, 0]
def searchEquivF518 : Formula := .neg searchEquivF517
def searchEquivF519 : Formula := .imp searchEquivF516 searchEquivF518
def searchEquivF520 : Formula := .neg searchEquivF519
def searchEquivF521 : Formula := .imp searchEquivF520 searchEquivF5
def searchEquivF522 : Formula := .all searchEquivF521
def searchEquivF523 : Formula := .all searchEquivF522
def searchEquivF524 : Formula := .imp searchEquivF9 searchEquivF523
def searchEquivF525 : Formula := .imp searchEquivF472 searchEquivF524
def searchEquivF526 : Formula := .imp searchEquivF524 searchEquivF525
def searchEquivF527 : Formula := .imp searchEquivF9 searchEquivF525
def searchEquivF528 : Formula := .imp searchEquivF525 searchEquivF527
def searchEquivF529 : Formula := .imp searchEquivF13 searchEquivF527
def searchEquivF530 : Formula := .imp searchEquivF527 searchEquivF529
def searchEquivF531 : Formula := .imp searchEquivF472 searchEquivF523
def searchEquivF532 : Formula := .imp searchEquivF473 searchEquivF531
def searchEquivF533 : Formula := .imp searchEquivF525 searchEquivF532
def searchEquivF534 : Formula := .imp searchEquivF9 searchEquivF533
def searchEquivF535 : Formula := .imp searchEquivF533 searchEquivF534
def searchEquivF536 : Formula := .imp searchEquivF9 searchEquivF532
def searchEquivF537 : Formula := .imp searchEquivF527 searchEquivF536
def searchEquivF538 : Formula := .imp searchEquivF534 searchEquivF537
def searchEquivF539 : Formula := .imp searchEquivF9 searchEquivF531
def searchEquivF540 : Formula := .imp searchEquivF474 searchEquivF539
def searchEquivF541 : Formula := .imp searchEquivF536 searchEquivF540
def searchEquivF542 : Formula := .imp searchEquivF527 searchEquivF541
def searchEquivF543 : Formula := .imp searchEquivF541 searchEquivF542
def searchEquivF544 : Formula := .imp searchEquivF527 searchEquivF540
def searchEquivF545 : Formula := .imp searchEquivF537 searchEquivF544
def searchEquivF546 : Formula := .imp searchEquivF542 searchEquivF545
def searchEquivF547 : Formula := .imp searchEquivF13 searchEquivF544
def searchEquivF548 : Formula := .imp searchEquivF544 searchEquivF547
def searchEquivF549 : Formula := .imp searchEquivF13 searchEquivF540
def searchEquivF550 : Formula := .imp searchEquivF529 searchEquivF549
def searchEquivF551 : Formula := .imp searchEquivF547 searchEquivF550
def searchEquivF552 : Formula := .imp searchEquivF13 searchEquivF539
def searchEquivF553 : Formula := .imp searchEquivF475 searchEquivF552
def searchEquivF554 : Formula := .imp searchEquivF549 searchEquivF553
def searchEquivF555 : Formula := .neg searchEquivF470
def searchEquivF556 : Formula := .neg searchEquivF555
def searchEquivF557 : Formula := .imp searchEquivF470 searchEquivF556
def searchEquivF558 : Formula := .imp searchEquivF556 searchEquivF557
def searchEquivF559 : Formula := .neg searchEquivF557
def searchEquivF560 : Formula := .neg searchEquivF559
def searchEquivF561 : Formula := .imp searchEquivF560 searchEquivF556
def searchEquivF562 : Formula := .imp searchEquivF556 searchEquivF561
def searchEquivF563 : Formula := .imp searchEquivF555 searchEquivF559
def searchEquivF564 : Formula := .imp searchEquivF561 searchEquivF563
def searchEquivF565 : Formula := .imp searchEquivF556 searchEquivF564
def searchEquivF566 : Formula := .imp searchEquivF564 searchEquivF565
def searchEquivF567 : Formula := .imp searchEquivF556 searchEquivF563
def searchEquivF568 : Formula := .imp searchEquivF562 searchEquivF567
def searchEquivF569 : Formula := .imp searchEquivF565 searchEquivF568
def searchEquivF570 : Formula := .imp searchEquivF557 searchEquivF470
def searchEquivF571 : Formula := .imp searchEquivF563 searchEquivF570
def searchEquivF572 : Formula := .imp searchEquivF556 searchEquivF571
def searchEquivF573 : Formula := .imp searchEquivF571 searchEquivF572
def searchEquivF574 : Formula := .imp searchEquivF556 searchEquivF570
def searchEquivF575 : Formula := .imp searchEquivF567 searchEquivF574
def searchEquivF576 : Formula := .imp searchEquivF572 searchEquivF575
def searchEquivF577 : Formula := .imp searchEquivF556 searchEquivF470
def searchEquivF578 : Formula := .imp searchEquivF558 searchEquivF577
def searchEquivF579 : Formula := .imp searchEquivF574 searchEquivF578
def searchEquivF580 : Formula := .imp searchEquivF470 searchEquivF471
def searchEquivF581 : Formula := .neg searchEquivF472
def searchEquivF582 : Formula := .neg searchEquivF581
def searchEquivF583 : Formula := .imp searchEquivF471 searchEquivF582
def searchEquivF584 : Formula := .imp searchEquivF582 searchEquivF583
def searchEquivF585 : Formula := .neg searchEquivF583
def searchEquivF586 : Formula := .neg searchEquivF585
def searchEquivF587 : Formula := .imp searchEquivF586 searchEquivF582
def searchEquivF588 : Formula := .imp searchEquivF582 searchEquivF587
def searchEquivF589 : Formula := .imp searchEquivF581 searchEquivF585
def searchEquivF590 : Formula := .imp searchEquivF587 searchEquivF589
def searchEquivF591 : Formula := .imp searchEquivF582 searchEquivF590
def searchEquivF592 : Formula := .imp searchEquivF590 searchEquivF591
def searchEquivF593 : Formula := .imp searchEquivF582 searchEquivF589
def searchEquivF594 : Formula := .imp searchEquivF588 searchEquivF593
def searchEquivF595 : Formula := .imp searchEquivF591 searchEquivF594
def searchEquivF596 : Formula := .imp searchEquivF583 searchEquivF472
def searchEquivF597 : Formula := .imp searchEquivF589 searchEquivF596
def searchEquivF598 : Formula := .imp searchEquivF582 searchEquivF597
def searchEquivF599 : Formula := .imp searchEquivF597 searchEquivF598
def searchEquivF600 : Formula := .imp searchEquivF582 searchEquivF596
def searchEquivF601 : Formula := .imp searchEquivF593 searchEquivF600
def searchEquivF602 : Formula := .imp searchEquivF598 searchEquivF601
def searchEquivF603 : Formula := .imp searchEquivF582 searchEquivF472
def searchEquivF604 : Formula := .imp searchEquivF584 searchEquivF603
def searchEquivF605 : Formula := .imp searchEquivF600 searchEquivF604
def searchEquivF606 : Formula := .imp searchEquivF471 searchEquivF581
def searchEquivF607 : Formula := .imp searchEquivF603 searchEquivF606
def searchEquivF608 : Formula := .imp searchEquivF556 searchEquivF580
def searchEquivF609 : Formula := .imp searchEquivF580 searchEquivF608
def searchEquivF610 : Formula := .imp searchEquivF556 searchEquivF471
def searchEquivF611 : Formula := .imp searchEquivF577 searchEquivF610
def searchEquivF612 : Formula := .imp searchEquivF608 searchEquivF611
def searchEquivF613 : Formula := .imp searchEquivF556 searchEquivF606
def searchEquivF614 : Formula := .imp searchEquivF606 searchEquivF613
def searchEquivF615 : Formula := .imp searchEquivF556 searchEquivF581
def searchEquivF616 : Formula := .imp searchEquivF610 searchEquivF615
def searchEquivF617 : Formula := .imp searchEquivF613 searchEquivF616
def searchEquivF618 : Formula := .imp searchEquivF472 searchEquivF555
def searchEquivF619 : Formula := .imp searchEquivF615 searchEquivF618
def searchEquivF620 : Formula := .atom 1 [3, 2]
def searchEquivF621 : Formula := .imp searchEquivF620 searchEquivF27
def searchEquivF622 : Formula := .neg searchEquivF621
def searchEquivF623 : Formula := .imp searchEquivF622 searchEquivF1
def searchEquivF624 : Formula := .all searchEquivF623
def searchEquivF625 : Formula := .imp searchEquivF523 searchEquivF624
def searchEquivF626 : Formula := .imp searchEquivF472 searchEquivF625
def searchEquivF627 : Formula := .imp searchEquivF625 searchEquivF626
def searchEquivF628 : Formula := .imp searchEquivF9 searchEquivF626
def searchEquivF629 : Formula := .imp searchEquivF626 searchEquivF628
def searchEquivF630 : Formula := .imp searchEquivF13 searchEquivF628
def searchEquivF631 : Formula := .imp searchEquivF628 searchEquivF630
def searchEquivF632 : Formula := .imp searchEquivF472 searchEquivF624
def searchEquivF633 : Formula := .imp searchEquivF531 searchEquivF632
def searchEquivF634 : Formula := .imp searchEquivF626 searchEquivF633
def searchEquivF635 : Formula := .imp searchEquivF9 searchEquivF634
def searchEquivF636 : Formula := .imp searchEquivF634 searchEquivF635
def searchEquivF637 : Formula := .imp searchEquivF9 searchEquivF633
def searchEquivF638 : Formula := .imp searchEquivF628 searchEquivF637
def searchEquivF639 : Formula := .imp searchEquivF635 searchEquivF638
def searchEquivF640 : Formula := .imp searchEquivF9 searchEquivF632
def searchEquivF641 : Formula := .imp searchEquivF539 searchEquivF640
def searchEquivF642 : Formula := .imp searchEquivF637 searchEquivF641
def searchEquivF643 : Formula := .imp searchEquivF628 searchEquivF642
def searchEquivF644 : Formula := .imp searchEquivF642 searchEquivF643
def searchEquivF645 : Formula := .imp searchEquivF628 searchEquivF641
def searchEquivF646 : Formula := .imp searchEquivF638 searchEquivF645
def searchEquivF647 : Formula := .imp searchEquivF643 searchEquivF646
def searchEquivF648 : Formula := .imp searchEquivF13 searchEquivF645
def searchEquivF649 : Formula := .imp searchEquivF645 searchEquivF648
def searchEquivF650 : Formula := .imp searchEquivF13 searchEquivF641
def searchEquivF651 : Formula := .imp searchEquivF630 searchEquivF650
def searchEquivF652 : Formula := .imp searchEquivF648 searchEquivF651
def searchEquivF653 : Formula := .imp searchEquivF13 searchEquivF640
def searchEquivF654 : Formula := .imp searchEquivF552 searchEquivF653
def searchEquivF655 : Formula := .imp searchEquivF650 searchEquivF654
def searchEquivF656 : Formula := .imp searchEquivF472 searchEquivF472
def searchEquivF657 : Formula := .imp searchEquivF472 searchEquivF656
def searchEquivF658 : Formula := .imp searchEquivF656 searchEquivF472
def searchEquivF659 : Formula := .imp searchEquivF472 searchEquivF658
def searchEquivF660 : Formula := .imp searchEquivF657 searchEquivF656
def searchEquivF661 : Formula := .imp searchEquivF659 searchEquivF660
def searchEquivF662 : Formula := .imp searchEquivF9 searchEquivF656
def searchEquivF663 : Formula := .imp searchEquivF656 searchEquivF662
def searchEquivF664 : Formula := .imp searchEquivF13 searchEquivF662
def searchEquivF665 : Formula := .imp searchEquivF662 searchEquivF664
def searchEquivF666 : Formula := .imp searchEquivF472 searchEquivF618
def searchEquivF667 : Formula := .imp searchEquivF618 searchEquivF666
def searchEquivF668 : Formula := .imp searchEquivF9 searchEquivF666
def searchEquivF669 : Formula := .imp searchEquivF666 searchEquivF668
def searchEquivF670 : Formula := .imp searchEquivF13 searchEquivF668
def searchEquivF671 : Formula := .imp searchEquivF668 searchEquivF670
def searchEquivF672 : Formula := .imp searchEquivF656 searchEquivF618
def searchEquivF673 : Formula := .imp searchEquivF666 searchEquivF672
def searchEquivF674 : Formula := .imp searchEquivF9 searchEquivF673
def searchEquivF675 : Formula := .imp searchEquivF673 searchEquivF674
def searchEquivF676 : Formula := .imp searchEquivF9 searchEquivF672
def searchEquivF677 : Formula := .imp searchEquivF668 searchEquivF676
def searchEquivF678 : Formula := .imp searchEquivF674 searchEquivF677
def searchEquivF679 : Formula := .imp searchEquivF9 searchEquivF618
def searchEquivF680 : Formula := .imp searchEquivF662 searchEquivF679
def searchEquivF681 : Formula := .imp searchEquivF676 searchEquivF680
def searchEquivF682 : Formula := .imp searchEquivF668 searchEquivF681
def searchEquivF683 : Formula := .imp searchEquivF681 searchEquivF682
def searchEquivF684 : Formula := .imp searchEquivF668 searchEquivF680
def searchEquivF685 : Formula := .imp searchEquivF677 searchEquivF684
def searchEquivF686 : Formula := .imp searchEquivF682 searchEquivF685
def searchEquivF687 : Formula := .imp searchEquivF13 searchEquivF684
def searchEquivF688 : Formula := .imp searchEquivF684 searchEquivF687
def searchEquivF689 : Formula := .imp searchEquivF13 searchEquivF680
def searchEquivF690 : Formula := .imp searchEquivF670 searchEquivF689
def searchEquivF691 : Formula := .imp searchEquivF687 searchEquivF690
def searchEquivF692 : Formula := .imp searchEquivF13 searchEquivF679
def searchEquivF693 : Formula := .imp searchEquivF664 searchEquivF692
def searchEquivF694 : Formula := .imp searchEquivF689 searchEquivF693
def searchEquivF695 : Formula := .imp searchEquivF5 searchEquivF555
def searchEquivF696 : Formula := .imp searchEquivF555 searchEquivF695
def searchEquivF697 : Formula := .neg searchEquivF695
def searchEquivF698 : Formula := .neg searchEquivF697
def searchEquivF699 : Formula := .imp searchEquivF698 searchEquivF555
def searchEquivF700 : Formula := .imp searchEquivF555 searchEquivF699
def searchEquivF701 : Formula := .imp searchEquivF470 searchEquivF697
def searchEquivF702 : Formula := .imp searchEquivF699 searchEquivF701
def searchEquivF703 : Formula := .imp searchEquivF555 searchEquivF702
def searchEquivF704 : Formula := .imp searchEquivF702 searchEquivF703
def searchEquivF705 : Formula := .imp searchEquivF555 searchEquivF701
def searchEquivF706 : Formula := .imp searchEquivF700 searchEquivF705
def searchEquivF707 : Formula := .imp searchEquivF703 searchEquivF706
def searchEquivF708 : Formula := .imp searchEquivF695 searchEquivF5
def searchEquivF709 : Formula := .imp searchEquivF701 searchEquivF708
def searchEquivF710 : Formula := .imp searchEquivF555 searchEquivF709
def searchEquivF711 : Formula := .imp searchEquivF709 searchEquivF710
def searchEquivF712 : Formula := .imp searchEquivF555 searchEquivF708
def searchEquivF713 : Formula := .imp searchEquivF705 searchEquivF712
def searchEquivF714 : Formula := .imp searchEquivF710 searchEquivF713
def searchEquivF715 : Formula := .imp searchEquivF555 searchEquivF5
def searchEquivF716 : Formula := .imp searchEquivF696 searchEquivF715
def searchEquivF717 : Formula := .imp searchEquivF712 searchEquivF716
def searchEquivF718 : Formula := .imp searchEquivF472 searchEquivF715
def searchEquivF719 : Formula := .imp searchEquivF715 searchEquivF718
def searchEquivF720 : Formula := .imp searchEquivF9 searchEquivF718
def searchEquivF721 : Formula := .imp searchEquivF718 searchEquivF720
def searchEquivF722 : Formula := .imp searchEquivF13 searchEquivF720
def searchEquivF723 : Formula := .imp searchEquivF720 searchEquivF722
def searchEquivF724 : Formula := .imp searchEquivF472 searchEquivF5
def searchEquivF725 : Formula := .imp searchEquivF618 searchEquivF724
def searchEquivF726 : Formula := .imp searchEquivF718 searchEquivF725
def searchEquivF727 : Formula := .imp searchEquivF9 searchEquivF726
def searchEquivF728 : Formula := .imp searchEquivF726 searchEquivF727
def searchEquivF729 : Formula := .imp searchEquivF9 searchEquivF725
def searchEquivF730 : Formula := .imp searchEquivF720 searchEquivF729
def searchEquivF731 : Formula := .imp searchEquivF727 searchEquivF730
def searchEquivF732 : Formula := .imp searchEquivF9 searchEquivF724
def searchEquivF733 : Formula := .imp searchEquivF679 searchEquivF732
def searchEquivF734 : Formula := .imp searchEquivF729 searchEquivF733
def searchEquivF735 : Formula := .imp searchEquivF720 searchEquivF734
def searchEquivF736 : Formula := .imp searchEquivF734 searchEquivF735
def searchEquivF737 : Formula := .imp searchEquivF720 searchEquivF733
def searchEquivF738 : Formula := .imp searchEquivF730 searchEquivF737
def searchEquivF739 : Formula := .imp searchEquivF735 searchEquivF738
def searchEquivF740 : Formula := .imp searchEquivF13 searchEquivF737
def searchEquivF741 : Formula := .imp searchEquivF737 searchEquivF740
def searchEquivF742 : Formula := .imp searchEquivF13 searchEquivF733
def searchEquivF743 : Formula := .imp searchEquivF722 searchEquivF742
def searchEquivF744 : Formula := .imp searchEquivF740 searchEquivF743
def searchEquivF745 : Formula := .imp searchEquivF13 searchEquivF732
def searchEquivF746 : Formula := .imp searchEquivF692 searchEquivF745
def searchEquivF747 : Formula := .imp searchEquivF742 searchEquivF746
def searchEquivF748 : Formula := .atom 1 [2, 2]
def searchEquivF749 : Formula := .neg searchEquivF748
def searchEquivF750 : Formula := .imp searchEquivF0 searchEquivF749
def searchEquivF751 : Formula := .neg searchEquivF750
def searchEquivF752 : Formula := .atom 1 [1, 2]
def searchEquivF753 : Formula := .imp searchEquivF751 searchEquivF752
def searchEquivF754 : Formula := .imp searchEquivF624 searchEquivF753
def searchEquivF755 : Formula := .imp searchEquivF472 searchEquivF754
def searchEquivF756 : Formula := .imp searchEquivF754 searchEquivF755
def searchEquivF757 : Formula := .imp searchEquivF9 searchEquivF755
def searchEquivF758 : Formula := .imp searchEquivF755 searchEquivF757
def searchEquivF759 : Formula := .imp searchEquivF13 searchEquivF757
def searchEquivF760 : Formula := .imp searchEquivF757 searchEquivF759
def searchEquivF761 : Formula := .imp searchEquivF472 searchEquivF753
def searchEquivF762 : Formula := .imp searchEquivF632 searchEquivF761
def searchEquivF763 : Formula := .imp searchEquivF755 searchEquivF762
def searchEquivF764 : Formula := .imp searchEquivF9 searchEquivF763
def searchEquivF765 : Formula := .imp searchEquivF763 searchEquivF764
def searchEquivF766 : Formula := .imp searchEquivF9 searchEquivF762
def searchEquivF767 : Formula := .imp searchEquivF757 searchEquivF766
def searchEquivF768 : Formula := .imp searchEquivF764 searchEquivF767
def searchEquivF769 : Formula := .imp searchEquivF9 searchEquivF761
def searchEquivF770 : Formula := .imp searchEquivF640 searchEquivF769
def searchEquivF771 : Formula := .imp searchEquivF766 searchEquivF770
def searchEquivF772 : Formula := .imp searchEquivF757 searchEquivF771
def searchEquivF773 : Formula := .imp searchEquivF771 searchEquivF772
def searchEquivF774 : Formula := .imp searchEquivF757 searchEquivF770
def searchEquivF775 : Formula := .imp searchEquivF767 searchEquivF774
def searchEquivF776 : Formula := .imp searchEquivF772 searchEquivF775
def searchEquivF777 : Formula := .imp searchEquivF13 searchEquivF774
def searchEquivF778 : Formula := .imp searchEquivF774 searchEquivF777
def searchEquivF779 : Formula := .imp searchEquivF13 searchEquivF770
def searchEquivF780 : Formula := .imp searchEquivF759 searchEquivF779
def searchEquivF781 : Formula := .imp searchEquivF777 searchEquivF780
def searchEquivF782 : Formula := .imp searchEquivF13 searchEquivF769
def searchEquivF783 : Formula := .imp searchEquivF653 searchEquivF782
def searchEquivF784 : Formula := .imp searchEquivF779 searchEquivF783
def searchEquivF785 : Formula := .atom 1 [2, 3]
def searchEquivF786 : Formula := .imp searchEquivF785 searchEquivF2
def searchEquivF787 : Formula := .neg searchEquivF786
def searchEquivF788 : Formula := .imp searchEquivF787 searchEquivF26
def searchEquivF789 : Formula := .all searchEquivF788
def searchEquivF790 : Formula := .imp searchEquivF32 searchEquivF789
def searchEquivF791 : Formula := .imp searchEquivF472 searchEquivF790
def searchEquivF792 : Formula := .imp searchEquivF790 searchEquivF791
def searchEquivF793 : Formula := .imp searchEquivF9 searchEquivF791
def searchEquivF794 : Formula := .imp searchEquivF791 searchEquivF793
def searchEquivF795 : Formula := .imp searchEquivF13 searchEquivF793
def searchEquivF796 : Formula := .imp searchEquivF793 searchEquivF795
def searchEquivF797 : Formula := .imp searchEquivF472 searchEquivF789
def searchEquivF798 : Formula := .imp searchEquivF492 searchEquivF797
def searchEquivF799 : Formula := .imp searchEquivF791 searchEquivF798
def searchEquivF800 : Formula := .imp searchEquivF9 searchEquivF799
def searchEquivF801 : Formula := .imp searchEquivF799 searchEquivF800
def searchEquivF802 : Formula := .imp searchEquivF9 searchEquivF798
def searchEquivF803 : Formula := .imp searchEquivF793 searchEquivF802
def searchEquivF804 : Formula := .imp searchEquivF800 searchEquivF803
def searchEquivF805 : Formula := .imp searchEquivF9 searchEquivF797
def searchEquivF806 : Formula := .imp searchEquivF500 searchEquivF805
def searchEquivF807 : Formula := .imp searchEquivF802 searchEquivF806
def searchEquivF808 : Formula := .imp searchEquivF793 searchEquivF807
def searchEquivF809 : Formula := .imp searchEquivF807 searchEquivF808
def searchEquivF810 : Formula := .imp searchEquivF793 searchEquivF806
def searchEquivF811 : Formula := .imp searchEquivF803 searchEquivF810
def searchEquivF812 : Formula := .imp searchEquivF808 searchEquivF811
def searchEquivF813 : Formula := .imp searchEquivF13 searchEquivF810
def searchEquivF814 : Formula := .imp searchEquivF810 searchEquivF813
def searchEquivF815 : Formula := .imp searchEquivF13 searchEquivF806
def searchEquivF816 : Formula := .imp searchEquivF795 searchEquivF815
def searchEquivF817 : Formula := .imp searchEquivF813 searchEquivF816
def searchEquivF818 : Formula := .imp searchEquivF13 searchEquivF805
def searchEquivF819 : Formula := .imp searchEquivF513 searchEquivF818
def searchEquivF820 : Formula := .imp searchEquivF815 searchEquivF819
def searchEquivF821 : Formula := .imp searchEquivF752 searchEquivF470
def searchEquivF822 : Formula := .neg searchEquivF821
def searchEquivF823 : Formula := .imp searchEquivF822 searchEquivF1
def searchEquivF824 : Formula := .imp searchEquivF789 searchEquivF823
def searchEquivF825 : Formula := .imp searchEquivF472 searchEquivF824
def searchEquivF826 : Formula := .imp searchEquivF824 searchEquivF825
def searchEquivF827 : Formula := .imp searchEquivF9 searchEquivF825
def searchEquivF828 : Formula := .imp searchEquivF825 searchEquivF827
def searchEquivF829 : Formula := .imp searchEquivF13 searchEquivF827
def searchEquivF830 : Formula := .imp searchEquivF827 searchEquivF829
def searchEquivF831 : Formula := .imp searchEquivF472 searchEquivF823
def searchEquivF832 : Formula := .imp searchEquivF797 searchEquivF831
def searchEquivF833 : Formula := .imp searchEquivF825 searchEquivF832
def searchEquivF834 : Formula := .imp searchEquivF9 searchEquivF833
def searchEquivF835 : Formula := .imp searchEquivF833 searchEquivF834
def searchEquivF836 : Formula := .imp searchEquivF9 searchEquivF832
def searchEquivF837 : Formula := .imp searchEquivF827 searchEquivF836
def searchEquivF838 : Formula := .imp searchEquivF834 searchEquivF837
def searchEquivF839 : Formula := .imp searchEquivF9 searchEquivF831
def searchEquivF840 : Formula := .imp searchEquivF805 searchEquivF839
def searchEquivF841 : Formula := .imp searchEquivF836 searchEquivF840
def searchEquivF842 : Formula := .imp searchEquivF827 searchEquivF841
def searchEquivF843 : Formula := .imp searchEquivF841 searchEquivF842
def searchEquivF844 : Formula := .imp searchEquivF827 searchEquivF840
def searchEquivF845 : Formula := .imp searchEquivF837 searchEquivF844
def searchEquivF846 : Formula := .imp searchEquivF842 searchEquivF845
def searchEquivF847 : Formula := .imp searchEquivF13 searchEquivF844
def searchEquivF848 : Formula := .imp searchEquivF844 searchEquivF847
def searchEquivF849 : Formula := .imp searchEquivF13 searchEquivF840
def searchEquivF850 : Formula := .imp searchEquivF829 searchEquivF849
def searchEquivF851 : Formula := .imp searchEquivF847 searchEquivF850
def searchEquivF852 : Formula := .imp searchEquivF13 searchEquivF839
def searchEquivF853 : Formula := .imp searchEquivF818 searchEquivF852
def searchEquivF854 : Formula := .imp searchEquivF849 searchEquivF853
def searchEquivF855 : Formula := .neg searchEquivF0
def searchEquivF856 : Formula := .imp searchEquivF555 searchEquivF855
def searchEquivF857 : Formula := .imp searchEquivF855 searchEquivF856
def searchEquivF858 : Formula := .imp searchEquivF856 searchEquivF471
def searchEquivF859 : Formula := .imp searchEquivF855 searchEquivF858
def searchEquivF860 : Formula := .imp searchEquivF858 searchEquivF859
def searchEquivF861 : Formula := .imp searchEquivF855 searchEquivF471
def searchEquivF862 : Formula := .imp searchEquivF857 searchEquivF861
def searchEquivF863 : Formula := .imp searchEquivF859 searchEquivF862
def searchEquivF864 : Formula := .imp searchEquivF855 searchEquivF606
def searchEquivF865 : Formula := .imp searchEquivF606 searchEquivF864
def searchEquivF866 : Formula := .imp searchEquivF855 searchEquivF581
def searchEquivF867 : Formula := .imp searchEquivF861 searchEquivF866
def searchEquivF868 : Formula := .imp searchEquivF864 searchEquivF867
def searchEquivF869 : Formula := .imp searchEquivF472 searchEquivF0
def searchEquivF870 : Formula := .imp searchEquivF866 searchEquivF869
def searchEquivF871 : Formula := .imp searchEquivF472 searchEquivF869
def searchEquivF872 : Formula := .imp searchEquivF869 searchEquivF871
def searchEquivF873 : Formula := .imp searchEquivF9 searchEquivF871
def searchEquivF874 : Formula := .imp searchEquivF871 searchEquivF873
def searchEquivF875 : Formula := .imp searchEquivF13 searchEquivF873
def searchEquivF876 : Formula := .imp searchEquivF873 searchEquivF875
def searchEquivF877 : Formula := .imp searchEquivF656 searchEquivF869
def searchEquivF878 : Formula := .imp searchEquivF871 searchEquivF877
def searchEquivF879 : Formula := .imp searchEquivF9 searchEquivF878
def searchEquivF880 : Formula := .imp searchEquivF878 searchEquivF879
def searchEquivF881 : Formula := .imp searchEquivF9 searchEquivF877
def searchEquivF882 : Formula := .imp searchEquivF873 searchEquivF881
def searchEquivF883 : Formula := .imp searchEquivF879 searchEquivF882
def searchEquivF884 : Formula := .imp searchEquivF9 searchEquivF869
def searchEquivF885 : Formula := .imp searchEquivF662 searchEquivF884
def searchEquivF886 : Formula := .imp searchEquivF881 searchEquivF885
def searchEquivF887 : Formula := .imp searchEquivF873 searchEquivF886
def searchEquivF888 : Formula := .imp searchEquivF886 searchEquivF887
def searchEquivF889 : Formula := .imp searchEquivF873 searchEquivF885
def searchEquivF890 : Formula := .imp searchEquivF882 searchEquivF889
def searchEquivF891 : Formula := .imp searchEquivF887 searchEquivF890
def searchEquivF892 : Formula := .imp searchEquivF13 searchEquivF889
def searchEquivF893 : Formula := .imp searchEquivF889 searchEquivF892
def searchEquivF894 : Formula := .imp searchEquivF13 searchEquivF885
def searchEquivF895 : Formula := .imp searchEquivF875 searchEquivF894
def searchEquivF896 : Formula := .imp searchEquivF892 searchEquivF895
def searchEquivF897 : Formula := .imp searchEquivF13 searchEquivF884
def searchEquivF898 : Formula := .imp searchEquivF664 searchEquivF897
def searchEquivF899 : Formula := .imp searchEquivF894 searchEquivF898
def searchEquivF900 : Formula := .imp searchEquivF13 searchEquivF748
def searchEquivF901 : Formula := .imp searchEquivF472 searchEquivF900
def searchEquivF902 : Formula := .imp searchEquivF900 searchEquivF901
def searchEquivF903 : Formula := .imp searchEquivF9 searchEquivF901
def searchEquivF904 : Formula := .imp searchEquivF901 searchEquivF903
def searchEquivF905 : Formula := .imp searchEquivF13 searchEquivF903
def searchEquivF906 : Formula := .imp searchEquivF903 searchEquivF905
def searchEquivF907 : Formula := .imp searchEquivF472 searchEquivF748
def searchEquivF908 : Formula := .imp searchEquivF477 searchEquivF907
def searchEquivF909 : Formula := .imp searchEquivF901 searchEquivF908
def searchEquivF910 : Formula := .imp searchEquivF9 searchEquivF909
def searchEquivF911 : Formula := .imp searchEquivF909 searchEquivF910
def searchEquivF912 : Formula := .imp searchEquivF9 searchEquivF908
def searchEquivF913 : Formula := .imp searchEquivF903 searchEquivF912
def searchEquivF914 : Formula := .imp searchEquivF910 searchEquivF913
def searchEquivF915 : Formula := .imp searchEquivF9 searchEquivF907
def searchEquivF916 : Formula := .imp searchEquivF479 searchEquivF915
def searchEquivF917 : Formula := .imp searchEquivF912 searchEquivF916
def searchEquivF918 : Formula := .imp searchEquivF903 searchEquivF917
def searchEquivF919 : Formula := .imp searchEquivF917 searchEquivF918
def searchEquivF920 : Formula := .imp searchEquivF903 searchEquivF916
def searchEquivF921 : Formula := .imp searchEquivF913 searchEquivF920
def searchEquivF922 : Formula := .imp searchEquivF918 searchEquivF921
def searchEquivF923 : Formula := .imp searchEquivF13 searchEquivF920
def searchEquivF924 : Formula := .imp searchEquivF920 searchEquivF923
def searchEquivF925 : Formula := .imp searchEquivF13 searchEquivF916
def searchEquivF926 : Formula := .imp searchEquivF905 searchEquivF925
def searchEquivF927 : Formula := .imp searchEquivF923 searchEquivF926
def searchEquivF928 : Formula := .imp searchEquivF13 searchEquivF915
def searchEquivF929 : Formula := .imp searchEquivF483 searchEquivF928
def searchEquivF930 : Formula := .imp searchEquivF925 searchEquivF929
def searchEquivF931 : Formula := .imp searchEquivF750 searchEquivF750
def searchEquivF932 : Formula := .imp searchEquivF750 searchEquivF931
def searchEquivF933 : Formula := .imp searchEquivF931 searchEquivF750
def searchEquivF934 : Formula := .imp searchEquivF750 searchEquivF933
def searchEquivF935 : Formula := .imp searchEquivF932 searchEquivF931
def searchEquivF936 : Formula := .imp searchEquivF934 searchEquivF935
def searchEquivF937 : Formula := .imp searchEquivF748 searchEquivF931
def searchEquivF938 : Formula := .imp searchEquivF931 searchEquivF937
def searchEquivF939 : Formula := .imp searchEquivF0 searchEquivF937
def searchEquivF940 : Formula := .imp searchEquivF937 searchEquivF939
def searchEquivF941 : Formula := .imp searchEquivF750 searchEquivF0
def searchEquivF942 : Formula := .imp searchEquivF0 searchEquivF941
def searchEquivF943 : Formula := .imp searchEquivF748 searchEquivF941
def searchEquivF944 : Formula := .imp searchEquivF941 searchEquivF943
def searchEquivF945 : Formula := .imp searchEquivF0 searchEquivF944
def searchEquivF946 : Formula := .imp searchEquivF944 searchEquivF945
def searchEquivF947 : Formula := .imp searchEquivF0 searchEquivF943
def searchEquivF948 : Formula := .imp searchEquivF942 searchEquivF947
def searchEquivF949 : Formula := .imp searchEquivF945 searchEquivF948
def searchEquivF950 : Formula := .imp searchEquivF750 searchEquivF749
def searchEquivF951 : Formula := .imp searchEquivF941 searchEquivF950
def searchEquivF952 : Formula := .imp searchEquivF931 searchEquivF951
def searchEquivF953 : Formula := .imp searchEquivF748 searchEquivF952
def searchEquivF954 : Formula := .imp searchEquivF952 searchEquivF953
def searchEquivF955 : Formula := .imp searchEquivF748 searchEquivF951
def searchEquivF956 : Formula := .imp searchEquivF937 searchEquivF955
def searchEquivF957 : Formula := .imp searchEquivF953 searchEquivF956
def searchEquivF958 : Formula := .imp searchEquivF748 searchEquivF950
def searchEquivF959 : Formula := .imp searchEquivF943 searchEquivF958
def searchEquivF960 : Formula := .imp searchEquivF955 searchEquivF959
def searchEquivF961 : Formula := .imp searchEquivF937 searchEquivF960
def searchEquivF962 : Formula := .imp searchEquivF960 searchEquivF961
def searchEquivF963 : Formula := .imp searchEquivF937 searchEquivF959
def searchEquivF964 : Formula := .imp searchEquivF956 searchEquivF963
def searchEquivF965 : Formula := .imp searchEquivF961 searchEquivF964
def searchEquivF966 : Formula := .imp searchEquivF0 searchEquivF963
def searchEquivF967 : Formula := .imp searchEquivF963 searchEquivF966
def searchEquivF968 : Formula := .imp searchEquivF0 searchEquivF959
def searchEquivF969 : Formula := .imp searchEquivF939 searchEquivF968
def searchEquivF970 : Formula := .imp searchEquivF966 searchEquivF969
def searchEquivF971 : Formula := .imp searchEquivF0 searchEquivF958
def searchEquivF972 : Formula := .imp searchEquivF947 searchEquivF971
def searchEquivF973 : Formula := .imp searchEquivF968 searchEquivF972
def searchEquivF974 : Formula := .imp searchEquivF750 searchEquivF748
def searchEquivF975 : Formula := .imp searchEquivF748 searchEquivF974
def searchEquivF976 : Formula := .imp searchEquivF0 searchEquivF975
def searchEquivF977 : Formula := .imp searchEquivF975 searchEquivF976
def searchEquivF978 : Formula := .imp searchEquivF223 searchEquivF749
def searchEquivF979 : Formula := .imp searchEquivF749 searchEquivF978
def searchEquivF980 : Formula := .imp searchEquivF748 searchEquivF222
def searchEquivF981 : Formula := .imp searchEquivF978 searchEquivF980
def searchEquivF982 : Formula := .imp searchEquivF749 searchEquivF981
def searchEquivF983 : Formula := .imp searchEquivF981 searchEquivF982
def searchEquivF984 : Formula := .imp searchEquivF749 searchEquivF980
def searchEquivF985 : Formula := .imp searchEquivF979 searchEquivF984
def searchEquivF986 : Formula := .imp searchEquivF982 searchEquivF985
def searchEquivF987 : Formula := .imp searchEquivF750 searchEquivF984
def searchEquivF988 : Formula := .imp searchEquivF984 searchEquivF987
def searchEquivF989 : Formula := .imp searchEquivF748 searchEquivF987
def searchEquivF990 : Formula := .imp searchEquivF987 searchEquivF989
def searchEquivF991 : Formula := .imp searchEquivF0 searchEquivF989
def searchEquivF992 : Formula := .imp searchEquivF989 searchEquivF991
def searchEquivF993 : Formula := .imp searchEquivF750 searchEquivF980
def searchEquivF994 : Formula := .imp searchEquivF950 searchEquivF993
def searchEquivF995 : Formula := .imp searchEquivF987 searchEquivF994
def searchEquivF996 : Formula := .imp searchEquivF748 searchEquivF995
def searchEquivF997 : Formula := .imp searchEquivF995 searchEquivF996
def searchEquivF998 : Formula := .imp searchEquivF748 searchEquivF994
def searchEquivF999 : Formula := .imp searchEquivF989 searchEquivF998
def searchEquivF1000 : Formula := .imp searchEquivF996 searchEquivF999
def searchEquivF1001 : Formula := .imp searchEquivF748 searchEquivF993
def searchEquivF1002 : Formula := .imp searchEquivF958 searchEquivF1001
def searchEquivF1003 : Formula := .imp searchEquivF998 searchEquivF1002
def searchEquivF1004 : Formula := .imp searchEquivF989 searchEquivF1003
def searchEquivF1005 : Formula := .imp searchEquivF1003 searchEquivF1004
def searchEquivF1006 : Formula := .imp searchEquivF989 searchEquivF1002
def searchEquivF1007 : Formula := .imp searchEquivF999 searchEquivF1006
def searchEquivF1008 : Formula := .imp searchEquivF1004 searchEquivF1007
def searchEquivF1009 : Formula := .imp searchEquivF0 searchEquivF1006
def searchEquivF1010 : Formula := .imp searchEquivF1006 searchEquivF1009
def searchEquivF1011 : Formula := .imp searchEquivF0 searchEquivF1002
def searchEquivF1012 : Formula := .imp searchEquivF991 searchEquivF1011
def searchEquivF1013 : Formula := .imp searchEquivF1009 searchEquivF1012
def searchEquivF1014 : Formula := .imp searchEquivF0 searchEquivF1001
def searchEquivF1015 : Formula := .imp searchEquivF971 searchEquivF1014
def searchEquivF1016 : Formula := .imp searchEquivF1011 searchEquivF1015
def searchEquivF1017 : Formula := .imp searchEquivF750 searchEquivF222
def searchEquivF1018 : Formula := .imp searchEquivF974 searchEquivF1017
def searchEquivF1019 : Formula := .imp searchEquivF993 searchEquivF1018
def searchEquivF1020 : Formula := .imp searchEquivF748 searchEquivF1019
def searchEquivF1021 : Formula := .imp searchEquivF1019 searchEquivF1020
def searchEquivF1022 : Formula := .imp searchEquivF748 searchEquivF1018
def searchEquivF1023 : Formula := .imp searchEquivF1001 searchEquivF1022
def searchEquivF1024 : Formula := .imp searchEquivF1020 searchEquivF1023
def searchEquivF1025 : Formula := .imp searchEquivF748 searchEquivF1017
def searchEquivF1026 : Formula := .imp searchEquivF975 searchEquivF1025
def searchEquivF1027 : Formula := .imp searchEquivF1022 searchEquivF1026
def searchEquivF1028 : Formula := .imp searchEquivF1001 searchEquivF1027
def searchEquivF1029 : Formula := .imp searchEquivF1027 searchEquivF1028
def searchEquivF1030 : Formula := .imp searchEquivF1001 searchEquivF1026
def searchEquivF1031 : Formula := .imp searchEquivF1023 searchEquivF1030
def searchEquivF1032 : Formula := .imp searchEquivF1028 searchEquivF1031
def searchEquivF1033 : Formula := .imp searchEquivF0 searchEquivF1030
def searchEquivF1034 : Formula := .imp searchEquivF1030 searchEquivF1033
def searchEquivF1035 : Formula := .imp searchEquivF0 searchEquivF1026
def searchEquivF1036 : Formula := .imp searchEquivF1014 searchEquivF1035
def searchEquivF1037 : Formula := .imp searchEquivF1033 searchEquivF1036
def searchEquivF1038 : Formula := .imp searchEquivF0 searchEquivF1025
def searchEquivF1039 : Formula := .imp searchEquivF976 searchEquivF1038
def searchEquivF1040 : Formula := .imp searchEquivF1035 searchEquivF1039
def searchEquivF1041 : Formula := .neg searchEquivF751
def searchEquivF1042 : Formula := .imp searchEquivF1041 searchEquivF1017
def searchEquivF1043 : Formula := .imp searchEquivF1017 searchEquivF1042
def searchEquivF1044 : Formula := .imp searchEquivF750 searchEquivF1041
def searchEquivF1045 : Formula := .imp searchEquivF1041 searchEquivF1044
def searchEquivF1046 : Formula := .neg searchEquivF1044
def searchEquivF1047 : Formula := .neg searchEquivF1046
def searchEquivF1048 : Formula := .imp searchEquivF1047 searchEquivF1041
def searchEquivF1049 : Formula := .imp searchEquivF1041 searchEquivF1048
def searchEquivF1050 : Formula := .imp searchEquivF751 searchEquivF1046
def searchEquivF1051 : Formula := .imp searchEquivF1048 searchEquivF1050
def searchEquivF1052 : Formula := .imp searchEquivF1041 searchEquivF1051
def searchEquivF1053 : Formula := .imp searchEquivF1051 searchEquivF1052
def searchEquivF1054 : Formula := .imp searchEquivF1041 searchEquivF1050
def searchEquivF1055 : Formula := .imp searchEquivF1049 searchEquivF1054
def searchEquivF1056 : Formula := .imp searchEquivF1052 searchEquivF1055
def searchEquivF1057 : Formula := .imp searchEquivF1044 searchEquivF750
def searchEquivF1058 : Formula := .imp searchEquivF1050 searchEquivF1057
def searchEquivF1059 : Formula := .imp searchEquivF1041 searchEquivF1058
def searchEquivF1060 : Formula := .imp searchEquivF1058 searchEquivF1059
def searchEquivF1061 : Formula := .imp searchEquivF1041 searchEquivF1057
def searchEquivF1062 : Formula := .imp searchEquivF1054 searchEquivF1061
def searchEquivF1063 : Formula := .imp searchEquivF1059 searchEquivF1062
def searchEquivF1064 : Formula := .imp searchEquivF1041 searchEquivF750
def searchEquivF1065 : Formula := .imp searchEquivF1045 searchEquivF1064
def searchEquivF1066 : Formula := .imp searchEquivF1061 searchEquivF1065
def searchEquivF1067 : Formula := .imp searchEquivF1017 searchEquivF1064
def searchEquivF1068 : Formula := .imp searchEquivF1064 searchEquivF1067
def searchEquivF1069 : Formula := .imp searchEquivF1041 searchEquivF222
def searchEquivF1070 : Formula := .imp searchEquivF1064 searchEquivF1069
def searchEquivF1071 : Formula := .imp searchEquivF1042 searchEquivF1070
def searchEquivF1072 : Formula := .imp searchEquivF1017 searchEquivF1071
def searchEquivF1073 : Formula := .imp searchEquivF1071 searchEquivF1072
def searchEquivF1074 : Formula := .imp searchEquivF1017 searchEquivF1070
def searchEquivF1075 : Formula := .imp searchEquivF1043 searchEquivF1074
def searchEquivF1076 : Formula := .imp searchEquivF1072 searchEquivF1075
def searchEquivF1077 : Formula := .imp searchEquivF1017 searchEquivF1069
def searchEquivF1078 : Formula := .imp searchEquivF1067 searchEquivF1077
def searchEquivF1079 : Formula := .imp searchEquivF1074 searchEquivF1078
def searchEquivF1080 : Formula := .imp searchEquivF1069 searchEquivF221
def searchEquivF1081 : Formula := .imp searchEquivF221 searchEquivF1080
def searchEquivF1082 : Formula := .imp searchEquivF221 searchEquivF751
def searchEquivF1083 : Formula := .imp searchEquivF1069 searchEquivF1082
def searchEquivF1084 : Formula := .imp searchEquivF1069 searchEquivF751
def searchEquivF1085 : Formula := .imp searchEquivF1080 searchEquivF1084
def searchEquivF1086 : Formula := .imp searchEquivF1083 searchEquivF1085
def searchEquivF1087 : Formula := .imp searchEquivF1017 searchEquivF1084
def searchEquivF1088 : Formula := .imp searchEquivF1084 searchEquivF1087
def searchEquivF1089 : Formula := .imp searchEquivF1017 searchEquivF751
def searchEquivF1090 : Formula := .imp searchEquivF1077 searchEquivF1089
def searchEquivF1091 : Formula := .imp searchEquivF1087 searchEquivF1090
def searchEquivF1092 : Formula := .imp searchEquivF748 searchEquivF1089
def searchEquivF1093 : Formula := .imp searchEquivF1089 searchEquivF1092
def searchEquivF1094 : Formula := .imp searchEquivF0 searchEquivF1092
def searchEquivF1095 : Formula := .imp searchEquivF1092 searchEquivF1094
def searchEquivF1096 : Formula := .imp searchEquivF748 searchEquivF751
def searchEquivF1097 : Formula := .imp searchEquivF1025 searchEquivF1096
def searchEquivF1098 : Formula := .imp searchEquivF1092 searchEquivF1097
def searchEquivF1099 : Formula := .imp searchEquivF0 searchEquivF1098
def searchEquivF1100 : Formula := .imp searchEquivF1098 searchEquivF1099
def searchEquivF1101 : Formula := .imp searchEquivF0 searchEquivF1097
def searchEquivF1102 : Formula := .imp searchEquivF1094 searchEquivF1101
def searchEquivF1103 : Formula := .imp searchEquivF1099 searchEquivF1102
def searchEquivF1104 : Formula := .imp searchEquivF0 searchEquivF1096
def searchEquivF1105 : Formula := .imp searchEquivF1038 searchEquivF1104
def searchEquivF1106 : Formula := .imp searchEquivF1101 searchEquivF1105
def searchEquivF1107 : Formula := .imp searchEquivF472 searchEquivF1104
def searchEquivF1108 : Formula := .imp searchEquivF1104 searchEquivF1107
def searchEquivF1109 : Formula := .imp searchEquivF9 searchEquivF1107
def searchEquivF1110 : Formula := .imp searchEquivF1107 searchEquivF1109
def searchEquivF1111 : Formula := .imp searchEquivF13 searchEquivF1109
def searchEquivF1112 : Formula := .imp searchEquivF1109 searchEquivF1111
def searchEquivF1113 : Formula := .imp searchEquivF472 searchEquivF1096
def searchEquivF1114 : Formula := .imp searchEquivF869 searchEquivF1113
def searchEquivF1115 : Formula := .imp searchEquivF1107 searchEquivF1114
def searchEquivF1116 : Formula := .imp searchEquivF9 searchEquivF1115
def searchEquivF1117 : Formula := .imp searchEquivF1115 searchEquivF1116
def searchEquivF1118 : Formula := .imp searchEquivF9 searchEquivF1114
def searchEquivF1119 : Formula := .imp searchEquivF1109 searchEquivF1118
def searchEquivF1120 : Formula := .imp searchEquivF1116 searchEquivF1119
def searchEquivF1121 : Formula := .imp searchEquivF9 searchEquivF1113
def searchEquivF1122 : Formula := .imp searchEquivF884 searchEquivF1121
def searchEquivF1123 : Formula := .imp searchEquivF1118 searchEquivF1122
def searchEquivF1124 : Formula := .imp searchEquivF1109 searchEquivF1123
def searchEquivF1125 : Formula := .imp searchEquivF1123 searchEquivF1124
def searchEquivF1126 : Formula := .imp searchEquivF1109 searchEquivF1122
def searchEquivF1127 : Formula := .imp searchEquivF1119 searchEquivF1126
def searchEquivF1128 : Formula := .imp searchEquivF1124 searchEquivF1127
def searchEquivF1129 : Formula := .imp searchEquivF13 searchEquivF1126
def searchEquivF1130 : Formula := .imp searchEquivF1126 searchEquivF1129
def searchEquivF1131 : Formula := .imp searchEquivF13 searchEquivF1122
def searchEquivF1132 : Formula := .imp searchEquivF1111 searchEquivF1131
def searchEquivF1133 : Formula := .imp searchEquivF1129 searchEquivF1132
def searchEquivF1134 : Formula := .imp searchEquivF13 searchEquivF1121
def searchEquivF1135 : Formula := .imp searchEquivF897 searchEquivF1134
def searchEquivF1136 : Formula := .imp searchEquivF1131 searchEquivF1135
def searchEquivF1137 : Formula := .imp searchEquivF472 searchEquivF751
def searchEquivF1138 : Formula := .imp searchEquivF907 searchEquivF1137
def searchEquivF1139 : Formula := .imp searchEquivF1113 searchEquivF1138
def searchEquivF1140 : Formula := .imp searchEquivF9 searchEquivF1139
def searchEquivF1141 : Formula := .imp searchEquivF1139 searchEquivF1140
def searchEquivF1142 : Formula := .imp searchEquivF9 searchEquivF1138
def searchEquivF1143 : Formula := .imp searchEquivF1121 searchEquivF1142
def searchEquivF1144 : Formula := .imp searchEquivF1140 searchEquivF1143
def searchEquivF1145 : Formula := .imp searchEquivF9 searchEquivF1137
def searchEquivF1146 : Formula := .imp searchEquivF915 searchEquivF1145
def searchEquivF1147 : Formula := .imp searchEquivF1142 searchEquivF1146
def searchEquivF1148 : Formula := .imp searchEquivF1121 searchEquivF1147
def searchEquivF1149 : Formula := .imp searchEquivF1147 searchEquivF1148
def searchEquivF1150 : Formula := .imp searchEquivF1121 searchEquivF1146
def searchEquivF1151 : Formula := .imp searchEquivF1143 searchEquivF1150
def searchEquivF1152 : Formula := .imp searchEquivF1148 searchEquivF1151
def searchEquivF1153 : Formula := .imp searchEquivF13 searchEquivF1150
def searchEquivF1154 : Formula := .imp searchEquivF1150 searchEquivF1153
def searchEquivF1155 : Formula := .imp searchEquivF13 searchEquivF1146
def searchEquivF1156 : Formula := .imp searchEquivF1134 searchEquivF1155
def searchEquivF1157 : Formula := .imp searchEquivF1153 searchEquivF1156
def searchEquivF1158 : Formula := .imp searchEquivF13 searchEquivF1145
def searchEquivF1159 : Formula := .imp searchEquivF928 searchEquivF1158
def searchEquivF1160 : Formula := .imp searchEquivF1155 searchEquivF1159
def searchEquivF1161 : Formula := .imp searchEquivF472 searchEquivF752
def searchEquivF1162 : Formula := .imp searchEquivF1137 searchEquivF1161
def searchEquivF1163 : Formula := .imp searchEquivF761 searchEquivF1162
def searchEquivF1164 : Formula := .imp searchEquivF9 searchEquivF1163
def searchEquivF1165 : Formula := .imp searchEquivF1163 searchEquivF1164
def searchEquivF1166 : Formula := .imp searchEquivF9 searchEquivF1162
def searchEquivF1167 : Formula := .imp searchEquivF769 searchEquivF1166
def searchEquivF1168 : Formula := .imp searchEquivF1164 searchEquivF1167
def searchEquivF1169 : Formula := .imp searchEquivF9 searchEquivF1161
def searchEquivF1170 : Formula := .imp searchEquivF1145 searchEquivF1169
def searchEquivF1171 : Formula := .imp searchEquivF1166 searchEquivF1170
def searchEquivF1172 : Formula := .imp searchEquivF769 searchEquivF1171
def searchEquivF1173 : Formula := .imp searchEquivF1171 searchEquivF1172
def searchEquivF1174 : Formula := .imp searchEquivF769 searchEquivF1170
def searchEquivF1175 : Formula := .imp searchEquivF1167 searchEquivF1174
def searchEquivF1176 : Formula := .imp searchEquivF1172 searchEquivF1175
def searchEquivF1177 : Formula := .imp searchEquivF13 searchEquivF1174
def searchEquivF1178 : Formula := .imp searchEquivF1174 searchEquivF1177
def searchEquivF1179 : Formula := .imp searchEquivF13 searchEquivF1170
def searchEquivF1180 : Formula := .imp searchEquivF782 searchEquivF1179
def searchEquivF1181 : Formula := .imp searchEquivF1177 searchEquivF1180
def searchEquivF1182 : Formula := .imp searchEquivF13 searchEquivF1169
def searchEquivF1183 : Formula := .imp searchEquivF1158 searchEquivF1182
def searchEquivF1184 : Formula := .imp searchEquivF1179 searchEquivF1183
def searchEquivF1185 : Formula := .imp searchEquivF223 searchEquivF470
def searchEquivF1186 : Formula := .imp searchEquivF470 searchEquivF1185
def searchEquivF1187 : Formula := .imp searchEquivF5 searchEquivF222
def searchEquivF1188 : Formula := .imp searchEquivF1185 searchEquivF1187
def searchEquivF1189 : Formula := .imp searchEquivF470 searchEquivF1188
def searchEquivF1190 : Formula := .imp searchEquivF1188 searchEquivF1189
def searchEquivF1191 : Formula := .imp searchEquivF470 searchEquivF1187
def searchEquivF1192 : Formula := .imp searchEquivF1186 searchEquivF1191
def searchEquivF1193 : Formula := .imp searchEquivF1189 searchEquivF1192
def searchEquivF1194 : Formula := .imp searchEquivF821 searchEquivF821
def searchEquivF1195 : Formula := .imp searchEquivF821 searchEquivF1194
def searchEquivF1196 : Formula := .imp searchEquivF1194 searchEquivF821
def searchEquivF1197 : Formula := .imp searchEquivF821 searchEquivF1196
def searchEquivF1198 : Formula := .imp searchEquivF1195 searchEquivF1194
def searchEquivF1199 : Formula := .imp searchEquivF1197 searchEquivF1198
def searchEquivF1200 : Formula := .imp searchEquivF5 searchEquivF1194
def searchEquivF1201 : Formula := .imp searchEquivF1194 searchEquivF1200
def searchEquivF1202 : Formula := .imp searchEquivF752 searchEquivF1200
def searchEquivF1203 : Formula := .imp searchEquivF1200 searchEquivF1202
def searchEquivF1204 : Formula := .imp searchEquivF821 searchEquivF752
def searchEquivF1205 : Formula := .imp searchEquivF752 searchEquivF1204
def searchEquivF1206 : Formula := .imp searchEquivF5 searchEquivF1204
def searchEquivF1207 : Formula := .imp searchEquivF1204 searchEquivF1206
def searchEquivF1208 : Formula := .imp searchEquivF752 searchEquivF1207
def searchEquivF1209 : Formula := .imp searchEquivF1207 searchEquivF1208
def searchEquivF1210 : Formula := .imp searchEquivF752 searchEquivF1206
def searchEquivF1211 : Formula := .imp searchEquivF1205 searchEquivF1210
def searchEquivF1212 : Formula := .imp searchEquivF1208 searchEquivF1211
def searchEquivF1213 : Formula := .imp searchEquivF821 searchEquivF470
def searchEquivF1214 : Formula := .imp searchEquivF1204 searchEquivF1213
def searchEquivF1215 : Formula := .imp searchEquivF1194 searchEquivF1214
def searchEquivF1216 : Formula := .imp searchEquivF5 searchEquivF1215
def searchEquivF1217 : Formula := .imp searchEquivF1215 searchEquivF1216
def searchEquivF1218 : Formula := .imp searchEquivF5 searchEquivF1214
def searchEquivF1219 : Formula := .imp searchEquivF1200 searchEquivF1218
def searchEquivF1220 : Formula := .imp searchEquivF1216 searchEquivF1219
def searchEquivF1221 : Formula := .imp searchEquivF5 searchEquivF1213
def searchEquivF1222 : Formula := .imp searchEquivF1206 searchEquivF1221
def searchEquivF1223 : Formula := .imp searchEquivF1218 searchEquivF1222
def searchEquivF1224 : Formula := .imp searchEquivF1200 searchEquivF1223
def searchEquivF1225 : Formula := .imp searchEquivF1223 searchEquivF1224
def searchEquivF1226 : Formula := .imp searchEquivF1200 searchEquivF1222
def searchEquivF1227 : Formula := .imp searchEquivF1219 searchEquivF1226
def searchEquivF1228 : Formula := .imp searchEquivF1224 searchEquivF1227
def searchEquivF1229 : Formula := .imp searchEquivF752 searchEquivF1226
def searchEquivF1230 : Formula := .imp searchEquivF1226 searchEquivF1229
def searchEquivF1231 : Formula := .imp searchEquivF752 searchEquivF1222
def searchEquivF1232 : Formula := .imp searchEquivF1202 searchEquivF1231
def searchEquivF1233 : Formula := .imp searchEquivF1229 searchEquivF1232
def searchEquivF1234 : Formula := .imp searchEquivF752 searchEquivF1221
def searchEquivF1235 : Formula := .imp searchEquivF1210 searchEquivF1234
def searchEquivF1236 : Formula := .imp searchEquivF1231 searchEquivF1235
def searchEquivF1237 : Formula := .imp searchEquivF821 searchEquivF5
def searchEquivF1238 : Formula := .imp searchEquivF5 searchEquivF1237
def searchEquivF1239 : Formula := .imp searchEquivF752 searchEquivF1238
def searchEquivF1240 : Formula := .imp searchEquivF1238 searchEquivF1239
def searchEquivF1241 : Formula := .imp searchEquivF821 searchEquivF1191
def searchEquivF1242 : Formula := .imp searchEquivF1191 searchEquivF1241
def searchEquivF1243 : Formula := .imp searchEquivF5 searchEquivF1241
def searchEquivF1244 : Formula := .imp searchEquivF1241 searchEquivF1243
def searchEquivF1245 : Formula := .imp searchEquivF752 searchEquivF1243
def searchEquivF1246 : Formula := .imp searchEquivF1243 searchEquivF1245
def searchEquivF1247 : Formula := .imp searchEquivF821 searchEquivF1187
def searchEquivF1248 : Formula := .imp searchEquivF1213 searchEquivF1247
def searchEquivF1249 : Formula := .imp searchEquivF1241 searchEquivF1248
def searchEquivF1250 : Formula := .imp searchEquivF5 searchEquivF1249
def searchEquivF1251 : Formula := .imp searchEquivF1249 searchEquivF1250
def searchEquivF1252 : Formula := .imp searchEquivF5 searchEquivF1248
def searchEquivF1253 : Formula := .imp searchEquivF1243 searchEquivF1252
def searchEquivF1254 : Formula := .imp searchEquivF1250 searchEquivF1253
def searchEquivF1255 : Formula := .imp searchEquivF5 searchEquivF1247
def searchEquivF1256 : Formula := .imp searchEquivF1221 searchEquivF1255
def searchEquivF1257 : Formula := .imp searchEquivF1252 searchEquivF1256
def searchEquivF1258 : Formula := .imp searchEquivF1243 searchEquivF1257
def searchEquivF1259 : Formula := .imp searchEquivF1257 searchEquivF1258
def searchEquivF1260 : Formula := .imp searchEquivF1243 searchEquivF1256
def searchEquivF1261 : Formula := .imp searchEquivF1253 searchEquivF1260
def searchEquivF1262 : Formula := .imp searchEquivF1258 searchEquivF1261
def searchEquivF1263 : Formula := .imp searchEquivF752 searchEquivF1260
def searchEquivF1264 : Formula := .imp searchEquivF1260 searchEquivF1263
def searchEquivF1265 : Formula := .imp searchEquivF752 searchEquivF1256
def searchEquivF1266 : Formula := .imp searchEquivF1245 searchEquivF1265
def searchEquivF1267 : Formula := .imp searchEquivF1263 searchEquivF1266
def searchEquivF1268 : Formula := .imp searchEquivF752 searchEquivF1255
def searchEquivF1269 : Formula := .imp searchEquivF1234 searchEquivF1268
def searchEquivF1270 : Formula := .imp searchEquivF1265 searchEquivF1269
def searchEquivF1271 : Formula := .imp searchEquivF821 searchEquivF222
def searchEquivF1272 : Formula := .imp searchEquivF1237 searchEquivF1271
def searchEquivF1273 : Formula := .imp searchEquivF1247 searchEquivF1272
def searchEquivF1274 : Formula := .imp searchEquivF5 searchEquivF1273
def searchEquivF1275 : Formula := .imp searchEquivF1273 searchEquivF1274
def searchEquivF1276 : Formula := .imp searchEquivF5 searchEquivF1272
def searchEquivF1277 : Formula := .imp searchEquivF1255 searchEquivF1276
def searchEquivF1278 : Formula := .imp searchEquivF1274 searchEquivF1277
def searchEquivF1279 : Formula := .imp searchEquivF5 searchEquivF1271
def searchEquivF1280 : Formula := .imp searchEquivF1238 searchEquivF1279
def searchEquivF1281 : Formula := .imp searchEquivF1276 searchEquivF1280
def searchEquivF1282 : Formula := .imp searchEquivF1255 searchEquivF1281
def searchEquivF1283 : Formula := .imp searchEquivF1281 searchEquivF1282
def searchEquivF1284 : Formula := .imp searchEquivF1255 searchEquivF1280
def searchEquivF1285 : Formula := .imp searchEquivF1277 searchEquivF1284
def searchEquivF1286 : Formula := .imp searchEquivF1282 searchEquivF1285
def searchEquivF1287 : Formula := .imp searchEquivF752 searchEquivF1284
def searchEquivF1288 : Formula := .imp searchEquivF1284 searchEquivF1287
def searchEquivF1289 : Formula := .imp searchEquivF752 searchEquivF1280
def searchEquivF1290 : Formula := .imp searchEquivF1268 searchEquivF1289
def searchEquivF1291 : Formula := .imp searchEquivF1287 searchEquivF1290
def searchEquivF1292 : Formula := .imp searchEquivF752 searchEquivF1279
def searchEquivF1293 : Formula := .imp searchEquivF1239 searchEquivF1292
def searchEquivF1294 : Formula := .imp searchEquivF1289 searchEquivF1293
def searchEquivF1295 : Formula := .neg searchEquivF822
def searchEquivF1296 : Formula := .imp searchEquivF1295 searchEquivF1271
def searchEquivF1297 : Formula := .imp searchEquivF1271 searchEquivF1296
def searchEquivF1298 : Formula := .imp searchEquivF821 searchEquivF1295
def searchEquivF1299 : Formula := .imp searchEquivF1295 searchEquivF1298
def searchEquivF1300 : Formula := .neg searchEquivF1298
def searchEquivF1301 : Formula := .neg searchEquivF1300
def searchEquivF1302 : Formula := .imp searchEquivF1301 searchEquivF1295
def searchEquivF1303 : Formula := .imp searchEquivF1295 searchEquivF1302
def searchEquivF1304 : Formula := .imp searchEquivF822 searchEquivF1300
def searchEquivF1305 : Formula := .imp searchEquivF1302 searchEquivF1304
def searchEquivF1306 : Formula := .imp searchEquivF1295 searchEquivF1305
def searchEquivF1307 : Formula := .imp searchEquivF1305 searchEquivF1306
def searchEquivF1308 : Formula := .imp searchEquivF1295 searchEquivF1304
def searchEquivF1309 : Formula := .imp searchEquivF1303 searchEquivF1308
def searchEquivF1310 : Formula := .imp searchEquivF1306 searchEquivF1309
def searchEquivF1311 : Formula := .imp searchEquivF1298 searchEquivF821
def searchEquivF1312 : Formula := .imp searchEquivF1304 searchEquivF1311
def searchEquivF1313 : Formula := .imp searchEquivF1295 searchEquivF1312
def searchEquivF1314 : Formula := .imp searchEquivF1312 searchEquivF1313
def searchEquivF1315 : Formula := .imp searchEquivF1295 searchEquivF1311
def searchEquivF1316 : Formula := .imp searchEquivF1308 searchEquivF1315
def searchEquivF1317 : Formula := .imp searchEquivF1313 searchEquivF1316
def searchEquivF1318 : Formula := .imp searchEquivF1295 searchEquivF821
def searchEquivF1319 : Formula := .imp searchEquivF1299 searchEquivF1318
def searchEquivF1320 : Formula := .imp searchEquivF1315 searchEquivF1319
def searchEquivF1321 : Formula := .imp searchEquivF1271 searchEquivF1318
def searchEquivF1322 : Formula := .imp searchEquivF1318 searchEquivF1321
def searchEquivF1323 : Formula := .imp searchEquivF1295 searchEquivF222
def searchEquivF1324 : Formula := .imp searchEquivF1318 searchEquivF1323
def searchEquivF1325 : Formula := .imp searchEquivF1296 searchEquivF1324
def searchEquivF1326 : Formula := .imp searchEquivF1271 searchEquivF1325
def searchEquivF1327 : Formula := .imp searchEquivF1325 searchEquivF1326
def searchEquivF1328 : Formula := .imp searchEquivF1271 searchEquivF1324
def searchEquivF1329 : Formula := .imp searchEquivF1297 searchEquivF1328
def searchEquivF1330 : Formula := .imp searchEquivF1326 searchEquivF1329
def searchEquivF1331 : Formula := .imp searchEquivF1271 searchEquivF1323
def searchEquivF1332 : Formula := .imp searchEquivF1321 searchEquivF1331
def searchEquivF1333 : Formula := .imp searchEquivF1328 searchEquivF1332
def searchEquivF1334 : Formula := .imp searchEquivF1323 searchEquivF221
def searchEquivF1335 : Formula := .imp searchEquivF221 searchEquivF1334
def searchEquivF1336 : Formula := .imp searchEquivF221 searchEquivF822
def searchEquivF1337 : Formula := .imp searchEquivF1323 searchEquivF1336
def searchEquivF1338 : Formula := .imp searchEquivF1323 searchEquivF822
def searchEquivF1339 : Formula := .imp searchEquivF1334 searchEquivF1338
def searchEquivF1340 : Formula := .imp searchEquivF1337 searchEquivF1339
def searchEquivF1341 : Formula := .imp searchEquivF1271 searchEquivF1338
def searchEquivF1342 : Formula := .imp searchEquivF1338 searchEquivF1341
def searchEquivF1343 : Formula := .imp searchEquivF1271 searchEquivF822
def searchEquivF1344 : Formula := .imp searchEquivF1331 searchEquivF1343
def searchEquivF1345 : Formula := .imp searchEquivF1341 searchEquivF1344
def searchEquivF1346 : Formula := .imp searchEquivF5 searchEquivF1343
def searchEquivF1347 : Formula := .imp searchEquivF1343 searchEquivF1346
def searchEquivF1348 : Formula := .imp searchEquivF752 searchEquivF1346
def searchEquivF1349 : Formula := .imp searchEquivF1346 searchEquivF1348
def searchEquivF1350 : Formula := .imp searchEquivF5 searchEquivF822
def searchEquivF1351 : Formula := .imp searchEquivF1279 searchEquivF1350
def searchEquivF1352 : Formula := .imp searchEquivF1346 searchEquivF1351
def searchEquivF1353 : Formula := .imp searchEquivF752 searchEquivF1352
def searchEquivF1354 : Formula := .imp searchEquivF1352 searchEquivF1353
def searchEquivF1355 : Formula := .imp searchEquivF752 searchEquivF1351
def searchEquivF1356 : Formula := .imp searchEquivF1348 searchEquivF1355
def searchEquivF1357 : Formula := .imp searchEquivF1353 searchEquivF1356
def searchEquivF1358 : Formula := .imp searchEquivF752 searchEquivF1350
def searchEquivF1359 : Formula := .imp searchEquivF1292 searchEquivF1358
def searchEquivF1360 : Formula := .imp searchEquivF1355 searchEquivF1359
def searchEquivF1361 : Formula := .imp searchEquivF472 searchEquivF1358
def searchEquivF1362 : Formula := .imp searchEquivF1358 searchEquivF1361
def searchEquivF1363 : Formula := .imp searchEquivF9 searchEquivF1361
def searchEquivF1364 : Formula := .imp searchEquivF1361 searchEquivF1363
def searchEquivF1365 : Formula := .imp searchEquivF13 searchEquivF1363
def searchEquivF1366 : Formula := .imp searchEquivF1363 searchEquivF1365
def searchEquivF1367 : Formula := .imp searchEquivF472 searchEquivF1350
def searchEquivF1368 : Formula := .imp searchEquivF1161 searchEquivF1367
def searchEquivF1369 : Formula := .imp searchEquivF1361 searchEquivF1368
def searchEquivF1370 : Formula := .imp searchEquivF9 searchEquivF1369
def searchEquivF1371 : Formula := .imp searchEquivF1369 searchEquivF1370
def searchEquivF1372 : Formula := .imp searchEquivF9 searchEquivF1368
def searchEquivF1373 : Formula := .imp searchEquivF1363 searchEquivF1372
def searchEquivF1374 : Formula := .imp searchEquivF1370 searchEquivF1373
def searchEquivF1375 : Formula := .imp searchEquivF9 searchEquivF1367
def searchEquivF1376 : Formula := .imp searchEquivF1169 searchEquivF1375
def searchEquivF1377 : Formula := .imp searchEquivF1372 searchEquivF1376
def searchEquivF1378 : Formula := .imp searchEquivF1363 searchEquivF1377
def searchEquivF1379 : Formula := .imp searchEquivF1377 searchEquivF1378
def searchEquivF1380 : Formula := .imp searchEquivF1363 searchEquivF1376
def searchEquivF1381 : Formula := .imp searchEquivF1373 searchEquivF1380
def searchEquivF1382 : Formula := .imp searchEquivF1378 searchEquivF1381
def searchEquivF1383 : Formula := .imp searchEquivF13 searchEquivF1380
def searchEquivF1384 : Formula := .imp searchEquivF1380 searchEquivF1383
def searchEquivF1385 : Formula := .imp searchEquivF13 searchEquivF1376
def searchEquivF1386 : Formula := .imp searchEquivF1365 searchEquivF1385
def searchEquivF1387 : Formula := .imp searchEquivF1383 searchEquivF1386
def searchEquivF1388 : Formula := .imp searchEquivF13 searchEquivF1375
def searchEquivF1389 : Formula := .imp searchEquivF1182 searchEquivF1388
def searchEquivF1390 : Formula := .imp searchEquivF1385 searchEquivF1389
def searchEquivF1391 : Formula := .imp searchEquivF472 searchEquivF822
def searchEquivF1392 : Formula := .imp searchEquivF724 searchEquivF1391
def searchEquivF1393 : Formula := .imp searchEquivF1367 searchEquivF1392
def searchEquivF1394 : Formula := .imp searchEquivF9 searchEquivF1393
def searchEquivF1395 : Formula := .imp searchEquivF1393 searchEquivF1394
def searchEquivF1396 : Formula := .imp searchEquivF9 searchEquivF1392
def searchEquivF1397 : Formula := .imp searchEquivF1375 searchEquivF1396
def searchEquivF1398 : Formula := .imp searchEquivF1394 searchEquivF1397
def searchEquivF1399 : Formula := .imp searchEquivF9 searchEquivF1391
def searchEquivF1400 : Formula := .imp searchEquivF732 searchEquivF1399
def searchEquivF1401 : Formula := .imp searchEquivF1396 searchEquivF1400
def searchEquivF1402 : Formula := .imp searchEquivF1375 searchEquivF1401
def searchEquivF1403 : Formula := .imp searchEquivF1401 searchEquivF1402
def searchEquivF1404 : Formula := .imp searchEquivF1375 searchEquivF1400
def searchEquivF1405 : Formula := .imp searchEquivF1397 searchEquivF1404
def searchEquivF1406 : Formula := .imp searchEquivF1402 searchEquivF1405
def searchEquivF1407 : Formula := .imp searchEquivF13 searchEquivF1404
def searchEquivF1408 : Formula := .imp searchEquivF1404 searchEquivF1407
def searchEquivF1409 : Formula := .imp searchEquivF13 searchEquivF1400
def searchEquivF1410 : Formula := .imp searchEquivF1388 searchEquivF1409
def searchEquivF1411 : Formula := .imp searchEquivF1407 searchEquivF1410
def searchEquivF1412 : Formula := .imp searchEquivF13 searchEquivF1399
def searchEquivF1413 : Formula := .imp searchEquivF745 searchEquivF1412
def searchEquivF1414 : Formula := .imp searchEquivF1409 searchEquivF1413
def searchEquivF1415 : Formula := .imp searchEquivF472 searchEquivF1
def searchEquivF1416 : Formula := .imp searchEquivF1391 searchEquivF1415
def searchEquivF1417 : Formula := .imp searchEquivF831 searchEquivF1416
def searchEquivF1418 : Formula := .imp searchEquivF9 searchEquivF1417
def searchEquivF1419 : Formula := .imp searchEquivF1417 searchEquivF1418
def searchEquivF1420 : Formula := .imp searchEquivF9 searchEquivF1416
def searchEquivF1421 : Formula := .imp searchEquivF839 searchEquivF1420
def searchEquivF1422 : Formula := .imp searchEquivF1418 searchEquivF1421
def searchEquivF1423 : Formula := .imp searchEquivF9 searchEquivF1415
def searchEquivF1424 : Formula := .imp searchEquivF1399 searchEquivF1423
def searchEquivF1425 : Formula := .imp searchEquivF1420 searchEquivF1424
def searchEquivF1426 : Formula := .imp searchEquivF839 searchEquivF1425
def searchEquivF1427 : Formula := .imp searchEquivF1425 searchEquivF1426
def searchEquivF1428 : Formula := .imp searchEquivF839 searchEquivF1424
def searchEquivF1429 : Formula := .imp searchEquivF1421 searchEquivF1428
def searchEquivF1430 : Formula := .imp searchEquivF1426 searchEquivF1429
def searchEquivF1431 : Formula := .imp searchEquivF13 searchEquivF1428
def searchEquivF1432 : Formula := .imp searchEquivF1428 searchEquivF1431
def searchEquivF1433 : Formula := .imp searchEquivF13 searchEquivF1424
def searchEquivF1434 : Formula := .imp searchEquivF852 searchEquivF1433
def searchEquivF1435 : Formula := .imp searchEquivF1431 searchEquivF1434
def searchEquivF1436 : Formula := .imp searchEquivF13 searchEquivF1423
def searchEquivF1437 : Formula := .imp searchEquivF1412 searchEquivF1436
def searchEquivF1438 : Formula := .imp searchEquivF1433 searchEquivF1437
def searchEquivF1439 : Formula := .all searchEquivF1436
def searchEquivF1440 : Formula := .all searchEquivF1423
def searchEquivF1441 : Formula := .imp searchEquivF13 searchEquivF1440
def searchEquivF1442 : Formula := .imp searchEquivF1439 searchEquivF1441
def searchEquivF1443 : Formula := .all searchEquivF1415
def searchEquivF1444 : Formula := .imp searchEquivF9 searchEquivF1443
def searchEquivF1445 : Formula := .imp searchEquivF1440 searchEquivF1444
def searchEquivF1446 : Formula := .imp searchEquivF13 searchEquivF1445
def searchEquivF1447 : Formula := .imp searchEquivF1445 searchEquivF1446
def searchEquivF1448 : Formula := .imp searchEquivF13 searchEquivF1444
def searchEquivF1449 : Formula := .imp searchEquivF1441 searchEquivF1448
def searchEquivF1450 : Formula := .imp searchEquivF1446 searchEquivF1449
def searchEquivF1451 : Formula := .imp searchEquivF1439 searchEquivF1449
def searchEquivF1452 : Formula := .imp searchEquivF1449 searchEquivF1451
def searchEquivF1453 : Formula := .imp searchEquivF1439 searchEquivF1448
def searchEquivF1454 : Formula := .imp searchEquivF1442 searchEquivF1453
def searchEquivF1455 : Formula := .imp searchEquivF1451 searchEquivF1454
def searchEquivF1456 : Formula := .all searchEquivF1448
def searchEquivF1457 : Formula := .all searchEquivF1444
def searchEquivF1458 : Formula := .imp searchEquivF13 searchEquivF1457
def searchEquivF1459 : Formula := .imp searchEquivF1456 searchEquivF1458
def searchEquivF1460 : Formula := .all searchEquivF1443
def searchEquivF1461 : Formula := .imp searchEquivF9 searchEquivF1460
def searchEquivF1462 : Formula := .imp searchEquivF1457 searchEquivF1461
def searchEquivF1463 : Formula := .imp searchEquivF13 searchEquivF1462
def searchEquivF1464 : Formula := .imp searchEquivF1462 searchEquivF1463
def searchEquivF1465 : Formula := .imp searchEquivF13 searchEquivF1461
def searchEquivF1466 : Formula := .imp searchEquivF1458 searchEquivF1465
def searchEquivF1467 : Formula := .imp searchEquivF1463 searchEquivF1466
def searchEquivF1468 : Formula := .imp searchEquivF1456 searchEquivF1466
def searchEquivF1469 : Formula := .imp searchEquivF1466 searchEquivF1468
def searchEquivF1470 : Formula := .imp searchEquivF1456 searchEquivF1465
def searchEquivF1471 : Formula := .imp searchEquivF1459 searchEquivF1470
def searchEquivF1472 : Formula := .imp searchEquivF1468 searchEquivF1471
def searchEquivF1473 : Formula := .all searchEquivF1465
def searchEquivF1474 : Formula := .all searchEquivF1461
def searchEquivF1475 : Formula := .imp searchEquivF13 searchEquivF1474
def searchEquivF1476 : Formula := .imp searchEquivF1473 searchEquivF1475
def searchEquivF1477 : Formula := .all searchEquivF1460
def searchEquivF1478 : Formula := .imp searchEquivF9 searchEquivF1477
def searchEquivF1479 : Formula := .imp searchEquivF1474 searchEquivF1478
def searchEquivF1480 : Formula := .imp searchEquivF13 searchEquivF1479
def searchEquivF1481 : Formula := .imp searchEquivF1479 searchEquivF1480
def searchEquivF1482 : Formula := .imp searchEquivF13 searchEquivF1478
def searchEquivF1483 : Formula := .imp searchEquivF1475 searchEquivF1482
def searchEquivF1484 : Formula := .imp searchEquivF1480 searchEquivF1483
def searchEquivF1485 : Formula := .imp searchEquivF1473 searchEquivF1483
def searchEquivF1486 : Formula := .imp searchEquivF1483 searchEquivF1485
def searchEquivF1487 : Formula := .imp searchEquivF1473 searchEquivF1482
def searchEquivF1488 : Formula := .imp searchEquivF1476 searchEquivF1487
def searchEquivF1489 : Formula := .imp searchEquivF1485 searchEquivF1488
def searchEquivF1490 : Formula := .neg searchEquivF1477
def searchEquivF1491 : Formula := .imp searchEquivF457 searchEquivF1490
def searchEquivF1492 : Formula := .imp searchEquivF1491 searchEquivF1491
def searchEquivF1493 : Formula := .imp searchEquivF1491 searchEquivF1492
def searchEquivF1494 : Formula := .imp searchEquivF1492 searchEquivF1491
def searchEquivF1495 : Formula := .imp searchEquivF1491 searchEquivF1494
def searchEquivF1496 : Formula := .imp searchEquivF1493 searchEquivF1492
def searchEquivF1497 : Formula := .imp searchEquivF1495 searchEquivF1496
def searchEquivF1498 : Formula := .imp searchEquivF1477 searchEquivF1492
def searchEquivF1499 : Formula := .imp searchEquivF1492 searchEquivF1498
def searchEquivF1500 : Formula := .imp searchEquivF457 searchEquivF1498
def searchEquivF1501 : Formula := .imp searchEquivF1498 searchEquivF1500
def searchEquivF1502 : Formula := .imp searchEquivF1491 searchEquivF457
def searchEquivF1503 : Formula := .imp searchEquivF457 searchEquivF1502
def searchEquivF1504 : Formula := .imp searchEquivF1477 searchEquivF1502
def searchEquivF1505 : Formula := .imp searchEquivF1502 searchEquivF1504
def searchEquivF1506 : Formula := .imp searchEquivF457 searchEquivF1505
def searchEquivF1507 : Formula := .imp searchEquivF1505 searchEquivF1506
def searchEquivF1508 : Formula := .imp searchEquivF457 searchEquivF1504
def searchEquivF1509 : Formula := .imp searchEquivF1503 searchEquivF1508
def searchEquivF1510 : Formula := .imp searchEquivF1506 searchEquivF1509
def searchEquivF1511 : Formula := .imp searchEquivF1491 searchEquivF1490
def searchEquivF1512 : Formula := .imp searchEquivF1502 searchEquivF1511
def searchEquivF1513 : Formula := .imp searchEquivF1492 searchEquivF1512
def searchEquivF1514 : Formula := .imp searchEquivF1477 searchEquivF1513
def searchEquivF1515 : Formula := .imp searchEquivF1513 searchEquivF1514
def searchEquivF1516 : Formula := .imp searchEquivF1477 searchEquivF1512
def searchEquivF1517 : Formula := .imp searchEquivF1498 searchEquivF1516
def searchEquivF1518 : Formula := .imp searchEquivF1514 searchEquivF1517
def searchEquivF1519 : Formula := .imp searchEquivF1477 searchEquivF1511
def searchEquivF1520 : Formula := .imp searchEquivF1504 searchEquivF1519
def searchEquivF1521 : Formula := .imp searchEquivF1516 searchEquivF1520
def searchEquivF1522 : Formula := .imp searchEquivF1498 searchEquivF1521
def searchEquivF1523 : Formula := .imp searchEquivF1521 searchEquivF1522
def searchEquivF1524 : Formula := .imp searchEquivF1498 searchEquivF1520
def searchEquivF1525 : Formula := .imp searchEquivF1517 searchEquivF1524
def searchEquivF1526 : Formula := .imp searchEquivF1522 searchEquivF1525
def searchEquivF1527 : Formula := .imp searchEquivF457 searchEquivF1524
def searchEquivF1528 : Formula := .imp searchEquivF1524 searchEquivF1527
def searchEquivF1529 : Formula := .imp searchEquivF457 searchEquivF1520
def searchEquivF1530 : Formula := .imp searchEquivF1500 searchEquivF1529
def searchEquivF1531 : Formula := .imp searchEquivF1527 searchEquivF1530
def searchEquivF1532 : Formula := .imp searchEquivF457 searchEquivF1519
def searchEquivF1533 : Formula := .imp searchEquivF1508 searchEquivF1532
def searchEquivF1534 : Formula := .imp searchEquivF1529 searchEquivF1533
def searchEquivF1535 : Formula := .imp searchEquivF1491 searchEquivF1477
def searchEquivF1536 : Formula := .imp searchEquivF1477 searchEquivF1535
def searchEquivF1537 : Formula := .imp searchEquivF457 searchEquivF1536
def searchEquivF1538 : Formula := .imp searchEquivF1536 searchEquivF1537
def searchEquivF1539 : Formula := .imp searchEquivF223 searchEquivF1490
def searchEquivF1540 : Formula := .imp searchEquivF1490 searchEquivF1539
def searchEquivF1541 : Formula := .imp searchEquivF1477 searchEquivF222
def searchEquivF1542 : Formula := .imp searchEquivF1539 searchEquivF1541
def searchEquivF1543 : Formula := .imp searchEquivF1490 searchEquivF1542
def searchEquivF1544 : Formula := .imp searchEquivF1542 searchEquivF1543
def searchEquivF1545 : Formula := .imp searchEquivF1490 searchEquivF1541
def searchEquivF1546 : Formula := .imp searchEquivF1540 searchEquivF1545
def searchEquivF1547 : Formula := .imp searchEquivF1543 searchEquivF1546
def searchEquivF1548 : Formula := .imp searchEquivF1491 searchEquivF1545
def searchEquivF1549 : Formula := .imp searchEquivF1545 searchEquivF1548
def searchEquivF1550 : Formula := .imp searchEquivF1477 searchEquivF1548
def searchEquivF1551 : Formula := .imp searchEquivF1548 searchEquivF1550
def searchEquivF1552 : Formula := .imp searchEquivF457 searchEquivF1550
def searchEquivF1553 : Formula := .imp searchEquivF1550 searchEquivF1552
def searchEquivF1554 : Formula := .imp searchEquivF1491 searchEquivF1541
def searchEquivF1555 : Formula := .imp searchEquivF1511 searchEquivF1554
def searchEquivF1556 : Formula := .imp searchEquivF1548 searchEquivF1555
def searchEquivF1557 : Formula := .imp searchEquivF1477 searchEquivF1556
def searchEquivF1558 : Formula := .imp searchEquivF1556 searchEquivF1557
def searchEquivF1559 : Formula := .imp searchEquivF1477 searchEquivF1555
def searchEquivF1560 : Formula := .imp searchEquivF1550 searchEquivF1559
def searchEquivF1561 : Formula := .imp searchEquivF1557 searchEquivF1560
def searchEquivF1562 : Formula := .imp searchEquivF1477 searchEquivF1554
def searchEquivF1563 : Formula := .imp searchEquivF1519 searchEquivF1562
def searchEquivF1564 : Formula := .imp searchEquivF1559 searchEquivF1563
def searchEquivF1565 : Formula := .imp searchEquivF1550 searchEquivF1564
def searchEquivF1566 : Formula := .imp searchEquivF1564 searchEquivF1565
def searchEquivF1567 : Formula := .imp searchEquivF1550 searchEquivF1563
def searchEquivF1568 : Formula := .imp searchEquivF1560 searchEquivF1567
def searchEquivF1569 : Formula := .imp searchEquivF1565 searchEquivF1568
def searchEquivF1570 : Formula := .imp searchEquivF457 searchEquivF1567
def searchEquivF1571 : Formula := .imp searchEquivF1567 searchEquivF1570
def searchEquivF1572 : Formula := .imp searchEquivF457 searchEquivF1563
def searchEquivF1573 : Formula := .imp searchEquivF1552 searchEquivF1572
def searchEquivF1574 : Formula := .imp searchEquivF1570 searchEquivF1573
def searchEquivF1575 : Formula := .imp searchEquivF457 searchEquivF1562
def searchEquivF1576 : Formula := .imp searchEquivF1532 searchEquivF1575
def searchEquivF1577 : Formula := .imp searchEquivF1572 searchEquivF1576
def searchEquivF1578 : Formula := .imp searchEquivF1491 searchEquivF222
def searchEquivF1579 : Formula := .imp searchEquivF1535 searchEquivF1578
def searchEquivF1580 : Formula := .imp searchEquivF1554 searchEquivF1579
def searchEquivF1581 : Formula := .imp searchEquivF1477 searchEquivF1580
def searchEquivF1582 : Formula := .imp searchEquivF1580 searchEquivF1581
def searchEquivF1583 : Formula := .imp searchEquivF1477 searchEquivF1579
def searchEquivF1584 : Formula := .imp searchEquivF1562 searchEquivF1583
def searchEquivF1585 : Formula := .imp searchEquivF1581 searchEquivF1584
def searchEquivF1586 : Formula := .imp searchEquivF1477 searchEquivF1578
def searchEquivF1587 : Formula := .imp searchEquivF1536 searchEquivF1586
def searchEquivF1588 : Formula := .imp searchEquivF1583 searchEquivF1587
def searchEquivF1589 : Formula := .imp searchEquivF1562 searchEquivF1588
def searchEquivF1590 : Formula := .imp searchEquivF1588 searchEquivF1589
def searchEquivF1591 : Formula := .imp searchEquivF1562 searchEquivF1587
def searchEquivF1592 : Formula := .imp searchEquivF1584 searchEquivF1591
def searchEquivF1593 : Formula := .imp searchEquivF1589 searchEquivF1592
def searchEquivF1594 : Formula := .imp searchEquivF457 searchEquivF1591
def searchEquivF1595 : Formula := .imp searchEquivF1591 searchEquivF1594
def searchEquivF1596 : Formula := .imp searchEquivF457 searchEquivF1587
def searchEquivF1597 : Formula := .imp searchEquivF1575 searchEquivF1596
def searchEquivF1598 : Formula := .imp searchEquivF1594 searchEquivF1597
def searchEquivF1599 : Formula := .imp searchEquivF457 searchEquivF1586
def searchEquivF1600 : Formula := .imp searchEquivF1537 searchEquivF1599
def searchEquivF1601 : Formula := .imp searchEquivF1596 searchEquivF1600
def searchEquivF1602 : Formula := .neg searchEquivF1491
def searchEquivF1603 : Formula := .neg searchEquivF1602
def searchEquivF1604 : Formula := .imp searchEquivF1603 searchEquivF1578
def searchEquivF1605 : Formula := .imp searchEquivF1578 searchEquivF1604
def searchEquivF1606 : Formula := .imp searchEquivF1491 searchEquivF1603
def searchEquivF1607 : Formula := .imp searchEquivF1603 searchEquivF1606
def searchEquivF1608 : Formula := .neg searchEquivF1606
def searchEquivF1609 : Formula := .neg searchEquivF1608
def searchEquivF1610 : Formula := .imp searchEquivF1609 searchEquivF1603
def searchEquivF1611 : Formula := .imp searchEquivF1603 searchEquivF1610
def searchEquivF1612 : Formula := .imp searchEquivF1602 searchEquivF1608
def searchEquivF1613 : Formula := .imp searchEquivF1610 searchEquivF1612
def searchEquivF1614 : Formula := .imp searchEquivF1603 searchEquivF1613
def searchEquivF1615 : Formula := .imp searchEquivF1613 searchEquivF1614
def searchEquivF1616 : Formula := .imp searchEquivF1603 searchEquivF1612
def searchEquivF1617 : Formula := .imp searchEquivF1611 searchEquivF1616
def searchEquivF1618 : Formula := .imp searchEquivF1614 searchEquivF1617
def searchEquivF1619 : Formula := .imp searchEquivF1606 searchEquivF1491
def searchEquivF1620 : Formula := .imp searchEquivF1612 searchEquivF1619
def searchEquivF1621 : Formula := .imp searchEquivF1603 searchEquivF1620
def searchEquivF1622 : Formula := .imp searchEquivF1620 searchEquivF1621
def searchEquivF1623 : Formula := .imp searchEquivF1603 searchEquivF1619
def searchEquivF1624 : Formula := .imp searchEquivF1616 searchEquivF1623
def searchEquivF1625 : Formula := .imp searchEquivF1621 searchEquivF1624
def searchEquivF1626 : Formula := .imp searchEquivF1603 searchEquivF1491
def searchEquivF1627 : Formula := .imp searchEquivF1607 searchEquivF1626
def searchEquivF1628 : Formula := .imp searchEquivF1623 searchEquivF1627
def searchEquivF1629 : Formula := .imp searchEquivF1578 searchEquivF1626
def searchEquivF1630 : Formula := .imp searchEquivF1626 searchEquivF1629
def searchEquivF1631 : Formula := .imp searchEquivF1603 searchEquivF222
def searchEquivF1632 : Formula := .imp searchEquivF1626 searchEquivF1631
def searchEquivF1633 : Formula := .imp searchEquivF1604 searchEquivF1632
def searchEquivF1634 : Formula := .imp searchEquivF1578 searchEquivF1633
def searchEquivF1635 : Formula := .imp searchEquivF1633 searchEquivF1634
def searchEquivF1636 : Formula := .imp searchEquivF1578 searchEquivF1632
def searchEquivF1637 : Formula := .imp searchEquivF1605 searchEquivF1636
def searchEquivF1638 : Formula := .imp searchEquivF1634 searchEquivF1637
def searchEquivF1639 : Formula := .imp searchEquivF1578 searchEquivF1631
def searchEquivF1640 : Formula := .imp searchEquivF1629 searchEquivF1639
def searchEquivF1641 : Formula := .imp searchEquivF1636 searchEquivF1640
def searchEquivF1642 : Formula := .imp searchEquivF1631 searchEquivF221
def searchEquivF1643 : Formula := .imp searchEquivF221 searchEquivF1642
def searchEquivF1644 : Formula := .imp searchEquivF221 searchEquivF1602
def searchEquivF1645 : Formula := .imp searchEquivF1631 searchEquivF1644
def searchEquivF1646 : Formula := .imp searchEquivF1631 searchEquivF1602
def searchEquivF1647 : Formula := .imp searchEquivF1642 searchEquivF1646
def searchEquivF1648 : Formula := .imp searchEquivF1645 searchEquivF1647
def searchEquivF1649 : Formula := .imp searchEquivF1578 searchEquivF1646
def searchEquivF1650 : Formula := .imp searchEquivF1646 searchEquivF1649
def searchEquivF1651 : Formula := .imp searchEquivF1578 searchEquivF1602
def searchEquivF1652 : Formula := .imp searchEquivF1639 searchEquivF1651
def searchEquivF1653 : Formula := .imp searchEquivF1649 searchEquivF1652
def searchEquivF1654 : Formula := .imp searchEquivF1477 searchEquivF1651
def searchEquivF1655 : Formula := .imp searchEquivF1651 searchEquivF1654
def searchEquivF1656 : Formula := .imp searchEquivF457 searchEquivF1654
def searchEquivF1657 : Formula := .imp searchEquivF1654 searchEquivF1656
def searchEquivF1658 : Formula := .imp searchEquivF1477 searchEquivF1602
def searchEquivF1659 : Formula := .imp searchEquivF1586 searchEquivF1658
def searchEquivF1660 : Formula := .imp searchEquivF1654 searchEquivF1659
def searchEquivF1661 : Formula := .imp searchEquivF457 searchEquivF1660
def searchEquivF1662 : Formula := .imp searchEquivF1660 searchEquivF1661
def searchEquivF1663 : Formula := .imp searchEquivF457 searchEquivF1659
def searchEquivF1664 : Formula := .imp searchEquivF1656 searchEquivF1663
def searchEquivF1665 : Formula := .imp searchEquivF1661 searchEquivF1664
def searchEquivF1666 : Formula := .imp searchEquivF457 searchEquivF1658
def searchEquivF1667 : Formula := .imp searchEquivF1599 searchEquivF1666
def searchEquivF1668 : Formula := .imp searchEquivF1663 searchEquivF1667
def searchEquivF1669 : Formula := .imp searchEquivF9 searchEquivF1666
def searchEquivF1670 : Formula := .imp searchEquivF1666 searchEquivF1669
def searchEquivF1671 : Formula := .imp searchEquivF13 searchEquivF1669
def searchEquivF1672 : Formula := .imp searchEquivF1669 searchEquivF1671
def searchEquivF1673 : Formula := .imp searchEquivF9 searchEquivF1658
def searchEquivF1674 : Formula := .imp searchEquivF458 searchEquivF1673
def searchEquivF1675 : Formula := .imp searchEquivF1669 searchEquivF1674
def searchEquivF1676 : Formula := .imp searchEquivF13 searchEquivF1675
def searchEquivF1677 : Formula := .imp searchEquivF1675 searchEquivF1676
def searchEquivF1678 : Formula := .imp searchEquivF13 searchEquivF1674
def searchEquivF1679 : Formula := .imp searchEquivF1671 searchEquivF1678
def searchEquivF1680 : Formula := .imp searchEquivF1676 searchEquivF1679
def searchEquivF1681 : Formula := .imp searchEquivF13 searchEquivF1673
def searchEquivF1682 : Formula := .imp searchEquivF462 searchEquivF1681
def searchEquivF1683 : Formula := .imp searchEquivF1678 searchEquivF1682
def searchEquivF1684 : Formula := .imp searchEquivF9 searchEquivF1602
def searchEquivF1685 : Formula := .imp searchEquivF1478 searchEquivF1684
def searchEquivF1686 : Formula := .imp searchEquivF1673 searchEquivF1685
def searchEquivF1687 : Formula := .imp searchEquivF13 searchEquivF1686
def searchEquivF1688 : Formula := .imp searchEquivF1686 searchEquivF1687
def searchEquivF1689 : Formula := .imp searchEquivF13 searchEquivF1685
def searchEquivF1690 : Formula := .imp searchEquivF1681 searchEquivF1689
def searchEquivF1691 : Formula := .imp searchEquivF1687 searchEquivF1690
def searchEquivF1692 : Formula := .imp searchEquivF13 searchEquivF1684
def searchEquivF1693 : Formula := .imp searchEquivF1482 searchEquivF1692
def searchEquivF1694 : Formula := .imp searchEquivF1689 searchEquivF1693

set_option maxRecDepth 100000 in
def searchEquivC0 : List (Formula × Just) := [
  (searchEquivF11, .prop 0 searchEquivF9 searchEquivF5 searchEquivF9),
  (searchEquivF15, .prop 0 searchEquivF11 searchEquivF13 searchEquivF11),
  (searchEquivF14, .mp 0 1),
  (searchEquivF17, .prop 0 searchEquivF13 searchEquivF5 searchEquivF13),
  (searchEquivF19, .prop 0 searchEquivF16 searchEquivF9 searchEquivF16),
  (searchEquivF21, .prop 0 searchEquivF19 searchEquivF13 searchEquivF19),
  (searchEquivF20, .mp 4 5),
  (searchEquivF24, .prop 1 searchEquivF13 searchEquivF16 searchEquivF18),
  (searchEquivF23, .mp 6 7),
  (searchEquivF22, .mp 3 8),
  (searchEquivF33, .allE searchEquivF8 1),
  (searchEquivF35, .prop 0 searchEquivF33 searchEquivF5 searchEquivF33),
  (searchEquivF34, .mp 10 11),
  (searchEquivF37, .prop 0 searchEquivF34 searchEquivF9 searchEquivF34),
  (searchEquivF36, .mp 12 13),
  (searchEquivF39, .prop 0 searchEquivF36 searchEquivF13 searchEquivF36),
  (searchEquivF38, .mp 14 15),
  (searchEquivF42, .prop 1 searchEquivF5 searchEquivF9 searchEquivF32),
  (searchEquivF44, .prop 0 searchEquivF42 searchEquivF9 searchEquivF42),
  (searchEquivF43, .mp 17 18),
  (searchEquivF47, .prop 1 searchEquivF9 searchEquivF34 searchEquivF41),
  (searchEquivF46, .mp 19 20),
  (searchEquivF50, .prop 1 searchEquivF9 searchEquivF10 searchEquivF40),
  (searchEquivF52, .prop 0 searchEquivF50 searchEquivF36 searchEquivF50),
  (searchEquivF51, .mp 22 23),
  (searchEquivF55, .prop 1 searchEquivF36 searchEquivF45 searchEquivF49),
  (searchEquivF54, .mp 24 25),
  (searchEquivF53, .mp 21 26),
  (searchEquivF57, .prop 0 searchEquivF53 searchEquivF13 searchEquivF53),
  (searchEquivF56, .mp 27 28),
  (searchEquivF60, .prop 1 searchEquivF13 searchEquivF36 searchEquivF49),
  (searchEquivF59, .mp 29 30),
  (searchEquivF58, .mp 16 31),
  (searchEquivF63, .prop 1 searchEquivF13 searchEquivF11 searchEquivF48),
  (searchEquivF62, .mp 32 33),
  (searchEquivF61, .mp 2 34),
  (searchEquivF64, .allE searchEquivF31 0),
  (searchEquivF66, .prop 0 searchEquivF64 searchEquivF5 searchEquivF64),
  (searchEquivF65, .mp 36 37),
  (searchEquivF68, .prop 0 searchEquivF65 searchEquivF9 searchEquivF65),
  (searchEquivF67, .mp 38 39),
  (searchEquivF70, .prop 0 searchEquivF67 searchEquivF13 searchEquivF67),
  (searchEquivF69, .mp 40 41),
  (searchEquivF73, .prop 1 searchEquivF5 searchEquivF32 searchEquivF7),
  (searchEquivF75, .prop 0 searchEquivF73 searchEquivF9 searchEquivF73),
  (searchEquivF74, .mp 43 44),
  (searchEquivF78, .prop 1 searchEquivF9 searchEquivF65 searchEquivF72),
  (searchEquivF77, .mp 45 46),
  (searchEquivF81, .prop 1 searchEquivF9 searchEquivF40 searchEquivF71),
  (searchEquivF83, .prop 0 searchEquivF81 searchEquivF67 searchEquivF81),
  (searchEquivF82, .mp 48 49),
  (searchEquivF86, .prop 1 searchEquivF67 searchEquivF76 searchEquivF80),
  (searchEquivF85, .mp 50 51),
  (searchEquivF84, .mp 47 52),
  (searchEquivF88, .prop 0 searchEquivF84 searchEquivF13 searchEquivF84),
  (searchEquivF87, .mp 53 54),
  (searchEquivF91, .prop 1 searchEquivF13 searchEquivF67 searchEquivF80),
  (searchEquivF90, .mp 55 56),
  (searchEquivF89, .mp 42 57),
  (searchEquivF94, .prop 1 searchEquivF13 searchEquivF48 searchEquivF79),
  (searchEquivF93, .mp 58 59),
  (searchEquivF92, .mp 35 60),
  (searchEquivF101, .allE searchEquivF6 1),
  (searchEquivF103, .prop 0 searchEquivF101 searchEquivF5 searchEquivF101),
  (searchEquivF102, .mp 62 63),
  (searchEquivF105, .prop 0 searchEquivF102 searchEquivF9 searchEquivF102),
  (searchEquivF104, .mp 64 65),
  (searchEquivF107, .prop 0 searchEquivF104 searchEquivF13 searchEquivF104),
  (searchEquivF106, .mp 66 67),
  (searchEquivF110, .prop 1 searchEquivF5 searchEquivF7 searchEquivF100),
  (searchEquivF112, .prop 0 searchEquivF110 searchEquivF9 searchEquivF110),
  (searchEquivF111, .mp 69 70),
  (searchEquivF115, .prop 1 searchEquivF9 searchEquivF102 searchEquivF109),
  (searchEquivF114, .mp 71 72),
  (searchEquivF118, .prop 1 searchEquivF9 searchEquivF71 searchEquivF108),
  (searchEquivF120, .prop 0 searchEquivF118 searchEquivF104 searchEquivF118),
  (searchEquivF119, .mp 74 75),
  (searchEquivF123, .prop 1 searchEquivF104 searchEquivF113 searchEquivF117),
  (searchEquivF122, .mp 76 77),
  (searchEquivF121, .mp 73 78),
  (searchEquivF125, .prop 0 searchEquivF121 searchEquivF13 searchEquivF121),
  (searchEquivF124, .mp 79 80),
  (searchEquivF128, .prop 1 searchEquivF13 searchEquivF104 searchEquivF117),
  (searchEquivF127, .mp 81 82),
  (searchEquivF126, .mp 68 83),
  (searchEquivF131, .prop 1 searchEquivF13 searchEquivF79 searchEquivF116),
  (searchEquivF130, .mp 84 85),
  (searchEquivF129, .mp 61 86),
  (searchEquivF133, .prop 0 searchEquivF5 searchEquivF5 searchEquivF5),
  (searchEquivF135, .prop 0 searchEquivF5 searchEquivF132 searchEquivF5),
  (searchEquivF137, .prop 1 searchEquivF5 searchEquivF132 searchEquivF5),
  (searchEquivF136, .mp 89 90),
  (searchEquivF132, .mp 88 91),
  (searchEquivF139, .prop 0 searchEquivF132 searchEquivF9 searchEquivF132),
  (searchEquivF138, .mp 92 93),
  (searchEquivF141, .prop 0 searchEquivF138 searchEquivF13 searchEquivF138),
  (searchEquivF140, .mp 94 95),
  (searchEquivF142, .allE searchEquivF12 1),
  (searchEquivF144, .prop 0 searchEquivF142 searchEquivF5 searchEquivF142),
  (searchEquivF143, .mp 97 98)]

set_option maxRecDepth 100000 in
def searchEquivC1 : List (Formula × Just) := [
  (searchEquivF146, .prop 0 searchEquivF143 searchEquivF9 searchEquivF143),
  (searchEquivF145, .mp 99 100),
  (searchEquivF148, .prop 0 searchEquivF145 searchEquivF13 searchEquivF145),
  (searchEquivF147, .mp 101 102),
  (searchEquivF151, .prop 1 searchEquivF5 searchEquivF13 searchEquivF95),
  (searchEquivF153, .prop 0 searchEquivF151 searchEquivF9 searchEquivF151),
  (searchEquivF152, .mp 104 105),
  (searchEquivF156, .prop 1 searchEquivF9 searchEquivF143 searchEquivF150),
  (searchEquivF155, .mp 106 107),
  (searchEquivF159, .prop 1 searchEquivF9 searchEquivF16 searchEquivF149),
  (searchEquivF161, .prop 0 searchEquivF159 searchEquivF145 searchEquivF159),
  (searchEquivF160, .mp 109 110),
  (searchEquivF164, .prop 1 searchEquivF145 searchEquivF154 searchEquivF158),
  (searchEquivF163, .mp 111 112),
  (searchEquivF162, .mp 108 113),
  (searchEquivF166, .prop 0 searchEquivF162 searchEquivF13 searchEquivF162),
  (searchEquivF165, .mp 114 115),
  (searchEquivF169, .prop 1 searchEquivF13 searchEquivF145 searchEquivF158),
  (searchEquivF168, .mp 116 117),
  (searchEquivF167, .mp 103 118),
  (searchEquivF172, .prop 1 searchEquivF13 searchEquivF18 searchEquivF157),
  (searchEquivF171, .mp 119 120),
  (searchEquivF170, .mp 9 121),
  (searchEquivF174, .prop 0 searchEquivF97 searchEquivF97 searchEquivF97),
  (searchEquivF176, .prop 0 searchEquivF97 searchEquivF173 searchEquivF97),
  (searchEquivF178, .prop 1 searchEquivF97 searchEquivF173 searchEquivF97),
  (searchEquivF177, .mp 124 125),
  (searchEquivF173, .mp 123 126),
  (searchEquivF180, .prop 0 searchEquivF173 searchEquivF95 searchEquivF173),
  (searchEquivF179, .mp 127 128),
  (searchEquivF182, .prop 0 searchEquivF179 searchEquivF5 searchEquivF179),
  (searchEquivF181, .mp 129 130),
  (searchEquivF184, .prop 0 searchEquivF5 searchEquivF97 searchEquivF5),
  (searchEquivF186, .prop 0 searchEquivF183 searchEquivF95 searchEquivF183),
  (searchEquivF188, .prop 0 searchEquivF186 searchEquivF5 searchEquivF186),
  (searchEquivF187, .mp 133 134),
  (searchEquivF191, .prop 1 searchEquivF5 searchEquivF183 searchEquivF185),
  (searchEquivF190, .mp 135 136),
  (searchEquivF189, .mp 132 137),
  (searchEquivF194, .prop 1 searchEquivF97 searchEquivF5 searchEquivF96),
  (searchEquivF196, .prop 0 searchEquivF194 searchEquivF95 searchEquivF194),
  (searchEquivF195, .mp 139 140),
  (searchEquivF199, .prop 1 searchEquivF95 searchEquivF173 searchEquivF193),
  (searchEquivF198, .mp 141 142),
  (searchEquivF202, .prop 1 searchEquivF95 searchEquivF183 searchEquivF192),
  (searchEquivF204, .prop 0 searchEquivF202 searchEquivF179 searchEquivF202),
  (searchEquivF203, .mp 144 145),
  (searchEquivF207, .prop 1 searchEquivF179 searchEquivF197 searchEquivF201),
  (searchEquivF206, .mp 146 147),
  (searchEquivF205, .mp 143 148),
  (searchEquivF209, .prop 0 searchEquivF205 searchEquivF5 searchEquivF205),
  (searchEquivF208, .mp 149 150),
  (searchEquivF212, .prop 1 searchEquivF5 searchEquivF179 searchEquivF201),
  (searchEquivF211, .mp 151 152),
  (searchEquivF210, .mp 131 153),
  (searchEquivF215, .prop 1 searchEquivF5 searchEquivF185 searchEquivF200),
  (searchEquivF214, .mp 154 155),
  (searchEquivF213, .mp 138 156),
  (searchEquivF217, .prop 0 searchEquivF95 searchEquivF97 searchEquivF95),
  (searchEquivF219, .prop 0 searchEquivF217 searchEquivF5 searchEquivF217),
  (searchEquivF218, .mp 158 159),
  (searchEquivF225, .prop 0 searchEquivF96 searchEquivF223 searchEquivF95),
  (searchEquivF227, .prop 2 searchEquivF95 searchEquivF222 searchEquivF95),
  (searchEquivF229, .prop 0 searchEquivF227 searchEquivF96 searchEquivF95),
  (searchEquivF228, .mp 162 163),
  (searchEquivF232, .prop 1 searchEquivF96 searchEquivF224 searchEquivF226),
  (searchEquivF231, .mp 164 165),
  (searchEquivF230, .mp 161 166),
  (searchEquivF234, .prop 0 searchEquivF230 searchEquivF97 searchEquivF230),
  (searchEquivF233, .mp 167 168),
  (searchEquivF236, .prop 0 searchEquivF233 searchEquivF95 searchEquivF233),
  (searchEquivF235, .mp 169 170),
  (searchEquivF238, .prop 0 searchEquivF235 searchEquivF5 searchEquivF235),
  (searchEquivF237, .mp 171 172),
  (searchEquivF241, .prop 1 searchEquivF97 searchEquivF96 searchEquivF226),
  (searchEquivF243, .prop 0 searchEquivF241 searchEquivF95 searchEquivF241),
  (searchEquivF242, .mp 174 175),
  (searchEquivF246, .prop 1 searchEquivF95 searchEquivF233 searchEquivF240),
  (searchEquivF245, .mp 176 177),
  (searchEquivF249, .prop 1 searchEquivF95 searchEquivF192 searchEquivF239),
  (searchEquivF251, .prop 0 searchEquivF249 searchEquivF235 searchEquivF249),
  (searchEquivF250, .mp 179 180),
  (searchEquivF254, .prop 1 searchEquivF235 searchEquivF244 searchEquivF248),
  (searchEquivF253, .mp 181 182),
  (searchEquivF252, .mp 178 183),
  (searchEquivF256, .prop 0 searchEquivF252 searchEquivF5 searchEquivF252),
  (searchEquivF255, .mp 184 185),
  (searchEquivF259, .prop 1 searchEquivF5 searchEquivF235 searchEquivF248),
  (searchEquivF258, .mp 186 187),
  (searchEquivF257, .mp 173 188),
  (searchEquivF262, .prop 1 searchEquivF5 searchEquivF200 searchEquivF247),
  (searchEquivF261, .mp 189 190),
  (searchEquivF260, .mp 157 191),
  (searchEquivF265, .prop 1 searchEquivF97 searchEquivF95 searchEquivF222),
  (searchEquivF267, .prop 0 searchEquivF265 searchEquivF95 searchEquivF265),
  (searchEquivF266, .mp 193 194),
  (searchEquivF270, .prop 1 searchEquivF95 searchEquivF239 searchEquivF264),
  (searchEquivF269, .mp 195 196),
  (searchEquivF273, .prop 1 searchEquivF95 searchEquivF216 searchEquivF263),
  (searchEquivF275, .prop 0 searchEquivF273 searchEquivF247 searchEquivF273)]

set_option maxRecDepth 100000 in
def searchEquivC2 : List (Formula × Just) := [
  (searchEquivF274, .mp 198 199),
  (searchEquivF278, .prop 1 searchEquivF247 searchEquivF268 searchEquivF272),
  (searchEquivF277, .mp 200 201),
  (searchEquivF276, .mp 197 202),
  (searchEquivF280, .prop 0 searchEquivF276 searchEquivF5 searchEquivF276),
  (searchEquivF279, .mp 203 204),
  (searchEquivF283, .prop 1 searchEquivF5 searchEquivF247 searchEquivF272),
  (searchEquivF282, .mp 205 206),
  (searchEquivF281, .mp 192 207),
  (searchEquivF286, .prop 1 searchEquivF5 searchEquivF217 searchEquivF271),
  (searchEquivF285, .mp 208 209),
  (searchEquivF284, .mp 160 210),
  (searchEquivF289, .prop 0 searchEquivF263 searchEquivF287 searchEquivF263),
  (searchEquivF291, .prop 0 searchEquivF287 searchEquivF97 searchEquivF97),
  (searchEquivF295, .prop 0 searchEquivF287 searchEquivF293 searchEquivF97),
  (searchEquivF297, .prop 2 searchEquivF98 searchEquivF292 searchEquivF97),
  (searchEquivF299, .prop 0 searchEquivF297 searchEquivF287 searchEquivF97),
  (searchEquivF298, .mp 215 216),
  (searchEquivF302, .prop 1 searchEquivF287 searchEquivF294 searchEquivF296),
  (searchEquivF301, .mp 217 218),
  (searchEquivF300, .mp 214 219),
  (searchEquivF304, .prop 2 searchEquivF290 searchEquivF97 searchEquivF97),
  (searchEquivF306, .prop 0 searchEquivF304 searchEquivF287 searchEquivF97),
  (searchEquivF305, .mp 221 222),
  (searchEquivF309, .prop 1 searchEquivF287 searchEquivF296 searchEquivF303),
  (searchEquivF308, .mp 223 224),
  (searchEquivF307, .mp 220 225),
  (searchEquivF312, .prop 1 searchEquivF287 searchEquivF290 searchEquivF97),
  (searchEquivF311, .mp 226 227),
  (searchEquivF310, .mp 213 228),
  (searchEquivF314, .prop 0 searchEquivF310 searchEquivF263 searchEquivF310),
  (searchEquivF313, .mp 229 230),
  (searchEquivF317, .prop 1 searchEquivF287 searchEquivF97 searchEquivF222),
  (searchEquivF319, .prop 0 searchEquivF317 searchEquivF263 searchEquivF317),
  (searchEquivF318, .mp 232 233),
  (searchEquivF322, .prop 1 searchEquivF263 searchEquivF288 searchEquivF316),
  (searchEquivF321, .mp 234 235),
  (searchEquivF320, .mp 212 236),
  (searchEquivF325, .prop 1 searchEquivF263 searchEquivF310 searchEquivF315),
  (searchEquivF324, .mp 237 238),
  (searchEquivF323, .mp 231 239),
  (searchEquivF327, .prop 0 searchEquivF220 searchEquivF98 searchEquivF98),
  (searchEquivF329, .prop 0 searchEquivF220 searchEquivF326 searchEquivF98),
  (searchEquivF331, .prop 1 searchEquivF220 searchEquivF326 searchEquivF220),
  (searchEquivF330, .mp 242 243),
  (searchEquivF221, .mp 241 244),
  (searchEquivF333, .prop 0 searchEquivF221 searchEquivF315 searchEquivF98),
  (searchEquivF332, .mp 245 246),
  (searchEquivF335, .prop 2 searchEquivF221 searchEquivF98 searchEquivF98),
  (searchEquivF338, .prop 1 searchEquivF315 searchEquivF221 searchEquivF98),
  (searchEquivF337, .mp 248 249),
  (searchEquivF336, .mp 247 250),
  (searchEquivF340, .prop 0 searchEquivF336 searchEquivF263 searchEquivF336),
  (searchEquivF339, .mp 251 252),
  (searchEquivF343, .prop 1 searchEquivF263 searchEquivF315 searchEquivF98),
  (searchEquivF342, .mp 253 254),
  (searchEquivF341, .mp 240 255),
  (searchEquivF345, .prop 0 searchEquivF341 searchEquivF95 searchEquivF341),
  (searchEquivF344, .mp 256 257),
  (searchEquivF347, .prop 0 searchEquivF344 searchEquivF5 searchEquivF344),
  (searchEquivF346, .mp 258 259),
  (searchEquivF350, .prop 1 searchEquivF95 searchEquivF263 searchEquivF98),
  (searchEquivF352, .prop 0 searchEquivF350 searchEquivF5 searchEquivF350),
  (searchEquivF351, .mp 261 262),
  (searchEquivF355, .prop 1 searchEquivF5 searchEquivF344 searchEquivF349),
  (searchEquivF354, .mp 263 264),
  (searchEquivF353, .mp 260 265),
  (searchEquivF358, .prop 1 searchEquivF5 searchEquivF271 searchEquivF348),
  (searchEquivF357, .mp 266 267),
  (searchEquivF356, .mp 211 268),
  (searchEquivF360, .prop 0 searchEquivF356 searchEquivF5 searchEquivF356),
  (searchEquivF359, .mp 269 270),
  (searchEquivF362, .prop 0 searchEquivF359 searchEquivF9 searchEquivF359),
  (searchEquivF361, .mp 271 272),
  (searchEquivF364, .prop 0 searchEquivF361 searchEquivF13 searchEquivF361),
  (searchEquivF363, .mp 273 274),
  (searchEquivF366, .prop 1 searchEquivF5 searchEquivF5 searchEquivF348),
  (searchEquivF368, .prop 0 searchEquivF366 searchEquivF9 searchEquivF366),
  (searchEquivF367, .mp 276 277),
  (searchEquivF371, .prop 1 searchEquivF9 searchEquivF359 searchEquivF365),
  (searchEquivF370, .mp 278 279),
  (searchEquivF374, .prop 1 searchEquivF9 searchEquivF132 searchEquivF356),
  (searchEquivF376, .prop 0 searchEquivF374 searchEquivF361 searchEquivF374),
  (searchEquivF375, .mp 281 282),
  (searchEquivF379, .prop 1 searchEquivF361 searchEquivF369 searchEquivF373),
  (searchEquivF378, .mp 283 284),
  (searchEquivF377, .mp 280 285),
  (searchEquivF381, .prop 0 searchEquivF377 searchEquivF13 searchEquivF377),
  (searchEquivF380, .mp 286 287),
  (searchEquivF384, .prop 1 searchEquivF13 searchEquivF361 searchEquivF373),
  (searchEquivF383, .mp 288 289),
  (searchEquivF382, .mp 275 290),
  (searchEquivF387, .prop 1 searchEquivF13 searchEquivF138 searchEquivF372),
  (searchEquivF386, .mp 291 292),
  (searchEquivF385, .mp 96 293),
  (searchEquivF390, .prop 1 searchEquivF5 searchEquivF95 searchEquivF98),
  (searchEquivF392, .prop 0 searchEquivF390 searchEquivF9 searchEquivF390),
  (searchEquivF391, .mp 295 296),
  (searchEquivF395, .prop 1 searchEquivF9 searchEquivF356 searchEquivF389),
  (searchEquivF394, .mp 297 298)]

set_option maxRecDepth 100000 in
def searchEquivC3 : List (Formula × Just) := [
  (searchEquivF398, .prop 1 searchEquivF9 searchEquivF149 searchEquivF388),
  (searchEquivF400, .prop 0 searchEquivF398 searchEquivF372 searchEquivF398),
  (searchEquivF399, .mp 300 301),
  (searchEquivF403, .prop 1 searchEquivF372 searchEquivF393 searchEquivF397),
  (searchEquivF402, .mp 302 303),
  (searchEquivF401, .mp 299 304),
  (searchEquivF405, .prop 0 searchEquivF401 searchEquivF13 searchEquivF401),
  (searchEquivF404, .mp 305 306),
  (searchEquivF408, .prop 1 searchEquivF13 searchEquivF372 searchEquivF397),
  (searchEquivF407, .mp 307 308),
  (searchEquivF406, .mp 294 309),
  (searchEquivF411, .prop 1 searchEquivF13 searchEquivF157 searchEquivF396),
  (searchEquivF410, .mp 310 311),
  (searchEquivF409, .mp 122 312),
  (searchEquivF414, .prop 1 searchEquivF5 searchEquivF98 searchEquivF99),
  (searchEquivF416, .prop 0 searchEquivF414 searchEquivF9 searchEquivF414),
  (searchEquivF415, .mp 314 315),
  (searchEquivF419, .prop 1 searchEquivF9 searchEquivF108 searchEquivF413),
  (searchEquivF418, .mp 316 317),
  (searchEquivF422, .prop 1 searchEquivF9 searchEquivF388 searchEquivF412),
  (searchEquivF424, .prop 0 searchEquivF422 searchEquivF116 searchEquivF422),
  (searchEquivF423, .mp 319 320),
  (searchEquivF427, .prop 1 searchEquivF116 searchEquivF417 searchEquivF421),
  (searchEquivF426, .mp 321 322),
  (searchEquivF425, .mp 318 323),
  (searchEquivF429, .prop 0 searchEquivF425 searchEquivF13 searchEquivF425),
  (searchEquivF428, .mp 324 325),
  (searchEquivF432, .prop 1 searchEquivF13 searchEquivF116 searchEquivF421),
  (searchEquivF431, .mp 326 327),
  (searchEquivF430, .mp 87 328),
  (searchEquivF435, .prop 1 searchEquivF13 searchEquivF396 searchEquivF420),
  (searchEquivF434, .mp 329 330),
  (searchEquivF433, .mp 313 331),
  (searchEquivF436, .gen 332),
  (searchEquivF439, .allD searchEquivF13 searchEquivF420),
  (searchEquivF442, .allD searchEquivF9 searchEquivF412),
  (searchEquivF444, .prop 0 searchEquivF442 searchEquivF13 searchEquivF442),
  (searchEquivF443, .mp 335 336),
  (searchEquivF447, .prop 1 searchEquivF13 searchEquivF437 searchEquivF441),
  (searchEquivF446, .mp 337 338),
  (searchEquivF449, .prop 0 searchEquivF446 searchEquivF436 searchEquivF446),
  (searchEquivF448, .mp 339 340),
  (searchEquivF452, .prop 1 searchEquivF436 searchEquivF438 searchEquivF445),
  (searchEquivF451, .mp 341 342),
  (searchEquivF450, .mp 334 343),
  (searchEquivF445, .mp 333 344),
  (searchEquivF453, .gen 345),
  (searchEquivF456, .allD searchEquivF13 searchEquivF441),
  (searchEquivF459, .allD searchEquivF9 searchEquivF440),
  (searchEquivF461, .prop 0 searchEquivF459 searchEquivF13 searchEquivF459),
  (searchEquivF460, .mp 348 349),
  (searchEquivF464, .prop 1 searchEquivF13 searchEquivF454 searchEquivF458),
  (searchEquivF463, .mp 350 351),
  (searchEquivF466, .prop 0 searchEquivF463 searchEquivF453 searchEquivF463),
  (searchEquivF465, .mp 352 353),
  (searchEquivF469, .prop 1 searchEquivF453 searchEquivF455 searchEquivF462),
  (searchEquivF468, .mp 354 355),
  (searchEquivF467, .mp 347 356),
  (searchEquivF462, .mp 346 357),
  (searchEquivF474, .prop 0 searchEquivF9 searchEquivF472 searchEquivF9),
  (searchEquivF476, .prop 0 searchEquivF474 searchEquivF13 searchEquivF474),
  (searchEquivF475, .mp 359 360),
  (searchEquivF478, .prop 0 searchEquivF13 searchEquivF472 searchEquivF13),
  (searchEquivF480, .prop 0 searchEquivF477 searchEquivF9 searchEquivF477),
  (searchEquivF482, .prop 0 searchEquivF480 searchEquivF13 searchEquivF480),
  (searchEquivF481, .mp 363 364),
  (searchEquivF485, .prop 1 searchEquivF13 searchEquivF477 searchEquivF479),
  (searchEquivF484, .mp 365 366),
  (searchEquivF483, .mp 362 367),
  (searchEquivF487, .prop 0 searchEquivF33 searchEquivF472 searchEquivF33),
  (searchEquivF486, .mp 10 369),
  (searchEquivF489, .prop 0 searchEquivF486 searchEquivF9 searchEquivF486),
  (searchEquivF488, .mp 370 371),
  (searchEquivF491, .prop 0 searchEquivF488 searchEquivF13 searchEquivF488),
  (searchEquivF490, .mp 372 373),
  (searchEquivF494, .prop 1 searchEquivF472 searchEquivF9 searchEquivF32),
  (searchEquivF496, .prop 0 searchEquivF494 searchEquivF9 searchEquivF494),
  (searchEquivF495, .mp 375 376),
  (searchEquivF499, .prop 1 searchEquivF9 searchEquivF486 searchEquivF493),
  (searchEquivF498, .mp 377 378),
  (searchEquivF502, .prop 1 searchEquivF9 searchEquivF473 searchEquivF492),
  (searchEquivF504, .prop 0 searchEquivF502 searchEquivF488 searchEquivF502),
  (searchEquivF503, .mp 380 381),
  (searchEquivF507, .prop 1 searchEquivF488 searchEquivF497 searchEquivF501),
  (searchEquivF506, .mp 382 383),
  (searchEquivF505, .mp 379 384),
  (searchEquivF509, .prop 0 searchEquivF505 searchEquivF13 searchEquivF505),
  (searchEquivF508, .mp 385 386),
  (searchEquivF512, .prop 1 searchEquivF13 searchEquivF488 searchEquivF501),
  (searchEquivF511, .mp 387 388),
  (searchEquivF510, .mp 374 389),
  (searchEquivF515, .prop 1 searchEquivF13 searchEquivF474 searchEquivF500),
  (searchEquivF514, .mp 390 391),
  (searchEquivF513, .mp 361 392),
  (searchEquivF524, .allE searchEquivF8 2),
  (searchEquivF526, .prop 0 searchEquivF524 searchEquivF472 searchEquivF524),
  (searchEquivF525, .mp 394 395),
  (searchEquivF528, .prop 0 searchEquivF525 searchEquivF9 searchEquivF525),
  (searchEquivF527, .mp 396 397),
  (searchEquivF530, .prop 0 searchEquivF527 searchEquivF13 searchEquivF527)]

set_option maxRecDepth 100000 in
def searchEquivC4 : List (Formula × Just) := [
  (searchEquivF529, .mp 398 399),
  (searchEquivF533, .prop 1 searchEquivF472 searchEquivF9 searchEquivF523),
  (searchEquivF535, .prop 0 searchEquivF533 searchEquivF9 searchEquivF533),
  (searchEquivF534, .mp 401 402),
  (searchEquivF538, .prop 1 searchEquivF9 searchEquivF525 searchEquivF532),
  (searchEquivF537, .mp 403 404),
  (searchEquivF541, .prop 1 searchEquivF9 searchEquivF473 searchEquivF531),
  (searchEquivF543, .prop 0 searchEquivF541 searchEquivF527 searchEquivF541),
  (searchEquivF542, .mp 406 407),
  (searchEquivF546, .prop 1 searchEquivF527 searchEquivF536 searchEquivF540),
  (searchEquivF545, .mp 408 409),
  (searchEquivF544, .mp 405 410),
  (searchEquivF548, .prop 0 searchEquivF544 searchEquivF13 searchEquivF544),
  (searchEquivF547, .mp 411 412),
  (searchEquivF551, .prop 1 searchEquivF13 searchEquivF527 searchEquivF540),
  (searchEquivF550, .mp 413 414),
  (searchEquivF549, .mp 400 415),
  (searchEquivF554, .prop 1 searchEquivF13 searchEquivF474 searchEquivF539),
  (searchEquivF553, .mp 416 417),
  (searchEquivF552, .mp 361 418),
  (searchEquivF558, .prop 0 searchEquivF556 searchEquivF470 searchEquivF470),
  (searchEquivF562, .prop 0 searchEquivF556 searchEquivF560 searchEquivF470),
  (searchEquivF564, .prop 2 searchEquivF555 searchEquivF559 searchEquivF470),
  (searchEquivF566, .prop 0 searchEquivF564 searchEquivF556 searchEquivF470),
  (searchEquivF565, .mp 422 423),
  (searchEquivF569, .prop 1 searchEquivF556 searchEquivF561 searchEquivF563),
  (searchEquivF568, .mp 424 425),
  (searchEquivF567, .mp 421 426),
  (searchEquivF571, .prop 2 searchEquivF557 searchEquivF470 searchEquivF470),
  (searchEquivF573, .prop 0 searchEquivF571 searchEquivF556 searchEquivF470),
  (searchEquivF572, .mp 428 429),
  (searchEquivF576, .prop 1 searchEquivF556 searchEquivF563 searchEquivF570),
  (searchEquivF575, .mp 430 431),
  (searchEquivF574, .mp 427 432),
  (searchEquivF579, .prop 1 searchEquivF556 searchEquivF557 searchEquivF470),
  (searchEquivF578, .mp 433 434),
  (searchEquivF577, .mp 420 435),
  (searchEquivF580, .prop 0 searchEquivF470 searchEquivF0 searchEquivF470),
  (searchEquivF584, .prop 0 searchEquivF582 searchEquivF471 searchEquivF471),
  (searchEquivF588, .prop 0 searchEquivF582 searchEquivF586 searchEquivF471),
  (searchEquivF590, .prop 2 searchEquivF581 searchEquivF585 searchEquivF471),
  (searchEquivF592, .prop 0 searchEquivF590 searchEquivF582 searchEquivF471),
  (searchEquivF591, .mp 440 441),
  (searchEquivF595, .prop 1 searchEquivF582 searchEquivF587 searchEquivF589),
  (searchEquivF594, .mp 442 443),
  (searchEquivF593, .mp 439 444),
  (searchEquivF597, .prop 2 searchEquivF583 searchEquivF472 searchEquivF471),
  (searchEquivF599, .prop 0 searchEquivF597 searchEquivF582 searchEquivF471),
  (searchEquivF598, .mp 446 447),
  (searchEquivF602, .prop 1 searchEquivF582 searchEquivF589 searchEquivF596),
  (searchEquivF601, .mp 448 449),
  (searchEquivF600, .mp 445 450),
  (searchEquivF605, .prop 1 searchEquivF582 searchEquivF583 searchEquivF472),
  (searchEquivF604, .mp 451 452),
  (searchEquivF603, .mp 438 453),
  (searchEquivF607, .prop 2 searchEquivF471 searchEquivF581 searchEquivF471),
  (searchEquivF606, .mp 454 455),
  (searchEquivF609, .prop 0 searchEquivF580 searchEquivF556 searchEquivF580),
  (searchEquivF608, .mp 437 457),
  (searchEquivF612, .prop 1 searchEquivF556 searchEquivF470 searchEquivF471),
  (searchEquivF611, .mp 458 459),
  (searchEquivF610, .mp 436 460),
  (searchEquivF614, .prop 0 searchEquivF606 searchEquivF556 searchEquivF606),
  (searchEquivF613, .mp 456 462),
  (searchEquivF617, .prop 1 searchEquivF556 searchEquivF471 searchEquivF581),
  (searchEquivF616, .mp 463 464),
  (searchEquivF615, .mp 461 465),
  (searchEquivF619, .prop 2 searchEquivF472 searchEquivF555 searchEquivF472),
  (searchEquivF618, .mp 466 467),
  (searchEquivF625, .allE searchEquivF522 1),
  (searchEquivF627, .prop 0 searchEquivF625 searchEquivF472 searchEquivF625),
  (searchEquivF626, .mp 469 470),
  (searchEquivF629, .prop 0 searchEquivF626 searchEquivF9 searchEquivF626),
  (searchEquivF628, .mp 471 472),
  (searchEquivF631, .prop 0 searchEquivF628 searchEquivF13 searchEquivF628),
  (searchEquivF630, .mp 473 474),
  (searchEquivF634, .prop 1 searchEquivF472 searchEquivF523 searchEquivF624),
  (searchEquivF636, .prop 0 searchEquivF634 searchEquivF9 searchEquivF634),
  (searchEquivF635, .mp 476 477),
  (searchEquivF639, .prop 1 searchEquivF9 searchEquivF626 searchEquivF633),
  (searchEquivF638, .mp 478 479),
  (searchEquivF642, .prop 1 searchEquivF9 searchEquivF531 searchEquivF632),
  (searchEquivF644, .prop 0 searchEquivF642 searchEquivF628 searchEquivF642),
  (searchEquivF643, .mp 481 482),
  (searchEquivF647, .prop 1 searchEquivF628 searchEquivF637 searchEquivF641),
  (searchEquivF646, .mp 483 484),
  (searchEquivF645, .mp 480 485),
  (searchEquivF649, .prop 0 searchEquivF645 searchEquivF13 searchEquivF645),
  (searchEquivF648, .mp 486 487),
  (searchEquivF652, .prop 1 searchEquivF13 searchEquivF628 searchEquivF641),
  (searchEquivF651, .mp 488 489),
  (searchEquivF650, .mp 475 490),
  (searchEquivF655, .prop 1 searchEquivF13 searchEquivF539 searchEquivF640),
  (searchEquivF654, .mp 491 492),
  (searchEquivF653, .mp 419 493),
  (searchEquivF657, .prop 0 searchEquivF472 searchEquivF472 searchEquivF472),
  (searchEquivF659, .prop 0 searchEquivF472 searchEquivF656 searchEquivF472),
  (searchEquivF661, .prop 1 searchEquivF472 searchEquivF656 searchEquivF472),
  (searchEquivF660, .mp 496 497),
  (searchEquivF656, .mp 495 498)]

set_option maxRecDepth 100000 in
def searchEquivC5 : List (Formula × Just) := [
  (searchEquivF663, .prop 0 searchEquivF656 searchEquivF9 searchEquivF656),
  (searchEquivF662, .mp 499 500),
  (searchEquivF665, .prop 0 searchEquivF662 searchEquivF13 searchEquivF662),
  (searchEquivF664, .mp 501 502),
  (searchEquivF667, .prop 0 searchEquivF618 searchEquivF472 searchEquivF618),
  (searchEquivF666, .mp 468 504),
  (searchEquivF669, .prop 0 searchEquivF666 searchEquivF9 searchEquivF666),
  (searchEquivF668, .mp 505 506),
  (searchEquivF671, .prop 0 searchEquivF668 searchEquivF13 searchEquivF668),
  (searchEquivF670, .mp 507 508),
  (searchEquivF673, .prop 1 searchEquivF472 searchEquivF472 searchEquivF555),
  (searchEquivF675, .prop 0 searchEquivF673 searchEquivF9 searchEquivF673),
  (searchEquivF674, .mp 510 511),
  (searchEquivF678, .prop 1 searchEquivF9 searchEquivF666 searchEquivF672),
  (searchEquivF677, .mp 512 513),
  (searchEquivF681, .prop 1 searchEquivF9 searchEquivF656 searchEquivF618),
  (searchEquivF683, .prop 0 searchEquivF681 searchEquivF668 searchEquivF681),
  (searchEquivF682, .mp 515 516),
  (searchEquivF686, .prop 1 searchEquivF668 searchEquivF676 searchEquivF680),
  (searchEquivF685, .mp 517 518),
  (searchEquivF684, .mp 514 519),
  (searchEquivF688, .prop 0 searchEquivF684 searchEquivF13 searchEquivF684),
  (searchEquivF687, .mp 520 521),
  (searchEquivF691, .prop 1 searchEquivF13 searchEquivF668 searchEquivF680),
  (searchEquivF690, .mp 522 523),
  (searchEquivF689, .mp 509 524),
  (searchEquivF694, .prop 1 searchEquivF13 searchEquivF662 searchEquivF679),
  (searchEquivF693, .mp 525 526),
  (searchEquivF692, .mp 503 527),
  (searchEquivF696, .prop 0 searchEquivF555 searchEquivF5 searchEquivF5),
  (searchEquivF700, .prop 0 searchEquivF555 searchEquivF698 searchEquivF5),
  (searchEquivF702, .prop 2 searchEquivF470 searchEquivF697 searchEquivF5),
  (searchEquivF704, .prop 0 searchEquivF702 searchEquivF555 searchEquivF5),
  (searchEquivF703, .mp 531 532),
  (searchEquivF707, .prop 1 searchEquivF555 searchEquivF699 searchEquivF701),
  (searchEquivF706, .mp 533 534),
  (searchEquivF705, .mp 530 535),
  (searchEquivF709, .prop 2 searchEquivF695 searchEquivF5 searchEquivF5),
  (searchEquivF711, .prop 0 searchEquivF709 searchEquivF555 searchEquivF5),
  (searchEquivF710, .mp 537 538),
  (searchEquivF714, .prop 1 searchEquivF555 searchEquivF701 searchEquivF708),
  (searchEquivF713, .mp 539 540),
  (searchEquivF712, .mp 536 541),
  (searchEquivF717, .prop 1 searchEquivF555 searchEquivF695 searchEquivF5),
  (searchEquivF716, .mp 542 543),
  (searchEquivF715, .mp 529 544),
  (searchEquivF719, .prop 0 searchEquivF715 searchEquivF472 searchEquivF715),
  (searchEquivF718, .mp 545 546),
  (searchEquivF721, .prop 0 searchEquivF718 searchEquivF9 searchEquivF718),
  (searchEquivF720, .mp 547 548),
  (searchEquivF723, .prop 0 searchEquivF720 searchEquivF13 searchEquivF720),
  (searchEquivF722, .mp 549 550),
  (searchEquivF726, .prop 1 searchEquivF472 searchEquivF555 searchEquivF5),
  (searchEquivF728, .prop 0 searchEquivF726 searchEquivF9 searchEquivF726),
  (searchEquivF727, .mp 552 553),
  (searchEquivF731, .prop 1 searchEquivF9 searchEquivF718 searchEquivF725),
  (searchEquivF730, .mp 554 555),
  (searchEquivF734, .prop 1 searchEquivF9 searchEquivF618 searchEquivF724),
  (searchEquivF736, .prop 0 searchEquivF734 searchEquivF720 searchEquivF734),
  (searchEquivF735, .mp 557 558),
  (searchEquivF739, .prop 1 searchEquivF720 searchEquivF729 searchEquivF733),
  (searchEquivF738, .mp 559 560),
  (searchEquivF737, .mp 556 561),
  (searchEquivF741, .prop 0 searchEquivF737 searchEquivF13 searchEquivF737),
  (searchEquivF740, .mp 562 563),
  (searchEquivF744, .prop 1 searchEquivF13 searchEquivF720 searchEquivF733),
  (searchEquivF743, .mp 564 565),
  (searchEquivF742, .mp 551 566),
  (searchEquivF747, .prop 1 searchEquivF13 searchEquivF679 searchEquivF732),
  (searchEquivF746, .mp 567 568),
  (searchEquivF745, .mp 528 569),
  (searchEquivF754, .allE searchEquivF623 2),
  (searchEquivF756, .prop 0 searchEquivF754 searchEquivF472 searchEquivF754),
  (searchEquivF755, .mp 571 572),
  (searchEquivF758, .prop 0 searchEquivF755 searchEquivF9 searchEquivF755),
  (searchEquivF757, .mp 573 574),
  (searchEquivF760, .prop 0 searchEquivF757 searchEquivF13 searchEquivF757),
  (searchEquivF759, .mp 575 576),
  (searchEquivF763, .prop 1 searchEquivF472 searchEquivF624 searchEquivF753),
  (searchEquivF765, .prop 0 searchEquivF763 searchEquivF9 searchEquivF763),
  (searchEquivF764, .mp 578 579),
  (searchEquivF768, .prop 1 searchEquivF9 searchEquivF755 searchEquivF762),
  (searchEquivF767, .mp 580 581),
  (searchEquivF771, .prop 1 searchEquivF9 searchEquivF632 searchEquivF761),
  (searchEquivF773, .prop 0 searchEquivF771 searchEquivF757 searchEquivF771),
  (searchEquivF772, .mp 583 584),
  (searchEquivF776, .prop 1 searchEquivF757 searchEquivF766 searchEquivF770),
  (searchEquivF775, .mp 585 586),
  (searchEquivF774, .mp 582 587),
  (searchEquivF778, .prop 0 searchEquivF774 searchEquivF13 searchEquivF774),
  (searchEquivF777, .mp 588 589),
  (searchEquivF781, .prop 1 searchEquivF13 searchEquivF757 searchEquivF770),
  (searchEquivF780, .mp 590 591),
  (searchEquivF779, .mp 577 592),
  (searchEquivF784, .prop 1 searchEquivF13 searchEquivF640 searchEquivF769),
  (searchEquivF783, .mp 593 594),
  (searchEquivF782, .mp 494 595),
  (searchEquivF790, .allE searchEquivF31 2),
  (searchEquivF792, .prop 0 searchEquivF790 searchEquivF472 searchEquivF790),
  (searchEquivF791, .mp 597 598)]

set_option maxRecDepth 100000 in
def searchEquivC6 : List (Formula × Just) := [
  (searchEquivF794, .prop 0 searchEquivF791 searchEquivF9 searchEquivF791),
  (searchEquivF793, .mp 599 600),
  (searchEquivF796, .prop 0 searchEquivF793 searchEquivF13 searchEquivF793),
  (searchEquivF795, .mp 601 602),
  (searchEquivF799, .prop 1 searchEquivF472 searchEquivF32 searchEquivF789),
  (searchEquivF801, .prop 0 searchEquivF799 searchEquivF9 searchEquivF799),
  (searchEquivF800, .mp 604 605),
  (searchEquivF804, .prop 1 searchEquivF9 searchEquivF791 searchEquivF798),
  (searchEquivF803, .mp 606 607),
  (searchEquivF807, .prop 1 searchEquivF9 searchEquivF492 searchEquivF797),
  (searchEquivF809, .prop 0 searchEquivF807 searchEquivF793 searchEquivF807),
  (searchEquivF808, .mp 609 610),
  (searchEquivF812, .prop 1 searchEquivF793 searchEquivF802 searchEquivF806),
  (searchEquivF811, .mp 611 612),
  (searchEquivF810, .mp 608 613),
  (searchEquivF814, .prop 0 searchEquivF810 searchEquivF13 searchEquivF810),
  (searchEquivF813, .mp 614 615),
  (searchEquivF817, .prop 1 searchEquivF13 searchEquivF793 searchEquivF806),
  (searchEquivF816, .mp 616 617),
  (searchEquivF815, .mp 603 618),
  (searchEquivF820, .prop 1 searchEquivF13 searchEquivF500 searchEquivF805),
  (searchEquivF819, .mp 619 620),
  (searchEquivF818, .mp 393 621),
  (searchEquivF824, .allE searchEquivF788 0),
  (searchEquivF826, .prop 0 searchEquivF824 searchEquivF472 searchEquivF824),
  (searchEquivF825, .mp 623 624),
  (searchEquivF828, .prop 0 searchEquivF825 searchEquivF9 searchEquivF825),
  (searchEquivF827, .mp 625 626),
  (searchEquivF830, .prop 0 searchEquivF827 searchEquivF13 searchEquivF827),
  (searchEquivF829, .mp 627 628),
  (searchEquivF833, .prop 1 searchEquivF472 searchEquivF789 searchEquivF823),
  (searchEquivF835, .prop 0 searchEquivF833 searchEquivF9 searchEquivF833),
  (searchEquivF834, .mp 630 631),
  (searchEquivF838, .prop 1 searchEquivF9 searchEquivF825 searchEquivF832),
  (searchEquivF837, .mp 632 633),
  (searchEquivF841, .prop 1 searchEquivF9 searchEquivF797 searchEquivF831),
  (searchEquivF843, .prop 0 searchEquivF841 searchEquivF827 searchEquivF841),
  (searchEquivF842, .mp 635 636),
  (searchEquivF846, .prop 1 searchEquivF827 searchEquivF836 searchEquivF840),
  (searchEquivF845, .mp 637 638),
  (searchEquivF844, .mp 634 639),
  (searchEquivF848, .prop 0 searchEquivF844 searchEquivF13 searchEquivF844),
  (searchEquivF847, .mp 640 641),
  (searchEquivF851, .prop 1 searchEquivF13 searchEquivF827 searchEquivF840),
  (searchEquivF850, .mp 642 643),
  (searchEquivF849, .mp 629 644),
  (searchEquivF854, .prop 1 searchEquivF13 searchEquivF805 searchEquivF839),
  (searchEquivF853, .mp 645 646),
  (searchEquivF852, .mp 622 647),
  (searchEquivF857, .prop 0 searchEquivF855 searchEquivF555 searchEquivF0),
  (searchEquivF858, .prop 2 searchEquivF0 searchEquivF470 searchEquivF0),
  (searchEquivF860, .prop 0 searchEquivF858 searchEquivF855 searchEquivF0),
  (searchEquivF859, .mp 650 651),
  (searchEquivF863, .prop 1 searchEquivF855 searchEquivF856 searchEquivF471),
  (searchEquivF862, .mp 652 653),
  (searchEquivF861, .mp 649 654),
  (searchEquivF865, .prop 0 searchEquivF606 searchEquivF855 searchEquivF606),
  (searchEquivF864, .mp 456 656),
  (searchEquivF868, .prop 1 searchEquivF855 searchEquivF471 searchEquivF581),
  (searchEquivF867, .mp 657 658),
  (searchEquivF866, .mp 655 659),
  (searchEquivF870, .prop 2 searchEquivF472 searchEquivF0 searchEquivF472),
  (searchEquivF869, .mp 660 661),
  (searchEquivF872, .prop 0 searchEquivF869 searchEquivF472 searchEquivF869),
  (searchEquivF871, .mp 662 663),
  (searchEquivF874, .prop 0 searchEquivF871 searchEquivF9 searchEquivF871),
  (searchEquivF873, .mp 664 665),
  (searchEquivF876, .prop 0 searchEquivF873 searchEquivF13 searchEquivF873),
  (searchEquivF875, .mp 666 667),
  (searchEquivF878, .prop 1 searchEquivF472 searchEquivF472 searchEquivF0),
  (searchEquivF880, .prop 0 searchEquivF878 searchEquivF9 searchEquivF878),
  (searchEquivF879, .mp 669 670),
  (searchEquivF883, .prop 1 searchEquivF9 searchEquivF871 searchEquivF877),
  (searchEquivF882, .mp 671 672),
  (searchEquivF886, .prop 1 searchEquivF9 searchEquivF656 searchEquivF869),
  (searchEquivF888, .prop 0 searchEquivF886 searchEquivF873 searchEquivF886),
  (searchEquivF887, .mp 674 675),
  (searchEquivF891, .prop 1 searchEquivF873 searchEquivF881 searchEquivF885),
  (searchEquivF890, .mp 676 677),
  (searchEquivF889, .mp 673 678),
  (searchEquivF893, .prop 0 searchEquivF889 searchEquivF13 searchEquivF889),
  (searchEquivF892, .mp 679 680),
  (searchEquivF896, .prop 1 searchEquivF13 searchEquivF873 searchEquivF885),
  (searchEquivF895, .mp 681 682),
  (searchEquivF894, .mp 668 683),
  (searchEquivF899, .prop 1 searchEquivF13 searchEquivF662 searchEquivF884),
  (searchEquivF898, .mp 684 685),
  (searchEquivF897, .mp 503 686),
  (searchEquivF900, .allE searchEquivF12 2),
  (searchEquivF902, .prop 0 searchEquivF900 searchEquivF472 searchEquivF900),
  (searchEquivF901, .mp 688 689),
  (searchEquivF904, .prop 0 searchEquivF901 searchEquivF9 searchEquivF901),
  (searchEquivF903, .mp 690 691),
  (searchEquivF906, .prop 0 searchEquivF903 searchEquivF13 searchEquivF903),
  (searchEquivF905, .mp 692 693),
  (searchEquivF909, .prop 1 searchEquivF472 searchEquivF13 searchEquivF748),
  (searchEquivF911, .prop 0 searchEquivF909 searchEquivF9 searchEquivF909),
  (searchEquivF910, .mp 695 696),
  (searchEquivF914, .prop 1 searchEquivF9 searchEquivF901 searchEquivF908),
  (searchEquivF913, .mp 697 698)]

set_option maxRecDepth 100000 in
def searchEquivC7 : List (Formula × Just) := [
  (searchEquivF917, .prop 1 searchEquivF9 searchEquivF477 searchEquivF907),
  (searchEquivF919, .prop 0 searchEquivF917 searchEquivF903 searchEquivF917),
  (searchEquivF918, .mp 700 701),
  (searchEquivF922, .prop 1 searchEquivF903 searchEquivF912 searchEquivF916),
  (searchEquivF921, .mp 702 703),
  (searchEquivF920, .mp 699 704),
  (searchEquivF924, .prop 0 searchEquivF920 searchEquivF13 searchEquivF920),
  (searchEquivF923, .mp 705 706),
  (searchEquivF927, .prop 1 searchEquivF13 searchEquivF903 searchEquivF916),
  (searchEquivF926, .mp 707 708),
  (searchEquivF925, .mp 694 709),
  (searchEquivF930, .prop 1 searchEquivF13 searchEquivF479 searchEquivF915),
  (searchEquivF929, .mp 710 711),
  (searchEquivF928, .mp 368 712),
  (searchEquivF932, .prop 0 searchEquivF750 searchEquivF750 searchEquivF750),
  (searchEquivF934, .prop 0 searchEquivF750 searchEquivF931 searchEquivF750),
  (searchEquivF936, .prop 1 searchEquivF750 searchEquivF931 searchEquivF750),
  (searchEquivF935, .mp 715 716),
  (searchEquivF931, .mp 714 717),
  (searchEquivF938, .prop 0 searchEquivF931 searchEquivF748 searchEquivF931),
  (searchEquivF937, .mp 718 719),
  (searchEquivF940, .prop 0 searchEquivF937 searchEquivF0 searchEquivF937),
  (searchEquivF939, .mp 720 721),
  (searchEquivF942, .prop 0 searchEquivF0 searchEquivF750 searchEquivF0),
  (searchEquivF944, .prop 0 searchEquivF941 searchEquivF748 searchEquivF941),
  (searchEquivF946, .prop 0 searchEquivF944 searchEquivF0 searchEquivF944),
  (searchEquivF945, .mp 724 725),
  (searchEquivF949, .prop 1 searchEquivF0 searchEquivF941 searchEquivF943),
  (searchEquivF948, .mp 726 727),
  (searchEquivF947, .mp 723 728),
  (searchEquivF952, .prop 1 searchEquivF750 searchEquivF0 searchEquivF749),
  (searchEquivF954, .prop 0 searchEquivF952 searchEquivF748 searchEquivF952),
  (searchEquivF953, .mp 730 731),
  (searchEquivF957, .prop 1 searchEquivF748 searchEquivF931 searchEquivF951),
  (searchEquivF956, .mp 732 733),
  (searchEquivF960, .prop 1 searchEquivF748 searchEquivF941 searchEquivF950),
  (searchEquivF962, .prop 0 searchEquivF960 searchEquivF937 searchEquivF960),
  (searchEquivF961, .mp 735 736),
  (searchEquivF965, .prop 1 searchEquivF937 searchEquivF955 searchEquivF959),
  (searchEquivF964, .mp 737 738),
  (searchEquivF963, .mp 734 739),
  (searchEquivF967, .prop 0 searchEquivF963 searchEquivF0 searchEquivF963),
  (searchEquivF966, .mp 740 741),
  (searchEquivF970, .prop 1 searchEquivF0 searchEquivF937 searchEquivF959),
  (searchEquivF969, .mp 742 743),
  (searchEquivF968, .mp 722 744),
  (searchEquivF973, .prop 1 searchEquivF0 searchEquivF943 searchEquivF958),
  (searchEquivF972, .mp 745 746),
  (searchEquivF971, .mp 729 747),
  (searchEquivF975, .prop 0 searchEquivF748 searchEquivF750 searchEquivF748),
  (searchEquivF977, .prop 0 searchEquivF975 searchEquivF0 searchEquivF975),
  (searchEquivF976, .mp 749 750),
  (searchEquivF979, .prop 0 searchEquivF749 searchEquivF223 searchEquivF748),
  (searchEquivF981, .prop 2 searchEquivF748 searchEquivF222 searchEquivF748),
  (searchEquivF983, .prop 0 searchEquivF981 searchEquivF749 searchEquivF748),
  (searchEquivF982, .mp 753 754),
  (searchEquivF986, .prop 1 searchEquivF749 searchEquivF978 searchEquivF980),
  (searchEquivF985, .mp 755 756),
  (searchEquivF984, .mp 752 757),
  (searchEquivF988, .prop 0 searchEquivF984 searchEquivF750 searchEquivF984),
  (searchEquivF987, .mp 758 759),
  (searchEquivF990, .prop 0 searchEquivF987 searchEquivF748 searchEquivF987),
  (searchEquivF989, .mp 760 761),
  (searchEquivF992, .prop 0 searchEquivF989 searchEquivF0 searchEquivF989),
  (searchEquivF991, .mp 762 763),
  (searchEquivF995, .prop 1 searchEquivF750 searchEquivF749 searchEquivF980),
  (searchEquivF997, .prop 0 searchEquivF995 searchEquivF748 searchEquivF995),
  (searchEquivF996, .mp 765 766),
  (searchEquivF1000, .prop 1 searchEquivF748 searchEquivF987 searchEquivF994),
  (searchEquivF999, .mp 767 768),
  (searchEquivF1003, .prop 1 searchEquivF748 searchEquivF950 searchEquivF993),
  (searchEquivF1005, .prop 0 searchEquivF1003 searchEquivF989 searchEquivF1003),
  (searchEquivF1004, .mp 770 771),
  (searchEquivF1008, .prop 1 searchEquivF989 searchEquivF998 searchEquivF1002),
  (searchEquivF1007, .mp 772 773),
  (searchEquivF1006, .mp 769 774),
  (searchEquivF1010, .prop 0 searchEquivF1006 searchEquivF0 searchEquivF1006),
  (searchEquivF1009, .mp 775 776),
  (searchEquivF1013, .prop 1 searchEquivF0 searchEquivF989 searchEquivF1002),
  (searchEquivF1012, .mp 777 778),
  (searchEquivF1011, .mp 764 779),
  (searchEquivF1016, .prop 1 searchEquivF0 searchEquivF958 searchEquivF1001),
  (searchEquivF1015, .mp 780 781),
  (searchEquivF1014, .mp 748 782),
  (searchEquivF1019, .prop 1 searchEquivF750 searchEquivF748 searchEquivF222),
  (searchEquivF1021, .prop 0 searchEquivF1019 searchEquivF748 searchEquivF1019),
  (searchEquivF1020, .mp 784 785),
  (searchEquivF1024, .prop 1 searchEquivF748 searchEquivF993 searchEquivF1018),
  (searchEquivF1023, .mp 786 787),
  (searchEquivF1027, .prop 1 searchEquivF748 searchEquivF974 searchEquivF1017),
  (searchEquivF1029, .prop 0 searchEquivF1027 searchEquivF1001 searchEquivF1027),
  (searchEquivF1028, .mp 789 790),
  (searchEquivF1032, .prop 1 searchEquivF1001 searchEquivF1022 searchEquivF1026),
  (searchEquivF1031, .mp 791 792),
  (searchEquivF1030, .mp 788 793),
  (searchEquivF1034, .prop 0 searchEquivF1030 searchEquivF0 searchEquivF1030),
  (searchEquivF1033, .mp 794 795),
  (searchEquivF1037, .prop 1 searchEquivF0 searchEquivF1001 searchEquivF1026),
  (searchEquivF1036, .mp 796 797),
  (searchEquivF1035, .mp 783 798)]

set_option maxRecDepth 100000 in
def searchEquivC8 : List (Formula × Just) := [
  (searchEquivF1040, .prop 1 searchEquivF0 searchEquivF975 searchEquivF1025),
  (searchEquivF1039, .mp 799 800),
  (searchEquivF1038, .mp 751 801),
  (searchEquivF1043, .prop 0 searchEquivF1017 searchEquivF1041 searchEquivF1017),
  (searchEquivF1045, .prop 0 searchEquivF1041 searchEquivF750 searchEquivF750),
  (searchEquivF1049, .prop 0 searchEquivF1041 searchEquivF1047 searchEquivF750),
  (searchEquivF1051, .prop 2 searchEquivF751 searchEquivF1046 searchEquivF750),
  (searchEquivF1053, .prop 0 searchEquivF1051 searchEquivF1041 searchEquivF750),
  (searchEquivF1052, .mp 806 807),
  (searchEquivF1056, .prop 1 searchEquivF1041 searchEquivF1048 searchEquivF1050),
  (searchEquivF1055, .mp 808 809),
  (searchEquivF1054, .mp 805 810),
  (searchEquivF1058, .prop 2 searchEquivF1044 searchEquivF750 searchEquivF750),
  (searchEquivF1060, .prop 0 searchEquivF1058 searchEquivF1041 searchEquivF750),
  (searchEquivF1059, .mp 812 813),
  (searchEquivF1063, .prop 1 searchEquivF1041 searchEquivF1050 searchEquivF1057),
  (searchEquivF1062, .mp 814 815),
  (searchEquivF1061, .mp 811 816),
  (searchEquivF1066, .prop 1 searchEquivF1041 searchEquivF1044 searchEquivF750),
  (searchEquivF1065, .mp 817 818),
  (searchEquivF1064, .mp 804 819),
  (searchEquivF1068, .prop 0 searchEquivF1064 searchEquivF1017 searchEquivF1064),
  (searchEquivF1067, .mp 820 821),
  (searchEquivF1071, .prop 1 searchEquivF1041 searchEquivF750 searchEquivF222),
  (searchEquivF1073, .prop 0 searchEquivF1071 searchEquivF1017 searchEquivF1071),
  (searchEquivF1072, .mp 823 824),
  (searchEquivF1076, .prop 1 searchEquivF1017 searchEquivF1042 searchEquivF1070),
  (searchEquivF1075, .mp 825 826),
  (searchEquivF1074, .mp 803 827),
  (searchEquivF1079, .prop 1 searchEquivF1017 searchEquivF1064 searchEquivF1069),
  (searchEquivF1078, .mp 828 829),
  (searchEquivF1077, .mp 822 830),
  (searchEquivF1081, .prop 0 searchEquivF221 searchEquivF1069 searchEquivF751),
  (searchEquivF1080, .mp 245 832),
  (searchEquivF1083, .prop 2 searchEquivF221 searchEquivF751 searchEquivF751),
  (searchEquivF1086, .prop 1 searchEquivF1069 searchEquivF221 searchEquivF751),
  (searchEquivF1085, .mp 834 835),
  (searchEquivF1084, .mp 833 836),
  (searchEquivF1088, .prop 0 searchEquivF1084 searchEquivF1017 searchEquivF1084),
  (searchEquivF1087, .mp 837 838),
  (searchEquivF1091, .prop 1 searchEquivF1017 searchEquivF1069 searchEquivF751),
  (searchEquivF1090, .mp 839 840),
  (searchEquivF1089, .mp 831 841),
  (searchEquivF1093, .prop 0 searchEquivF1089 searchEquivF748 searchEquivF1089),
  (searchEquivF1092, .mp 842 843),
  (searchEquivF1095, .prop 0 searchEquivF1092 searchEquivF0 searchEquivF1092),
  (searchEquivF1094, .mp 844 845),
  (searchEquivF1098, .prop 1 searchEquivF748 searchEquivF1017 searchEquivF751),
  (searchEquivF1100, .prop 0 searchEquivF1098 searchEquivF0 searchEquivF1098),
  (searchEquivF1099, .mp 847 848),
  (searchEquivF1103, .prop 1 searchEquivF0 searchEquivF1092 searchEquivF1097),
  (searchEquivF1102, .mp 849 850),
  (searchEquivF1101, .mp 846 851),
  (searchEquivF1106, .prop 1 searchEquivF0 searchEquivF1025 searchEquivF1096),
  (searchEquivF1105, .mp 852 853),
  (searchEquivF1104, .mp 802 854),
  (searchEquivF1108, .prop 0 searchEquivF1104 searchEquivF472 searchEquivF1104),
  (searchEquivF1107, .mp 855 856),
  (searchEquivF1110, .prop 0 searchEquivF1107 searchEquivF9 searchEquivF1107),
  (searchEquivF1109, .mp 857 858),
  (searchEquivF1112, .prop 0 searchEquivF1109 searchEquivF13 searchEquivF1109),
  (searchEquivF1111, .mp 859 860),
  (searchEquivF1115, .prop 1 searchEquivF472 searchEquivF0 searchEquivF1096),
  (searchEquivF1117, .prop 0 searchEquivF1115 searchEquivF9 searchEquivF1115),
  (searchEquivF1116, .mp 862 863),
  (searchEquivF1120, .prop 1 searchEquivF9 searchEquivF1107 searchEquivF1114),
  (searchEquivF1119, .mp 864 865),
  (searchEquivF1123, .prop 1 searchEquivF9 searchEquivF869 searchEquivF1113),
  (searchEquivF1125, .prop 0 searchEquivF1123 searchEquivF1109 searchEquivF1123),
  (searchEquivF1124, .mp 867 868),
  (searchEquivF1128, .prop 1 searchEquivF1109 searchEquivF1118 searchEquivF1122),
  (searchEquivF1127, .mp 869 870),
  (searchEquivF1126, .mp 866 871),
  (searchEquivF1130, .prop 0 searchEquivF1126 searchEquivF13 searchEquivF1126),
  (searchEquivF1129, .mp 872 873),
  (searchEquivF1133, .prop 1 searchEquivF13 searchEquivF1109 searchEquivF1122),
  (searchEquivF1132, .mp 874 875),
  (searchEquivF1131, .mp 861 876),
  (searchEquivF1136, .prop 1 searchEquivF13 searchEquivF884 searchEquivF1121),
  (searchEquivF1135, .mp 877 878),
  (searchEquivF1134, .mp 687 879),
  (searchEquivF1139, .prop 1 searchEquivF472 searchEquivF748 searchEquivF751),
  (searchEquivF1141, .prop 0 searchEquivF1139 searchEquivF9 searchEquivF1139),
  (searchEquivF1140, .mp 881 882),
  (searchEquivF1144, .prop 1 searchEquivF9 searchEquivF1113 searchEquivF1138),
  (searchEquivF1143, .mp 883 884),
  (searchEquivF1147, .prop 1 searchEquivF9 searchEquivF907 searchEquivF1137),
  (searchEquivF1149, .prop 0 searchEquivF1147 searchEquivF1121 searchEquivF1147),
  (searchEquivF1148, .mp 886 887),
  (searchEquivF1152, .prop 1 searchEquivF1121 searchEquivF1142 searchEquivF1146),
  (searchEquivF1151, .mp 888 889),
  (searchEquivF1150, .mp 885 890),
  (searchEquivF1154, .prop 0 searchEquivF1150 searchEquivF13 searchEquivF1150),
  (searchEquivF1153, .mp 891 892),
  (searchEquivF1157, .prop 1 searchEquivF13 searchEquivF1121 searchEquivF1146),
  (searchEquivF1156, .mp 893 894),
  (searchEquivF1155, .mp 880 895),
  (searchEquivF1160, .prop 1 searchEquivF13 searchEquivF915 searchEquivF1145),
  (searchEquivF1159, .mp 896 897),
  (searchEquivF1158, .mp 713 898)]

set_option maxRecDepth 100000 in
def searchEquivC9 : List (Formula × Just) := [
  (searchEquivF1163, .prop 1 searchEquivF472 searchEquivF751 searchEquivF752),
  (searchEquivF1165, .prop 0 searchEquivF1163 searchEquivF9 searchEquivF1163),
  (searchEquivF1164, .mp 900 901),
  (searchEquivF1168, .prop 1 searchEquivF9 searchEquivF761 searchEquivF1162),
  (searchEquivF1167, .mp 902 903),
  (searchEquivF1171, .prop 1 searchEquivF9 searchEquivF1137 searchEquivF1161),
  (searchEquivF1173, .prop 0 searchEquivF1171 searchEquivF769 searchEquivF1171),
  (searchEquivF1172, .mp 905 906),
  (searchEquivF1176, .prop 1 searchEquivF769 searchEquivF1166 searchEquivF1170),
  (searchEquivF1175, .mp 907 908),
  (searchEquivF1174, .mp 904 909),
  (searchEquivF1178, .prop 0 searchEquivF1174 searchEquivF13 searchEquivF1174),
  (searchEquivF1177, .mp 910 911),
  (searchEquivF1181, .prop 1 searchEquivF13 searchEquivF769 searchEquivF1170),
  (searchEquivF1180, .mp 912 913),
  (searchEquivF1179, .mp 596 914),
  (searchEquivF1184, .prop 1 searchEquivF13 searchEquivF1145 searchEquivF1169),
  (searchEquivF1183, .mp 915 916),
  (searchEquivF1182, .mp 899 917),
  (searchEquivF1186, .prop 0 searchEquivF470 searchEquivF223 searchEquivF5),
  (searchEquivF1188, .prop 2 searchEquivF5 searchEquivF222 searchEquivF5),
  (searchEquivF1190, .prop 0 searchEquivF1188 searchEquivF470 searchEquivF5),
  (searchEquivF1189, .mp 920 921),
  (searchEquivF1193, .prop 1 searchEquivF470 searchEquivF1185 searchEquivF1187),
  (searchEquivF1192, .mp 922 923),
  (searchEquivF1191, .mp 919 924),
  (searchEquivF1195, .prop 0 searchEquivF821 searchEquivF821 searchEquivF821),
  (searchEquivF1197, .prop 0 searchEquivF821 searchEquivF1194 searchEquivF821),
  (searchEquivF1199, .prop 1 searchEquivF821 searchEquivF1194 searchEquivF821),
  (searchEquivF1198, .mp 927 928),
  (searchEquivF1194, .mp 926 929),
  (searchEquivF1201, .prop 0 searchEquivF1194 searchEquivF5 searchEquivF1194),
  (searchEquivF1200, .mp 930 931),
  (searchEquivF1203, .prop 0 searchEquivF1200 searchEquivF752 searchEquivF1200),
  (searchEquivF1202, .mp 932 933),
  (searchEquivF1205, .prop 0 searchEquivF752 searchEquivF821 searchEquivF752),
  (searchEquivF1207, .prop 0 searchEquivF1204 searchEquivF5 searchEquivF1204),
  (searchEquivF1209, .prop 0 searchEquivF1207 searchEquivF752 searchEquivF1207),
  (searchEquivF1208, .mp 936 937),
  (searchEquivF1212, .prop 1 searchEquivF752 searchEquivF1204 searchEquivF1206),
  (searchEquivF1211, .mp 938 939),
  (searchEquivF1210, .mp 935 940),
  (searchEquivF1215, .prop 1 searchEquivF821 searchEquivF752 searchEquivF470),
  (searchEquivF1217, .prop 0 searchEquivF1215 searchEquivF5 searchEquivF1215),
  (searchEquivF1216, .mp 942 943),
  (searchEquivF1220, .prop 1 searchEquivF5 searchEquivF1194 searchEquivF1214),
  (searchEquivF1219, .mp 944 945),
  (searchEquivF1223, .prop 1 searchEquivF5 searchEquivF1204 searchEquivF1213),
  (searchEquivF1225, .prop 0 searchEquivF1223 searchEquivF1200 searchEquivF1223),
  (searchEquivF1224, .mp 947 948),
  (searchEquivF1228, .prop 1 searchEquivF1200 searchEquivF1218 searchEquivF1222),
  (searchEquivF1227, .mp 949 950),
  (searchEquivF1226, .mp 946 951),
  (searchEquivF1230, .prop 0 searchEquivF1226 searchEquivF752 searchEquivF1226),
  (searchEquivF1229, .mp 952 953),
  (searchEquivF1233, .prop 1 searchEquivF752 searchEquivF1200 searchEquivF1222),
  (searchEquivF1232, .mp 954 955),
  (searchEquivF1231, .mp 934 956),
  (searchEquivF1236, .prop 1 searchEquivF752 searchEquivF1206 searchEquivF1221),
  (searchEquivF1235, .mp 957 958),
  (searchEquivF1234, .mp 941 959),
  (searchEquivF1238, .prop 0 searchEquivF5 searchEquivF821 searchEquivF5),
  (searchEquivF1240, .prop 0 searchEquivF1238 searchEquivF752 searchEquivF1238),
  (searchEquivF1239, .mp 961 962),
  (searchEquivF1242, .prop 0 searchEquivF1191 searchEquivF821 searchEquivF1191),
  (searchEquivF1241, .mp 925 964),
  (searchEquivF1244, .prop 0 searchEquivF1241 searchEquivF5 searchEquivF1241),
  (searchEquivF1243, .mp 965 966),
  (searchEquivF1246, .prop 0 searchEquivF1243 searchEquivF752 searchEquivF1243),
  (searchEquivF1245, .mp 967 968),
  (searchEquivF1249, .prop 1 searchEquivF821 searchEquivF470 searchEquivF1187),
  (searchEquivF1251, .prop 0 searchEquivF1249 searchEquivF5 searchEquivF1249),
  (searchEquivF1250, .mp 970 971),
  (searchEquivF1254, .prop 1 searchEquivF5 searchEquivF1241 searchEquivF1248),
  (searchEquivF1253, .mp 972 973),
  (searchEquivF1257, .prop 1 searchEquivF5 searchEquivF1213 searchEquivF1247),
  (searchEquivF1259, .prop 0 searchEquivF1257 searchEquivF1243 searchEquivF1257),
  (searchEquivF1258, .mp 975 976),
  (searchEquivF1262, .prop 1 searchEquivF1243 searchEquivF1252 searchEquivF1256),
  (searchEquivF1261, .mp 977 978),
  (searchEquivF1260, .mp 974 979),
  (searchEquivF1264, .prop 0 searchEquivF1260 searchEquivF752 searchEquivF1260),
  (searchEquivF1263, .mp 980 981),
  (searchEquivF1267, .prop 1 searchEquivF752 searchEquivF1243 searchEquivF1256),
  (searchEquivF1266, .mp 982 983),
  (searchEquivF1265, .mp 969 984),
  (searchEquivF1270, .prop 1 searchEquivF752 searchEquivF1221 searchEquivF1255),
  (searchEquivF1269, .mp 985 986),
  (searchEquivF1268, .mp 960 987),
  (searchEquivF1273, .prop 1 searchEquivF821 searchEquivF5 searchEquivF222),
  (searchEquivF1275, .prop 0 searchEquivF1273 searchEquivF5 searchEquivF1273),
  (searchEquivF1274, .mp 989 990),
  (searchEquivF1278, .prop 1 searchEquivF5 searchEquivF1247 searchEquivF1272),
  (searchEquivF1277, .mp 991 992),
  (searchEquivF1281, .prop 1 searchEquivF5 searchEquivF1237 searchEquivF1271),
  (searchEquivF1283, .prop 0 searchEquivF1281 searchEquivF1255 searchEquivF1281),
  (searchEquivF1282, .mp 994 995),
  (searchEquivF1286, .prop 1 searchEquivF1255 searchEquivF1276 searchEquivF1280),
  (searchEquivF1285, .mp 996 997),
  (searchEquivF1284, .mp 993 998)]

set_option maxRecDepth 100000 in
def searchEquivC10 : List (Formula × Just) := [
  (searchEquivF1288, .prop 0 searchEquivF1284 searchEquivF752 searchEquivF1284),
  (searchEquivF1287, .mp 999 1000),
  (searchEquivF1291, .prop 1 searchEquivF752 searchEquivF1255 searchEquivF1280),
  (searchEquivF1290, .mp 1001 1002),
  (searchEquivF1289, .mp 988 1003),
  (searchEquivF1294, .prop 1 searchEquivF752 searchEquivF1238 searchEquivF1279),
  (searchEquivF1293, .mp 1004 1005),
  (searchEquivF1292, .mp 963 1006),
  (searchEquivF1297, .prop 0 searchEquivF1271 searchEquivF1295 searchEquivF1271),
  (searchEquivF1299, .prop 0 searchEquivF1295 searchEquivF821 searchEquivF821),
  (searchEquivF1303, .prop 0 searchEquivF1295 searchEquivF1301 searchEquivF821),
  (searchEquivF1305, .prop 2 searchEquivF822 searchEquivF1300 searchEquivF821),
  (searchEquivF1307, .prop 0 searchEquivF1305 searchEquivF1295 searchEquivF821),
  (searchEquivF1306, .mp 1011 1012),
  (searchEquivF1310, .prop 1 searchEquivF1295 searchEquivF1302 searchEquivF1304),
  (searchEquivF1309, .mp 1013 1014),
  (searchEquivF1308, .mp 1010 1015),
  (searchEquivF1312, .prop 2 searchEquivF1298 searchEquivF821 searchEquivF821),
  (searchEquivF1314, .prop 0 searchEquivF1312 searchEquivF1295 searchEquivF821),
  (searchEquivF1313, .mp 1017 1018),
  (searchEquivF1317, .prop 1 searchEquivF1295 searchEquivF1304 searchEquivF1311),
  (searchEquivF1316, .mp 1019 1020),
  (searchEquivF1315, .mp 1016 1021),
  (searchEquivF1320, .prop 1 searchEquivF1295 searchEquivF1298 searchEquivF821),
  (searchEquivF1319, .mp 1022 1023),
  (searchEquivF1318, .mp 1009 1024),
  (searchEquivF1322, .prop 0 searchEquivF1318 searchEquivF1271 searchEquivF1318),
  (searchEquivF1321, .mp 1025 1026),
  (searchEquivF1325, .prop 1 searchEquivF1295 searchEquivF821 searchEquivF222),
  (searchEquivF1327, .prop 0 searchEquivF1325 searchEquivF1271 searchEquivF1325),
  (searchEquivF1326, .mp 1028 1029),
  (searchEquivF1330, .prop 1 searchEquivF1271 searchEquivF1296 searchEquivF1324),
  (searchEquivF1329, .mp 1030 1031),
  (searchEquivF1328, .mp 1008 1032),
  (searchEquivF1333, .prop 1 searchEquivF1271 searchEquivF1318 searchEquivF1323),
  (searchEquivF1332, .mp 1033 1034),
  (searchEquivF1331, .mp 1027 1035),
  (searchEquivF1335, .prop 0 searchEquivF221 searchEquivF1323 searchEquivF822),
  (searchEquivF1334, .mp 245 1037),
  (searchEquivF1337, .prop 2 searchEquivF221 searchEquivF822 searchEquivF822),
  (searchEquivF1340, .prop 1 searchEquivF1323 searchEquivF221 searchEquivF822),
  (searchEquivF1339, .mp 1039 1040),
  (searchEquivF1338, .mp 1038 1041),
  (searchEquivF1342, .prop 0 searchEquivF1338 searchEquivF1271 searchEquivF1338),
  (searchEquivF1341, .mp 1042 1043),
  (searchEquivF1345, .prop 1 searchEquivF1271 searchEquivF1323 searchEquivF822),
  (searchEquivF1344, .mp 1044 1045),
  (searchEquivF1343, .mp 1036 1046),
  (searchEquivF1347, .prop 0 searchEquivF1343 searchEquivF5 searchEquivF1343),
  (searchEquivF1346, .mp 1047 1048),
  (searchEquivF1349, .prop 0 searchEquivF1346 searchEquivF752 searchEquivF1346),
  (searchEquivF1348, .mp 1049 1050),
  (searchEquivF1352, .prop 1 searchEquivF5 searchEquivF1271 searchEquivF822),
  (searchEquivF1354, .prop 0 searchEquivF1352 searchEquivF752 searchEquivF1352),
  (searchEquivF1353, .mp 1052 1053),
  (searchEquivF1357, .prop 1 searchEquivF752 searchEquivF1346 searchEquivF1351),
  (searchEquivF1356, .mp 1054 1055),
  (searchEquivF1355, .mp 1051 1056),
  (searchEquivF1360, .prop 1 searchEquivF752 searchEquivF1279 searchEquivF1350),
  (searchEquivF1359, .mp 1057 1058),
  (searchEquivF1358, .mp 1007 1059),
  (searchEquivF1362, .prop 0 searchEquivF1358 searchEquivF472 searchEquivF1358),
  (searchEquivF1361, .mp 1060 1061),
  (searchEquivF1364, .prop 0 searchEquivF1361 searchEquivF9 searchEquivF1361),
  (searchEquivF1363, .mp 1062 1063),
  (searchEquivF1366, .prop 0 searchEquivF1363 searchEquivF13 searchEquivF1363),
  (searchEquivF1365, .mp 1064 1065),
  (searchEquivF1369, .prop 1 searchEquivF472 searchEquivF752 searchEquivF1350),
  (searchEquivF1371, .prop 0 searchEquivF1369 searchEquivF9 searchEquivF1369),
  (searchEquivF1370, .mp 1067 1068),
  (searchEquivF1374, .prop 1 searchEquivF9 searchEquivF1361 searchEquivF1368),
  (searchEquivF1373, .mp 1069 1070),
  (searchEquivF1377, .prop 1 searchEquivF9 searchEquivF1161 searchEquivF1367),
  (searchEquivF1379, .prop 0 searchEquivF1377 searchEquivF1363 searchEquivF1377),
  (searchEquivF1378, .mp 1072 1073),
  (searchEquivF1382, .prop 1 searchEquivF1363 searchEquivF1372 searchEquivF1376),
  (searchEquivF1381, .mp 1074 1075),
  (searchEquivF1380, .mp 1071 1076),
  (searchEquivF1384, .prop 0 searchEquivF1380 searchEquivF13 searchEquivF1380),
  (searchEquivF1383, .mp 1077 1078),
  (searchEquivF1387, .prop 1 searchEquivF13 searchEquivF1363 searchEquivF1376),
  (searchEquivF1386, .mp 1079 1080),
  (searchEquivF1385, .mp 1066 1081),
  (searchEquivF1390, .prop 1 searchEquivF13 searchEquivF1169 searchEquivF1375),
  (searchEquivF1389, .mp 1082 1083),
  (searchEquivF1388, .mp 918 1084),
  (searchEquivF1393, .prop 1 searchEquivF472 searchEquivF5 searchEquivF822),
  (searchEquivF1395, .prop 0 searchEquivF1393 searchEquivF9 searchEquivF1393),
  (searchEquivF1394, .mp 1086 1087),
  (searchEquivF1398, .prop 1 searchEquivF9 searchEquivF1367 searchEquivF1392),
  (searchEquivF1397, .mp 1088 1089),
  (searchEquivF1401, .prop 1 searchEquivF9 searchEquivF724 searchEquivF1391),
  (searchEquivF1403, .prop 0 searchEquivF1401 searchEquivF1375 searchEquivF1401),
  (searchEquivF1402, .mp 1091 1092),
  (searchEquivF1406, .prop 1 searchEquivF1375 searchEquivF1396 searchEquivF1400),
  (searchEquivF1405, .mp 1093 1094),
  (searchEquivF1404, .mp 1090 1095),
  (searchEquivF1408, .prop 0 searchEquivF1404 searchEquivF13 searchEquivF1404),
  (searchEquivF1407, .mp 1096 1097),
  (searchEquivF1411, .prop 1 searchEquivF13 searchEquivF1375 searchEquivF1400)]

set_option maxRecDepth 100000 in
def searchEquivC11 : List (Formula × Just) := [
  (searchEquivF1410, .mp 1098 1099),
  (searchEquivF1409, .mp 1085 1100),
  (searchEquivF1414, .prop 1 searchEquivF13 searchEquivF732 searchEquivF1399),
  (searchEquivF1413, .mp 1101 1102),
  (searchEquivF1412, .mp 570 1103),
  (searchEquivF1417, .prop 1 searchEquivF472 searchEquivF822 searchEquivF1),
  (searchEquivF1419, .prop 0 searchEquivF1417 searchEquivF9 searchEquivF1417),
  (searchEquivF1418, .mp 1105 1106),
  (searchEquivF1422, .prop 1 searchEquivF9 searchEquivF831 searchEquivF1416),
  (searchEquivF1421, .mp 1107 1108),
  (searchEquivF1425, .prop 1 searchEquivF9 searchEquivF1391 searchEquivF1415),
  (searchEquivF1427, .prop 0 searchEquivF1425 searchEquivF839 searchEquivF1425),
  (searchEquivF1426, .mp 1110 1111),
  (searchEquivF1430, .prop 1 searchEquivF839 searchEquivF1420 searchEquivF1424),
  (searchEquivF1429, .mp 1112 1113),
  (searchEquivF1428, .mp 1109 1114),
  (searchEquivF1432, .prop 0 searchEquivF1428 searchEquivF13 searchEquivF1428),
  (searchEquivF1431, .mp 1115 1116),
  (searchEquivF1435, .prop 1 searchEquivF13 searchEquivF839 searchEquivF1424),
  (searchEquivF1434, .mp 1117 1118),
  (searchEquivF1433, .mp 648 1119),
  (searchEquivF1438, .prop 1 searchEquivF13 searchEquivF1399 searchEquivF1423),
  (searchEquivF1437, .mp 1120 1121),
  (searchEquivF1436, .mp 1104 1122),
  (searchEquivF1439, .gen 1123),
  (searchEquivF1442, .allD searchEquivF13 searchEquivF1423),
  (searchEquivF1445, .allD searchEquivF9 searchEquivF1415),
  (searchEquivF1447, .prop 0 searchEquivF1445 searchEquivF13 searchEquivF1445),
  (searchEquivF1446, .mp 1126 1127),
  (searchEquivF1450, .prop 1 searchEquivF13 searchEquivF1440 searchEquivF1444),
  (searchEquivF1449, .mp 1128 1129),
  (searchEquivF1452, .prop 0 searchEquivF1449 searchEquivF1439 searchEquivF1449),
  (searchEquivF1451, .mp 1130 1131),
  (searchEquivF1455, .prop 1 searchEquivF1439 searchEquivF1441 searchEquivF1448),
  (searchEquivF1454, .mp 1132 1133),
  (searchEquivF1453, .mp 1125 1134),
  (searchEquivF1448, .mp 1124 1135),
  (searchEquivF1456, .gen 1136),
  (searchEquivF1459, .allD searchEquivF13 searchEquivF1444),
  (searchEquivF1462, .allD searchEquivF9 searchEquivF1443),
  (searchEquivF1464, .prop 0 searchEquivF1462 searchEquivF13 searchEquivF1462),
  (searchEquivF1463, .mp 1139 1140),
  (searchEquivF1467, .prop 1 searchEquivF13 searchEquivF1457 searchEquivF1461),
  (searchEquivF1466, .mp 1141 1142),
  (searchEquivF1469, .prop 0 searchEquivF1466 searchEquivF1456 searchEquivF1466),
  (searchEquivF1468, .mp 1143 1144),
  (searchEquivF1472, .prop 1 searchEquivF1456 searchEquivF1458 searchEquivF1465),
  (searchEquivF1471, .mp 1145 1146),
  (searchEquivF1470, .mp 1138 1147),
  (searchEquivF1465, .mp 1137 1148),
  (searchEquivF1473, .gen 1149),
  (searchEquivF1476, .allD searchEquivF13 searchEquivF1461),
  (searchEquivF1479, .allD searchEquivF9 searchEquivF1460),
  (searchEquivF1481, .prop 0 searchEquivF1479 searchEquivF13 searchEquivF1479),
  (searchEquivF1480, .mp 1152 1153),
  (searchEquivF1484, .prop 1 searchEquivF13 searchEquivF1474 searchEquivF1478),
  (searchEquivF1483, .mp 1154 1155),
  (searchEquivF1486, .prop 0 searchEquivF1483 searchEquivF1473 searchEquivF1483),
  (searchEquivF1485, .mp 1156 1157),
  (searchEquivF1489, .prop 1 searchEquivF1473 searchEquivF1475 searchEquivF1482),
  (searchEquivF1488, .mp 1158 1159),
  (searchEquivF1487, .mp 1151 1160),
  (searchEquivF1482, .mp 1150 1161),
  (searchEquivF1493, .prop 0 searchEquivF1491 searchEquivF1491 searchEquivF1491),
  (searchEquivF1495, .prop 0 searchEquivF1491 searchEquivF1492 searchEquivF1491),
  (searchEquivF1497, .prop 1 searchEquivF1491 searchEquivF1492 searchEquivF1491),
  (searchEquivF1496, .mp 1164 1165),
  (searchEquivF1492, .mp 1163 1166),
  (searchEquivF1499, .prop 0 searchEquivF1492 searchEquivF1477 searchEquivF1492),
  (searchEquivF1498, .mp 1167 1168),
  (searchEquivF1501, .prop 0 searchEquivF1498 searchEquivF457 searchEquivF1498),
  (searchEquivF1500, .mp 1169 1170),
  (searchEquivF1503, .prop 0 searchEquivF457 searchEquivF1491 searchEquivF457),
  (searchEquivF1505, .prop 0 searchEquivF1502 searchEquivF1477 searchEquivF1502),
  (searchEquivF1507, .prop 0 searchEquivF1505 searchEquivF457 searchEquivF1505),
  (searchEquivF1506, .mp 1173 1174),
  (searchEquivF1510, .prop 1 searchEquivF457 searchEquivF1502 searchEquivF1504),
  (searchEquivF1509, .mp 1175 1176),
  (searchEquivF1508, .mp 1172 1177),
  (searchEquivF1513, .prop 1 searchEquivF1491 searchEquivF457 searchEquivF1490),
  (searchEquivF1515, .prop 0 searchEquivF1513 searchEquivF1477 searchEquivF1513),
  (searchEquivF1514, .mp 1179 1180),
  (searchEquivF1518, .prop 1 searchEquivF1477 searchEquivF1492 searchEquivF1512),
  (searchEquivF1517, .mp 1181 1182),
  (searchEquivF1521, .prop 1 searchEquivF1477 searchEquivF1502 searchEquivF1511),
  (searchEquivF1523, .prop 0 searchEquivF1521 searchEquivF1498 searchEquivF1521),
  (searchEquivF1522, .mp 1184 1185),
  (searchEquivF1526, .prop 1 searchEquivF1498 searchEquivF1516 searchEquivF1520),
  (searchEquivF1525, .mp 1186 1187),
  (searchEquivF1524, .mp 1183 1188),
  (searchEquivF1528, .prop 0 searchEquivF1524 searchEquivF457 searchEquivF1524),
  (searchEquivF1527, .mp 1189 1190),
  (searchEquivF1531, .prop 1 searchEquivF457 searchEquivF1498 searchEquivF1520),
  (searchEquivF1530, .mp 1191 1192),
  (searchEquivF1529, .mp 1171 1193),
  (searchEquivF1534, .prop 1 searchEquivF457 searchEquivF1504 searchEquivF1519),
  (searchEquivF1533, .mp 1194 1195),
  (searchEquivF1532, .mp 1178 1196),
  (searchEquivF1536, .prop 0 searchEquivF1477 searchEquivF1491 searchEquivF1477),
  (searchEquivF1538, .prop 0 searchEquivF1536 searchEquivF457 searchEquivF1536)]

set_option maxRecDepth 100000 in
def searchEquivC12 : List (Formula × Just) := [
  (searchEquivF1537, .mp 1198 1199),
  (searchEquivF1540, .prop 0 searchEquivF1490 searchEquivF223 searchEquivF1477),
  (searchEquivF1542, .prop 2 searchEquivF1477 searchEquivF222 searchEquivF1477),
  (searchEquivF1544, .prop 0 searchEquivF1542 searchEquivF1490 searchEquivF1477),
  (searchEquivF1543, .mp 1202 1203),
  (searchEquivF1547, .prop 1 searchEquivF1490 searchEquivF1539 searchEquivF1541),
  (searchEquivF1546, .mp 1204 1205),
  (searchEquivF1545, .mp 1201 1206),
  (searchEquivF1549, .prop 0 searchEquivF1545 searchEquivF1491 searchEquivF1545),
  (searchEquivF1548, .mp 1207 1208),
  (searchEquivF1551, .prop 0 searchEquivF1548 searchEquivF1477 searchEquivF1548),
  (searchEquivF1550, .mp 1209 1210),
  (searchEquivF1553, .prop 0 searchEquivF1550 searchEquivF457 searchEquivF1550),
  (searchEquivF1552, .mp 1211 1212),
  (searchEquivF1556, .prop 1 searchEquivF1491 searchEquivF1490 searchEquivF1541),
  (searchEquivF1558, .prop 0 searchEquivF1556 searchEquivF1477 searchEquivF1556),
  (searchEquivF1557, .mp 1214 1215),
  (searchEquivF1561, .prop 1 searchEquivF1477 searchEquivF1548 searchEquivF1555),
  (searchEquivF1560, .mp 1216 1217),
  (searchEquivF1564, .prop 1 searchEquivF1477 searchEquivF1511 searchEquivF1554),
  (searchEquivF1566, .prop 0 searchEquivF1564 searchEquivF1550 searchEquivF1564),
  (searchEquivF1565, .mp 1219 1220),
  (searchEquivF1569, .prop 1 searchEquivF1550 searchEquivF1559 searchEquivF1563),
  (searchEquivF1568, .mp 1221 1222),
  (searchEquivF1567, .mp 1218 1223),
  (searchEquivF1571, .prop 0 searchEquivF1567 searchEquivF457 searchEquivF1567),
  (searchEquivF1570, .mp 1224 1225),
  (searchEquivF1574, .prop 1 searchEquivF457 searchEquivF1550 searchEquivF1563),
  (searchEquivF1573, .mp 1226 1227),
  (searchEquivF1572, .mp 1213 1228),
  (searchEquivF1577, .prop 1 searchEquivF457 searchEquivF1519 searchEquivF1562),
  (searchEquivF1576, .mp 1229 1230),
  (searchEquivF1575, .mp 1197 1231),
  (searchEquivF1580, .prop 1 searchEquivF1491 searchEquivF1477 searchEquivF222),
  (searchEquivF1582, .prop 0 searchEquivF1580 searchEquivF1477 searchEquivF1580),
  (searchEquivF1581, .mp 1233 1234),
  (searchEquivF1585, .prop 1 searchEquivF1477 searchEquivF1554 searchEquivF1579),
  (searchEquivF1584, .mp 1235 1236),
  (searchEquivF1588, .prop 1 searchEquivF1477 searchEquivF1535 searchEquivF1578),
  (searchEquivF1590, .prop 0 searchEquivF1588 searchEquivF1562 searchEquivF1588),
  (searchEquivF1589, .mp 1238 1239),
  (searchEquivF1593, .prop 1 searchEquivF1562 searchEquivF1583 searchEquivF1587),
  (searchEquivF1592, .mp 1240 1241),
  (searchEquivF1591, .mp 1237 1242),
  (searchEquivF1595, .prop 0 searchEquivF1591 searchEquivF457 searchEquivF1591),
  (searchEquivF1594, .mp 1243 1244),
  (searchEquivF1598, .prop 1 searchEquivF457 searchEquivF1562 searchEquivF1587),
  (searchEquivF1597, .mp 1245 1246),
  (searchEquivF1596, .mp 1232 1247),
  (searchEquivF1601, .prop 1 searchEquivF457 searchEquivF1536 searchEquivF1586),
  (searchEquivF1600, .mp 1248 1249),
  (searchEquivF1599, .mp 1200 1250),
  (searchEquivF1605, .prop 0 searchEquivF1578 searchEquivF1603 searchEquivF1578),
  (searchEquivF1607, .prop 0 searchEquivF1603 searchEquivF1491 searchEquivF1491),
  (searchEquivF1611, .prop 0 searchEquivF1603 searchEquivF1609 searchEquivF1491),
  (searchEquivF1613, .prop 2 searchEquivF1602 searchEquivF1608 searchEquivF1491),
  (searchEquivF1615, .prop 0 searchEquivF1613 searchEquivF1603 searchEquivF1491),
  (searchEquivF1614, .mp 1255 1256),
  (searchEquivF1618, .prop 1 searchEquivF1603 searchEquivF1610 searchEquivF1612),
  (searchEquivF1617, .mp 1257 1258),
  (searchEquivF1616, .mp 1254 1259),
  (searchEquivF1620, .prop 2 searchEquivF1606 searchEquivF1491 searchEquivF1491),
  (searchEquivF1622, .prop 0 searchEquivF1620 searchEquivF1603 searchEquivF1491),
  (searchEquivF1621, .mp 1261 1262),
  (searchEquivF1625, .prop 1 searchEquivF1603 searchEquivF1612 searchEquivF1619),
  (searchEquivF1624, .mp 1263 1264),
  (searchEquivF1623, .mp 1260 1265),
  (searchEquivF1628, .prop 1 searchEquivF1603 searchEquivF1606 searchEquivF1491),
  (searchEquivF1627, .mp 1266 1267),
  (searchEquivF1626, .mp 1253 1268),
  (searchEquivF1630, .prop 0 searchEquivF1626 searchEquivF1578 searchEquivF1626),
  (searchEquivF1629, .mp 1269 1270),
  (searchEquivF1633, .prop 1 searchEquivF1603 searchEquivF1491 searchEquivF222),
  (searchEquivF1635, .prop 0 searchEquivF1633 searchEquivF1578 searchEquivF1633),
  (searchEquivF1634, .mp 1272 1273),
  (searchEquivF1638, .prop 1 searchEquivF1578 searchEquivF1604 searchEquivF1632),
  (searchEquivF1637, .mp 1274 1275),
  (searchEquivF1636, .mp 1252 1276),
  (searchEquivF1641, .prop 1 searchEquivF1578 searchEquivF1626 searchEquivF1631),
  (searchEquivF1640, .mp 1277 1278),
  (searchEquivF1639, .mp 1271 1279),
  (searchEquivF1643, .prop 0 searchEquivF221 searchEquivF1631 searchEquivF1602),
  (searchEquivF1642, .mp 245 1281),
  (searchEquivF1645, .prop 2 searchEquivF221 searchEquivF1602 searchEquivF1602),
  (searchEquivF1648, .prop 1 searchEquivF1631 searchEquivF221 searchEquivF1602),
  (searchEquivF1647, .mp 1283 1284),
  (searchEquivF1646, .mp 1282 1285),
  (searchEquivF1650, .prop 0 searchEquivF1646 searchEquivF1578 searchEquivF1646),
  (searchEquivF1649, .mp 1286 1287),
  (searchEquivF1653, .prop 1 searchEquivF1578 searchEquivF1631 searchEquivF1602),
  (searchEquivF1652, .mp 1288 1289),
  (searchEquivF1651, .mp 1280 1290),
  (searchEquivF1655, .prop 0 searchEquivF1651 searchEquivF1477 searchEquivF1651),
  (searchEquivF1654, .mp 1291 1292),
  (searchEquivF1657, .prop 0 searchEquivF1654 searchEquivF457 searchEquivF1654),
  (searchEquivF1656, .mp 1293 1294),
  (searchEquivF1660, .prop 1 searchEquivF1477 searchEquivF1578 searchEquivF1602),
  (searchEquivF1662, .prop 0 searchEquivF1660 searchEquivF457 searchEquivF1660),
  (searchEquivF1661, .mp 1296 1297),
  (searchEquivF1665, .prop 1 searchEquivF457 searchEquivF1654 searchEquivF1659)]

set_option maxRecDepth 100000 in
def searchEquivC13 : List (Formula × Just) := [
  (searchEquivF1664, .mp 1298 1299),
  (searchEquivF1663, .mp 1295 1300),
  (searchEquivF1668, .prop 1 searchEquivF457 searchEquivF1586 searchEquivF1658),
  (searchEquivF1667, .mp 1301 1302),
  (searchEquivF1666, .mp 1251 1303),
  (searchEquivF1670, .prop 0 searchEquivF1666 searchEquivF9 searchEquivF1666),
  (searchEquivF1669, .mp 1304 1305),
  (searchEquivF1672, .prop 0 searchEquivF1669 searchEquivF13 searchEquivF1669),
  (searchEquivF1671, .mp 1306 1307),
  (searchEquivF1675, .prop 1 searchEquivF9 searchEquivF457 searchEquivF1658),
  (searchEquivF1677, .prop 0 searchEquivF1675 searchEquivF13 searchEquivF1675),
  (searchEquivF1676, .mp 1309 1310),
  (searchEquivF1680, .prop 1 searchEquivF13 searchEquivF1669 searchEquivF1674),
  (searchEquivF1679, .mp 1311 1312),
  (searchEquivF1678, .mp 1308 1313),
  (searchEquivF1683, .prop 1 searchEquivF13 searchEquivF458 searchEquivF1673),
  (searchEquivF1682, .mp 1314 1315),
  (searchEquivF1681, .mp 358 1316),
  (searchEquivF1686, .prop 1 searchEquivF9 searchEquivF1477 searchEquivF1602),
  (searchEquivF1688, .prop 0 searchEquivF1686 searchEquivF13 searchEquivF1686),
  (searchEquivF1687, .mp 1318 1319),
  (searchEquivF1691, .prop 1 searchEquivF13 searchEquivF1673 searchEquivF1685),
  (searchEquivF1690, .mp 1320 1321),
  (searchEquivF1689, .mp 1317 1322),
  (searchEquivF1694, .prop 1 searchEquivF13 searchEquivF1478 searchEquivF1684),
  (searchEquivF1693, .mp 1323 1324),
  (searchEquivF1692, .mp 1162 1325)]

def searchEquivP0 : List Formula := []
def searchEquivP1 : List Formula := searchEquivP0 ++ searchEquivC0.map Prod.fst
def searchEquivP2 : List Formula := searchEquivP1 ++ searchEquivC1.map Prod.fst
def searchEquivP3 : List Formula := searchEquivP2 ++ searchEquivC2.map Prod.fst
def searchEquivP4 : List Formula := searchEquivP3 ++ searchEquivC3.map Prod.fst
def searchEquivP5 : List Formula := searchEquivP4 ++ searchEquivC4.map Prod.fst
def searchEquivP6 : List Formula := searchEquivP5 ++ searchEquivC5.map Prod.fst
def searchEquivP7 : List Formula := searchEquivP6 ++ searchEquivC6.map Prod.fst
def searchEquivP8 : List Formula := searchEquivP7 ++ searchEquivC7.map Prod.fst
def searchEquivP9 : List Formula := searchEquivP8 ++ searchEquivC8.map Prod.fst
def searchEquivP10 : List Formula := searchEquivP9 ++ searchEquivC9.map Prod.fst
def searchEquivP11 : List Formula := searchEquivP10 ++ searchEquivC10.map Prod.fst
def searchEquivP12 : List Formula := searchEquivP11 ++ searchEquivC11.map Prod.fst
def searchEquivP13 : List Formula := searchEquivP12 ++ searchEquivC12.map Prod.fst

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchEquiv_ok0 : checkDeriv searchEquivP0 searchEquivC0 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchEquiv_ok1 : checkDeriv searchEquivP1 searchEquivC1 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchEquiv_ok2 : checkDeriv searchEquivP2 searchEquivC2 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchEquiv_ok3 : checkDeriv searchEquivP3 searchEquivC3 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchEquiv_ok4 : checkDeriv searchEquivP4 searchEquivC4 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchEquiv_ok5 : checkDeriv searchEquivP5 searchEquivC5 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchEquiv_ok6 : checkDeriv searchEquivP6 searchEquivC6 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchEquiv_ok7 : checkDeriv searchEquivP7 searchEquivC7 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchEquiv_ok8 : checkDeriv searchEquivP8 searchEquivC8 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchEquiv_ok9 : checkDeriv searchEquivP9 searchEquivC9 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchEquiv_ok10 : checkDeriv searchEquivP10 searchEquivC10 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchEquiv_ok11 : checkDeriv searchEquivP11 searchEquivC11 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchEquiv_ok12 : checkDeriv searchEquivP12 searchEquivC12 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 27 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchEquiv_ok13 : checkDeriv searchEquivP13 searchEquivC13 = true := by decide +kernel

def searchEquivT13 : List (Formula × Just) := searchEquivC13
def searchEquivT12 : List (Formula × Just) := searchEquivC12 ++ searchEquivT13
def searchEquivT11 : List (Formula × Just) := searchEquivC11 ++ searchEquivT12
def searchEquivT10 : List (Formula × Just) := searchEquivC10 ++ searchEquivT11
def searchEquivT9 : List (Formula × Just) := searchEquivC9 ++ searchEquivT10
def searchEquivT8 : List (Formula × Just) := searchEquivC8 ++ searchEquivT9
def searchEquivT7 : List (Formula × Just) := searchEquivC7 ++ searchEquivT8
def searchEquivT6 : List (Formula × Just) := searchEquivC6 ++ searchEquivT7
def searchEquivT5 : List (Formula × Just) := searchEquivC5 ++ searchEquivT6
def searchEquivT4 : List (Formula × Just) := searchEquivC4 ++ searchEquivT5
def searchEquivT3 : List (Formula × Just) := searchEquivC3 ++ searchEquivT4
def searchEquivT2 : List (Formula × Just) := searchEquivC2 ++ searchEquivT3
def searchEquivT1 : List (Formula × Just) := searchEquivC1 ++ searchEquivT2
def searchEquivT0 : List (Formula × Just) := searchEquivC0 ++ searchEquivT1

theorem searchEquiv_tail13 : checkDeriv searchEquivP13 searchEquivT13 = true := searchEquiv_ok13
theorem searchEquiv_tail12 : checkDeriv searchEquivP12 searchEquivT12 = true := by
  rw [searchEquivT12, checkDeriv_append, searchEquiv_ok12, Bool.true_and]
  exact searchEquiv_tail13
theorem searchEquiv_tail11 : checkDeriv searchEquivP11 searchEquivT11 = true := by
  rw [searchEquivT11, checkDeriv_append, searchEquiv_ok11, Bool.true_and]
  exact searchEquiv_tail12
theorem searchEquiv_tail10 : checkDeriv searchEquivP10 searchEquivT10 = true := by
  rw [searchEquivT10, checkDeriv_append, searchEquiv_ok10, Bool.true_and]
  exact searchEquiv_tail11
theorem searchEquiv_tail9 : checkDeriv searchEquivP9 searchEquivT9 = true := by
  rw [searchEquivT9, checkDeriv_append, searchEquiv_ok9, Bool.true_and]
  exact searchEquiv_tail10
theorem searchEquiv_tail8 : checkDeriv searchEquivP8 searchEquivT8 = true := by
  rw [searchEquivT8, checkDeriv_append, searchEquiv_ok8, Bool.true_and]
  exact searchEquiv_tail9
theorem searchEquiv_tail7 : checkDeriv searchEquivP7 searchEquivT7 = true := by
  rw [searchEquivT7, checkDeriv_append, searchEquiv_ok7, Bool.true_and]
  exact searchEquiv_tail8
theorem searchEquiv_tail6 : checkDeriv searchEquivP6 searchEquivT6 = true := by
  rw [searchEquivT6, checkDeriv_append, searchEquiv_ok6, Bool.true_and]
  exact searchEquiv_tail7
theorem searchEquiv_tail5 : checkDeriv searchEquivP5 searchEquivT5 = true := by
  rw [searchEquivT5, checkDeriv_append, searchEquiv_ok5, Bool.true_and]
  exact searchEquiv_tail6
theorem searchEquiv_tail4 : checkDeriv searchEquivP4 searchEquivT4 = true := by
  rw [searchEquivT4, checkDeriv_append, searchEquiv_ok4, Bool.true_and]
  exact searchEquiv_tail5
theorem searchEquiv_tail3 : checkDeriv searchEquivP3 searchEquivT3 = true := by
  rw [searchEquivT3, checkDeriv_append, searchEquiv_ok3, Bool.true_and]
  exact searchEquiv_tail4
theorem searchEquiv_tail2 : checkDeriv searchEquivP2 searchEquivT2 = true := by
  rw [searchEquivT2, checkDeriv_append, searchEquiv_ok2, Bool.true_and]
  exact searchEquiv_tail3
theorem searchEquiv_tail1 : checkDeriv searchEquivP1 searchEquivT1 = true := by
  rw [searchEquivT1, checkDeriv_append, searchEquiv_ok1, Bool.true_and]
  exact searchEquiv_tail2
theorem searchEquiv_tail0 : checkDeriv searchEquivP0 searchEquivT0 = true := by
  rw [searchEquivT0, checkDeriv_append, searchEquiv_ok0, Bool.true_and]
  exact searchEquiv_tail1

set_option maxRecDepth 100000 in
/-- The formula above, found by the search and checked by the kernel. -/
theorem searchEquiv_checks : Derives searchEquivT0 searchEquivF1692 :=
  ⟨searchEquiv_tail0, by decide +kernel⟩

end Ant.FOL
