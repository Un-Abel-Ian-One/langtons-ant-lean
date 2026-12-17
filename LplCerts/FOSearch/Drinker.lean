/-
A first-order proof found by `tools/fo_search.py`:

    exists x. (P(x) -> forall y. P(y))

The derivation is for the checker of `Lpl/FOL.lean`; the kernel checks it in chunks
(`checkDeriv_append`). By `provable_iff_ant` (`Lpl/FOLAnt.lean`) the ant accepts it.
Generated: do not edit.
-/
import Lpl.FOL

namespace Ant.FOL
-- exists x. (P(x) -> forall y. P(y))
-- found by tools/fo_search.py: 1137 lines, 1390 formulas, checked in 12 chunks

def searchDrinkerF0 : Formula := .atom 1 [0]
def searchDrinkerF1 : Formula := .imp searchDrinkerF0 searchDrinkerF0
def searchDrinkerF2 : Formula := .imp searchDrinkerF1 searchDrinkerF0
def searchDrinkerF3 : Formula := .imp searchDrinkerF0 searchDrinkerF2
def searchDrinkerF4 : Formula := .imp searchDrinkerF0 searchDrinkerF1
def searchDrinkerF5 : Formula := .imp searchDrinkerF4 searchDrinkerF1
def searchDrinkerF6 : Formula := .imp searchDrinkerF3 searchDrinkerF5
def searchDrinkerF7 : Formula := .all searchDrinkerF0
def searchDrinkerF8 : Formula := .imp searchDrinkerF0 searchDrinkerF7
def searchDrinkerF9 : Formula := .neg searchDrinkerF8
def searchDrinkerF10 : Formula := .imp searchDrinkerF9 searchDrinkerF1
def searchDrinkerF11 : Formula := .imp searchDrinkerF1 searchDrinkerF10
def searchDrinkerF12 : Formula := .neg searchDrinkerF0
def searchDrinkerF13 : Formula := .imp searchDrinkerF12 searchDrinkerF10
def searchDrinkerF14 : Formula := .imp searchDrinkerF10 searchDrinkerF13
def searchDrinkerF15 : Formula := .neg searchDrinkerF7
def searchDrinkerF16 : Formula := .imp searchDrinkerF15 searchDrinkerF13
def searchDrinkerF17 : Formula := .imp searchDrinkerF13 searchDrinkerF16
def searchDrinkerF18 : Formula := .atom 1 [1]
def searchDrinkerF19 : Formula := .imp searchDrinkerF18 searchDrinkerF7
def searchDrinkerF20 : Formula := .neg searchDrinkerF19
def searchDrinkerF21 : Formula := .imp searchDrinkerF20 searchDrinkerF16
def searchDrinkerF22 : Formula := .imp searchDrinkerF16 searchDrinkerF21
def searchDrinkerF23 : Formula := .all searchDrinkerF9
def searchDrinkerF24 : Formula := .imp searchDrinkerF23 searchDrinkerF21
def searchDrinkerF25 : Formula := .imp searchDrinkerF21 searchDrinkerF24
def searchDrinkerF26 : Formula := .neg searchDrinkerF23
def searchDrinkerF27 : Formula := .neg searchDrinkerF26
def searchDrinkerF28 : Formula := .imp searchDrinkerF27 searchDrinkerF24
def searchDrinkerF29 : Formula := .imp searchDrinkerF24 searchDrinkerF28
def searchDrinkerF30 : Formula := .imp searchDrinkerF0 searchDrinkerF12
def searchDrinkerF31 : Formula := .imp searchDrinkerF12 searchDrinkerF30
def searchDrinkerF32 : Formula := .imp searchDrinkerF9 searchDrinkerF30
def searchDrinkerF33 : Formula := .imp searchDrinkerF30 searchDrinkerF32
def searchDrinkerF34 : Formula := .imp searchDrinkerF12 searchDrinkerF33
def searchDrinkerF35 : Formula := .imp searchDrinkerF33 searchDrinkerF34
def searchDrinkerF36 : Formula := .imp searchDrinkerF12 searchDrinkerF32
def searchDrinkerF37 : Formula := .imp searchDrinkerF31 searchDrinkerF36
def searchDrinkerF38 : Formula := .imp searchDrinkerF34 searchDrinkerF37
def searchDrinkerF39 : Formula := .imp searchDrinkerF15 searchDrinkerF36
def searchDrinkerF40 : Formula := .imp searchDrinkerF36 searchDrinkerF39
def searchDrinkerF41 : Formula := .imp searchDrinkerF20 searchDrinkerF39
def searchDrinkerF42 : Formula := .imp searchDrinkerF39 searchDrinkerF41
def searchDrinkerF43 : Formula := .imp searchDrinkerF23 searchDrinkerF41
def searchDrinkerF44 : Formula := .imp searchDrinkerF41 searchDrinkerF43
def searchDrinkerF45 : Formula := .imp searchDrinkerF27 searchDrinkerF43
def searchDrinkerF46 : Formula := .imp searchDrinkerF43 searchDrinkerF45
def searchDrinkerF47 : Formula := .atom 0 []
def searchDrinkerF48 : Formula := .imp searchDrinkerF47 searchDrinkerF47
def searchDrinkerF49 : Formula := .neg searchDrinkerF48
def searchDrinkerF50 : Formula := .neg searchDrinkerF49
def searchDrinkerF51 : Formula := .imp searchDrinkerF50 searchDrinkerF12
def searchDrinkerF52 : Formula := .imp searchDrinkerF12 searchDrinkerF51
def searchDrinkerF53 : Formula := .imp searchDrinkerF0 searchDrinkerF49
def searchDrinkerF54 : Formula := .imp searchDrinkerF51 searchDrinkerF53
def searchDrinkerF55 : Formula := .imp searchDrinkerF12 searchDrinkerF54
def searchDrinkerF56 : Formula := .imp searchDrinkerF54 searchDrinkerF55
def searchDrinkerF57 : Formula := .imp searchDrinkerF12 searchDrinkerF53
def searchDrinkerF58 : Formula := .imp searchDrinkerF52 searchDrinkerF57
def searchDrinkerF59 : Formula := .imp searchDrinkerF55 searchDrinkerF58
def searchDrinkerF60 : Formula := .imp searchDrinkerF0 searchDrinkerF57
def searchDrinkerF61 : Formula := .imp searchDrinkerF57 searchDrinkerF60
def searchDrinkerF62 : Formula := .imp searchDrinkerF9 searchDrinkerF60
def searchDrinkerF63 : Formula := .imp searchDrinkerF60 searchDrinkerF62
def searchDrinkerF64 : Formula := .imp searchDrinkerF12 searchDrinkerF62
def searchDrinkerF65 : Formula := .imp searchDrinkerF62 searchDrinkerF64
def searchDrinkerF66 : Formula := .imp searchDrinkerF15 searchDrinkerF64
def searchDrinkerF67 : Formula := .imp searchDrinkerF64 searchDrinkerF66
def searchDrinkerF68 : Formula := .imp searchDrinkerF20 searchDrinkerF66
def searchDrinkerF69 : Formula := .imp searchDrinkerF66 searchDrinkerF68
def searchDrinkerF70 : Formula := .imp searchDrinkerF23 searchDrinkerF68
def searchDrinkerF71 : Formula := .imp searchDrinkerF68 searchDrinkerF70
def searchDrinkerF72 : Formula := .imp searchDrinkerF27 searchDrinkerF70
def searchDrinkerF73 : Formula := .imp searchDrinkerF70 searchDrinkerF72
def searchDrinkerF74 : Formula := .imp searchDrinkerF0 searchDrinkerF53
def searchDrinkerF75 : Formula := .imp searchDrinkerF30 searchDrinkerF74
def searchDrinkerF76 : Formula := .imp searchDrinkerF60 searchDrinkerF75
def searchDrinkerF77 : Formula := .imp searchDrinkerF9 searchDrinkerF76
def searchDrinkerF78 : Formula := .imp searchDrinkerF76 searchDrinkerF77
def searchDrinkerF79 : Formula := .imp searchDrinkerF9 searchDrinkerF75
def searchDrinkerF80 : Formula := .imp searchDrinkerF62 searchDrinkerF79
def searchDrinkerF81 : Formula := .imp searchDrinkerF77 searchDrinkerF80
def searchDrinkerF82 : Formula := .imp searchDrinkerF9 searchDrinkerF74
def searchDrinkerF83 : Formula := .imp searchDrinkerF32 searchDrinkerF82
def searchDrinkerF84 : Formula := .imp searchDrinkerF79 searchDrinkerF83
def searchDrinkerF85 : Formula := .imp searchDrinkerF62 searchDrinkerF84
def searchDrinkerF86 : Formula := .imp searchDrinkerF84 searchDrinkerF85
def searchDrinkerF87 : Formula := .imp searchDrinkerF62 searchDrinkerF83
def searchDrinkerF88 : Formula := .imp searchDrinkerF80 searchDrinkerF87
def searchDrinkerF89 : Formula := .imp searchDrinkerF85 searchDrinkerF88
def searchDrinkerF90 : Formula := .imp searchDrinkerF12 searchDrinkerF87
def searchDrinkerF91 : Formula := .imp searchDrinkerF87 searchDrinkerF90
def searchDrinkerF92 : Formula := .imp searchDrinkerF12 searchDrinkerF83
def searchDrinkerF93 : Formula := .imp searchDrinkerF64 searchDrinkerF92
def searchDrinkerF94 : Formula := .imp searchDrinkerF90 searchDrinkerF93
def searchDrinkerF95 : Formula := .imp searchDrinkerF12 searchDrinkerF82
def searchDrinkerF96 : Formula := .imp searchDrinkerF36 searchDrinkerF95
def searchDrinkerF97 : Formula := .imp searchDrinkerF92 searchDrinkerF96
def searchDrinkerF98 : Formula := .imp searchDrinkerF64 searchDrinkerF97
def searchDrinkerF99 : Formula := .imp searchDrinkerF97 searchDrinkerF98
def searchDrinkerF100 : Formula := .imp searchDrinkerF64 searchDrinkerF96
def searchDrinkerF101 : Formula := .imp searchDrinkerF93 searchDrinkerF100
def searchDrinkerF102 : Formula := .imp searchDrinkerF98 searchDrinkerF101
def searchDrinkerF103 : Formula := .imp searchDrinkerF15 searchDrinkerF100
def searchDrinkerF104 : Formula := .imp searchDrinkerF100 searchDrinkerF103
def searchDrinkerF105 : Formula := .imp searchDrinkerF15 searchDrinkerF96
def searchDrinkerF106 : Formula := .imp searchDrinkerF66 searchDrinkerF105
def searchDrinkerF107 : Formula := .imp searchDrinkerF103 searchDrinkerF106
def searchDrinkerF108 : Formula := .imp searchDrinkerF15 searchDrinkerF95
def searchDrinkerF109 : Formula := .imp searchDrinkerF39 searchDrinkerF108
def searchDrinkerF110 : Formula := .imp searchDrinkerF105 searchDrinkerF109
def searchDrinkerF111 : Formula := .imp searchDrinkerF66 searchDrinkerF110
def searchDrinkerF112 : Formula := .imp searchDrinkerF110 searchDrinkerF111
def searchDrinkerF113 : Formula := .imp searchDrinkerF66 searchDrinkerF109
def searchDrinkerF114 : Formula := .imp searchDrinkerF106 searchDrinkerF113
def searchDrinkerF115 : Formula := .imp searchDrinkerF111 searchDrinkerF114
def searchDrinkerF116 : Formula := .imp searchDrinkerF20 searchDrinkerF113
def searchDrinkerF117 : Formula := .imp searchDrinkerF113 searchDrinkerF116
def searchDrinkerF118 : Formula := .imp searchDrinkerF20 searchDrinkerF109
def searchDrinkerF119 : Formula := .imp searchDrinkerF68 searchDrinkerF118
def searchDrinkerF120 : Formula := .imp searchDrinkerF116 searchDrinkerF119
def searchDrinkerF121 : Formula := .imp searchDrinkerF20 searchDrinkerF108
def searchDrinkerF122 : Formula := .imp searchDrinkerF41 searchDrinkerF121
def searchDrinkerF123 : Formula := .imp searchDrinkerF118 searchDrinkerF122
def searchDrinkerF124 : Formula := .imp searchDrinkerF68 searchDrinkerF123
def searchDrinkerF125 : Formula := .imp searchDrinkerF123 searchDrinkerF124
def searchDrinkerF126 : Formula := .imp searchDrinkerF68 searchDrinkerF122
def searchDrinkerF127 : Formula := .imp searchDrinkerF119 searchDrinkerF126
def searchDrinkerF128 : Formula := .imp searchDrinkerF124 searchDrinkerF127
def searchDrinkerF129 : Formula := .imp searchDrinkerF23 searchDrinkerF126
def searchDrinkerF130 : Formula := .imp searchDrinkerF126 searchDrinkerF129
def searchDrinkerF131 : Formula := .imp searchDrinkerF23 searchDrinkerF122
def searchDrinkerF132 : Formula := .imp searchDrinkerF70 searchDrinkerF131
def searchDrinkerF133 : Formula := .imp searchDrinkerF129 searchDrinkerF132
def searchDrinkerF134 : Formula := .imp searchDrinkerF23 searchDrinkerF121
def searchDrinkerF135 : Formula := .imp searchDrinkerF43 searchDrinkerF134
def searchDrinkerF136 : Formula := .imp searchDrinkerF131 searchDrinkerF135
def searchDrinkerF137 : Formula := .imp searchDrinkerF70 searchDrinkerF136
def searchDrinkerF138 : Formula := .imp searchDrinkerF136 searchDrinkerF137
def searchDrinkerF139 : Formula := .imp searchDrinkerF70 searchDrinkerF135
def searchDrinkerF140 : Formula := .imp searchDrinkerF132 searchDrinkerF139
def searchDrinkerF141 : Formula := .imp searchDrinkerF137 searchDrinkerF140
def searchDrinkerF142 : Formula := .imp searchDrinkerF27 searchDrinkerF139
def searchDrinkerF143 : Formula := .imp searchDrinkerF139 searchDrinkerF142
def searchDrinkerF144 : Formula := .imp searchDrinkerF27 searchDrinkerF135
def searchDrinkerF145 : Formula := .imp searchDrinkerF72 searchDrinkerF144
def searchDrinkerF146 : Formula := .imp searchDrinkerF142 searchDrinkerF145
def searchDrinkerF147 : Formula := .imp searchDrinkerF27 searchDrinkerF134
def searchDrinkerF148 : Formula := .imp searchDrinkerF45 searchDrinkerF147
def searchDrinkerF149 : Formula := .imp searchDrinkerF144 searchDrinkerF148
def searchDrinkerF150 : Formula := .imp searchDrinkerF72 searchDrinkerF149
def searchDrinkerF151 : Formula := .imp searchDrinkerF149 searchDrinkerF150
def searchDrinkerF152 : Formula := .imp searchDrinkerF72 searchDrinkerF148
def searchDrinkerF153 : Formula := .imp searchDrinkerF145 searchDrinkerF152
def searchDrinkerF154 : Formula := .imp searchDrinkerF150 searchDrinkerF153
def searchDrinkerF155 : Formula := .imp searchDrinkerF1 searchDrinkerF53
def searchDrinkerF156 : Formula := .imp searchDrinkerF74 searchDrinkerF155
def searchDrinkerF157 : Formula := .imp searchDrinkerF9 searchDrinkerF156
def searchDrinkerF158 : Formula := .imp searchDrinkerF156 searchDrinkerF157
def searchDrinkerF159 : Formula := .imp searchDrinkerF9 searchDrinkerF155
def searchDrinkerF160 : Formula := .imp searchDrinkerF82 searchDrinkerF159
def searchDrinkerF161 : Formula := .imp searchDrinkerF157 searchDrinkerF160
def searchDrinkerF162 : Formula := .imp searchDrinkerF9 searchDrinkerF53
def searchDrinkerF163 : Formula := .imp searchDrinkerF10 searchDrinkerF162
def searchDrinkerF164 : Formula := .imp searchDrinkerF159 searchDrinkerF163
def searchDrinkerF165 : Formula := .imp searchDrinkerF82 searchDrinkerF164
def searchDrinkerF166 : Formula := .imp searchDrinkerF164 searchDrinkerF165
def searchDrinkerF167 : Formula := .imp searchDrinkerF82 searchDrinkerF163
def searchDrinkerF168 : Formula := .imp searchDrinkerF160 searchDrinkerF167
def searchDrinkerF169 : Formula := .imp searchDrinkerF165 searchDrinkerF168
def searchDrinkerF170 : Formula := .imp searchDrinkerF12 searchDrinkerF167
def searchDrinkerF171 : Formula := .imp searchDrinkerF167 searchDrinkerF170
def searchDrinkerF172 : Formula := .imp searchDrinkerF12 searchDrinkerF163
def searchDrinkerF173 : Formula := .imp searchDrinkerF95 searchDrinkerF172
def searchDrinkerF174 : Formula := .imp searchDrinkerF170 searchDrinkerF173
def searchDrinkerF175 : Formula := .imp searchDrinkerF12 searchDrinkerF162
def searchDrinkerF176 : Formula := .imp searchDrinkerF13 searchDrinkerF175
def searchDrinkerF177 : Formula := .imp searchDrinkerF172 searchDrinkerF176
def searchDrinkerF178 : Formula := .imp searchDrinkerF95 searchDrinkerF177
def searchDrinkerF179 : Formula := .imp searchDrinkerF177 searchDrinkerF178
def searchDrinkerF180 : Formula := .imp searchDrinkerF95 searchDrinkerF176
def searchDrinkerF181 : Formula := .imp searchDrinkerF173 searchDrinkerF180
def searchDrinkerF182 : Formula := .imp searchDrinkerF178 searchDrinkerF181
def searchDrinkerF183 : Formula := .imp searchDrinkerF15 searchDrinkerF180
def searchDrinkerF184 : Formula := .imp searchDrinkerF180 searchDrinkerF183
def searchDrinkerF185 : Formula := .imp searchDrinkerF15 searchDrinkerF176
def searchDrinkerF186 : Formula := .imp searchDrinkerF108 searchDrinkerF185
def searchDrinkerF187 : Formula := .imp searchDrinkerF183 searchDrinkerF186
def searchDrinkerF188 : Formula := .imp searchDrinkerF15 searchDrinkerF175
def searchDrinkerF189 : Formula := .imp searchDrinkerF16 searchDrinkerF188
def searchDrinkerF190 : Formula := .imp searchDrinkerF185 searchDrinkerF189
def searchDrinkerF191 : Formula := .imp searchDrinkerF108 searchDrinkerF190
def searchDrinkerF192 : Formula := .imp searchDrinkerF190 searchDrinkerF191
def searchDrinkerF193 : Formula := .imp searchDrinkerF108 searchDrinkerF189
def searchDrinkerF194 : Formula := .imp searchDrinkerF186 searchDrinkerF193
def searchDrinkerF195 : Formula := .imp searchDrinkerF191 searchDrinkerF194
def searchDrinkerF196 : Formula := .imp searchDrinkerF20 searchDrinkerF193
def searchDrinkerF197 : Formula := .imp searchDrinkerF193 searchDrinkerF196
def searchDrinkerF198 : Formula := .imp searchDrinkerF20 searchDrinkerF189
def searchDrinkerF199 : Formula := .imp searchDrinkerF121 searchDrinkerF198
def searchDrinkerF200 : Formula := .imp searchDrinkerF196 searchDrinkerF199
def searchDrinkerF201 : Formula := .imp searchDrinkerF20 searchDrinkerF188
def searchDrinkerF202 : Formula := .imp searchDrinkerF21 searchDrinkerF201
def searchDrinkerF203 : Formula := .imp searchDrinkerF198 searchDrinkerF202
def searchDrinkerF204 : Formula := .imp searchDrinkerF121 searchDrinkerF203
def searchDrinkerF205 : Formula := .imp searchDrinkerF203 searchDrinkerF204
def searchDrinkerF206 : Formula := .imp searchDrinkerF121 searchDrinkerF202
def searchDrinkerF207 : Formula := .imp searchDrinkerF199 searchDrinkerF206
def searchDrinkerF208 : Formula := .imp searchDrinkerF204 searchDrinkerF207
def searchDrinkerF209 : Formula := .imp searchDrinkerF23 searchDrinkerF206
def searchDrinkerF210 : Formula := .imp searchDrinkerF206 searchDrinkerF209
def searchDrinkerF211 : Formula := .imp searchDrinkerF23 searchDrinkerF202
def searchDrinkerF212 : Formula := .imp searchDrinkerF134 searchDrinkerF211
def searchDrinkerF213 : Formula := .imp searchDrinkerF209 searchDrinkerF212
def searchDrinkerF214 : Formula := .imp searchDrinkerF23 searchDrinkerF201
def searchDrinkerF215 : Formula := .imp searchDrinkerF24 searchDrinkerF214
def searchDrinkerF216 : Formula := .imp searchDrinkerF211 searchDrinkerF215
def searchDrinkerF217 : Formula := .imp searchDrinkerF134 searchDrinkerF216
def searchDrinkerF218 : Formula := .imp searchDrinkerF216 searchDrinkerF217
def searchDrinkerF219 : Formula := .imp searchDrinkerF134 searchDrinkerF215
def searchDrinkerF220 : Formula := .imp searchDrinkerF212 searchDrinkerF219
def searchDrinkerF221 : Formula := .imp searchDrinkerF217 searchDrinkerF220
def searchDrinkerF222 : Formula := .imp searchDrinkerF27 searchDrinkerF219
def searchDrinkerF223 : Formula := .imp searchDrinkerF219 searchDrinkerF222
def searchDrinkerF224 : Formula := .imp searchDrinkerF27 searchDrinkerF215
def searchDrinkerF225 : Formula := .imp searchDrinkerF147 searchDrinkerF224
def searchDrinkerF226 : Formula := .imp searchDrinkerF222 searchDrinkerF225
def searchDrinkerF227 : Formula := .imp searchDrinkerF27 searchDrinkerF214
def searchDrinkerF228 : Formula := .imp searchDrinkerF28 searchDrinkerF227
def searchDrinkerF229 : Formula := .imp searchDrinkerF224 searchDrinkerF228
def searchDrinkerF230 : Formula := .imp searchDrinkerF147 searchDrinkerF229
def searchDrinkerF231 : Formula := .imp searchDrinkerF229 searchDrinkerF230
def searchDrinkerF232 : Formula := .imp searchDrinkerF147 searchDrinkerF228
def searchDrinkerF233 : Formula := .imp searchDrinkerF225 searchDrinkerF232
def searchDrinkerF234 : Formula := .imp searchDrinkerF230 searchDrinkerF233
def searchDrinkerF235 : Formula := .imp searchDrinkerF15 searchDrinkerF0
def searchDrinkerF236 : Formula := .imp searchDrinkerF0 searchDrinkerF235
def searchDrinkerF237 : Formula := .imp searchDrinkerF12 searchDrinkerF236
def searchDrinkerF238 : Formula := .imp searchDrinkerF236 searchDrinkerF237
def searchDrinkerF239 : Formula := .imp searchDrinkerF9 searchDrinkerF237
def searchDrinkerF240 : Formula := .imp searchDrinkerF237 searchDrinkerF239
def searchDrinkerF241 : Formula := .imp searchDrinkerF15 searchDrinkerF12
def searchDrinkerF242 : Formula := .imp searchDrinkerF12 searchDrinkerF241
def searchDrinkerF243 : Formula := .imp searchDrinkerF0 searchDrinkerF241
def searchDrinkerF244 : Formula := .imp searchDrinkerF241 searchDrinkerF243
def searchDrinkerF245 : Formula := .imp searchDrinkerF12 searchDrinkerF244
def searchDrinkerF246 : Formula := .imp searchDrinkerF244 searchDrinkerF245
def searchDrinkerF247 : Formula := .imp searchDrinkerF12 searchDrinkerF243
def searchDrinkerF248 : Formula := .imp searchDrinkerF242 searchDrinkerF247
def searchDrinkerF249 : Formula := .imp searchDrinkerF245 searchDrinkerF248
def searchDrinkerF250 : Formula := .imp searchDrinkerF9 searchDrinkerF247
def searchDrinkerF251 : Formula := .imp searchDrinkerF247 searchDrinkerF250
def searchDrinkerF252 : Formula := .imp searchDrinkerF15 searchDrinkerF57
def searchDrinkerF253 : Formula := .imp searchDrinkerF57 searchDrinkerF252
def searchDrinkerF254 : Formula := .imp searchDrinkerF0 searchDrinkerF252
def searchDrinkerF255 : Formula := .imp searchDrinkerF252 searchDrinkerF254
def searchDrinkerF256 : Formula := .imp searchDrinkerF12 searchDrinkerF254
def searchDrinkerF257 : Formula := .imp searchDrinkerF254 searchDrinkerF256
def searchDrinkerF258 : Formula := .imp searchDrinkerF9 searchDrinkerF256
def searchDrinkerF259 : Formula := .imp searchDrinkerF256 searchDrinkerF258
def searchDrinkerF260 : Formula := .imp searchDrinkerF15 searchDrinkerF53
def searchDrinkerF261 : Formula := .imp searchDrinkerF241 searchDrinkerF260
def searchDrinkerF262 : Formula := .imp searchDrinkerF252 searchDrinkerF261
def searchDrinkerF263 : Formula := .imp searchDrinkerF0 searchDrinkerF262
def searchDrinkerF264 : Formula := .imp searchDrinkerF262 searchDrinkerF263
def searchDrinkerF265 : Formula := .imp searchDrinkerF0 searchDrinkerF261
def searchDrinkerF266 : Formula := .imp searchDrinkerF254 searchDrinkerF265
def searchDrinkerF267 : Formula := .imp searchDrinkerF263 searchDrinkerF266
def searchDrinkerF268 : Formula := .imp searchDrinkerF0 searchDrinkerF260
def searchDrinkerF269 : Formula := .imp searchDrinkerF243 searchDrinkerF268
def searchDrinkerF270 : Formula := .imp searchDrinkerF265 searchDrinkerF269
def searchDrinkerF271 : Formula := .imp searchDrinkerF254 searchDrinkerF270
def searchDrinkerF272 : Formula := .imp searchDrinkerF270 searchDrinkerF271
def searchDrinkerF273 : Formula := .imp searchDrinkerF254 searchDrinkerF269
def searchDrinkerF274 : Formula := .imp searchDrinkerF266 searchDrinkerF273
def searchDrinkerF275 : Formula := .imp searchDrinkerF271 searchDrinkerF274
def searchDrinkerF276 : Formula := .imp searchDrinkerF12 searchDrinkerF273
def searchDrinkerF277 : Formula := .imp searchDrinkerF273 searchDrinkerF276
def searchDrinkerF278 : Formula := .imp searchDrinkerF12 searchDrinkerF269
def searchDrinkerF279 : Formula := .imp searchDrinkerF256 searchDrinkerF278
def searchDrinkerF280 : Formula := .imp searchDrinkerF276 searchDrinkerF279
def searchDrinkerF281 : Formula := .imp searchDrinkerF12 searchDrinkerF268
def searchDrinkerF282 : Formula := .imp searchDrinkerF247 searchDrinkerF281
def searchDrinkerF283 : Formula := .imp searchDrinkerF278 searchDrinkerF282
def searchDrinkerF284 : Formula := .imp searchDrinkerF256 searchDrinkerF283
def searchDrinkerF285 : Formula := .imp searchDrinkerF283 searchDrinkerF284
def searchDrinkerF286 : Formula := .imp searchDrinkerF256 searchDrinkerF282
def searchDrinkerF287 : Formula := .imp searchDrinkerF279 searchDrinkerF286
def searchDrinkerF288 : Formula := .imp searchDrinkerF284 searchDrinkerF287
def searchDrinkerF289 : Formula := .imp searchDrinkerF9 searchDrinkerF286
def searchDrinkerF290 : Formula := .imp searchDrinkerF286 searchDrinkerF289
def searchDrinkerF291 : Formula := .imp searchDrinkerF9 searchDrinkerF282
def searchDrinkerF292 : Formula := .imp searchDrinkerF258 searchDrinkerF291
def searchDrinkerF293 : Formula := .imp searchDrinkerF289 searchDrinkerF292
def searchDrinkerF294 : Formula := .imp searchDrinkerF9 searchDrinkerF281
def searchDrinkerF295 : Formula := .imp searchDrinkerF250 searchDrinkerF294
def searchDrinkerF296 : Formula := .imp searchDrinkerF291 searchDrinkerF295
def searchDrinkerF297 : Formula := .imp searchDrinkerF258 searchDrinkerF296
def searchDrinkerF298 : Formula := .imp searchDrinkerF296 searchDrinkerF297
def searchDrinkerF299 : Formula := .imp searchDrinkerF258 searchDrinkerF295
def searchDrinkerF300 : Formula := .imp searchDrinkerF292 searchDrinkerF299
def searchDrinkerF301 : Formula := .imp searchDrinkerF297 searchDrinkerF300
def searchDrinkerF302 : Formula := .imp searchDrinkerF15 searchDrinkerF49
def searchDrinkerF303 : Formula := .imp searchDrinkerF235 searchDrinkerF302
def searchDrinkerF304 : Formula := .imp searchDrinkerF260 searchDrinkerF303
def searchDrinkerF305 : Formula := .imp searchDrinkerF0 searchDrinkerF304
def searchDrinkerF306 : Formula := .imp searchDrinkerF304 searchDrinkerF305
def searchDrinkerF307 : Formula := .imp searchDrinkerF0 searchDrinkerF303
def searchDrinkerF308 : Formula := .imp searchDrinkerF268 searchDrinkerF307
def searchDrinkerF309 : Formula := .imp searchDrinkerF305 searchDrinkerF308
def searchDrinkerF310 : Formula := .imp searchDrinkerF0 searchDrinkerF302
def searchDrinkerF311 : Formula := .imp searchDrinkerF236 searchDrinkerF310
def searchDrinkerF312 : Formula := .imp searchDrinkerF307 searchDrinkerF311
def searchDrinkerF313 : Formula := .imp searchDrinkerF268 searchDrinkerF312
def searchDrinkerF314 : Formula := .imp searchDrinkerF312 searchDrinkerF313
def searchDrinkerF315 : Formula := .imp searchDrinkerF268 searchDrinkerF311
def searchDrinkerF316 : Formula := .imp searchDrinkerF308 searchDrinkerF315
def searchDrinkerF317 : Formula := .imp searchDrinkerF313 searchDrinkerF316
def searchDrinkerF318 : Formula := .imp searchDrinkerF12 searchDrinkerF315
def searchDrinkerF319 : Formula := .imp searchDrinkerF315 searchDrinkerF318
def searchDrinkerF320 : Formula := .imp searchDrinkerF12 searchDrinkerF311
def searchDrinkerF321 : Formula := .imp searchDrinkerF281 searchDrinkerF320
def searchDrinkerF322 : Formula := .imp searchDrinkerF318 searchDrinkerF321
def searchDrinkerF323 : Formula := .imp searchDrinkerF12 searchDrinkerF310
def searchDrinkerF324 : Formula := .imp searchDrinkerF237 searchDrinkerF323
def searchDrinkerF325 : Formula := .imp searchDrinkerF320 searchDrinkerF324
def searchDrinkerF326 : Formula := .imp searchDrinkerF281 searchDrinkerF325
def searchDrinkerF327 : Formula := .imp searchDrinkerF325 searchDrinkerF326
def searchDrinkerF328 : Formula := .imp searchDrinkerF281 searchDrinkerF324
def searchDrinkerF329 : Formula := .imp searchDrinkerF321 searchDrinkerF328
def searchDrinkerF330 : Formula := .imp searchDrinkerF326 searchDrinkerF329
def searchDrinkerF331 : Formula := .imp searchDrinkerF9 searchDrinkerF328
def searchDrinkerF332 : Formula := .imp searchDrinkerF328 searchDrinkerF331
def searchDrinkerF333 : Formula := .imp searchDrinkerF9 searchDrinkerF324
def searchDrinkerF334 : Formula := .imp searchDrinkerF294 searchDrinkerF333
def searchDrinkerF335 : Formula := .imp searchDrinkerF331 searchDrinkerF334
def searchDrinkerF336 : Formula := .imp searchDrinkerF9 searchDrinkerF323
def searchDrinkerF337 : Formula := .imp searchDrinkerF239 searchDrinkerF336
def searchDrinkerF338 : Formula := .imp searchDrinkerF333 searchDrinkerF337
def searchDrinkerF339 : Formula := .imp searchDrinkerF294 searchDrinkerF338
def searchDrinkerF340 : Formula := .imp searchDrinkerF338 searchDrinkerF339
def searchDrinkerF341 : Formula := .imp searchDrinkerF294 searchDrinkerF337
def searchDrinkerF342 : Formula := .imp searchDrinkerF334 searchDrinkerF341
def searchDrinkerF343 : Formula := .imp searchDrinkerF339 searchDrinkerF342
def searchDrinkerF344 : Formula := .imp searchDrinkerF48 searchDrinkerF7
def searchDrinkerF345 : Formula := .imp searchDrinkerF302 searchDrinkerF344
def searchDrinkerF346 : Formula := .imp searchDrinkerF0 searchDrinkerF345
def searchDrinkerF347 : Formula := .imp searchDrinkerF345 searchDrinkerF346
def searchDrinkerF348 : Formula := .imp searchDrinkerF12 searchDrinkerF346
def searchDrinkerF349 : Formula := .imp searchDrinkerF346 searchDrinkerF348
def searchDrinkerF350 : Formula := .imp searchDrinkerF9 searchDrinkerF348
def searchDrinkerF351 : Formula := .imp searchDrinkerF348 searchDrinkerF350
def searchDrinkerF352 : Formula := .imp searchDrinkerF0 searchDrinkerF344
def searchDrinkerF353 : Formula := .imp searchDrinkerF310 searchDrinkerF352
def searchDrinkerF354 : Formula := .imp searchDrinkerF346 searchDrinkerF353
def searchDrinkerF355 : Formula := .imp searchDrinkerF12 searchDrinkerF354
def searchDrinkerF356 : Formula := .imp searchDrinkerF354 searchDrinkerF355
def searchDrinkerF357 : Formula := .imp searchDrinkerF12 searchDrinkerF353
def searchDrinkerF358 : Formula := .imp searchDrinkerF348 searchDrinkerF357
def searchDrinkerF359 : Formula := .imp searchDrinkerF355 searchDrinkerF358
def searchDrinkerF360 : Formula := .imp searchDrinkerF12 searchDrinkerF352
def searchDrinkerF361 : Formula := .imp searchDrinkerF323 searchDrinkerF360
def searchDrinkerF362 : Formula := .imp searchDrinkerF357 searchDrinkerF361
def searchDrinkerF363 : Formula := .imp searchDrinkerF348 searchDrinkerF362
def searchDrinkerF364 : Formula := .imp searchDrinkerF362 searchDrinkerF363
def searchDrinkerF365 : Formula := .imp searchDrinkerF348 searchDrinkerF361
def searchDrinkerF366 : Formula := .imp searchDrinkerF358 searchDrinkerF365
def searchDrinkerF367 : Formula := .imp searchDrinkerF363 searchDrinkerF366
def searchDrinkerF368 : Formula := .imp searchDrinkerF9 searchDrinkerF365
def searchDrinkerF369 : Formula := .imp searchDrinkerF365 searchDrinkerF368
def searchDrinkerF370 : Formula := .imp searchDrinkerF9 searchDrinkerF361
def searchDrinkerF371 : Formula := .imp searchDrinkerF350 searchDrinkerF370
def searchDrinkerF372 : Formula := .imp searchDrinkerF368 searchDrinkerF371
def searchDrinkerF373 : Formula := .imp searchDrinkerF9 searchDrinkerF360
def searchDrinkerF374 : Formula := .imp searchDrinkerF336 searchDrinkerF373
def searchDrinkerF375 : Formula := .imp searchDrinkerF370 searchDrinkerF374
def searchDrinkerF376 : Formula := .imp searchDrinkerF350 searchDrinkerF375
def searchDrinkerF377 : Formula := .imp searchDrinkerF375 searchDrinkerF376
def searchDrinkerF378 : Formula := .imp searchDrinkerF350 searchDrinkerF374
def searchDrinkerF379 : Formula := .imp searchDrinkerF371 searchDrinkerF378
def searchDrinkerF380 : Formula := .imp searchDrinkerF376 searchDrinkerF379
def searchDrinkerF381 : Formula := .imp searchDrinkerF48 searchDrinkerF47
def searchDrinkerF382 : Formula := .imp searchDrinkerF47 searchDrinkerF381
def searchDrinkerF383 : Formula := .imp searchDrinkerF47 searchDrinkerF48
def searchDrinkerF384 : Formula := .imp searchDrinkerF383 searchDrinkerF48
def searchDrinkerF385 : Formula := .imp searchDrinkerF382 searchDrinkerF384
def searchDrinkerF386 : Formula := .imp searchDrinkerF0 searchDrinkerF48
def searchDrinkerF387 : Formula := .imp searchDrinkerF48 searchDrinkerF386
def searchDrinkerF388 : Formula := .imp searchDrinkerF12 searchDrinkerF386
def searchDrinkerF389 : Formula := .imp searchDrinkerF386 searchDrinkerF388
def searchDrinkerF390 : Formula := .imp searchDrinkerF9 searchDrinkerF388
def searchDrinkerF391 : Formula := .imp searchDrinkerF388 searchDrinkerF390
def searchDrinkerF392 : Formula := .imp searchDrinkerF386 searchDrinkerF8
def searchDrinkerF393 : Formula := .imp searchDrinkerF352 searchDrinkerF392
def searchDrinkerF394 : Formula := .imp searchDrinkerF12 searchDrinkerF393
def searchDrinkerF395 : Formula := .imp searchDrinkerF393 searchDrinkerF394
def searchDrinkerF396 : Formula := .imp searchDrinkerF12 searchDrinkerF392
def searchDrinkerF397 : Formula := .imp searchDrinkerF360 searchDrinkerF396
def searchDrinkerF398 : Formula := .imp searchDrinkerF394 searchDrinkerF397
def searchDrinkerF399 : Formula := .imp searchDrinkerF12 searchDrinkerF8
def searchDrinkerF400 : Formula := .imp searchDrinkerF388 searchDrinkerF399
def searchDrinkerF401 : Formula := .imp searchDrinkerF396 searchDrinkerF400
def searchDrinkerF402 : Formula := .imp searchDrinkerF360 searchDrinkerF401
def searchDrinkerF403 : Formula := .imp searchDrinkerF401 searchDrinkerF402
def searchDrinkerF404 : Formula := .imp searchDrinkerF360 searchDrinkerF400
def searchDrinkerF405 : Formula := .imp searchDrinkerF397 searchDrinkerF404
def searchDrinkerF406 : Formula := .imp searchDrinkerF402 searchDrinkerF405
def searchDrinkerF407 : Formula := .imp searchDrinkerF9 searchDrinkerF404
def searchDrinkerF408 : Formula := .imp searchDrinkerF404 searchDrinkerF407
def searchDrinkerF409 : Formula := .imp searchDrinkerF9 searchDrinkerF400
def searchDrinkerF410 : Formula := .imp searchDrinkerF373 searchDrinkerF409
def searchDrinkerF411 : Formula := .imp searchDrinkerF407 searchDrinkerF410
def searchDrinkerF412 : Formula := .imp searchDrinkerF9 searchDrinkerF399
def searchDrinkerF413 : Formula := .imp searchDrinkerF390 searchDrinkerF412
def searchDrinkerF414 : Formula := .imp searchDrinkerF409 searchDrinkerF413
def searchDrinkerF415 : Formula := .imp searchDrinkerF373 searchDrinkerF414
def searchDrinkerF416 : Formula := .imp searchDrinkerF414 searchDrinkerF415
def searchDrinkerF417 : Formula := .imp searchDrinkerF373 searchDrinkerF413
def searchDrinkerF418 : Formula := .imp searchDrinkerF410 searchDrinkerF417
def searchDrinkerF419 : Formula := .imp searchDrinkerF415 searchDrinkerF418
def searchDrinkerF420 : Formula := .imp searchDrinkerF12 searchDrinkerF9
def searchDrinkerF421 : Formula := .imp searchDrinkerF9 searchDrinkerF420
def searchDrinkerF422 : Formula := .imp searchDrinkerF50 searchDrinkerF9
def searchDrinkerF423 : Formula := .imp searchDrinkerF9 searchDrinkerF422
def searchDrinkerF424 : Formula := .imp searchDrinkerF8 searchDrinkerF49
def searchDrinkerF425 : Formula := .imp searchDrinkerF422 searchDrinkerF424
def searchDrinkerF426 : Formula := .imp searchDrinkerF9 searchDrinkerF425
def searchDrinkerF427 : Formula := .imp searchDrinkerF425 searchDrinkerF426
def searchDrinkerF428 : Formula := .imp searchDrinkerF9 searchDrinkerF424
def searchDrinkerF429 : Formula := .imp searchDrinkerF423 searchDrinkerF428
def searchDrinkerF430 : Formula := .imp searchDrinkerF426 searchDrinkerF429
def searchDrinkerF431 : Formula := .imp searchDrinkerF12 searchDrinkerF428
def searchDrinkerF432 : Formula := .imp searchDrinkerF428 searchDrinkerF431
def searchDrinkerF433 : Formula := .imp searchDrinkerF9 searchDrinkerF431
def searchDrinkerF434 : Formula := .imp searchDrinkerF431 searchDrinkerF433
def searchDrinkerF435 : Formula := .imp searchDrinkerF12 searchDrinkerF424
def searchDrinkerF436 : Formula := .imp searchDrinkerF420 searchDrinkerF435
def searchDrinkerF437 : Formula := .imp searchDrinkerF431 searchDrinkerF436
def searchDrinkerF438 : Formula := .imp searchDrinkerF9 searchDrinkerF437
def searchDrinkerF439 : Formula := .imp searchDrinkerF437 searchDrinkerF438
def searchDrinkerF440 : Formula := .imp searchDrinkerF9 searchDrinkerF436
def searchDrinkerF441 : Formula := .imp searchDrinkerF433 searchDrinkerF440
def searchDrinkerF442 : Formula := .imp searchDrinkerF438 searchDrinkerF441
def searchDrinkerF443 : Formula := .imp searchDrinkerF9 searchDrinkerF435
def searchDrinkerF444 : Formula := .imp searchDrinkerF421 searchDrinkerF443
def searchDrinkerF445 : Formula := .imp searchDrinkerF440 searchDrinkerF444
def searchDrinkerF446 : Formula := .imp searchDrinkerF433 searchDrinkerF445
def searchDrinkerF447 : Formula := .imp searchDrinkerF445 searchDrinkerF446
def searchDrinkerF448 : Formula := .imp searchDrinkerF433 searchDrinkerF444
def searchDrinkerF449 : Formula := .imp searchDrinkerF441 searchDrinkerF448
def searchDrinkerF450 : Formula := .imp searchDrinkerF446 searchDrinkerF449
def searchDrinkerF451 : Formula := .imp searchDrinkerF12 searchDrinkerF49
def searchDrinkerF452 : Formula := .imp searchDrinkerF399 searchDrinkerF451
def searchDrinkerF453 : Formula := .imp searchDrinkerF435 searchDrinkerF452
def searchDrinkerF454 : Formula := .imp searchDrinkerF9 searchDrinkerF453
def searchDrinkerF455 : Formula := .imp searchDrinkerF453 searchDrinkerF454
def searchDrinkerF456 : Formula := .imp searchDrinkerF9 searchDrinkerF452
def searchDrinkerF457 : Formula := .imp searchDrinkerF443 searchDrinkerF456
def searchDrinkerF458 : Formula := .imp searchDrinkerF454 searchDrinkerF457
def searchDrinkerF459 : Formula := .imp searchDrinkerF9 searchDrinkerF451
def searchDrinkerF460 : Formula := .imp searchDrinkerF412 searchDrinkerF459
def searchDrinkerF461 : Formula := .imp searchDrinkerF456 searchDrinkerF460
def searchDrinkerF462 : Formula := .imp searchDrinkerF443 searchDrinkerF461
def searchDrinkerF463 : Formula := .imp searchDrinkerF461 searchDrinkerF462
def searchDrinkerF464 : Formula := .imp searchDrinkerF443 searchDrinkerF460
def searchDrinkerF465 : Formula := .imp searchDrinkerF457 searchDrinkerF464
def searchDrinkerF466 : Formula := .imp searchDrinkerF462 searchDrinkerF465
def searchDrinkerF467 : Formula := .imp searchDrinkerF48 searchDrinkerF0
def searchDrinkerF468 : Formula := .imp searchDrinkerF451 searchDrinkerF467
def searchDrinkerF469 : Formula := .imp searchDrinkerF9 searchDrinkerF468
def searchDrinkerF470 : Formula := .imp searchDrinkerF468 searchDrinkerF469
def searchDrinkerF471 : Formula := .imp searchDrinkerF9 searchDrinkerF467
def searchDrinkerF472 : Formula := .imp searchDrinkerF459 searchDrinkerF471
def searchDrinkerF473 : Formula := .imp searchDrinkerF469 searchDrinkerF472
def searchDrinkerF474 : Formula := .imp searchDrinkerF9 searchDrinkerF48
def searchDrinkerF475 : Formula := .imp searchDrinkerF48 searchDrinkerF474
def searchDrinkerF476 : Formula := .imp searchDrinkerF9 searchDrinkerF0
def searchDrinkerF477 : Formula := .imp searchDrinkerF474 searchDrinkerF476
def searchDrinkerF478 : Formula := .imp searchDrinkerF471 searchDrinkerF477
def searchDrinkerF479 : Formula := .imp searchDrinkerF9 searchDrinkerF476
def searchDrinkerF480 : Formula := .imp searchDrinkerF476 searchDrinkerF479
def searchDrinkerF481 : Formula := .imp searchDrinkerF12 searchDrinkerF479
def searchDrinkerF482 : Formula := .imp searchDrinkerF479 searchDrinkerF481
def searchDrinkerF483 : Formula := .imp searchDrinkerF15 searchDrinkerF481
def searchDrinkerF484 : Formula := .imp searchDrinkerF481 searchDrinkerF483
def searchDrinkerF485 : Formula := .imp searchDrinkerF20 searchDrinkerF483
def searchDrinkerF486 : Formula := .imp searchDrinkerF483 searchDrinkerF485
def searchDrinkerF487 : Formula := .imp searchDrinkerF23 searchDrinkerF485
def searchDrinkerF488 : Formula := .imp searchDrinkerF485 searchDrinkerF487
def searchDrinkerF489 : Formula := .imp searchDrinkerF27 searchDrinkerF487
def searchDrinkerF490 : Formula := .imp searchDrinkerF487 searchDrinkerF489
def searchDrinkerF491 : Formula := .imp searchDrinkerF9 searchDrinkerF9
def searchDrinkerF492 : Formula := .imp searchDrinkerF491 searchDrinkerF9
def searchDrinkerF493 : Formula := .imp searchDrinkerF9 searchDrinkerF492
def searchDrinkerF494 : Formula := .imp searchDrinkerF9 searchDrinkerF491
def searchDrinkerF495 : Formula := .imp searchDrinkerF494 searchDrinkerF491
def searchDrinkerF496 : Formula := .imp searchDrinkerF493 searchDrinkerF495
def searchDrinkerF497 : Formula := .imp searchDrinkerF12 searchDrinkerF491
def searchDrinkerF498 : Formula := .imp searchDrinkerF491 searchDrinkerF497
def searchDrinkerF499 : Formula := .imp searchDrinkerF15 searchDrinkerF497
def searchDrinkerF500 : Formula := .imp searchDrinkerF497 searchDrinkerF499
def searchDrinkerF501 : Formula := .imp searchDrinkerF20 searchDrinkerF499
def searchDrinkerF502 : Formula := .imp searchDrinkerF499 searchDrinkerF501
def searchDrinkerF503 : Formula := .imp searchDrinkerF23 searchDrinkerF501
def searchDrinkerF504 : Formula := .imp searchDrinkerF501 searchDrinkerF503
def searchDrinkerF505 : Formula := .imp searchDrinkerF27 searchDrinkerF503
def searchDrinkerF506 : Formula := .imp searchDrinkerF503 searchDrinkerF505
def searchDrinkerF507 : Formula := .imp searchDrinkerF491 searchDrinkerF476
def searchDrinkerF508 : Formula := .imp searchDrinkerF479 searchDrinkerF507
def searchDrinkerF509 : Formula := .imp searchDrinkerF12 searchDrinkerF508
def searchDrinkerF510 : Formula := .imp searchDrinkerF508 searchDrinkerF509
def searchDrinkerF511 : Formula := .imp searchDrinkerF12 searchDrinkerF507
def searchDrinkerF512 : Formula := .imp searchDrinkerF481 searchDrinkerF511
def searchDrinkerF513 : Formula := .imp searchDrinkerF509 searchDrinkerF512
def searchDrinkerF514 : Formula := .imp searchDrinkerF12 searchDrinkerF476
def searchDrinkerF515 : Formula := .imp searchDrinkerF497 searchDrinkerF514
def searchDrinkerF516 : Formula := .imp searchDrinkerF511 searchDrinkerF515
def searchDrinkerF517 : Formula := .imp searchDrinkerF481 searchDrinkerF516
def searchDrinkerF518 : Formula := .imp searchDrinkerF516 searchDrinkerF517
def searchDrinkerF519 : Formula := .imp searchDrinkerF481 searchDrinkerF515
def searchDrinkerF520 : Formula := .imp searchDrinkerF512 searchDrinkerF519
def searchDrinkerF521 : Formula := .imp searchDrinkerF517 searchDrinkerF520
def searchDrinkerF522 : Formula := .imp searchDrinkerF15 searchDrinkerF519
def searchDrinkerF523 : Formula := .imp searchDrinkerF519 searchDrinkerF522
def searchDrinkerF524 : Formula := .imp searchDrinkerF15 searchDrinkerF515
def searchDrinkerF525 : Formula := .imp searchDrinkerF483 searchDrinkerF524
def searchDrinkerF526 : Formula := .imp searchDrinkerF522 searchDrinkerF525
def searchDrinkerF527 : Formula := .imp searchDrinkerF15 searchDrinkerF514
def searchDrinkerF528 : Formula := .imp searchDrinkerF499 searchDrinkerF527
def searchDrinkerF529 : Formula := .imp searchDrinkerF524 searchDrinkerF528
def searchDrinkerF530 : Formula := .imp searchDrinkerF483 searchDrinkerF529
def searchDrinkerF531 : Formula := .imp searchDrinkerF529 searchDrinkerF530
def searchDrinkerF532 : Formula := .imp searchDrinkerF483 searchDrinkerF528
def searchDrinkerF533 : Formula := .imp searchDrinkerF525 searchDrinkerF532
def searchDrinkerF534 : Formula := .imp searchDrinkerF530 searchDrinkerF533
def searchDrinkerF535 : Formula := .imp searchDrinkerF20 searchDrinkerF532
def searchDrinkerF536 : Formula := .imp searchDrinkerF532 searchDrinkerF535
def searchDrinkerF537 : Formula := .imp searchDrinkerF20 searchDrinkerF528
def searchDrinkerF538 : Formula := .imp searchDrinkerF485 searchDrinkerF537
def searchDrinkerF539 : Formula := .imp searchDrinkerF535 searchDrinkerF538
def searchDrinkerF540 : Formula := .imp searchDrinkerF20 searchDrinkerF527
def searchDrinkerF541 : Formula := .imp searchDrinkerF501 searchDrinkerF540
def searchDrinkerF542 : Formula := .imp searchDrinkerF537 searchDrinkerF541
def searchDrinkerF543 : Formula := .imp searchDrinkerF485 searchDrinkerF542
def searchDrinkerF544 : Formula := .imp searchDrinkerF542 searchDrinkerF543
def searchDrinkerF545 : Formula := .imp searchDrinkerF485 searchDrinkerF541
def searchDrinkerF546 : Formula := .imp searchDrinkerF538 searchDrinkerF545
def searchDrinkerF547 : Formula := .imp searchDrinkerF543 searchDrinkerF546
def searchDrinkerF548 : Formula := .imp searchDrinkerF23 searchDrinkerF545
def searchDrinkerF549 : Formula := .imp searchDrinkerF545 searchDrinkerF548
def searchDrinkerF550 : Formula := .imp searchDrinkerF23 searchDrinkerF541
def searchDrinkerF551 : Formula := .imp searchDrinkerF487 searchDrinkerF550
def searchDrinkerF552 : Formula := .imp searchDrinkerF548 searchDrinkerF551
def searchDrinkerF553 : Formula := .imp searchDrinkerF23 searchDrinkerF540
def searchDrinkerF554 : Formula := .imp searchDrinkerF503 searchDrinkerF553
def searchDrinkerF555 : Formula := .imp searchDrinkerF550 searchDrinkerF554
def searchDrinkerF556 : Formula := .imp searchDrinkerF487 searchDrinkerF555
def searchDrinkerF557 : Formula := .imp searchDrinkerF555 searchDrinkerF556
def searchDrinkerF558 : Formula := .imp searchDrinkerF487 searchDrinkerF554
def searchDrinkerF559 : Formula := .imp searchDrinkerF551 searchDrinkerF558
def searchDrinkerF560 : Formula := .imp searchDrinkerF556 searchDrinkerF559
def searchDrinkerF561 : Formula := .imp searchDrinkerF27 searchDrinkerF558
def searchDrinkerF562 : Formula := .imp searchDrinkerF558 searchDrinkerF561
def searchDrinkerF563 : Formula := .imp searchDrinkerF27 searchDrinkerF554
def searchDrinkerF564 : Formula := .imp searchDrinkerF489 searchDrinkerF563
def searchDrinkerF565 : Formula := .imp searchDrinkerF561 searchDrinkerF564
def searchDrinkerF566 : Formula := .imp searchDrinkerF27 searchDrinkerF553
def searchDrinkerF567 : Formula := .imp searchDrinkerF505 searchDrinkerF566
def searchDrinkerF568 : Formula := .imp searchDrinkerF563 searchDrinkerF567
def searchDrinkerF569 : Formula := .imp searchDrinkerF489 searchDrinkerF568
def searchDrinkerF570 : Formula := .imp searchDrinkerF568 searchDrinkerF569
def searchDrinkerF571 : Formula := .imp searchDrinkerF489 searchDrinkerF567
def searchDrinkerF572 : Formula := .imp searchDrinkerF564 searchDrinkerF571
def searchDrinkerF573 : Formula := .imp searchDrinkerF569 searchDrinkerF572
def searchDrinkerF574 : Formula := .imp searchDrinkerF9 searchDrinkerF49
def searchDrinkerF575 : Formula := .imp searchDrinkerF476 searchDrinkerF574
def searchDrinkerF576 : Formula := .imp searchDrinkerF162 searchDrinkerF575
def searchDrinkerF577 : Formula := .imp searchDrinkerF12 searchDrinkerF576
def searchDrinkerF578 : Formula := .imp searchDrinkerF576 searchDrinkerF577
def searchDrinkerF579 : Formula := .imp searchDrinkerF12 searchDrinkerF575
def searchDrinkerF580 : Formula := .imp searchDrinkerF175 searchDrinkerF579
def searchDrinkerF581 : Formula := .imp searchDrinkerF577 searchDrinkerF580
def searchDrinkerF582 : Formula := .imp searchDrinkerF12 searchDrinkerF574
def searchDrinkerF583 : Formula := .imp searchDrinkerF514 searchDrinkerF582
def searchDrinkerF584 : Formula := .imp searchDrinkerF579 searchDrinkerF583
def searchDrinkerF585 : Formula := .imp searchDrinkerF175 searchDrinkerF584
def searchDrinkerF586 : Formula := .imp searchDrinkerF584 searchDrinkerF585
def searchDrinkerF587 : Formula := .imp searchDrinkerF175 searchDrinkerF583
def searchDrinkerF588 : Formula := .imp searchDrinkerF580 searchDrinkerF587
def searchDrinkerF589 : Formula := .imp searchDrinkerF585 searchDrinkerF588
def searchDrinkerF590 : Formula := .imp searchDrinkerF15 searchDrinkerF587
def searchDrinkerF591 : Formula := .imp searchDrinkerF587 searchDrinkerF590
def searchDrinkerF592 : Formula := .imp searchDrinkerF15 searchDrinkerF583
def searchDrinkerF593 : Formula := .imp searchDrinkerF188 searchDrinkerF592
def searchDrinkerF594 : Formula := .imp searchDrinkerF590 searchDrinkerF593
def searchDrinkerF595 : Formula := .imp searchDrinkerF15 searchDrinkerF582
def searchDrinkerF596 : Formula := .imp searchDrinkerF527 searchDrinkerF595
def searchDrinkerF597 : Formula := .imp searchDrinkerF592 searchDrinkerF596
def searchDrinkerF598 : Formula := .imp searchDrinkerF188 searchDrinkerF597
def searchDrinkerF599 : Formula := .imp searchDrinkerF597 searchDrinkerF598
def searchDrinkerF600 : Formula := .imp searchDrinkerF188 searchDrinkerF596
def searchDrinkerF601 : Formula := .imp searchDrinkerF593 searchDrinkerF600
def searchDrinkerF602 : Formula := .imp searchDrinkerF598 searchDrinkerF601
def searchDrinkerF603 : Formula := .imp searchDrinkerF20 searchDrinkerF600
def searchDrinkerF604 : Formula := .imp searchDrinkerF600 searchDrinkerF603
def searchDrinkerF605 : Formula := .imp searchDrinkerF20 searchDrinkerF596
def searchDrinkerF606 : Formula := .imp searchDrinkerF201 searchDrinkerF605
def searchDrinkerF607 : Formula := .imp searchDrinkerF603 searchDrinkerF606
def searchDrinkerF608 : Formula := .imp searchDrinkerF20 searchDrinkerF595
def searchDrinkerF609 : Formula := .imp searchDrinkerF540 searchDrinkerF608
def searchDrinkerF610 : Formula := .imp searchDrinkerF605 searchDrinkerF609
def searchDrinkerF611 : Formula := .imp searchDrinkerF201 searchDrinkerF610
def searchDrinkerF612 : Formula := .imp searchDrinkerF610 searchDrinkerF611
def searchDrinkerF613 : Formula := .imp searchDrinkerF201 searchDrinkerF609
def searchDrinkerF614 : Formula := .imp searchDrinkerF606 searchDrinkerF613
def searchDrinkerF615 : Formula := .imp searchDrinkerF611 searchDrinkerF614
def searchDrinkerF616 : Formula := .imp searchDrinkerF23 searchDrinkerF613
def searchDrinkerF617 : Formula := .imp searchDrinkerF613 searchDrinkerF616
def searchDrinkerF618 : Formula := .imp searchDrinkerF23 searchDrinkerF609
def searchDrinkerF619 : Formula := .imp searchDrinkerF214 searchDrinkerF618
def searchDrinkerF620 : Formula := .imp searchDrinkerF616 searchDrinkerF619
def searchDrinkerF621 : Formula := .imp searchDrinkerF23 searchDrinkerF608
def searchDrinkerF622 : Formula := .imp searchDrinkerF553 searchDrinkerF621
def searchDrinkerF623 : Formula := .imp searchDrinkerF618 searchDrinkerF622
def searchDrinkerF624 : Formula := .imp searchDrinkerF214 searchDrinkerF623
def searchDrinkerF625 : Formula := .imp searchDrinkerF623 searchDrinkerF624
def searchDrinkerF626 : Formula := .imp searchDrinkerF214 searchDrinkerF622
def searchDrinkerF627 : Formula := .imp searchDrinkerF619 searchDrinkerF626
def searchDrinkerF628 : Formula := .imp searchDrinkerF624 searchDrinkerF627
def searchDrinkerF629 : Formula := .imp searchDrinkerF27 searchDrinkerF626
def searchDrinkerF630 : Formula := .imp searchDrinkerF626 searchDrinkerF629
def searchDrinkerF631 : Formula := .imp searchDrinkerF27 searchDrinkerF622
def searchDrinkerF632 : Formula := .imp searchDrinkerF227 searchDrinkerF631
def searchDrinkerF633 : Formula := .imp searchDrinkerF629 searchDrinkerF632
def searchDrinkerF634 : Formula := .imp searchDrinkerF27 searchDrinkerF621
def searchDrinkerF635 : Formula := .imp searchDrinkerF566 searchDrinkerF634
def searchDrinkerF636 : Formula := .imp searchDrinkerF631 searchDrinkerF635
def searchDrinkerF637 : Formula := .imp searchDrinkerF227 searchDrinkerF636
def searchDrinkerF638 : Formula := .imp searchDrinkerF636 searchDrinkerF637
def searchDrinkerF639 : Formula := .imp searchDrinkerF227 searchDrinkerF635
def searchDrinkerF640 : Formula := .imp searchDrinkerF632 searchDrinkerF639
def searchDrinkerF641 : Formula := .imp searchDrinkerF637 searchDrinkerF640
def searchDrinkerF642 : Formula := .imp searchDrinkerF23 searchDrinkerF9
def searchDrinkerF643 : Formula := .imp searchDrinkerF12 searchDrinkerF642
def searchDrinkerF644 : Formula := .imp searchDrinkerF642 searchDrinkerF643
def searchDrinkerF645 : Formula := .imp searchDrinkerF15 searchDrinkerF643
def searchDrinkerF646 : Formula := .imp searchDrinkerF643 searchDrinkerF645
def searchDrinkerF647 : Formula := .imp searchDrinkerF20 searchDrinkerF645
def searchDrinkerF648 : Formula := .imp searchDrinkerF645 searchDrinkerF647
def searchDrinkerF649 : Formula := .imp searchDrinkerF23 searchDrinkerF647
def searchDrinkerF650 : Formula := .imp searchDrinkerF647 searchDrinkerF649
def searchDrinkerF651 : Formula := .imp searchDrinkerF27 searchDrinkerF649
def searchDrinkerF652 : Formula := .imp searchDrinkerF649 searchDrinkerF651
def searchDrinkerF653 : Formula := .imp searchDrinkerF12 searchDrinkerF23
def searchDrinkerF654 : Formula := .imp searchDrinkerF23 searchDrinkerF653
def searchDrinkerF655 : Formula := .imp searchDrinkerF15 searchDrinkerF653
def searchDrinkerF656 : Formula := .imp searchDrinkerF653 searchDrinkerF655
def searchDrinkerF657 : Formula := .imp searchDrinkerF23 searchDrinkerF656
def searchDrinkerF658 : Formula := .imp searchDrinkerF656 searchDrinkerF657
def searchDrinkerF659 : Formula := .imp searchDrinkerF23 searchDrinkerF655
def searchDrinkerF660 : Formula := .imp searchDrinkerF654 searchDrinkerF659
def searchDrinkerF661 : Formula := .imp searchDrinkerF657 searchDrinkerF660
def searchDrinkerF662 : Formula := .imp searchDrinkerF20 searchDrinkerF655
def searchDrinkerF663 : Formula := .imp searchDrinkerF655 searchDrinkerF662
def searchDrinkerF664 : Formula := .imp searchDrinkerF23 searchDrinkerF663
def searchDrinkerF665 : Formula := .imp searchDrinkerF663 searchDrinkerF664
def searchDrinkerF666 : Formula := .imp searchDrinkerF23 searchDrinkerF662
def searchDrinkerF667 : Formula := .imp searchDrinkerF659 searchDrinkerF666
def searchDrinkerF668 : Formula := .imp searchDrinkerF664 searchDrinkerF667
def searchDrinkerF669 : Formula := .imp searchDrinkerF27 searchDrinkerF666
def searchDrinkerF670 : Formula := .imp searchDrinkerF666 searchDrinkerF669
def searchDrinkerF671 : Formula := .imp searchDrinkerF653 searchDrinkerF420
def searchDrinkerF672 : Formula := .imp searchDrinkerF643 searchDrinkerF671
def searchDrinkerF673 : Formula := .imp searchDrinkerF15 searchDrinkerF672
def searchDrinkerF674 : Formula := .imp searchDrinkerF672 searchDrinkerF673
def searchDrinkerF675 : Formula := .imp searchDrinkerF15 searchDrinkerF671
def searchDrinkerF676 : Formula := .imp searchDrinkerF645 searchDrinkerF675
def searchDrinkerF677 : Formula := .imp searchDrinkerF673 searchDrinkerF676
def searchDrinkerF678 : Formula := .imp searchDrinkerF15 searchDrinkerF420
def searchDrinkerF679 : Formula := .imp searchDrinkerF655 searchDrinkerF678
def searchDrinkerF680 : Formula := .imp searchDrinkerF675 searchDrinkerF679
def searchDrinkerF681 : Formula := .imp searchDrinkerF645 searchDrinkerF680
def searchDrinkerF682 : Formula := .imp searchDrinkerF680 searchDrinkerF681
def searchDrinkerF683 : Formula := .imp searchDrinkerF645 searchDrinkerF679
def searchDrinkerF684 : Formula := .imp searchDrinkerF676 searchDrinkerF683
def searchDrinkerF685 : Formula := .imp searchDrinkerF681 searchDrinkerF684
def searchDrinkerF686 : Formula := .imp searchDrinkerF20 searchDrinkerF683
def searchDrinkerF687 : Formula := .imp searchDrinkerF683 searchDrinkerF686
def searchDrinkerF688 : Formula := .imp searchDrinkerF20 searchDrinkerF679
def searchDrinkerF689 : Formula := .imp searchDrinkerF647 searchDrinkerF688
def searchDrinkerF690 : Formula := .imp searchDrinkerF686 searchDrinkerF689
def searchDrinkerF691 : Formula := .imp searchDrinkerF20 searchDrinkerF678
def searchDrinkerF692 : Formula := .imp searchDrinkerF662 searchDrinkerF691
def searchDrinkerF693 : Formula := .imp searchDrinkerF688 searchDrinkerF692
def searchDrinkerF694 : Formula := .imp searchDrinkerF647 searchDrinkerF693
def searchDrinkerF695 : Formula := .imp searchDrinkerF693 searchDrinkerF694
def searchDrinkerF696 : Formula := .imp searchDrinkerF647 searchDrinkerF692
def searchDrinkerF697 : Formula := .imp searchDrinkerF689 searchDrinkerF696
def searchDrinkerF698 : Formula := .imp searchDrinkerF694 searchDrinkerF697
def searchDrinkerF699 : Formula := .imp searchDrinkerF23 searchDrinkerF696
def searchDrinkerF700 : Formula := .imp searchDrinkerF696 searchDrinkerF699
def searchDrinkerF701 : Formula := .imp searchDrinkerF23 searchDrinkerF692
def searchDrinkerF702 : Formula := .imp searchDrinkerF649 searchDrinkerF701
def searchDrinkerF703 : Formula := .imp searchDrinkerF699 searchDrinkerF702
def searchDrinkerF704 : Formula := .imp searchDrinkerF23 searchDrinkerF691
def searchDrinkerF705 : Formula := .imp searchDrinkerF666 searchDrinkerF704
def searchDrinkerF706 : Formula := .imp searchDrinkerF701 searchDrinkerF705
def searchDrinkerF707 : Formula := .imp searchDrinkerF649 searchDrinkerF706
def searchDrinkerF708 : Formula := .imp searchDrinkerF706 searchDrinkerF707
def searchDrinkerF709 : Formula := .imp searchDrinkerF649 searchDrinkerF705
def searchDrinkerF710 : Formula := .imp searchDrinkerF702 searchDrinkerF709
def searchDrinkerF711 : Formula := .imp searchDrinkerF707 searchDrinkerF710
def searchDrinkerF712 : Formula := .imp searchDrinkerF27 searchDrinkerF709
def searchDrinkerF713 : Formula := .imp searchDrinkerF709 searchDrinkerF712
def searchDrinkerF714 : Formula := .imp searchDrinkerF27 searchDrinkerF705
def searchDrinkerF715 : Formula := .imp searchDrinkerF651 searchDrinkerF714
def searchDrinkerF716 : Formula := .imp searchDrinkerF712 searchDrinkerF715
def searchDrinkerF717 : Formula := .imp searchDrinkerF27 searchDrinkerF704
def searchDrinkerF718 : Formula := .imp searchDrinkerF669 searchDrinkerF717
def searchDrinkerF719 : Formula := .imp searchDrinkerF714 searchDrinkerF718
def searchDrinkerF720 : Formula := .imp searchDrinkerF651 searchDrinkerF719
def searchDrinkerF721 : Formula := .imp searchDrinkerF719 searchDrinkerF720
def searchDrinkerF722 : Formula := .imp searchDrinkerF651 searchDrinkerF718
def searchDrinkerF723 : Formula := .imp searchDrinkerF715 searchDrinkerF722
def searchDrinkerF724 : Formula := .imp searchDrinkerF720 searchDrinkerF723
def searchDrinkerF725 : Formula := .imp searchDrinkerF420 searchDrinkerF451
def searchDrinkerF726 : Formula := .imp searchDrinkerF582 searchDrinkerF725
def searchDrinkerF727 : Formula := .imp searchDrinkerF15 searchDrinkerF726
def searchDrinkerF728 : Formula := .imp searchDrinkerF726 searchDrinkerF727
def searchDrinkerF729 : Formula := .imp searchDrinkerF15 searchDrinkerF725
def searchDrinkerF730 : Formula := .imp searchDrinkerF595 searchDrinkerF729
def searchDrinkerF731 : Formula := .imp searchDrinkerF727 searchDrinkerF730
def searchDrinkerF732 : Formula := .imp searchDrinkerF15 searchDrinkerF451
def searchDrinkerF733 : Formula := .imp searchDrinkerF678 searchDrinkerF732
def searchDrinkerF734 : Formula := .imp searchDrinkerF729 searchDrinkerF733
def searchDrinkerF735 : Formula := .imp searchDrinkerF595 searchDrinkerF734
def searchDrinkerF736 : Formula := .imp searchDrinkerF734 searchDrinkerF735
def searchDrinkerF737 : Formula := .imp searchDrinkerF595 searchDrinkerF733
def searchDrinkerF738 : Formula := .imp searchDrinkerF730 searchDrinkerF737
def searchDrinkerF739 : Formula := .imp searchDrinkerF735 searchDrinkerF738
def searchDrinkerF740 : Formula := .imp searchDrinkerF20 searchDrinkerF737
def searchDrinkerF741 : Formula := .imp searchDrinkerF737 searchDrinkerF740
def searchDrinkerF742 : Formula := .imp searchDrinkerF20 searchDrinkerF733
def searchDrinkerF743 : Formula := .imp searchDrinkerF608 searchDrinkerF742
def searchDrinkerF744 : Formula := .imp searchDrinkerF740 searchDrinkerF743
def searchDrinkerF745 : Formula := .imp searchDrinkerF20 searchDrinkerF732
def searchDrinkerF746 : Formula := .imp searchDrinkerF691 searchDrinkerF745
def searchDrinkerF747 : Formula := .imp searchDrinkerF742 searchDrinkerF746
def searchDrinkerF748 : Formula := .imp searchDrinkerF608 searchDrinkerF747
def searchDrinkerF749 : Formula := .imp searchDrinkerF747 searchDrinkerF748
def searchDrinkerF750 : Formula := .imp searchDrinkerF608 searchDrinkerF746
def searchDrinkerF751 : Formula := .imp searchDrinkerF743 searchDrinkerF750
def searchDrinkerF752 : Formula := .imp searchDrinkerF748 searchDrinkerF751
def searchDrinkerF753 : Formula := .imp searchDrinkerF23 searchDrinkerF750
def searchDrinkerF754 : Formula := .imp searchDrinkerF750 searchDrinkerF753
def searchDrinkerF755 : Formula := .imp searchDrinkerF23 searchDrinkerF746
def searchDrinkerF756 : Formula := .imp searchDrinkerF621 searchDrinkerF755
def searchDrinkerF757 : Formula := .imp searchDrinkerF753 searchDrinkerF756
def searchDrinkerF758 : Formula := .imp searchDrinkerF23 searchDrinkerF745
def searchDrinkerF759 : Formula := .imp searchDrinkerF704 searchDrinkerF758
def searchDrinkerF760 : Formula := .imp searchDrinkerF755 searchDrinkerF759
def searchDrinkerF761 : Formula := .imp searchDrinkerF621 searchDrinkerF760
def searchDrinkerF762 : Formula := .imp searchDrinkerF760 searchDrinkerF761
def searchDrinkerF763 : Formula := .imp searchDrinkerF621 searchDrinkerF759
def searchDrinkerF764 : Formula := .imp searchDrinkerF756 searchDrinkerF763
def searchDrinkerF765 : Formula := .imp searchDrinkerF761 searchDrinkerF764
def searchDrinkerF766 : Formula := .imp searchDrinkerF27 searchDrinkerF763
def searchDrinkerF767 : Formula := .imp searchDrinkerF763 searchDrinkerF766
def searchDrinkerF768 : Formula := .imp searchDrinkerF27 searchDrinkerF759
def searchDrinkerF769 : Formula := .imp searchDrinkerF634 searchDrinkerF768
def searchDrinkerF770 : Formula := .imp searchDrinkerF766 searchDrinkerF769
def searchDrinkerF771 : Formula := .imp searchDrinkerF27 searchDrinkerF758
def searchDrinkerF772 : Formula := .imp searchDrinkerF717 searchDrinkerF771
def searchDrinkerF773 : Formula := .imp searchDrinkerF768 searchDrinkerF772
def searchDrinkerF774 : Formula := .imp searchDrinkerF634 searchDrinkerF773
def searchDrinkerF775 : Formula := .imp searchDrinkerF773 searchDrinkerF774
def searchDrinkerF776 : Formula := .imp searchDrinkerF634 searchDrinkerF772
def searchDrinkerF777 : Formula := .imp searchDrinkerF769 searchDrinkerF776
def searchDrinkerF778 : Formula := .imp searchDrinkerF774 searchDrinkerF777
def searchDrinkerF779 : Formula := .imp searchDrinkerF15 searchDrinkerF468
def searchDrinkerF780 : Formula := .imp searchDrinkerF468 searchDrinkerF779
def searchDrinkerF781 : Formula := .imp searchDrinkerF20 searchDrinkerF779
def searchDrinkerF782 : Formula := .imp searchDrinkerF779 searchDrinkerF781
def searchDrinkerF783 : Formula := .imp searchDrinkerF23 searchDrinkerF781
def searchDrinkerF784 : Formula := .imp searchDrinkerF781 searchDrinkerF783
def searchDrinkerF785 : Formula := .imp searchDrinkerF27 searchDrinkerF783
def searchDrinkerF786 : Formula := .imp searchDrinkerF783 searchDrinkerF785
def searchDrinkerF787 : Formula := .imp searchDrinkerF15 searchDrinkerF467
def searchDrinkerF788 : Formula := .imp searchDrinkerF732 searchDrinkerF787
def searchDrinkerF789 : Formula := .imp searchDrinkerF779 searchDrinkerF788
def searchDrinkerF790 : Formula := .imp searchDrinkerF20 searchDrinkerF789
def searchDrinkerF791 : Formula := .imp searchDrinkerF789 searchDrinkerF790
def searchDrinkerF792 : Formula := .imp searchDrinkerF20 searchDrinkerF788
def searchDrinkerF793 : Formula := .imp searchDrinkerF781 searchDrinkerF792
def searchDrinkerF794 : Formula := .imp searchDrinkerF790 searchDrinkerF793
def searchDrinkerF795 : Formula := .imp searchDrinkerF20 searchDrinkerF787
def searchDrinkerF796 : Formula := .imp searchDrinkerF745 searchDrinkerF795
def searchDrinkerF797 : Formula := .imp searchDrinkerF792 searchDrinkerF796
def searchDrinkerF798 : Formula := .imp searchDrinkerF781 searchDrinkerF797
def searchDrinkerF799 : Formula := .imp searchDrinkerF797 searchDrinkerF798
def searchDrinkerF800 : Formula := .imp searchDrinkerF781 searchDrinkerF796
def searchDrinkerF801 : Formula := .imp searchDrinkerF793 searchDrinkerF800
def searchDrinkerF802 : Formula := .imp searchDrinkerF798 searchDrinkerF801
def searchDrinkerF803 : Formula := .imp searchDrinkerF23 searchDrinkerF800
def searchDrinkerF804 : Formula := .imp searchDrinkerF800 searchDrinkerF803
def searchDrinkerF805 : Formula := .imp searchDrinkerF23 searchDrinkerF796
def searchDrinkerF806 : Formula := .imp searchDrinkerF783 searchDrinkerF805
def searchDrinkerF807 : Formula := .imp searchDrinkerF803 searchDrinkerF806
def searchDrinkerF808 : Formula := .imp searchDrinkerF23 searchDrinkerF795
def searchDrinkerF809 : Formula := .imp searchDrinkerF758 searchDrinkerF808
def searchDrinkerF810 : Formula := .imp searchDrinkerF805 searchDrinkerF809
def searchDrinkerF811 : Formula := .imp searchDrinkerF783 searchDrinkerF810
def searchDrinkerF812 : Formula := .imp searchDrinkerF810 searchDrinkerF811
def searchDrinkerF813 : Formula := .imp searchDrinkerF783 searchDrinkerF809
def searchDrinkerF814 : Formula := .imp searchDrinkerF806 searchDrinkerF813
def searchDrinkerF815 : Formula := .imp searchDrinkerF811 searchDrinkerF814
def searchDrinkerF816 : Formula := .imp searchDrinkerF27 searchDrinkerF813
def searchDrinkerF817 : Formula := .imp searchDrinkerF813 searchDrinkerF816
def searchDrinkerF818 : Formula := .imp searchDrinkerF27 searchDrinkerF809
def searchDrinkerF819 : Formula := .imp searchDrinkerF785 searchDrinkerF818
def searchDrinkerF820 : Formula := .imp searchDrinkerF816 searchDrinkerF819
def searchDrinkerF821 : Formula := .imp searchDrinkerF27 searchDrinkerF808
def searchDrinkerF822 : Formula := .imp searchDrinkerF771 searchDrinkerF821
def searchDrinkerF823 : Formula := .imp searchDrinkerF818 searchDrinkerF822
def searchDrinkerF824 : Formula := .imp searchDrinkerF785 searchDrinkerF823
def searchDrinkerF825 : Formula := .imp searchDrinkerF823 searchDrinkerF824
def searchDrinkerF826 : Formula := .imp searchDrinkerF785 searchDrinkerF822
def searchDrinkerF827 : Formula := .imp searchDrinkerF819 searchDrinkerF826
def searchDrinkerF828 : Formula := .imp searchDrinkerF824 searchDrinkerF827
def searchDrinkerF829 : Formula := .imp searchDrinkerF15 searchDrinkerF48
def searchDrinkerF830 : Formula := .imp searchDrinkerF48 searchDrinkerF829
def searchDrinkerF831 : Formula := .imp searchDrinkerF20 searchDrinkerF829
def searchDrinkerF832 : Formula := .imp searchDrinkerF829 searchDrinkerF831
def searchDrinkerF833 : Formula := .imp searchDrinkerF23 searchDrinkerF831
def searchDrinkerF834 : Formula := .imp searchDrinkerF831 searchDrinkerF833
def searchDrinkerF835 : Formula := .imp searchDrinkerF27 searchDrinkerF833
def searchDrinkerF836 : Formula := .imp searchDrinkerF833 searchDrinkerF835
def searchDrinkerF837 : Formula := .imp searchDrinkerF829 searchDrinkerF235
def searchDrinkerF838 : Formula := .imp searchDrinkerF787 searchDrinkerF837
def searchDrinkerF839 : Formula := .imp searchDrinkerF20 searchDrinkerF838
def searchDrinkerF840 : Formula := .imp searchDrinkerF838 searchDrinkerF839
def searchDrinkerF841 : Formula := .imp searchDrinkerF20 searchDrinkerF837
def searchDrinkerF842 : Formula := .imp searchDrinkerF795 searchDrinkerF841
def searchDrinkerF843 : Formula := .imp searchDrinkerF839 searchDrinkerF842
def searchDrinkerF844 : Formula := .imp searchDrinkerF20 searchDrinkerF235
def searchDrinkerF845 : Formula := .imp searchDrinkerF831 searchDrinkerF844
def searchDrinkerF846 : Formula := .imp searchDrinkerF841 searchDrinkerF845
def searchDrinkerF847 : Formula := .imp searchDrinkerF795 searchDrinkerF846
def searchDrinkerF848 : Formula := .imp searchDrinkerF846 searchDrinkerF847
def searchDrinkerF849 : Formula := .imp searchDrinkerF795 searchDrinkerF845
def searchDrinkerF850 : Formula := .imp searchDrinkerF842 searchDrinkerF849
def searchDrinkerF851 : Formula := .imp searchDrinkerF847 searchDrinkerF850
def searchDrinkerF852 : Formula := .imp searchDrinkerF23 searchDrinkerF849
def searchDrinkerF853 : Formula := .imp searchDrinkerF849 searchDrinkerF852
def searchDrinkerF854 : Formula := .imp searchDrinkerF23 searchDrinkerF845
def searchDrinkerF855 : Formula := .imp searchDrinkerF808 searchDrinkerF854
def searchDrinkerF856 : Formula := .imp searchDrinkerF852 searchDrinkerF855
def searchDrinkerF857 : Formula := .imp searchDrinkerF23 searchDrinkerF844
def searchDrinkerF858 : Formula := .imp searchDrinkerF833 searchDrinkerF857
def searchDrinkerF859 : Formula := .imp searchDrinkerF854 searchDrinkerF858
def searchDrinkerF860 : Formula := .imp searchDrinkerF808 searchDrinkerF859
def searchDrinkerF861 : Formula := .imp searchDrinkerF859 searchDrinkerF860
def searchDrinkerF862 : Formula := .imp searchDrinkerF808 searchDrinkerF858
def searchDrinkerF863 : Formula := .imp searchDrinkerF855 searchDrinkerF862
def searchDrinkerF864 : Formula := .imp searchDrinkerF860 searchDrinkerF863
def searchDrinkerF865 : Formula := .imp searchDrinkerF27 searchDrinkerF862
def searchDrinkerF866 : Formula := .imp searchDrinkerF862 searchDrinkerF865
def searchDrinkerF867 : Formula := .imp searchDrinkerF27 searchDrinkerF858
def searchDrinkerF868 : Formula := .imp searchDrinkerF821 searchDrinkerF867
def searchDrinkerF869 : Formula := .imp searchDrinkerF865 searchDrinkerF868
def searchDrinkerF870 : Formula := .imp searchDrinkerF27 searchDrinkerF857
def searchDrinkerF871 : Formula := .imp searchDrinkerF835 searchDrinkerF870
def searchDrinkerF872 : Formula := .imp searchDrinkerF867 searchDrinkerF871
def searchDrinkerF873 : Formula := .imp searchDrinkerF821 searchDrinkerF872
def searchDrinkerF874 : Formula := .imp searchDrinkerF872 searchDrinkerF873
def searchDrinkerF875 : Formula := .imp searchDrinkerF821 searchDrinkerF871
def searchDrinkerF876 : Formula := .imp searchDrinkerF868 searchDrinkerF875
def searchDrinkerF877 : Formula := .imp searchDrinkerF873 searchDrinkerF876
def searchDrinkerF878 : Formula := .all searchDrinkerF870
def searchDrinkerF879 : Formula := .all searchDrinkerF857
def searchDrinkerF880 : Formula := .imp searchDrinkerF27 searchDrinkerF879
def searchDrinkerF881 : Formula := .imp searchDrinkerF878 searchDrinkerF880
def searchDrinkerF882 : Formula := .all searchDrinkerF844
def searchDrinkerF883 : Formula := .imp searchDrinkerF23 searchDrinkerF882
def searchDrinkerF884 : Formula := .imp searchDrinkerF879 searchDrinkerF883
def searchDrinkerF885 : Formula := .all searchDrinkerF235
def searchDrinkerF886 : Formula := .imp searchDrinkerF9 searchDrinkerF885
def searchDrinkerF887 : Formula := .imp searchDrinkerF882 searchDrinkerF886
def searchDrinkerF888 : Formula := .imp searchDrinkerF15 searchDrinkerF7
def searchDrinkerF889 : Formula := .imp searchDrinkerF885 searchDrinkerF888
def searchDrinkerF890 : Formula := .imp searchDrinkerF9 searchDrinkerF889
def searchDrinkerF891 : Formula := .imp searchDrinkerF889 searchDrinkerF890
def searchDrinkerF892 : Formula := .imp searchDrinkerF9 searchDrinkerF888
def searchDrinkerF893 : Formula := .imp searchDrinkerF886 searchDrinkerF892
def searchDrinkerF894 : Formula := .imp searchDrinkerF890 searchDrinkerF893
def searchDrinkerF895 : Formula := .imp searchDrinkerF882 searchDrinkerF893
def searchDrinkerF896 : Formula := .imp searchDrinkerF893 searchDrinkerF895
def searchDrinkerF897 : Formula := .imp searchDrinkerF882 searchDrinkerF892
def searchDrinkerF898 : Formula := .imp searchDrinkerF887 searchDrinkerF897
def searchDrinkerF899 : Formula := .imp searchDrinkerF895 searchDrinkerF898
def searchDrinkerF900 : Formula := .imp searchDrinkerF23 searchDrinkerF897
def searchDrinkerF901 : Formula := .imp searchDrinkerF897 searchDrinkerF900
def searchDrinkerF902 : Formula := .imp searchDrinkerF23 searchDrinkerF892
def searchDrinkerF903 : Formula := .imp searchDrinkerF883 searchDrinkerF902
def searchDrinkerF904 : Formula := .imp searchDrinkerF900 searchDrinkerF903
def searchDrinkerF905 : Formula := .imp searchDrinkerF879 searchDrinkerF903
def searchDrinkerF906 : Formula := .imp searchDrinkerF903 searchDrinkerF905
def searchDrinkerF907 : Formula := .imp searchDrinkerF879 searchDrinkerF902
def searchDrinkerF908 : Formula := .imp searchDrinkerF884 searchDrinkerF907
def searchDrinkerF909 : Formula := .imp searchDrinkerF905 searchDrinkerF908
def searchDrinkerF910 : Formula := .imp searchDrinkerF27 searchDrinkerF907
def searchDrinkerF911 : Formula := .imp searchDrinkerF907 searchDrinkerF910
def searchDrinkerF912 : Formula := .imp searchDrinkerF27 searchDrinkerF902
def searchDrinkerF913 : Formula := .imp searchDrinkerF880 searchDrinkerF912
def searchDrinkerF914 : Formula := .imp searchDrinkerF910 searchDrinkerF913
def searchDrinkerF915 : Formula := .imp searchDrinkerF878 searchDrinkerF913
def searchDrinkerF916 : Formula := .imp searchDrinkerF913 searchDrinkerF915
def searchDrinkerF917 : Formula := .imp searchDrinkerF878 searchDrinkerF912
def searchDrinkerF918 : Formula := .imp searchDrinkerF881 searchDrinkerF917
def searchDrinkerF919 : Formula := .imp searchDrinkerF915 searchDrinkerF918
def searchDrinkerF920 : Formula := .imp searchDrinkerF15 searchDrinkerF15
def searchDrinkerF921 : Formula := .imp searchDrinkerF920 searchDrinkerF15
def searchDrinkerF922 : Formula := .imp searchDrinkerF15 searchDrinkerF921
def searchDrinkerF923 : Formula := .imp searchDrinkerF15 searchDrinkerF920
def searchDrinkerF924 : Formula := .imp searchDrinkerF923 searchDrinkerF920
def searchDrinkerF925 : Formula := .imp searchDrinkerF922 searchDrinkerF924
def searchDrinkerF926 : Formula := .imp searchDrinkerF9 searchDrinkerF920
def searchDrinkerF927 : Formula := .imp searchDrinkerF920 searchDrinkerF926
def searchDrinkerF928 : Formula := .imp searchDrinkerF23 searchDrinkerF926
def searchDrinkerF929 : Formula := .imp searchDrinkerF926 searchDrinkerF928
def searchDrinkerF930 : Formula := .imp searchDrinkerF27 searchDrinkerF928
def searchDrinkerF931 : Formula := .imp searchDrinkerF928 searchDrinkerF930
def searchDrinkerF932 : Formula := .imp searchDrinkerF50 searchDrinkerF15
def searchDrinkerF933 : Formula := .imp searchDrinkerF15 searchDrinkerF932
def searchDrinkerF934 : Formula := .imp searchDrinkerF7 searchDrinkerF49
def searchDrinkerF935 : Formula := .imp searchDrinkerF932 searchDrinkerF934
def searchDrinkerF936 : Formula := .imp searchDrinkerF15 searchDrinkerF935
def searchDrinkerF937 : Formula := .imp searchDrinkerF935 searchDrinkerF936
def searchDrinkerF938 : Formula := .imp searchDrinkerF15 searchDrinkerF934
def searchDrinkerF939 : Formula := .imp searchDrinkerF933 searchDrinkerF938
def searchDrinkerF940 : Formula := .imp searchDrinkerF936 searchDrinkerF939
def searchDrinkerF941 : Formula := .imp searchDrinkerF15 searchDrinkerF938
def searchDrinkerF942 : Formula := .imp searchDrinkerF938 searchDrinkerF941
def searchDrinkerF943 : Formula := .imp searchDrinkerF9 searchDrinkerF941
def searchDrinkerF944 : Formula := .imp searchDrinkerF941 searchDrinkerF943
def searchDrinkerF945 : Formula := .imp searchDrinkerF23 searchDrinkerF943
def searchDrinkerF946 : Formula := .imp searchDrinkerF943 searchDrinkerF945
def searchDrinkerF947 : Formula := .imp searchDrinkerF27 searchDrinkerF945
def searchDrinkerF948 : Formula := .imp searchDrinkerF945 searchDrinkerF947
def searchDrinkerF949 : Formula := .imp searchDrinkerF920 searchDrinkerF938
def searchDrinkerF950 : Formula := .imp searchDrinkerF941 searchDrinkerF949
def searchDrinkerF951 : Formula := .imp searchDrinkerF9 searchDrinkerF950
def searchDrinkerF952 : Formula := .imp searchDrinkerF950 searchDrinkerF951
def searchDrinkerF953 : Formula := .imp searchDrinkerF9 searchDrinkerF949
def searchDrinkerF954 : Formula := .imp searchDrinkerF943 searchDrinkerF953
def searchDrinkerF955 : Formula := .imp searchDrinkerF951 searchDrinkerF954
def searchDrinkerF956 : Formula := .imp searchDrinkerF9 searchDrinkerF938
def searchDrinkerF957 : Formula := .imp searchDrinkerF926 searchDrinkerF956
def searchDrinkerF958 : Formula := .imp searchDrinkerF953 searchDrinkerF957
def searchDrinkerF959 : Formula := .imp searchDrinkerF943 searchDrinkerF958
def searchDrinkerF960 : Formula := .imp searchDrinkerF958 searchDrinkerF959
def searchDrinkerF961 : Formula := .imp searchDrinkerF943 searchDrinkerF957
def searchDrinkerF962 : Formula := .imp searchDrinkerF954 searchDrinkerF961
def searchDrinkerF963 : Formula := .imp searchDrinkerF959 searchDrinkerF962
def searchDrinkerF964 : Formula := .imp searchDrinkerF23 searchDrinkerF961
def searchDrinkerF965 : Formula := .imp searchDrinkerF961 searchDrinkerF964
def searchDrinkerF966 : Formula := .imp searchDrinkerF23 searchDrinkerF957
def searchDrinkerF967 : Formula := .imp searchDrinkerF945 searchDrinkerF966
def searchDrinkerF968 : Formula := .imp searchDrinkerF964 searchDrinkerF967
def searchDrinkerF969 : Formula := .imp searchDrinkerF23 searchDrinkerF956
def searchDrinkerF970 : Formula := .imp searchDrinkerF928 searchDrinkerF969
def searchDrinkerF971 : Formula := .imp searchDrinkerF966 searchDrinkerF970
def searchDrinkerF972 : Formula := .imp searchDrinkerF945 searchDrinkerF971
def searchDrinkerF973 : Formula := .imp searchDrinkerF971 searchDrinkerF972
def searchDrinkerF974 : Formula := .imp searchDrinkerF945 searchDrinkerF970
def searchDrinkerF975 : Formula := .imp searchDrinkerF967 searchDrinkerF974
def searchDrinkerF976 : Formula := .imp searchDrinkerF972 searchDrinkerF975
def searchDrinkerF977 : Formula := .imp searchDrinkerF27 searchDrinkerF974
def searchDrinkerF978 : Formula := .imp searchDrinkerF974 searchDrinkerF977
def searchDrinkerF979 : Formula := .imp searchDrinkerF27 searchDrinkerF970
def searchDrinkerF980 : Formula := .imp searchDrinkerF947 searchDrinkerF979
def searchDrinkerF981 : Formula := .imp searchDrinkerF977 searchDrinkerF980
def searchDrinkerF982 : Formula := .imp searchDrinkerF27 searchDrinkerF969
def searchDrinkerF983 : Formula := .imp searchDrinkerF930 searchDrinkerF982
def searchDrinkerF984 : Formula := .imp searchDrinkerF979 searchDrinkerF983
def searchDrinkerF985 : Formula := .imp searchDrinkerF947 searchDrinkerF984
def searchDrinkerF986 : Formula := .imp searchDrinkerF984 searchDrinkerF985
def searchDrinkerF987 : Formula := .imp searchDrinkerF947 searchDrinkerF983
def searchDrinkerF988 : Formula := .imp searchDrinkerF980 searchDrinkerF987
def searchDrinkerF989 : Formula := .imp searchDrinkerF985 searchDrinkerF988
def searchDrinkerF990 : Formula := .imp searchDrinkerF888 searchDrinkerF302
def searchDrinkerF991 : Formula := .imp searchDrinkerF938 searchDrinkerF990
def searchDrinkerF992 : Formula := .imp searchDrinkerF9 searchDrinkerF991
def searchDrinkerF993 : Formula := .imp searchDrinkerF991 searchDrinkerF992
def searchDrinkerF994 : Formula := .imp searchDrinkerF9 searchDrinkerF990
def searchDrinkerF995 : Formula := .imp searchDrinkerF956 searchDrinkerF994
def searchDrinkerF996 : Formula := .imp searchDrinkerF992 searchDrinkerF995
def searchDrinkerF997 : Formula := .imp searchDrinkerF9 searchDrinkerF302
def searchDrinkerF998 : Formula := .imp searchDrinkerF892 searchDrinkerF997
def searchDrinkerF999 : Formula := .imp searchDrinkerF994 searchDrinkerF998
def searchDrinkerF1000 : Formula := .imp searchDrinkerF956 searchDrinkerF999
def searchDrinkerF1001 : Formula := .imp searchDrinkerF999 searchDrinkerF1000
def searchDrinkerF1002 : Formula := .imp searchDrinkerF956 searchDrinkerF998
def searchDrinkerF1003 : Formula := .imp searchDrinkerF995 searchDrinkerF1002
def searchDrinkerF1004 : Formula := .imp searchDrinkerF1000 searchDrinkerF1003
def searchDrinkerF1005 : Formula := .imp searchDrinkerF23 searchDrinkerF1002
def searchDrinkerF1006 : Formula := .imp searchDrinkerF1002 searchDrinkerF1005
def searchDrinkerF1007 : Formula := .imp searchDrinkerF23 searchDrinkerF998
def searchDrinkerF1008 : Formula := .imp searchDrinkerF969 searchDrinkerF1007
def searchDrinkerF1009 : Formula := .imp searchDrinkerF1005 searchDrinkerF1008
def searchDrinkerF1010 : Formula := .imp searchDrinkerF23 searchDrinkerF997
def searchDrinkerF1011 : Formula := .imp searchDrinkerF902 searchDrinkerF1010
def searchDrinkerF1012 : Formula := .imp searchDrinkerF1007 searchDrinkerF1011
def searchDrinkerF1013 : Formula := .imp searchDrinkerF969 searchDrinkerF1012
def searchDrinkerF1014 : Formula := .imp searchDrinkerF1012 searchDrinkerF1013
def searchDrinkerF1015 : Formula := .imp searchDrinkerF969 searchDrinkerF1011
def searchDrinkerF1016 : Formula := .imp searchDrinkerF1008 searchDrinkerF1015
def searchDrinkerF1017 : Formula := .imp searchDrinkerF1013 searchDrinkerF1016
def searchDrinkerF1018 : Formula := .imp searchDrinkerF27 searchDrinkerF1015
def searchDrinkerF1019 : Formula := .imp searchDrinkerF1015 searchDrinkerF1018
def searchDrinkerF1020 : Formula := .imp searchDrinkerF27 searchDrinkerF1011
def searchDrinkerF1021 : Formula := .imp searchDrinkerF982 searchDrinkerF1020
def searchDrinkerF1022 : Formula := .imp searchDrinkerF1018 searchDrinkerF1021
def searchDrinkerF1023 : Formula := .imp searchDrinkerF27 searchDrinkerF1010
def searchDrinkerF1024 : Formula := .imp searchDrinkerF912 searchDrinkerF1023
def searchDrinkerF1025 : Formula := .imp searchDrinkerF1020 searchDrinkerF1024
def searchDrinkerF1026 : Formula := .imp searchDrinkerF982 searchDrinkerF1025
def searchDrinkerF1027 : Formula := .imp searchDrinkerF1025 searchDrinkerF1026
def searchDrinkerF1028 : Formula := .imp searchDrinkerF982 searchDrinkerF1024
def searchDrinkerF1029 : Formula := .imp searchDrinkerF1021 searchDrinkerF1028
def searchDrinkerF1030 : Formula := .imp searchDrinkerF1026 searchDrinkerF1029
def searchDrinkerF1031 : Formula := .imp searchDrinkerF0 searchDrinkerF920
def searchDrinkerF1032 : Formula := .imp searchDrinkerF920 searchDrinkerF1031
def searchDrinkerF1033 : Formula := .neg searchDrinkerF15
def searchDrinkerF1034 : Formula := .imp searchDrinkerF1033 searchDrinkerF1031
def searchDrinkerF1035 : Formula := .imp searchDrinkerF1031 searchDrinkerF1034
def searchDrinkerF1036 : Formula := .imp searchDrinkerF9 searchDrinkerF1034
def searchDrinkerF1037 : Formula := .imp searchDrinkerF1034 searchDrinkerF1036
def searchDrinkerF1038 : Formula := .imp searchDrinkerF15 searchDrinkerF1033
def searchDrinkerF1039 : Formula := .imp searchDrinkerF1033 searchDrinkerF1038
def searchDrinkerF1040 : Formula := .imp searchDrinkerF0 searchDrinkerF1038
def searchDrinkerF1041 : Formula := .imp searchDrinkerF1038 searchDrinkerF1040
def searchDrinkerF1042 : Formula := .imp searchDrinkerF1033 searchDrinkerF1041
def searchDrinkerF1043 : Formula := .imp searchDrinkerF1041 searchDrinkerF1042
def searchDrinkerF1044 : Formula := .imp searchDrinkerF1033 searchDrinkerF1040
def searchDrinkerF1045 : Formula := .imp searchDrinkerF1039 searchDrinkerF1044
def searchDrinkerF1046 : Formula := .imp searchDrinkerF1042 searchDrinkerF1045
def searchDrinkerF1047 : Formula := .imp searchDrinkerF9 searchDrinkerF1044
def searchDrinkerF1048 : Formula := .imp searchDrinkerF1044 searchDrinkerF1047
def searchDrinkerF1049 : Formula := .imp searchDrinkerF50 searchDrinkerF1033
def searchDrinkerF1050 : Formula := .imp searchDrinkerF1033 searchDrinkerF1049
def searchDrinkerF1051 : Formula := .imp searchDrinkerF1049 searchDrinkerF302
def searchDrinkerF1052 : Formula := .imp searchDrinkerF1033 searchDrinkerF1051
def searchDrinkerF1053 : Formula := .imp searchDrinkerF1051 searchDrinkerF1052
def searchDrinkerF1054 : Formula := .imp searchDrinkerF1033 searchDrinkerF302
def searchDrinkerF1055 : Formula := .imp searchDrinkerF1050 searchDrinkerF1054
def searchDrinkerF1056 : Formula := .imp searchDrinkerF1052 searchDrinkerF1055
def searchDrinkerF1057 : Formula := .imp searchDrinkerF15 searchDrinkerF1054
def searchDrinkerF1058 : Formula := .imp searchDrinkerF1054 searchDrinkerF1057
def searchDrinkerF1059 : Formula := .imp searchDrinkerF0 searchDrinkerF1057
def searchDrinkerF1060 : Formula := .imp searchDrinkerF1057 searchDrinkerF1059
def searchDrinkerF1061 : Formula := .imp searchDrinkerF1033 searchDrinkerF1059
def searchDrinkerF1062 : Formula := .imp searchDrinkerF1059 searchDrinkerF1061
def searchDrinkerF1063 : Formula := .imp searchDrinkerF9 searchDrinkerF1061
def searchDrinkerF1064 : Formula := .imp searchDrinkerF1061 searchDrinkerF1063
def searchDrinkerF1065 : Formula := .imp searchDrinkerF15 searchDrinkerF302
def searchDrinkerF1066 : Formula := .imp searchDrinkerF1038 searchDrinkerF1065
def searchDrinkerF1067 : Formula := .imp searchDrinkerF1057 searchDrinkerF1066
def searchDrinkerF1068 : Formula := .imp searchDrinkerF0 searchDrinkerF1067
def searchDrinkerF1069 : Formula := .imp searchDrinkerF1067 searchDrinkerF1068
def searchDrinkerF1070 : Formula := .imp searchDrinkerF0 searchDrinkerF1066
def searchDrinkerF1071 : Formula := .imp searchDrinkerF1059 searchDrinkerF1070
def searchDrinkerF1072 : Formula := .imp searchDrinkerF1068 searchDrinkerF1071
def searchDrinkerF1073 : Formula := .imp searchDrinkerF0 searchDrinkerF1065
def searchDrinkerF1074 : Formula := .imp searchDrinkerF1040 searchDrinkerF1073
def searchDrinkerF1075 : Formula := .imp searchDrinkerF1070 searchDrinkerF1074
def searchDrinkerF1076 : Formula := .imp searchDrinkerF1059 searchDrinkerF1075
def searchDrinkerF1077 : Formula := .imp searchDrinkerF1075 searchDrinkerF1076
def searchDrinkerF1078 : Formula := .imp searchDrinkerF1059 searchDrinkerF1074
def searchDrinkerF1079 : Formula := .imp searchDrinkerF1071 searchDrinkerF1078
def searchDrinkerF1080 : Formula := .imp searchDrinkerF1076 searchDrinkerF1079
def searchDrinkerF1081 : Formula := .imp searchDrinkerF1033 searchDrinkerF1078
def searchDrinkerF1082 : Formula := .imp searchDrinkerF1078 searchDrinkerF1081
def searchDrinkerF1083 : Formula := .imp searchDrinkerF1033 searchDrinkerF1074
def searchDrinkerF1084 : Formula := .imp searchDrinkerF1061 searchDrinkerF1083
def searchDrinkerF1085 : Formula := .imp searchDrinkerF1081 searchDrinkerF1084
def searchDrinkerF1086 : Formula := .imp searchDrinkerF1033 searchDrinkerF1073
def searchDrinkerF1087 : Formula := .imp searchDrinkerF1044 searchDrinkerF1086
def searchDrinkerF1088 : Formula := .imp searchDrinkerF1083 searchDrinkerF1087
def searchDrinkerF1089 : Formula := .imp searchDrinkerF1061 searchDrinkerF1088
def searchDrinkerF1090 : Formula := .imp searchDrinkerF1088 searchDrinkerF1089
def searchDrinkerF1091 : Formula := .imp searchDrinkerF1061 searchDrinkerF1087
def searchDrinkerF1092 : Formula := .imp searchDrinkerF1084 searchDrinkerF1091
def searchDrinkerF1093 : Formula := .imp searchDrinkerF1089 searchDrinkerF1092
def searchDrinkerF1094 : Formula := .imp searchDrinkerF9 searchDrinkerF1091
def searchDrinkerF1095 : Formula := .imp searchDrinkerF1091 searchDrinkerF1094
def searchDrinkerF1096 : Formula := .imp searchDrinkerF9 searchDrinkerF1087
def searchDrinkerF1097 : Formula := .imp searchDrinkerF1063 searchDrinkerF1096
def searchDrinkerF1098 : Formula := .imp searchDrinkerF1094 searchDrinkerF1097
def searchDrinkerF1099 : Formula := .imp searchDrinkerF9 searchDrinkerF1086
def searchDrinkerF1100 : Formula := .imp searchDrinkerF1047 searchDrinkerF1099
def searchDrinkerF1101 : Formula := .imp searchDrinkerF1096 searchDrinkerF1100
def searchDrinkerF1102 : Formula := .imp searchDrinkerF1063 searchDrinkerF1101
def searchDrinkerF1103 : Formula := .imp searchDrinkerF1101 searchDrinkerF1102
def searchDrinkerF1104 : Formula := .imp searchDrinkerF1063 searchDrinkerF1100
def searchDrinkerF1105 : Formula := .imp searchDrinkerF1097 searchDrinkerF1104
def searchDrinkerF1106 : Formula := .imp searchDrinkerF1102 searchDrinkerF1105
def searchDrinkerF1107 : Formula := .imp searchDrinkerF920 searchDrinkerF302
def searchDrinkerF1108 : Formula := .imp searchDrinkerF1065 searchDrinkerF1107
def searchDrinkerF1109 : Formula := .imp searchDrinkerF0 searchDrinkerF1108
def searchDrinkerF1110 : Formula := .imp searchDrinkerF1108 searchDrinkerF1109
def searchDrinkerF1111 : Formula := .imp searchDrinkerF0 searchDrinkerF1107
def searchDrinkerF1112 : Formula := .imp searchDrinkerF1073 searchDrinkerF1111
def searchDrinkerF1113 : Formula := .imp searchDrinkerF1109 searchDrinkerF1112
def searchDrinkerF1114 : Formula := .imp searchDrinkerF1031 searchDrinkerF310
def searchDrinkerF1115 : Formula := .imp searchDrinkerF1111 searchDrinkerF1114
def searchDrinkerF1116 : Formula := .imp searchDrinkerF1073 searchDrinkerF1115
def searchDrinkerF1117 : Formula := .imp searchDrinkerF1115 searchDrinkerF1116
def searchDrinkerF1118 : Formula := .imp searchDrinkerF1073 searchDrinkerF1114
def searchDrinkerF1119 : Formula := .imp searchDrinkerF1112 searchDrinkerF1118
def searchDrinkerF1120 : Formula := .imp searchDrinkerF1116 searchDrinkerF1119
def searchDrinkerF1121 : Formula := .imp searchDrinkerF1033 searchDrinkerF1118
def searchDrinkerF1122 : Formula := .imp searchDrinkerF1118 searchDrinkerF1121
def searchDrinkerF1123 : Formula := .imp searchDrinkerF1033 searchDrinkerF1114
def searchDrinkerF1124 : Formula := .imp searchDrinkerF1086 searchDrinkerF1123
def searchDrinkerF1125 : Formula := .imp searchDrinkerF1121 searchDrinkerF1124
def searchDrinkerF1126 : Formula := .imp searchDrinkerF1033 searchDrinkerF310
def searchDrinkerF1127 : Formula := .imp searchDrinkerF1034 searchDrinkerF1126
def searchDrinkerF1128 : Formula := .imp searchDrinkerF1123 searchDrinkerF1127
def searchDrinkerF1129 : Formula := .imp searchDrinkerF1086 searchDrinkerF1128
def searchDrinkerF1130 : Formula := .imp searchDrinkerF1128 searchDrinkerF1129
def searchDrinkerF1131 : Formula := .imp searchDrinkerF1086 searchDrinkerF1127
def searchDrinkerF1132 : Formula := .imp searchDrinkerF1124 searchDrinkerF1131
def searchDrinkerF1133 : Formula := .imp searchDrinkerF1129 searchDrinkerF1132
def searchDrinkerF1134 : Formula := .imp searchDrinkerF9 searchDrinkerF1131
def searchDrinkerF1135 : Formula := .imp searchDrinkerF1131 searchDrinkerF1134
def searchDrinkerF1136 : Formula := .imp searchDrinkerF9 searchDrinkerF1127
def searchDrinkerF1137 : Formula := .imp searchDrinkerF1099 searchDrinkerF1136
def searchDrinkerF1138 : Formula := .imp searchDrinkerF1134 searchDrinkerF1137
def searchDrinkerF1139 : Formula := .imp searchDrinkerF9 searchDrinkerF1126
def searchDrinkerF1140 : Formula := .imp searchDrinkerF1036 searchDrinkerF1139
def searchDrinkerF1141 : Formula := .imp searchDrinkerF1136 searchDrinkerF1140
def searchDrinkerF1142 : Formula := .imp searchDrinkerF1099 searchDrinkerF1141
def searchDrinkerF1143 : Formula := .imp searchDrinkerF1141 searchDrinkerF1142
def searchDrinkerF1144 : Formula := .imp searchDrinkerF1099 searchDrinkerF1140
def searchDrinkerF1145 : Formula := .imp searchDrinkerF1137 searchDrinkerF1144
def searchDrinkerF1146 : Formula := .imp searchDrinkerF1142 searchDrinkerF1145
def searchDrinkerF1147 : Formula := .imp searchDrinkerF1033 searchDrinkerF346
def searchDrinkerF1148 : Formula := .imp searchDrinkerF346 searchDrinkerF1147
def searchDrinkerF1149 : Formula := .imp searchDrinkerF9 searchDrinkerF1147
def searchDrinkerF1150 : Formula := .imp searchDrinkerF1147 searchDrinkerF1149
def searchDrinkerF1151 : Formula := .imp searchDrinkerF1033 searchDrinkerF354
def searchDrinkerF1152 : Formula := .imp searchDrinkerF354 searchDrinkerF1151
def searchDrinkerF1153 : Formula := .imp searchDrinkerF1033 searchDrinkerF353
def searchDrinkerF1154 : Formula := .imp searchDrinkerF1147 searchDrinkerF1153
def searchDrinkerF1155 : Formula := .imp searchDrinkerF1151 searchDrinkerF1154
def searchDrinkerF1156 : Formula := .imp searchDrinkerF1033 searchDrinkerF352
def searchDrinkerF1157 : Formula := .imp searchDrinkerF1126 searchDrinkerF1156
def searchDrinkerF1158 : Formula := .imp searchDrinkerF1153 searchDrinkerF1157
def searchDrinkerF1159 : Formula := .imp searchDrinkerF1147 searchDrinkerF1158
def searchDrinkerF1160 : Formula := .imp searchDrinkerF1158 searchDrinkerF1159
def searchDrinkerF1161 : Formula := .imp searchDrinkerF1147 searchDrinkerF1157
def searchDrinkerF1162 : Formula := .imp searchDrinkerF1154 searchDrinkerF1161
def searchDrinkerF1163 : Formula := .imp searchDrinkerF1159 searchDrinkerF1162
def searchDrinkerF1164 : Formula := .imp searchDrinkerF9 searchDrinkerF1161
def searchDrinkerF1165 : Formula := .imp searchDrinkerF1161 searchDrinkerF1164
def searchDrinkerF1166 : Formula := .imp searchDrinkerF9 searchDrinkerF1157
def searchDrinkerF1167 : Formula := .imp searchDrinkerF1149 searchDrinkerF1166
def searchDrinkerF1168 : Formula := .imp searchDrinkerF1164 searchDrinkerF1167
def searchDrinkerF1169 : Formula := .imp searchDrinkerF9 searchDrinkerF1156
def searchDrinkerF1170 : Formula := .imp searchDrinkerF1139 searchDrinkerF1169
def searchDrinkerF1171 : Formula := .imp searchDrinkerF1166 searchDrinkerF1170
def searchDrinkerF1172 : Formula := .imp searchDrinkerF1149 searchDrinkerF1171
def searchDrinkerF1173 : Formula := .imp searchDrinkerF1171 searchDrinkerF1172
def searchDrinkerF1174 : Formula := .imp searchDrinkerF1149 searchDrinkerF1170
def searchDrinkerF1175 : Formula := .imp searchDrinkerF1167 searchDrinkerF1174
def searchDrinkerF1176 : Formula := .imp searchDrinkerF1172 searchDrinkerF1175
def searchDrinkerF1177 : Formula := .imp searchDrinkerF1033 searchDrinkerF386
def searchDrinkerF1178 : Formula := .imp searchDrinkerF386 searchDrinkerF1177
def searchDrinkerF1179 : Formula := .imp searchDrinkerF9 searchDrinkerF1177
def searchDrinkerF1180 : Formula := .imp searchDrinkerF1177 searchDrinkerF1179
def searchDrinkerF1181 : Formula := .imp searchDrinkerF1033 searchDrinkerF393
def searchDrinkerF1182 : Formula := .imp searchDrinkerF393 searchDrinkerF1181
def searchDrinkerF1183 : Formula := .imp searchDrinkerF1033 searchDrinkerF392
def searchDrinkerF1184 : Formula := .imp searchDrinkerF1156 searchDrinkerF1183
def searchDrinkerF1185 : Formula := .imp searchDrinkerF1181 searchDrinkerF1184
def searchDrinkerF1186 : Formula := .imp searchDrinkerF1033 searchDrinkerF8
def searchDrinkerF1187 : Formula := .imp searchDrinkerF1177 searchDrinkerF1186
def searchDrinkerF1188 : Formula := .imp searchDrinkerF1183 searchDrinkerF1187
def searchDrinkerF1189 : Formula := .imp searchDrinkerF1156 searchDrinkerF1188
def searchDrinkerF1190 : Formula := .imp searchDrinkerF1188 searchDrinkerF1189
def searchDrinkerF1191 : Formula := .imp searchDrinkerF1156 searchDrinkerF1187
def searchDrinkerF1192 : Formula := .imp searchDrinkerF1184 searchDrinkerF1191
def searchDrinkerF1193 : Formula := .imp searchDrinkerF1189 searchDrinkerF1192
def searchDrinkerF1194 : Formula := .imp searchDrinkerF9 searchDrinkerF1191
def searchDrinkerF1195 : Formula := .imp searchDrinkerF1191 searchDrinkerF1194
def searchDrinkerF1196 : Formula := .imp searchDrinkerF9 searchDrinkerF1187
def searchDrinkerF1197 : Formula := .imp searchDrinkerF1169 searchDrinkerF1196
def searchDrinkerF1198 : Formula := .imp searchDrinkerF1194 searchDrinkerF1197
def searchDrinkerF1199 : Formula := .imp searchDrinkerF9 searchDrinkerF1186
def searchDrinkerF1200 : Formula := .imp searchDrinkerF1179 searchDrinkerF1199
def searchDrinkerF1201 : Formula := .imp searchDrinkerF1196 searchDrinkerF1200
def searchDrinkerF1202 : Formula := .imp searchDrinkerF1169 searchDrinkerF1201
def searchDrinkerF1203 : Formula := .imp searchDrinkerF1201 searchDrinkerF1202
def searchDrinkerF1204 : Formula := .imp searchDrinkerF1169 searchDrinkerF1200
def searchDrinkerF1205 : Formula := .imp searchDrinkerF1197 searchDrinkerF1204
def searchDrinkerF1206 : Formula := .imp searchDrinkerF1202 searchDrinkerF1205
def searchDrinkerF1207 : Formula := .imp searchDrinkerF1033 searchDrinkerF9
def searchDrinkerF1208 : Formula := .imp searchDrinkerF9 searchDrinkerF1207
def searchDrinkerF1209 : Formula := .imp searchDrinkerF1033 searchDrinkerF428
def searchDrinkerF1210 : Formula := .imp searchDrinkerF428 searchDrinkerF1209
def searchDrinkerF1211 : Formula := .imp searchDrinkerF9 searchDrinkerF1209
def searchDrinkerF1212 : Formula := .imp searchDrinkerF1209 searchDrinkerF1211
def searchDrinkerF1213 : Formula := .imp searchDrinkerF1033 searchDrinkerF424
def searchDrinkerF1214 : Formula := .imp searchDrinkerF1207 searchDrinkerF1213
def searchDrinkerF1215 : Formula := .imp searchDrinkerF1209 searchDrinkerF1214
def searchDrinkerF1216 : Formula := .imp searchDrinkerF9 searchDrinkerF1215
def searchDrinkerF1217 : Formula := .imp searchDrinkerF1215 searchDrinkerF1216
def searchDrinkerF1218 : Formula := .imp searchDrinkerF9 searchDrinkerF1214
def searchDrinkerF1219 : Formula := .imp searchDrinkerF1211 searchDrinkerF1218
def searchDrinkerF1220 : Formula := .imp searchDrinkerF1216 searchDrinkerF1219
def searchDrinkerF1221 : Formula := .imp searchDrinkerF9 searchDrinkerF1213
def searchDrinkerF1222 : Formula := .imp searchDrinkerF1208 searchDrinkerF1221
def searchDrinkerF1223 : Formula := .imp searchDrinkerF1218 searchDrinkerF1222
def searchDrinkerF1224 : Formula := .imp searchDrinkerF1211 searchDrinkerF1223
def searchDrinkerF1225 : Formula := .imp searchDrinkerF1223 searchDrinkerF1224
def searchDrinkerF1226 : Formula := .imp searchDrinkerF1211 searchDrinkerF1222
def searchDrinkerF1227 : Formula := .imp searchDrinkerF1219 searchDrinkerF1226
def searchDrinkerF1228 : Formula := .imp searchDrinkerF1224 searchDrinkerF1227
def searchDrinkerF1229 : Formula := .imp searchDrinkerF1033 searchDrinkerF49
def searchDrinkerF1230 : Formula := .imp searchDrinkerF1186 searchDrinkerF1229
def searchDrinkerF1231 : Formula := .imp searchDrinkerF1213 searchDrinkerF1230
def searchDrinkerF1232 : Formula := .imp searchDrinkerF9 searchDrinkerF1231
def searchDrinkerF1233 : Formula := .imp searchDrinkerF1231 searchDrinkerF1232
def searchDrinkerF1234 : Formula := .imp searchDrinkerF9 searchDrinkerF1230
def searchDrinkerF1235 : Formula := .imp searchDrinkerF1221 searchDrinkerF1234
def searchDrinkerF1236 : Formula := .imp searchDrinkerF1232 searchDrinkerF1235
def searchDrinkerF1237 : Formula := .imp searchDrinkerF9 searchDrinkerF1229
def searchDrinkerF1238 : Formula := .imp searchDrinkerF1199 searchDrinkerF1237
def searchDrinkerF1239 : Formula := .imp searchDrinkerF1234 searchDrinkerF1238
def searchDrinkerF1240 : Formula := .imp searchDrinkerF1221 searchDrinkerF1239
def searchDrinkerF1241 : Formula := .imp searchDrinkerF1239 searchDrinkerF1240
def searchDrinkerF1242 : Formula := .imp searchDrinkerF1221 searchDrinkerF1238
def searchDrinkerF1243 : Formula := .imp searchDrinkerF1235 searchDrinkerF1242
def searchDrinkerF1244 : Formula := .imp searchDrinkerF1240 searchDrinkerF1243
def searchDrinkerF1245 : Formula := .imp searchDrinkerF48 searchDrinkerF15
def searchDrinkerF1246 : Formula := .imp searchDrinkerF1229 searchDrinkerF1245
def searchDrinkerF1247 : Formula := .imp searchDrinkerF9 searchDrinkerF1246
def searchDrinkerF1248 : Formula := .imp searchDrinkerF1246 searchDrinkerF1247
def searchDrinkerF1249 : Formula := .imp searchDrinkerF9 searchDrinkerF1245
def searchDrinkerF1250 : Formula := .imp searchDrinkerF1237 searchDrinkerF1249
def searchDrinkerF1251 : Formula := .imp searchDrinkerF1247 searchDrinkerF1250
def searchDrinkerF1252 : Formula := .imp searchDrinkerF9 searchDrinkerF15
def searchDrinkerF1253 : Formula := .imp searchDrinkerF474 searchDrinkerF1252
def searchDrinkerF1254 : Formula := .imp searchDrinkerF1249 searchDrinkerF1253
def searchDrinkerF1255 : Formula := .imp searchDrinkerF9 searchDrinkerF1252
def searchDrinkerF1256 : Formula := .imp searchDrinkerF1252 searchDrinkerF1255
def searchDrinkerF1257 : Formula := .imp searchDrinkerF23 searchDrinkerF1255
def searchDrinkerF1258 : Formula := .imp searchDrinkerF1255 searchDrinkerF1257
def searchDrinkerF1259 : Formula := .imp searchDrinkerF27 searchDrinkerF1257
def searchDrinkerF1260 : Formula := .imp searchDrinkerF1257 searchDrinkerF1259
def searchDrinkerF1261 : Formula := .imp searchDrinkerF23 searchDrinkerF491
def searchDrinkerF1262 : Formula := .imp searchDrinkerF491 searchDrinkerF1261
def searchDrinkerF1263 : Formula := .imp searchDrinkerF27 searchDrinkerF1261
def searchDrinkerF1264 : Formula := .imp searchDrinkerF1261 searchDrinkerF1263
def searchDrinkerF1265 : Formula := .imp searchDrinkerF491 searchDrinkerF1252
def searchDrinkerF1266 : Formula := .imp searchDrinkerF1255 searchDrinkerF1265
def searchDrinkerF1267 : Formula := .imp searchDrinkerF23 searchDrinkerF1266
def searchDrinkerF1268 : Formula := .imp searchDrinkerF1266 searchDrinkerF1267
def searchDrinkerF1269 : Formula := .imp searchDrinkerF23 searchDrinkerF1265
def searchDrinkerF1270 : Formula := .imp searchDrinkerF1257 searchDrinkerF1269
def searchDrinkerF1271 : Formula := .imp searchDrinkerF1267 searchDrinkerF1270
def searchDrinkerF1272 : Formula := .imp searchDrinkerF23 searchDrinkerF1252
def searchDrinkerF1273 : Formula := .imp searchDrinkerF1261 searchDrinkerF1272
def searchDrinkerF1274 : Formula := .imp searchDrinkerF1269 searchDrinkerF1273
def searchDrinkerF1275 : Formula := .imp searchDrinkerF1257 searchDrinkerF1274
def searchDrinkerF1276 : Formula := .imp searchDrinkerF1274 searchDrinkerF1275
def searchDrinkerF1277 : Formula := .imp searchDrinkerF1257 searchDrinkerF1273
def searchDrinkerF1278 : Formula := .imp searchDrinkerF1270 searchDrinkerF1277
def searchDrinkerF1279 : Formula := .imp searchDrinkerF1275 searchDrinkerF1278
def searchDrinkerF1280 : Formula := .imp searchDrinkerF27 searchDrinkerF1277
def searchDrinkerF1281 : Formula := .imp searchDrinkerF1277 searchDrinkerF1280
def searchDrinkerF1282 : Formula := .imp searchDrinkerF27 searchDrinkerF1273
def searchDrinkerF1283 : Formula := .imp searchDrinkerF1259 searchDrinkerF1282
def searchDrinkerF1284 : Formula := .imp searchDrinkerF1280 searchDrinkerF1283
def searchDrinkerF1285 : Formula := .imp searchDrinkerF27 searchDrinkerF1272
def searchDrinkerF1286 : Formula := .imp searchDrinkerF1263 searchDrinkerF1285
def searchDrinkerF1287 : Formula := .imp searchDrinkerF1282 searchDrinkerF1286
def searchDrinkerF1288 : Formula := .imp searchDrinkerF1259 searchDrinkerF1287
def searchDrinkerF1289 : Formula := .imp searchDrinkerF1287 searchDrinkerF1288
def searchDrinkerF1290 : Formula := .imp searchDrinkerF1259 searchDrinkerF1286
def searchDrinkerF1291 : Formula := .imp searchDrinkerF1283 searchDrinkerF1290
def searchDrinkerF1292 : Formula := .imp searchDrinkerF1288 searchDrinkerF1291
def searchDrinkerF1293 : Formula := .imp searchDrinkerF1252 searchDrinkerF574
def searchDrinkerF1294 : Formula := .imp searchDrinkerF997 searchDrinkerF1293
def searchDrinkerF1295 : Formula := .imp searchDrinkerF23 searchDrinkerF1294
def searchDrinkerF1296 : Formula := .imp searchDrinkerF1294 searchDrinkerF1295
def searchDrinkerF1297 : Formula := .imp searchDrinkerF23 searchDrinkerF1293
def searchDrinkerF1298 : Formula := .imp searchDrinkerF1010 searchDrinkerF1297
def searchDrinkerF1299 : Formula := .imp searchDrinkerF1295 searchDrinkerF1298
def searchDrinkerF1300 : Formula := .imp searchDrinkerF23 searchDrinkerF574
def searchDrinkerF1301 : Formula := .imp searchDrinkerF1272 searchDrinkerF1300
def searchDrinkerF1302 : Formula := .imp searchDrinkerF1297 searchDrinkerF1301
def searchDrinkerF1303 : Formula := .imp searchDrinkerF1010 searchDrinkerF1302
def searchDrinkerF1304 : Formula := .imp searchDrinkerF1302 searchDrinkerF1303
def searchDrinkerF1305 : Formula := .imp searchDrinkerF1010 searchDrinkerF1301
def searchDrinkerF1306 : Formula := .imp searchDrinkerF1298 searchDrinkerF1305
def searchDrinkerF1307 : Formula := .imp searchDrinkerF1303 searchDrinkerF1306
def searchDrinkerF1308 : Formula := .imp searchDrinkerF27 searchDrinkerF1305
def searchDrinkerF1309 : Formula := .imp searchDrinkerF1305 searchDrinkerF1308
def searchDrinkerF1310 : Formula := .imp searchDrinkerF27 searchDrinkerF1301
def searchDrinkerF1311 : Formula := .imp searchDrinkerF1023 searchDrinkerF1310
def searchDrinkerF1312 : Formula := .imp searchDrinkerF1308 searchDrinkerF1311
def searchDrinkerF1313 : Formula := .imp searchDrinkerF27 searchDrinkerF1300
def searchDrinkerF1314 : Formula := .imp searchDrinkerF1285 searchDrinkerF1313
def searchDrinkerF1315 : Formula := .imp searchDrinkerF1310 searchDrinkerF1314
def searchDrinkerF1316 : Formula := .imp searchDrinkerF1023 searchDrinkerF1315
def searchDrinkerF1317 : Formula := .imp searchDrinkerF1315 searchDrinkerF1316
def searchDrinkerF1318 : Formula := .imp searchDrinkerF1023 searchDrinkerF1314
def searchDrinkerF1319 : Formula := .imp searchDrinkerF1311 searchDrinkerF1318
def searchDrinkerF1320 : Formula := .imp searchDrinkerF1316 searchDrinkerF1319
def searchDrinkerF1321 : Formula := .imp searchDrinkerF23 searchDrinkerF642
def searchDrinkerF1322 : Formula := .imp searchDrinkerF642 searchDrinkerF1321
def searchDrinkerF1323 : Formula := .imp searchDrinkerF27 searchDrinkerF1321
def searchDrinkerF1324 : Formula := .imp searchDrinkerF1321 searchDrinkerF1323
def searchDrinkerF1325 : Formula := .imp searchDrinkerF23 searchDrinkerF23
def searchDrinkerF1326 : Formula := .imp searchDrinkerF1325 searchDrinkerF23
def searchDrinkerF1327 : Formula := .imp searchDrinkerF23 searchDrinkerF1326
def searchDrinkerF1328 : Formula := .imp searchDrinkerF23 searchDrinkerF1325
def searchDrinkerF1329 : Formula := .imp searchDrinkerF1328 searchDrinkerF1325
def searchDrinkerF1330 : Formula := .imp searchDrinkerF1327 searchDrinkerF1329
def searchDrinkerF1331 : Formula := .imp searchDrinkerF27 searchDrinkerF1325
def searchDrinkerF1332 : Formula := .imp searchDrinkerF1325 searchDrinkerF1331
def searchDrinkerF1333 : Formula := .imp searchDrinkerF1325 searchDrinkerF642
def searchDrinkerF1334 : Formula := .imp searchDrinkerF1321 searchDrinkerF1333
def searchDrinkerF1335 : Formula := .imp searchDrinkerF27 searchDrinkerF1334
def searchDrinkerF1336 : Formula := .imp searchDrinkerF1334 searchDrinkerF1335
def searchDrinkerF1337 : Formula := .imp searchDrinkerF27 searchDrinkerF1333
def searchDrinkerF1338 : Formula := .imp searchDrinkerF1323 searchDrinkerF1337
def searchDrinkerF1339 : Formula := .imp searchDrinkerF1335 searchDrinkerF1338
def searchDrinkerF1340 : Formula := .imp searchDrinkerF27 searchDrinkerF642
def searchDrinkerF1341 : Formula := .imp searchDrinkerF1331 searchDrinkerF1340
def searchDrinkerF1342 : Formula := .imp searchDrinkerF1337 searchDrinkerF1341
def searchDrinkerF1343 : Formula := .imp searchDrinkerF1323 searchDrinkerF1342
def searchDrinkerF1344 : Formula := .imp searchDrinkerF1342 searchDrinkerF1343
def searchDrinkerF1345 : Formula := .imp searchDrinkerF1323 searchDrinkerF1341
def searchDrinkerF1346 : Formula := .imp searchDrinkerF1338 searchDrinkerF1345
def searchDrinkerF1347 : Formula := .imp searchDrinkerF1343 searchDrinkerF1346
def searchDrinkerF1348 : Formula := .imp searchDrinkerF23 searchDrinkerF49
def searchDrinkerF1349 : Formula := .imp searchDrinkerF642 searchDrinkerF1348
def searchDrinkerF1350 : Formula := .imp searchDrinkerF1300 searchDrinkerF1349
def searchDrinkerF1351 : Formula := .imp searchDrinkerF27 searchDrinkerF1350
def searchDrinkerF1352 : Formula := .imp searchDrinkerF1350 searchDrinkerF1351
def searchDrinkerF1353 : Formula := .imp searchDrinkerF27 searchDrinkerF1349
def searchDrinkerF1354 : Formula := .imp searchDrinkerF1313 searchDrinkerF1353
def searchDrinkerF1355 : Formula := .imp searchDrinkerF1351 searchDrinkerF1354
def searchDrinkerF1356 : Formula := .imp searchDrinkerF27 searchDrinkerF1348
def searchDrinkerF1357 : Formula := .imp searchDrinkerF1340 searchDrinkerF1356
def searchDrinkerF1358 : Formula := .imp searchDrinkerF1353 searchDrinkerF1357
def searchDrinkerF1359 : Formula := .imp searchDrinkerF1313 searchDrinkerF1358
def searchDrinkerF1360 : Formula := .imp searchDrinkerF1358 searchDrinkerF1359
def searchDrinkerF1361 : Formula := .imp searchDrinkerF1313 searchDrinkerF1357
def searchDrinkerF1362 : Formula := .imp searchDrinkerF1354 searchDrinkerF1361
def searchDrinkerF1363 : Formula := .imp searchDrinkerF1359 searchDrinkerF1362
def searchDrinkerF1364 : Formula := .imp searchDrinkerF50 searchDrinkerF27
def searchDrinkerF1365 : Formula := .imp searchDrinkerF27 searchDrinkerF1364
def searchDrinkerF1366 : Formula := .imp searchDrinkerF26 searchDrinkerF49
def searchDrinkerF1367 : Formula := .imp searchDrinkerF1364 searchDrinkerF1366
def searchDrinkerF1368 : Formula := .imp searchDrinkerF27 searchDrinkerF1367
def searchDrinkerF1369 : Formula := .imp searchDrinkerF1367 searchDrinkerF1368
def searchDrinkerF1370 : Formula := .imp searchDrinkerF27 searchDrinkerF1366
def searchDrinkerF1371 : Formula := .imp searchDrinkerF1365 searchDrinkerF1370
def searchDrinkerF1372 : Formula := .imp searchDrinkerF1368 searchDrinkerF1371
def searchDrinkerF1373 : Formula := .imp searchDrinkerF48 searchDrinkerF23
def searchDrinkerF1374 : Formula := .imp searchDrinkerF1366 searchDrinkerF1373
def searchDrinkerF1375 : Formula := .imp searchDrinkerF27 searchDrinkerF1374
def searchDrinkerF1376 : Formula := .imp searchDrinkerF1374 searchDrinkerF1375
def searchDrinkerF1377 : Formula := .imp searchDrinkerF27 searchDrinkerF1373
def searchDrinkerF1378 : Formula := .imp searchDrinkerF1370 searchDrinkerF1377
def searchDrinkerF1379 : Formula := .imp searchDrinkerF1375 searchDrinkerF1378
def searchDrinkerF1380 : Formula := .imp searchDrinkerF27 searchDrinkerF48
def searchDrinkerF1381 : Formula := .imp searchDrinkerF48 searchDrinkerF1380
def searchDrinkerF1382 : Formula := .imp searchDrinkerF27 searchDrinkerF23
def searchDrinkerF1383 : Formula := .imp searchDrinkerF1380 searchDrinkerF1382
def searchDrinkerF1384 : Formula := .imp searchDrinkerF1377 searchDrinkerF1383
def searchDrinkerF1385 : Formula := .imp searchDrinkerF27 searchDrinkerF49
def searchDrinkerF1386 : Formula := .imp searchDrinkerF1382 searchDrinkerF1385
def searchDrinkerF1387 : Formula := .imp searchDrinkerF1356 searchDrinkerF1386
def searchDrinkerF1388 : Formula := .imp searchDrinkerF48 searchDrinkerF26
def searchDrinkerF1389 : Formula := .imp searchDrinkerF1385 searchDrinkerF1388

set_option maxRecDepth 100000 in
def searchDrinkerC0 : List (Formula × Just) := [
  (searchDrinkerF6, .prop 1 searchDrinkerF0 searchDrinkerF1 searchDrinkerF0),
  (searchDrinkerF3, .prop 0 searchDrinkerF0 searchDrinkerF1 searchDrinkerF0),
  (searchDrinkerF4, .prop 0 searchDrinkerF0 searchDrinkerF0 searchDrinkerF0),
  (searchDrinkerF5, .mp 1 0),
  (searchDrinkerF1, .mp 2 3),
  (searchDrinkerF11, .prop 0 searchDrinkerF1 searchDrinkerF9 searchDrinkerF1),
  (searchDrinkerF10, .mp 4 5),
  (searchDrinkerF14, .prop 0 searchDrinkerF10 searchDrinkerF12 searchDrinkerF10),
  (searchDrinkerF13, .mp 6 7),
  (searchDrinkerF17, .prop 0 searchDrinkerF13 searchDrinkerF15 searchDrinkerF13),
  (searchDrinkerF16, .mp 8 9),
  (searchDrinkerF22, .prop 0 searchDrinkerF16 searchDrinkerF20 searchDrinkerF16),
  (searchDrinkerF21, .mp 10 11),
  (searchDrinkerF25, .prop 0 searchDrinkerF21 searchDrinkerF23 searchDrinkerF21),
  (searchDrinkerF24, .mp 12 13),
  (searchDrinkerF29, .prop 0 searchDrinkerF24 searchDrinkerF27 searchDrinkerF24),
  (searchDrinkerF28, .mp 14 15),
  (searchDrinkerF31, .prop 0 searchDrinkerF12 searchDrinkerF0 searchDrinkerF12),
  (searchDrinkerF33, .prop 0 searchDrinkerF30 searchDrinkerF9 searchDrinkerF30),
  (searchDrinkerF35, .prop 0 searchDrinkerF33 searchDrinkerF12 searchDrinkerF33),
  (searchDrinkerF34, .mp 18 19),
  (searchDrinkerF38, .prop 1 searchDrinkerF12 searchDrinkerF30 searchDrinkerF32),
  (searchDrinkerF37, .mp 20 21),
  (searchDrinkerF36, .mp 17 22),
  (searchDrinkerF40, .prop 0 searchDrinkerF36 searchDrinkerF15 searchDrinkerF36),
  (searchDrinkerF39, .mp 23 24),
  (searchDrinkerF42, .prop 0 searchDrinkerF39 searchDrinkerF20 searchDrinkerF39),
  (searchDrinkerF41, .mp 25 26),
  (searchDrinkerF44, .prop 0 searchDrinkerF41 searchDrinkerF23 searchDrinkerF41),
  (searchDrinkerF43, .mp 27 28),
  (searchDrinkerF46, .prop 0 searchDrinkerF43 searchDrinkerF27 searchDrinkerF43),
  (searchDrinkerF45, .mp 29 30),
  (searchDrinkerF52, .prop 0 searchDrinkerF12 searchDrinkerF50 searchDrinkerF12),
  (searchDrinkerF54, .prop 2 searchDrinkerF0 searchDrinkerF49 searchDrinkerF0),
  (searchDrinkerF56, .prop 0 searchDrinkerF54 searchDrinkerF12 searchDrinkerF54),
  (searchDrinkerF55, .mp 33 34),
  (searchDrinkerF59, .prop 1 searchDrinkerF12 searchDrinkerF51 searchDrinkerF53),
  (searchDrinkerF58, .mp 35 36),
  (searchDrinkerF57, .mp 32 37),
  (searchDrinkerF61, .prop 0 searchDrinkerF57 searchDrinkerF0 searchDrinkerF57),
  (searchDrinkerF60, .mp 38 39),
  (searchDrinkerF63, .prop 0 searchDrinkerF60 searchDrinkerF9 searchDrinkerF60),
  (searchDrinkerF62, .mp 40 41),
  (searchDrinkerF65, .prop 0 searchDrinkerF62 searchDrinkerF12 searchDrinkerF62),
  (searchDrinkerF64, .mp 42 43),
  (searchDrinkerF67, .prop 0 searchDrinkerF64 searchDrinkerF15 searchDrinkerF64),
  (searchDrinkerF66, .mp 44 45),
  (searchDrinkerF69, .prop 0 searchDrinkerF66 searchDrinkerF20 searchDrinkerF66),
  (searchDrinkerF68, .mp 46 47),
  (searchDrinkerF71, .prop 0 searchDrinkerF68 searchDrinkerF23 searchDrinkerF68),
  (searchDrinkerF70, .mp 48 49),
  (searchDrinkerF73, .prop 0 searchDrinkerF70 searchDrinkerF27 searchDrinkerF70),
  (searchDrinkerF72, .mp 50 51),
  (searchDrinkerF76, .prop 1 searchDrinkerF0 searchDrinkerF12 searchDrinkerF53),
  (searchDrinkerF78, .prop 0 searchDrinkerF76 searchDrinkerF9 searchDrinkerF76),
  (searchDrinkerF77, .mp 53 54),
  (searchDrinkerF81, .prop 1 searchDrinkerF9 searchDrinkerF60 searchDrinkerF75),
  (searchDrinkerF80, .mp 55 56),
  (searchDrinkerF84, .prop 1 searchDrinkerF9 searchDrinkerF30 searchDrinkerF74),
  (searchDrinkerF86, .prop 0 searchDrinkerF84 searchDrinkerF62 searchDrinkerF84),
  (searchDrinkerF85, .mp 58 59),
  (searchDrinkerF89, .prop 1 searchDrinkerF62 searchDrinkerF79 searchDrinkerF83),
  (searchDrinkerF88, .mp 60 61),
  (searchDrinkerF87, .mp 57 62),
  (searchDrinkerF91, .prop 0 searchDrinkerF87 searchDrinkerF12 searchDrinkerF87),
  (searchDrinkerF90, .mp 63 64),
  (searchDrinkerF94, .prop 1 searchDrinkerF12 searchDrinkerF62 searchDrinkerF83),
  (searchDrinkerF93, .mp 65 66),
  (searchDrinkerF97, .prop 1 searchDrinkerF12 searchDrinkerF32 searchDrinkerF82),
  (searchDrinkerF99, .prop 0 searchDrinkerF97 searchDrinkerF64 searchDrinkerF97),
  (searchDrinkerF98, .mp 68 69),
  (searchDrinkerF102, .prop 1 searchDrinkerF64 searchDrinkerF92 searchDrinkerF96),
  (searchDrinkerF101, .mp 70 71),
  (searchDrinkerF100, .mp 67 72),
  (searchDrinkerF104, .prop 0 searchDrinkerF100 searchDrinkerF15 searchDrinkerF100),
  (searchDrinkerF103, .mp 73 74),
  (searchDrinkerF107, .prop 1 searchDrinkerF15 searchDrinkerF64 searchDrinkerF96),
  (searchDrinkerF106, .mp 75 76),
  (searchDrinkerF110, .prop 1 searchDrinkerF15 searchDrinkerF36 searchDrinkerF95),
  (searchDrinkerF112, .prop 0 searchDrinkerF110 searchDrinkerF66 searchDrinkerF110),
  (searchDrinkerF111, .mp 78 79),
  (searchDrinkerF115, .prop 1 searchDrinkerF66 searchDrinkerF105 searchDrinkerF109),
  (searchDrinkerF114, .mp 80 81),
  (searchDrinkerF113, .mp 77 82),
  (searchDrinkerF117, .prop 0 searchDrinkerF113 searchDrinkerF20 searchDrinkerF113),
  (searchDrinkerF116, .mp 83 84),
  (searchDrinkerF120, .prop 1 searchDrinkerF20 searchDrinkerF66 searchDrinkerF109),
  (searchDrinkerF119, .mp 85 86),
  (searchDrinkerF123, .prop 1 searchDrinkerF20 searchDrinkerF39 searchDrinkerF108),
  (searchDrinkerF125, .prop 0 searchDrinkerF123 searchDrinkerF68 searchDrinkerF123),
  (searchDrinkerF124, .mp 88 89),
  (searchDrinkerF128, .prop 1 searchDrinkerF68 searchDrinkerF118 searchDrinkerF122),
  (searchDrinkerF127, .mp 90 91),
  (searchDrinkerF126, .mp 87 92),
  (searchDrinkerF130, .prop 0 searchDrinkerF126 searchDrinkerF23 searchDrinkerF126),
  (searchDrinkerF129, .mp 93 94),
  (searchDrinkerF133, .prop 1 searchDrinkerF23 searchDrinkerF68 searchDrinkerF122),
  (searchDrinkerF132, .mp 95 96),
  (searchDrinkerF136, .prop 1 searchDrinkerF23 searchDrinkerF41 searchDrinkerF121),
  (searchDrinkerF138, .prop 0 searchDrinkerF136 searchDrinkerF70 searchDrinkerF136)]

set_option maxRecDepth 100000 in
def searchDrinkerC1 : List (Formula × Just) := [
  (searchDrinkerF137, .mp 98 99),
  (searchDrinkerF141, .prop 1 searchDrinkerF70 searchDrinkerF131 searchDrinkerF135),
  (searchDrinkerF140, .mp 100 101),
  (searchDrinkerF139, .mp 97 102),
  (searchDrinkerF143, .prop 0 searchDrinkerF139 searchDrinkerF27 searchDrinkerF139),
  (searchDrinkerF142, .mp 103 104),
  (searchDrinkerF146, .prop 1 searchDrinkerF27 searchDrinkerF70 searchDrinkerF135),
  (searchDrinkerF145, .mp 105 106),
  (searchDrinkerF149, .prop 1 searchDrinkerF27 searchDrinkerF43 searchDrinkerF134),
  (searchDrinkerF151, .prop 0 searchDrinkerF149 searchDrinkerF72 searchDrinkerF149),
  (searchDrinkerF150, .mp 108 109),
  (searchDrinkerF154, .prop 1 searchDrinkerF72 searchDrinkerF144 searchDrinkerF148),
  (searchDrinkerF153, .mp 110 111),
  (searchDrinkerF152, .mp 107 112),
  (searchDrinkerF148, .mp 52 113),
  (searchDrinkerF147, .mp 31 114),
  (searchDrinkerF156, .prop 1 searchDrinkerF0 searchDrinkerF0 searchDrinkerF49),
  (searchDrinkerF158, .prop 0 searchDrinkerF156 searchDrinkerF9 searchDrinkerF156),
  (searchDrinkerF157, .mp 116 117),
  (searchDrinkerF161, .prop 1 searchDrinkerF9 searchDrinkerF74 searchDrinkerF155),
  (searchDrinkerF160, .mp 118 119),
  (searchDrinkerF164, .prop 1 searchDrinkerF9 searchDrinkerF1 searchDrinkerF53),
  (searchDrinkerF166, .prop 0 searchDrinkerF164 searchDrinkerF82 searchDrinkerF164),
  (searchDrinkerF165, .mp 121 122),
  (searchDrinkerF169, .prop 1 searchDrinkerF82 searchDrinkerF159 searchDrinkerF163),
  (searchDrinkerF168, .mp 123 124),
  (searchDrinkerF167, .mp 120 125),
  (searchDrinkerF171, .prop 0 searchDrinkerF167 searchDrinkerF12 searchDrinkerF167),
  (searchDrinkerF170, .mp 126 127),
  (searchDrinkerF174, .prop 1 searchDrinkerF12 searchDrinkerF82 searchDrinkerF163),
  (searchDrinkerF173, .mp 128 129),
  (searchDrinkerF177, .prop 1 searchDrinkerF12 searchDrinkerF10 searchDrinkerF162),
  (searchDrinkerF179, .prop 0 searchDrinkerF177 searchDrinkerF95 searchDrinkerF177),
  (searchDrinkerF178, .mp 131 132),
  (searchDrinkerF182, .prop 1 searchDrinkerF95 searchDrinkerF172 searchDrinkerF176),
  (searchDrinkerF181, .mp 133 134),
  (searchDrinkerF180, .mp 130 135),
  (searchDrinkerF184, .prop 0 searchDrinkerF180 searchDrinkerF15 searchDrinkerF180),
  (searchDrinkerF183, .mp 136 137),
  (searchDrinkerF187, .prop 1 searchDrinkerF15 searchDrinkerF95 searchDrinkerF176),
  (searchDrinkerF186, .mp 138 139),
  (searchDrinkerF190, .prop 1 searchDrinkerF15 searchDrinkerF13 searchDrinkerF175),
  (searchDrinkerF192, .prop 0 searchDrinkerF190 searchDrinkerF108 searchDrinkerF190),
  (searchDrinkerF191, .mp 141 142),
  (searchDrinkerF195, .prop 1 searchDrinkerF108 searchDrinkerF185 searchDrinkerF189),
  (searchDrinkerF194, .mp 143 144),
  (searchDrinkerF193, .mp 140 145),
  (searchDrinkerF197, .prop 0 searchDrinkerF193 searchDrinkerF20 searchDrinkerF193),
  (searchDrinkerF196, .mp 146 147),
  (searchDrinkerF200, .prop 1 searchDrinkerF20 searchDrinkerF108 searchDrinkerF189),
  (searchDrinkerF199, .mp 148 149),
  (searchDrinkerF203, .prop 1 searchDrinkerF20 searchDrinkerF16 searchDrinkerF188),
  (searchDrinkerF205, .prop 0 searchDrinkerF203 searchDrinkerF121 searchDrinkerF203),
  (searchDrinkerF204, .mp 151 152),
  (searchDrinkerF208, .prop 1 searchDrinkerF121 searchDrinkerF198 searchDrinkerF202),
  (searchDrinkerF207, .mp 153 154),
  (searchDrinkerF206, .mp 150 155),
  (searchDrinkerF210, .prop 0 searchDrinkerF206 searchDrinkerF23 searchDrinkerF206),
  (searchDrinkerF209, .mp 156 157),
  (searchDrinkerF213, .prop 1 searchDrinkerF23 searchDrinkerF121 searchDrinkerF202),
  (searchDrinkerF212, .mp 158 159),
  (searchDrinkerF216, .prop 1 searchDrinkerF23 searchDrinkerF21 searchDrinkerF201),
  (searchDrinkerF218, .prop 0 searchDrinkerF216 searchDrinkerF134 searchDrinkerF216),
  (searchDrinkerF217, .mp 161 162),
  (searchDrinkerF221, .prop 1 searchDrinkerF134 searchDrinkerF211 searchDrinkerF215),
  (searchDrinkerF220, .mp 163 164),
  (searchDrinkerF219, .mp 160 165),
  (searchDrinkerF223, .prop 0 searchDrinkerF219 searchDrinkerF27 searchDrinkerF219),
  (searchDrinkerF222, .mp 166 167),
  (searchDrinkerF226, .prop 1 searchDrinkerF27 searchDrinkerF134 searchDrinkerF215),
  (searchDrinkerF225, .mp 168 169),
  (searchDrinkerF229, .prop 1 searchDrinkerF27 searchDrinkerF24 searchDrinkerF214),
  (searchDrinkerF231, .prop 0 searchDrinkerF229 searchDrinkerF147 searchDrinkerF229),
  (searchDrinkerF230, .mp 171 172),
  (searchDrinkerF234, .prop 1 searchDrinkerF147 searchDrinkerF224 searchDrinkerF228),
  (searchDrinkerF233, .mp 173 174),
  (searchDrinkerF232, .mp 170 175),
  (searchDrinkerF228, .mp 115 176),
  (searchDrinkerF227, .mp 16 177),
  (searchDrinkerF236, .prop 0 searchDrinkerF0 searchDrinkerF15 searchDrinkerF0),
  (searchDrinkerF238, .prop 0 searchDrinkerF236 searchDrinkerF12 searchDrinkerF236),
  (searchDrinkerF237, .mp 179 180),
  (searchDrinkerF240, .prop 0 searchDrinkerF237 searchDrinkerF9 searchDrinkerF237),
  (searchDrinkerF239, .mp 181 182),
  (searchDrinkerF242, .prop 0 searchDrinkerF12 searchDrinkerF15 searchDrinkerF12),
  (searchDrinkerF244, .prop 0 searchDrinkerF241 searchDrinkerF0 searchDrinkerF241),
  (searchDrinkerF246, .prop 0 searchDrinkerF244 searchDrinkerF12 searchDrinkerF244),
  (searchDrinkerF245, .mp 185 186),
  (searchDrinkerF249, .prop 1 searchDrinkerF12 searchDrinkerF241 searchDrinkerF243),
  (searchDrinkerF248, .mp 187 188),
  (searchDrinkerF247, .mp 184 189),
  (searchDrinkerF251, .prop 0 searchDrinkerF247 searchDrinkerF9 searchDrinkerF247),
  (searchDrinkerF250, .mp 190 191),
  (searchDrinkerF253, .prop 0 searchDrinkerF57 searchDrinkerF15 searchDrinkerF57),
  (searchDrinkerF252, .mp 38 193),
  (searchDrinkerF255, .prop 0 searchDrinkerF252 searchDrinkerF0 searchDrinkerF252),
  (searchDrinkerF254, .mp 194 195),
  (searchDrinkerF257, .prop 0 searchDrinkerF254 searchDrinkerF12 searchDrinkerF254),
  (searchDrinkerF256, .mp 196 197),
  (searchDrinkerF259, .prop 0 searchDrinkerF256 searchDrinkerF9 searchDrinkerF256)]

set_option maxRecDepth 100000 in
def searchDrinkerC2 : List (Formula × Just) := [
  (searchDrinkerF258, .mp 198 199),
  (searchDrinkerF262, .prop 1 searchDrinkerF15 searchDrinkerF12 searchDrinkerF53),
  (searchDrinkerF264, .prop 0 searchDrinkerF262 searchDrinkerF0 searchDrinkerF262),
  (searchDrinkerF263, .mp 201 202),
  (searchDrinkerF267, .prop 1 searchDrinkerF0 searchDrinkerF252 searchDrinkerF261),
  (searchDrinkerF266, .mp 203 204),
  (searchDrinkerF270, .prop 1 searchDrinkerF0 searchDrinkerF241 searchDrinkerF260),
  (searchDrinkerF272, .prop 0 searchDrinkerF270 searchDrinkerF254 searchDrinkerF270),
  (searchDrinkerF271, .mp 206 207),
  (searchDrinkerF275, .prop 1 searchDrinkerF254 searchDrinkerF265 searchDrinkerF269),
  (searchDrinkerF274, .mp 208 209),
  (searchDrinkerF273, .mp 205 210),
  (searchDrinkerF277, .prop 0 searchDrinkerF273 searchDrinkerF12 searchDrinkerF273),
  (searchDrinkerF276, .mp 211 212),
  (searchDrinkerF280, .prop 1 searchDrinkerF12 searchDrinkerF254 searchDrinkerF269),
  (searchDrinkerF279, .mp 213 214),
  (searchDrinkerF283, .prop 1 searchDrinkerF12 searchDrinkerF243 searchDrinkerF268),
  (searchDrinkerF285, .prop 0 searchDrinkerF283 searchDrinkerF256 searchDrinkerF283),
  (searchDrinkerF284, .mp 216 217),
  (searchDrinkerF288, .prop 1 searchDrinkerF256 searchDrinkerF278 searchDrinkerF282),
  (searchDrinkerF287, .mp 218 219),
  (searchDrinkerF286, .mp 215 220),
  (searchDrinkerF290, .prop 0 searchDrinkerF286 searchDrinkerF9 searchDrinkerF286),
  (searchDrinkerF289, .mp 221 222),
  (searchDrinkerF293, .prop 1 searchDrinkerF9 searchDrinkerF256 searchDrinkerF282),
  (searchDrinkerF292, .mp 223 224),
  (searchDrinkerF296, .prop 1 searchDrinkerF9 searchDrinkerF247 searchDrinkerF281),
  (searchDrinkerF298, .prop 0 searchDrinkerF296 searchDrinkerF258 searchDrinkerF296),
  (searchDrinkerF297, .mp 226 227),
  (searchDrinkerF301, .prop 1 searchDrinkerF258 searchDrinkerF291 searchDrinkerF295),
  (searchDrinkerF300, .mp 228 229),
  (searchDrinkerF299, .mp 225 230),
  (searchDrinkerF295, .mp 200 231),
  (searchDrinkerF294, .mp 192 232),
  (searchDrinkerF304, .prop 1 searchDrinkerF15 searchDrinkerF0 searchDrinkerF49),
  (searchDrinkerF306, .prop 0 searchDrinkerF304 searchDrinkerF0 searchDrinkerF304),
  (searchDrinkerF305, .mp 234 235),
  (searchDrinkerF309, .prop 1 searchDrinkerF0 searchDrinkerF260 searchDrinkerF303),
  (searchDrinkerF308, .mp 236 237),
  (searchDrinkerF312, .prop 1 searchDrinkerF0 searchDrinkerF235 searchDrinkerF302),
  (searchDrinkerF314, .prop 0 searchDrinkerF312 searchDrinkerF268 searchDrinkerF312),
  (searchDrinkerF313, .mp 239 240),
  (searchDrinkerF317, .prop 1 searchDrinkerF268 searchDrinkerF307 searchDrinkerF311),
  (searchDrinkerF316, .mp 241 242),
  (searchDrinkerF315, .mp 238 243),
  (searchDrinkerF319, .prop 0 searchDrinkerF315 searchDrinkerF12 searchDrinkerF315),
  (searchDrinkerF318, .mp 244 245),
  (searchDrinkerF322, .prop 1 searchDrinkerF12 searchDrinkerF268 searchDrinkerF311),
  (searchDrinkerF321, .mp 246 247),
  (searchDrinkerF325, .prop 1 searchDrinkerF12 searchDrinkerF236 searchDrinkerF310),
  (searchDrinkerF327, .prop 0 searchDrinkerF325 searchDrinkerF281 searchDrinkerF325),
  (searchDrinkerF326, .mp 249 250),
  (searchDrinkerF330, .prop 1 searchDrinkerF281 searchDrinkerF320 searchDrinkerF324),
  (searchDrinkerF329, .mp 251 252),
  (searchDrinkerF328, .mp 248 253),
  (searchDrinkerF332, .prop 0 searchDrinkerF328 searchDrinkerF9 searchDrinkerF328),
  (searchDrinkerF331, .mp 254 255),
  (searchDrinkerF335, .prop 1 searchDrinkerF9 searchDrinkerF281 searchDrinkerF324),
  (searchDrinkerF334, .mp 256 257),
  (searchDrinkerF338, .prop 1 searchDrinkerF9 searchDrinkerF237 searchDrinkerF323),
  (searchDrinkerF340, .prop 0 searchDrinkerF338 searchDrinkerF294 searchDrinkerF338),
  (searchDrinkerF339, .mp 259 260),
  (searchDrinkerF343, .prop 1 searchDrinkerF294 searchDrinkerF333 searchDrinkerF337),
  (searchDrinkerF342, .mp 261 262),
  (searchDrinkerF341, .mp 258 263),
  (searchDrinkerF337, .mp 233 264),
  (searchDrinkerF336, .mp 183 265),
  (searchDrinkerF345, .prop 2 searchDrinkerF48 searchDrinkerF7 searchDrinkerF48),
  (searchDrinkerF347, .prop 0 searchDrinkerF345 searchDrinkerF0 searchDrinkerF345),
  (searchDrinkerF346, .mp 267 268),
  (searchDrinkerF349, .prop 0 searchDrinkerF346 searchDrinkerF12 searchDrinkerF346),
  (searchDrinkerF348, .mp 269 270),
  (searchDrinkerF351, .prop 0 searchDrinkerF348 searchDrinkerF9 searchDrinkerF348),
  (searchDrinkerF350, .mp 271 272),
  (searchDrinkerF354, .prop 1 searchDrinkerF0 searchDrinkerF302 searchDrinkerF344),
  (searchDrinkerF356, .prop 0 searchDrinkerF354 searchDrinkerF12 searchDrinkerF354),
  (searchDrinkerF355, .mp 274 275),
  (searchDrinkerF359, .prop 1 searchDrinkerF12 searchDrinkerF346 searchDrinkerF353),
  (searchDrinkerF358, .mp 276 277),
  (searchDrinkerF362, .prop 1 searchDrinkerF12 searchDrinkerF310 searchDrinkerF352),
  (searchDrinkerF364, .prop 0 searchDrinkerF362 searchDrinkerF348 searchDrinkerF362),
  (searchDrinkerF363, .mp 279 280),
  (searchDrinkerF367, .prop 1 searchDrinkerF348 searchDrinkerF357 searchDrinkerF361),
  (searchDrinkerF366, .mp 281 282),
  (searchDrinkerF365, .mp 278 283),
  (searchDrinkerF369, .prop 0 searchDrinkerF365 searchDrinkerF9 searchDrinkerF365),
  (searchDrinkerF368, .mp 284 285),
  (searchDrinkerF372, .prop 1 searchDrinkerF9 searchDrinkerF348 searchDrinkerF361),
  (searchDrinkerF371, .mp 286 287),
  (searchDrinkerF375, .prop 1 searchDrinkerF9 searchDrinkerF323 searchDrinkerF360),
  (searchDrinkerF377, .prop 0 searchDrinkerF375 searchDrinkerF350 searchDrinkerF375),
  (searchDrinkerF376, .mp 289 290),
  (searchDrinkerF380, .prop 1 searchDrinkerF350 searchDrinkerF370 searchDrinkerF374),
  (searchDrinkerF379, .mp 291 292),
  (searchDrinkerF378, .mp 288 293),
  (searchDrinkerF374, .mp 273 294),
  (searchDrinkerF373, .mp 266 295),
  (searchDrinkerF385, .prop 1 searchDrinkerF47 searchDrinkerF48 searchDrinkerF47),
  (searchDrinkerF382, .prop 0 searchDrinkerF47 searchDrinkerF48 searchDrinkerF47),
  (searchDrinkerF383, .prop 0 searchDrinkerF47 searchDrinkerF47 searchDrinkerF47)]

set_option maxRecDepth 100000 in
def searchDrinkerC3 : List (Formula × Just) := [
  (searchDrinkerF384, .mp 298 297),
  (searchDrinkerF48, .mp 299 300),
  (searchDrinkerF387, .prop 0 searchDrinkerF48 searchDrinkerF0 searchDrinkerF48),
  (searchDrinkerF386, .mp 301 302),
  (searchDrinkerF389, .prop 0 searchDrinkerF386 searchDrinkerF12 searchDrinkerF386),
  (searchDrinkerF388, .mp 303 304),
  (searchDrinkerF391, .prop 0 searchDrinkerF388 searchDrinkerF9 searchDrinkerF388),
  (searchDrinkerF390, .mp 305 306),
  (searchDrinkerF393, .prop 1 searchDrinkerF0 searchDrinkerF48 searchDrinkerF7),
  (searchDrinkerF395, .prop 0 searchDrinkerF393 searchDrinkerF12 searchDrinkerF393),
  (searchDrinkerF394, .mp 308 309),
  (searchDrinkerF398, .prop 1 searchDrinkerF12 searchDrinkerF352 searchDrinkerF392),
  (searchDrinkerF397, .mp 310 311),
  (searchDrinkerF401, .prop 1 searchDrinkerF12 searchDrinkerF386 searchDrinkerF8),
  (searchDrinkerF403, .prop 0 searchDrinkerF401 searchDrinkerF360 searchDrinkerF401),
  (searchDrinkerF402, .mp 313 314),
  (searchDrinkerF406, .prop 1 searchDrinkerF360 searchDrinkerF396 searchDrinkerF400),
  (searchDrinkerF405, .mp 315 316),
  (searchDrinkerF404, .mp 312 317),
  (searchDrinkerF408, .prop 0 searchDrinkerF404 searchDrinkerF9 searchDrinkerF404),
  (searchDrinkerF407, .mp 318 319),
  (searchDrinkerF411, .prop 1 searchDrinkerF9 searchDrinkerF360 searchDrinkerF400),
  (searchDrinkerF410, .mp 320 321),
  (searchDrinkerF414, .prop 1 searchDrinkerF9 searchDrinkerF388 searchDrinkerF399),
  (searchDrinkerF416, .prop 0 searchDrinkerF414 searchDrinkerF373 searchDrinkerF414),
  (searchDrinkerF415, .mp 323 324),
  (searchDrinkerF419, .prop 1 searchDrinkerF373 searchDrinkerF409 searchDrinkerF413),
  (searchDrinkerF418, .mp 325 326),
  (searchDrinkerF417, .mp 322 327),
  (searchDrinkerF413, .mp 296 328),
  (searchDrinkerF412, .mp 307 329),
  (searchDrinkerF421, .prop 0 searchDrinkerF9 searchDrinkerF12 searchDrinkerF9),
  (searchDrinkerF423, .prop 0 searchDrinkerF9 searchDrinkerF50 searchDrinkerF9),
  (searchDrinkerF425, .prop 2 searchDrinkerF8 searchDrinkerF49 searchDrinkerF8),
  (searchDrinkerF427, .prop 0 searchDrinkerF425 searchDrinkerF9 searchDrinkerF425),
  (searchDrinkerF426, .mp 333 334),
  (searchDrinkerF430, .prop 1 searchDrinkerF9 searchDrinkerF422 searchDrinkerF424),
  (searchDrinkerF429, .mp 335 336),
  (searchDrinkerF428, .mp 332 337),
  (searchDrinkerF432, .prop 0 searchDrinkerF428 searchDrinkerF12 searchDrinkerF428),
  (searchDrinkerF431, .mp 338 339),
  (searchDrinkerF434, .prop 0 searchDrinkerF431 searchDrinkerF9 searchDrinkerF431),
  (searchDrinkerF433, .mp 340 341),
  (searchDrinkerF437, .prop 1 searchDrinkerF12 searchDrinkerF9 searchDrinkerF424),
  (searchDrinkerF439, .prop 0 searchDrinkerF437 searchDrinkerF9 searchDrinkerF437),
  (searchDrinkerF438, .mp 343 344),
  (searchDrinkerF442, .prop 1 searchDrinkerF9 searchDrinkerF431 searchDrinkerF436),
  (searchDrinkerF441, .mp 345 346),
  (searchDrinkerF445, .prop 1 searchDrinkerF9 searchDrinkerF420 searchDrinkerF435),
  (searchDrinkerF447, .prop 0 searchDrinkerF445 searchDrinkerF433 searchDrinkerF445),
  (searchDrinkerF446, .mp 348 349),
  (searchDrinkerF450, .prop 1 searchDrinkerF433 searchDrinkerF440 searchDrinkerF444),
  (searchDrinkerF449, .mp 350 351),
  (searchDrinkerF448, .mp 347 352),
  (searchDrinkerF444, .mp 342 353),
  (searchDrinkerF443, .mp 331 354),
  (searchDrinkerF453, .prop 1 searchDrinkerF12 searchDrinkerF8 searchDrinkerF49),
  (searchDrinkerF455, .prop 0 searchDrinkerF453 searchDrinkerF9 searchDrinkerF453),
  (searchDrinkerF454, .mp 356 357),
  (searchDrinkerF458, .prop 1 searchDrinkerF9 searchDrinkerF435 searchDrinkerF452),
  (searchDrinkerF457, .mp 358 359),
  (searchDrinkerF461, .prop 1 searchDrinkerF9 searchDrinkerF399 searchDrinkerF451),
  (searchDrinkerF463, .prop 0 searchDrinkerF461 searchDrinkerF443 searchDrinkerF461),
  (searchDrinkerF462, .mp 361 362),
  (searchDrinkerF466, .prop 1 searchDrinkerF443 searchDrinkerF456 searchDrinkerF460),
  (searchDrinkerF465, .mp 363 364),
  (searchDrinkerF464, .mp 360 365),
  (searchDrinkerF460, .mp 355 366),
  (searchDrinkerF459, .mp 330 367),
  (searchDrinkerF468, .prop 2 searchDrinkerF48 searchDrinkerF0 searchDrinkerF48),
  (searchDrinkerF470, .prop 0 searchDrinkerF468 searchDrinkerF9 searchDrinkerF468),
  (searchDrinkerF469, .mp 369 370),
  (searchDrinkerF473, .prop 1 searchDrinkerF9 searchDrinkerF451 searchDrinkerF467),
  (searchDrinkerF472, .mp 371 372),
  (searchDrinkerF471, .mp 368 373),
  (searchDrinkerF475, .prop 0 searchDrinkerF48 searchDrinkerF9 searchDrinkerF48),
  (searchDrinkerF474, .mp 301 375),
  (searchDrinkerF478, .prop 1 searchDrinkerF9 searchDrinkerF48 searchDrinkerF0),
  (searchDrinkerF477, .mp 374 377),
  (searchDrinkerF476, .mp 376 378),
  (searchDrinkerF480, .prop 0 searchDrinkerF476 searchDrinkerF9 searchDrinkerF476),
  (searchDrinkerF479, .mp 379 380),
  (searchDrinkerF482, .prop 0 searchDrinkerF479 searchDrinkerF12 searchDrinkerF479),
  (searchDrinkerF481, .mp 381 382),
  (searchDrinkerF484, .prop 0 searchDrinkerF481 searchDrinkerF15 searchDrinkerF481),
  (searchDrinkerF483, .mp 383 384),
  (searchDrinkerF486, .prop 0 searchDrinkerF483 searchDrinkerF20 searchDrinkerF483),
  (searchDrinkerF485, .mp 385 386),
  (searchDrinkerF488, .prop 0 searchDrinkerF485 searchDrinkerF23 searchDrinkerF485),
  (searchDrinkerF487, .mp 387 388),
  (searchDrinkerF490, .prop 0 searchDrinkerF487 searchDrinkerF27 searchDrinkerF487),
  (searchDrinkerF489, .mp 389 390),
  (searchDrinkerF496, .prop 1 searchDrinkerF9 searchDrinkerF491 searchDrinkerF9),
  (searchDrinkerF493, .prop 0 searchDrinkerF9 searchDrinkerF491 searchDrinkerF9),
  (searchDrinkerF494, .prop 0 searchDrinkerF9 searchDrinkerF9 searchDrinkerF9),
  (searchDrinkerF495, .mp 393 392),
  (searchDrinkerF491, .mp 394 395),
  (searchDrinkerF498, .prop 0 searchDrinkerF491 searchDrinkerF12 searchDrinkerF491),
  (searchDrinkerF497, .mp 396 397),
  (searchDrinkerF500, .prop 0 searchDrinkerF497 searchDrinkerF15 searchDrinkerF497)]

set_option maxRecDepth 100000 in
def searchDrinkerC4 : List (Formula × Just) := [
  (searchDrinkerF499, .mp 398 399),
  (searchDrinkerF502, .prop 0 searchDrinkerF499 searchDrinkerF20 searchDrinkerF499),
  (searchDrinkerF501, .mp 400 401),
  (searchDrinkerF504, .prop 0 searchDrinkerF501 searchDrinkerF23 searchDrinkerF501),
  (searchDrinkerF503, .mp 402 403),
  (searchDrinkerF506, .prop 0 searchDrinkerF503 searchDrinkerF27 searchDrinkerF503),
  (searchDrinkerF505, .mp 404 405),
  (searchDrinkerF508, .prop 1 searchDrinkerF9 searchDrinkerF9 searchDrinkerF0),
  (searchDrinkerF510, .prop 0 searchDrinkerF508 searchDrinkerF12 searchDrinkerF508),
  (searchDrinkerF509, .mp 407 408),
  (searchDrinkerF513, .prop 1 searchDrinkerF12 searchDrinkerF479 searchDrinkerF507),
  (searchDrinkerF512, .mp 409 410),
  (searchDrinkerF516, .prop 1 searchDrinkerF12 searchDrinkerF491 searchDrinkerF476),
  (searchDrinkerF518, .prop 0 searchDrinkerF516 searchDrinkerF481 searchDrinkerF516),
  (searchDrinkerF517, .mp 412 413),
  (searchDrinkerF521, .prop 1 searchDrinkerF481 searchDrinkerF511 searchDrinkerF515),
  (searchDrinkerF520, .mp 414 415),
  (searchDrinkerF519, .mp 411 416),
  (searchDrinkerF523, .prop 0 searchDrinkerF519 searchDrinkerF15 searchDrinkerF519),
  (searchDrinkerF522, .mp 417 418),
  (searchDrinkerF526, .prop 1 searchDrinkerF15 searchDrinkerF481 searchDrinkerF515),
  (searchDrinkerF525, .mp 419 420),
  (searchDrinkerF529, .prop 1 searchDrinkerF15 searchDrinkerF497 searchDrinkerF514),
  (searchDrinkerF531, .prop 0 searchDrinkerF529 searchDrinkerF483 searchDrinkerF529),
  (searchDrinkerF530, .mp 422 423),
  (searchDrinkerF534, .prop 1 searchDrinkerF483 searchDrinkerF524 searchDrinkerF528),
  (searchDrinkerF533, .mp 424 425),
  (searchDrinkerF532, .mp 421 426),
  (searchDrinkerF536, .prop 0 searchDrinkerF532 searchDrinkerF20 searchDrinkerF532),
  (searchDrinkerF535, .mp 427 428),
  (searchDrinkerF539, .prop 1 searchDrinkerF20 searchDrinkerF483 searchDrinkerF528),
  (searchDrinkerF538, .mp 429 430),
  (searchDrinkerF542, .prop 1 searchDrinkerF20 searchDrinkerF499 searchDrinkerF527),
  (searchDrinkerF544, .prop 0 searchDrinkerF542 searchDrinkerF485 searchDrinkerF542),
  (searchDrinkerF543, .mp 432 433),
  (searchDrinkerF547, .prop 1 searchDrinkerF485 searchDrinkerF537 searchDrinkerF541),
  (searchDrinkerF546, .mp 434 435),
  (searchDrinkerF545, .mp 431 436),
  (searchDrinkerF549, .prop 0 searchDrinkerF545 searchDrinkerF23 searchDrinkerF545),
  (searchDrinkerF548, .mp 437 438),
  (searchDrinkerF552, .prop 1 searchDrinkerF23 searchDrinkerF485 searchDrinkerF541),
  (searchDrinkerF551, .mp 439 440),
  (searchDrinkerF555, .prop 1 searchDrinkerF23 searchDrinkerF501 searchDrinkerF540),
  (searchDrinkerF557, .prop 0 searchDrinkerF555 searchDrinkerF487 searchDrinkerF555),
  (searchDrinkerF556, .mp 442 443),
  (searchDrinkerF560, .prop 1 searchDrinkerF487 searchDrinkerF550 searchDrinkerF554),
  (searchDrinkerF559, .mp 444 445),
  (searchDrinkerF558, .mp 441 446),
  (searchDrinkerF562, .prop 0 searchDrinkerF558 searchDrinkerF27 searchDrinkerF558),
  (searchDrinkerF561, .mp 447 448),
  (searchDrinkerF565, .prop 1 searchDrinkerF27 searchDrinkerF487 searchDrinkerF554),
  (searchDrinkerF564, .mp 449 450),
  (searchDrinkerF568, .prop 1 searchDrinkerF27 searchDrinkerF503 searchDrinkerF553),
  (searchDrinkerF570, .prop 0 searchDrinkerF568 searchDrinkerF489 searchDrinkerF568),
  (searchDrinkerF569, .mp 452 453),
  (searchDrinkerF573, .prop 1 searchDrinkerF489 searchDrinkerF563 searchDrinkerF567),
  (searchDrinkerF572, .mp 454 455),
  (searchDrinkerF571, .mp 451 456),
  (searchDrinkerF567, .mp 391 457),
  (searchDrinkerF566, .mp 406 458),
  (searchDrinkerF576, .prop 1 searchDrinkerF9 searchDrinkerF0 searchDrinkerF49),
  (searchDrinkerF578, .prop 0 searchDrinkerF576 searchDrinkerF12 searchDrinkerF576),
  (searchDrinkerF577, .mp 460 461),
  (searchDrinkerF581, .prop 1 searchDrinkerF12 searchDrinkerF162 searchDrinkerF575),
  (searchDrinkerF580, .mp 462 463),
  (searchDrinkerF584, .prop 1 searchDrinkerF12 searchDrinkerF476 searchDrinkerF574),
  (searchDrinkerF586, .prop 0 searchDrinkerF584 searchDrinkerF175 searchDrinkerF584),
  (searchDrinkerF585, .mp 465 466),
  (searchDrinkerF589, .prop 1 searchDrinkerF175 searchDrinkerF579 searchDrinkerF583),
  (searchDrinkerF588, .mp 467 468),
  (searchDrinkerF587, .mp 464 469),
  (searchDrinkerF591, .prop 0 searchDrinkerF587 searchDrinkerF15 searchDrinkerF587),
  (searchDrinkerF590, .mp 470 471),
  (searchDrinkerF594, .prop 1 searchDrinkerF15 searchDrinkerF175 searchDrinkerF583),
  (searchDrinkerF593, .mp 472 473),
  (searchDrinkerF597, .prop 1 searchDrinkerF15 searchDrinkerF514 searchDrinkerF582),
  (searchDrinkerF599, .prop 0 searchDrinkerF597 searchDrinkerF188 searchDrinkerF597),
  (searchDrinkerF598, .mp 475 476),
  (searchDrinkerF602, .prop 1 searchDrinkerF188 searchDrinkerF592 searchDrinkerF596),
  (searchDrinkerF601, .mp 477 478),
  (searchDrinkerF600, .mp 474 479),
  (searchDrinkerF604, .prop 0 searchDrinkerF600 searchDrinkerF20 searchDrinkerF600),
  (searchDrinkerF603, .mp 480 481),
  (searchDrinkerF607, .prop 1 searchDrinkerF20 searchDrinkerF188 searchDrinkerF596),
  (searchDrinkerF606, .mp 482 483),
  (searchDrinkerF610, .prop 1 searchDrinkerF20 searchDrinkerF527 searchDrinkerF595),
  (searchDrinkerF612, .prop 0 searchDrinkerF610 searchDrinkerF201 searchDrinkerF610),
  (searchDrinkerF611, .mp 485 486),
  (searchDrinkerF615, .prop 1 searchDrinkerF201 searchDrinkerF605 searchDrinkerF609),
  (searchDrinkerF614, .mp 487 488),
  (searchDrinkerF613, .mp 484 489),
  (searchDrinkerF617, .prop 0 searchDrinkerF613 searchDrinkerF23 searchDrinkerF613),
  (searchDrinkerF616, .mp 490 491),
  (searchDrinkerF620, .prop 1 searchDrinkerF23 searchDrinkerF201 searchDrinkerF609),
  (searchDrinkerF619, .mp 492 493),
  (searchDrinkerF623, .prop 1 searchDrinkerF23 searchDrinkerF540 searchDrinkerF608),
  (searchDrinkerF625, .prop 0 searchDrinkerF623 searchDrinkerF214 searchDrinkerF623),
  (searchDrinkerF624, .mp 495 496),
  (searchDrinkerF628, .prop 1 searchDrinkerF214 searchDrinkerF618 searchDrinkerF622),
  (searchDrinkerF627, .mp 497 498)]

set_option maxRecDepth 100000 in
def searchDrinkerC5 : List (Formula × Just) := [
  (searchDrinkerF626, .mp 494 499),
  (searchDrinkerF630, .prop 0 searchDrinkerF626 searchDrinkerF27 searchDrinkerF626),
  (searchDrinkerF629, .mp 500 501),
  (searchDrinkerF633, .prop 1 searchDrinkerF27 searchDrinkerF214 searchDrinkerF622),
  (searchDrinkerF632, .mp 502 503),
  (searchDrinkerF636, .prop 1 searchDrinkerF27 searchDrinkerF553 searchDrinkerF621),
  (searchDrinkerF638, .prop 0 searchDrinkerF636 searchDrinkerF227 searchDrinkerF636),
  (searchDrinkerF637, .mp 505 506),
  (searchDrinkerF641, .prop 1 searchDrinkerF227 searchDrinkerF631 searchDrinkerF635),
  (searchDrinkerF640, .mp 507 508),
  (searchDrinkerF639, .mp 504 509),
  (searchDrinkerF635, .mp 178 510),
  (searchDrinkerF634, .mp 459 511),
  (searchDrinkerF642, .allE searchDrinkerF9 0),
  (searchDrinkerF644, .prop 0 searchDrinkerF642 searchDrinkerF12 searchDrinkerF642),
  (searchDrinkerF643, .mp 513 514),
  (searchDrinkerF646, .prop 0 searchDrinkerF643 searchDrinkerF15 searchDrinkerF643),
  (searchDrinkerF645, .mp 515 516),
  (searchDrinkerF648, .prop 0 searchDrinkerF645 searchDrinkerF20 searchDrinkerF645),
  (searchDrinkerF647, .mp 517 518),
  (searchDrinkerF650, .prop 0 searchDrinkerF647 searchDrinkerF23 searchDrinkerF647),
  (searchDrinkerF649, .mp 519 520),
  (searchDrinkerF652, .prop 0 searchDrinkerF649 searchDrinkerF27 searchDrinkerF649),
  (searchDrinkerF651, .mp 521 522),
  (searchDrinkerF654, .prop 0 searchDrinkerF23 searchDrinkerF12 searchDrinkerF23),
  (searchDrinkerF656, .prop 0 searchDrinkerF653 searchDrinkerF15 searchDrinkerF653),
  (searchDrinkerF658, .prop 0 searchDrinkerF656 searchDrinkerF23 searchDrinkerF656),
  (searchDrinkerF657, .mp 525 526),
  (searchDrinkerF661, .prop 1 searchDrinkerF23 searchDrinkerF653 searchDrinkerF655),
  (searchDrinkerF660, .mp 527 528),
  (searchDrinkerF659, .mp 524 529),
  (searchDrinkerF663, .prop 0 searchDrinkerF655 searchDrinkerF20 searchDrinkerF655),
  (searchDrinkerF665, .prop 0 searchDrinkerF663 searchDrinkerF23 searchDrinkerF663),
  (searchDrinkerF664, .mp 531 532),
  (searchDrinkerF668, .prop 1 searchDrinkerF23 searchDrinkerF655 searchDrinkerF662),
  (searchDrinkerF667, .mp 533 534),
  (searchDrinkerF666, .mp 530 535),
  (searchDrinkerF670, .prop 0 searchDrinkerF666 searchDrinkerF27 searchDrinkerF666),
  (searchDrinkerF669, .mp 536 537),
  (searchDrinkerF672, .prop 1 searchDrinkerF12 searchDrinkerF23 searchDrinkerF9),
  (searchDrinkerF674, .prop 0 searchDrinkerF672 searchDrinkerF15 searchDrinkerF672),
  (searchDrinkerF673, .mp 539 540),
  (searchDrinkerF677, .prop 1 searchDrinkerF15 searchDrinkerF643 searchDrinkerF671),
  (searchDrinkerF676, .mp 541 542),
  (searchDrinkerF680, .prop 1 searchDrinkerF15 searchDrinkerF653 searchDrinkerF420),
  (searchDrinkerF682, .prop 0 searchDrinkerF680 searchDrinkerF645 searchDrinkerF680),
  (searchDrinkerF681, .mp 544 545),
  (searchDrinkerF685, .prop 1 searchDrinkerF645 searchDrinkerF675 searchDrinkerF679),
  (searchDrinkerF684, .mp 546 547),
  (searchDrinkerF683, .mp 543 548),
  (searchDrinkerF687, .prop 0 searchDrinkerF683 searchDrinkerF20 searchDrinkerF683),
  (searchDrinkerF686, .mp 549 550),
  (searchDrinkerF690, .prop 1 searchDrinkerF20 searchDrinkerF645 searchDrinkerF679),
  (searchDrinkerF689, .mp 551 552),
  (searchDrinkerF693, .prop 1 searchDrinkerF20 searchDrinkerF655 searchDrinkerF678),
  (searchDrinkerF695, .prop 0 searchDrinkerF693 searchDrinkerF647 searchDrinkerF693),
  (searchDrinkerF694, .mp 554 555),
  (searchDrinkerF698, .prop 1 searchDrinkerF647 searchDrinkerF688 searchDrinkerF692),
  (searchDrinkerF697, .mp 556 557),
  (searchDrinkerF696, .mp 553 558),
  (searchDrinkerF700, .prop 0 searchDrinkerF696 searchDrinkerF23 searchDrinkerF696),
  (searchDrinkerF699, .mp 559 560),
  (searchDrinkerF703, .prop 1 searchDrinkerF23 searchDrinkerF647 searchDrinkerF692),
  (searchDrinkerF702, .mp 561 562),
  (searchDrinkerF706, .prop 1 searchDrinkerF23 searchDrinkerF662 searchDrinkerF691),
  (searchDrinkerF708, .prop 0 searchDrinkerF706 searchDrinkerF649 searchDrinkerF706),
  (searchDrinkerF707, .mp 564 565),
  (searchDrinkerF711, .prop 1 searchDrinkerF649 searchDrinkerF701 searchDrinkerF705),
  (searchDrinkerF710, .mp 566 567),
  (searchDrinkerF709, .mp 563 568),
  (searchDrinkerF713, .prop 0 searchDrinkerF709 searchDrinkerF27 searchDrinkerF709),
  (searchDrinkerF712, .mp 569 570),
  (searchDrinkerF716, .prop 1 searchDrinkerF27 searchDrinkerF649 searchDrinkerF705),
  (searchDrinkerF715, .mp 571 572),
  (searchDrinkerF719, .prop 1 searchDrinkerF27 searchDrinkerF666 searchDrinkerF704),
  (searchDrinkerF721, .prop 0 searchDrinkerF719 searchDrinkerF651 searchDrinkerF719),
  (searchDrinkerF720, .mp 574 575),
  (searchDrinkerF724, .prop 1 searchDrinkerF651 searchDrinkerF714 searchDrinkerF718),
  (searchDrinkerF723, .mp 576 577),
  (searchDrinkerF722, .mp 573 578),
  (searchDrinkerF718, .mp 523 579),
  (searchDrinkerF717, .mp 538 580),
  (searchDrinkerF726, .prop 1 searchDrinkerF12 searchDrinkerF9 searchDrinkerF49),
  (searchDrinkerF728, .prop 0 searchDrinkerF726 searchDrinkerF15 searchDrinkerF726),
  (searchDrinkerF727, .mp 582 583),
  (searchDrinkerF731, .prop 1 searchDrinkerF15 searchDrinkerF582 searchDrinkerF725),
  (searchDrinkerF730, .mp 584 585),
  (searchDrinkerF734, .prop 1 searchDrinkerF15 searchDrinkerF420 searchDrinkerF451),
  (searchDrinkerF736, .prop 0 searchDrinkerF734 searchDrinkerF595 searchDrinkerF734),
  (searchDrinkerF735, .mp 587 588),
  (searchDrinkerF739, .prop 1 searchDrinkerF595 searchDrinkerF729 searchDrinkerF733),
  (searchDrinkerF738, .mp 589 590),
  (searchDrinkerF737, .mp 586 591),
  (searchDrinkerF741, .prop 0 searchDrinkerF737 searchDrinkerF20 searchDrinkerF737),
  (searchDrinkerF740, .mp 592 593),
  (searchDrinkerF744, .prop 1 searchDrinkerF20 searchDrinkerF595 searchDrinkerF733),
  (searchDrinkerF743, .mp 594 595),
  (searchDrinkerF747, .prop 1 searchDrinkerF20 searchDrinkerF678 searchDrinkerF732),
  (searchDrinkerF749, .prop 0 searchDrinkerF747 searchDrinkerF608 searchDrinkerF747),
  (searchDrinkerF748, .mp 597 598)]

set_option maxRecDepth 100000 in
def searchDrinkerC6 : List (Formula × Just) := [
  (searchDrinkerF752, .prop 1 searchDrinkerF608 searchDrinkerF742 searchDrinkerF746),
  (searchDrinkerF751, .mp 599 600),
  (searchDrinkerF750, .mp 596 601),
  (searchDrinkerF754, .prop 0 searchDrinkerF750 searchDrinkerF23 searchDrinkerF750),
  (searchDrinkerF753, .mp 602 603),
  (searchDrinkerF757, .prop 1 searchDrinkerF23 searchDrinkerF608 searchDrinkerF746),
  (searchDrinkerF756, .mp 604 605),
  (searchDrinkerF760, .prop 1 searchDrinkerF23 searchDrinkerF691 searchDrinkerF745),
  (searchDrinkerF762, .prop 0 searchDrinkerF760 searchDrinkerF621 searchDrinkerF760),
  (searchDrinkerF761, .mp 607 608),
  (searchDrinkerF765, .prop 1 searchDrinkerF621 searchDrinkerF755 searchDrinkerF759),
  (searchDrinkerF764, .mp 609 610),
  (searchDrinkerF763, .mp 606 611),
  (searchDrinkerF767, .prop 0 searchDrinkerF763 searchDrinkerF27 searchDrinkerF763),
  (searchDrinkerF766, .mp 612 613),
  (searchDrinkerF770, .prop 1 searchDrinkerF27 searchDrinkerF621 searchDrinkerF759),
  (searchDrinkerF769, .mp 614 615),
  (searchDrinkerF773, .prop 1 searchDrinkerF27 searchDrinkerF704 searchDrinkerF758),
  (searchDrinkerF775, .prop 0 searchDrinkerF773 searchDrinkerF634 searchDrinkerF773),
  (searchDrinkerF774, .mp 617 618),
  (searchDrinkerF778, .prop 1 searchDrinkerF634 searchDrinkerF768 searchDrinkerF772),
  (searchDrinkerF777, .mp 619 620),
  (searchDrinkerF776, .mp 616 621),
  (searchDrinkerF772, .mp 512 622),
  (searchDrinkerF771, .mp 581 623),
  (searchDrinkerF780, .prop 0 searchDrinkerF468 searchDrinkerF15 searchDrinkerF468),
  (searchDrinkerF779, .mp 369 625),
  (searchDrinkerF782, .prop 0 searchDrinkerF779 searchDrinkerF20 searchDrinkerF779),
  (searchDrinkerF781, .mp 626 627),
  (searchDrinkerF784, .prop 0 searchDrinkerF781 searchDrinkerF23 searchDrinkerF781),
  (searchDrinkerF783, .mp 628 629),
  (searchDrinkerF786, .prop 0 searchDrinkerF783 searchDrinkerF27 searchDrinkerF783),
  (searchDrinkerF785, .mp 630 631),
  (searchDrinkerF789, .prop 1 searchDrinkerF15 searchDrinkerF451 searchDrinkerF467),
  (searchDrinkerF791, .prop 0 searchDrinkerF789 searchDrinkerF20 searchDrinkerF789),
  (searchDrinkerF790, .mp 633 634),
  (searchDrinkerF794, .prop 1 searchDrinkerF20 searchDrinkerF779 searchDrinkerF788),
  (searchDrinkerF793, .mp 635 636),
  (searchDrinkerF797, .prop 1 searchDrinkerF20 searchDrinkerF732 searchDrinkerF787),
  (searchDrinkerF799, .prop 0 searchDrinkerF797 searchDrinkerF781 searchDrinkerF797),
  (searchDrinkerF798, .mp 638 639),
  (searchDrinkerF802, .prop 1 searchDrinkerF781 searchDrinkerF792 searchDrinkerF796),
  (searchDrinkerF801, .mp 640 641),
  (searchDrinkerF800, .mp 637 642),
  (searchDrinkerF804, .prop 0 searchDrinkerF800 searchDrinkerF23 searchDrinkerF800),
  (searchDrinkerF803, .mp 643 644),
  (searchDrinkerF807, .prop 1 searchDrinkerF23 searchDrinkerF781 searchDrinkerF796),
  (searchDrinkerF806, .mp 645 646),
  (searchDrinkerF810, .prop 1 searchDrinkerF23 searchDrinkerF745 searchDrinkerF795),
  (searchDrinkerF812, .prop 0 searchDrinkerF810 searchDrinkerF783 searchDrinkerF810),
  (searchDrinkerF811, .mp 648 649),
  (searchDrinkerF815, .prop 1 searchDrinkerF783 searchDrinkerF805 searchDrinkerF809),
  (searchDrinkerF814, .mp 650 651),
  (searchDrinkerF813, .mp 647 652),
  (searchDrinkerF817, .prop 0 searchDrinkerF813 searchDrinkerF27 searchDrinkerF813),
  (searchDrinkerF816, .mp 653 654),
  (searchDrinkerF820, .prop 1 searchDrinkerF27 searchDrinkerF783 searchDrinkerF809),
  (searchDrinkerF819, .mp 655 656),
  (searchDrinkerF823, .prop 1 searchDrinkerF27 searchDrinkerF758 searchDrinkerF808),
  (searchDrinkerF825, .prop 0 searchDrinkerF823 searchDrinkerF785 searchDrinkerF823),
  (searchDrinkerF824, .mp 658 659),
  (searchDrinkerF828, .prop 1 searchDrinkerF785 searchDrinkerF818 searchDrinkerF822),
  (searchDrinkerF827, .mp 660 661),
  (searchDrinkerF826, .mp 657 662),
  (searchDrinkerF822, .mp 632 663),
  (searchDrinkerF821, .mp 624 664),
  (searchDrinkerF830, .prop 0 searchDrinkerF48 searchDrinkerF15 searchDrinkerF48),
  (searchDrinkerF829, .mp 301 666),
  (searchDrinkerF832, .prop 0 searchDrinkerF829 searchDrinkerF20 searchDrinkerF829),
  (searchDrinkerF831, .mp 667 668),
  (searchDrinkerF834, .prop 0 searchDrinkerF831 searchDrinkerF23 searchDrinkerF831),
  (searchDrinkerF833, .mp 669 670),
  (searchDrinkerF836, .prop 0 searchDrinkerF833 searchDrinkerF27 searchDrinkerF833),
  (searchDrinkerF835, .mp 671 672),
  (searchDrinkerF838, .prop 1 searchDrinkerF15 searchDrinkerF48 searchDrinkerF0),
  (searchDrinkerF840, .prop 0 searchDrinkerF838 searchDrinkerF20 searchDrinkerF838),
  (searchDrinkerF839, .mp 674 675),
  (searchDrinkerF843, .prop 1 searchDrinkerF20 searchDrinkerF787 searchDrinkerF837),
  (searchDrinkerF842, .mp 676 677),
  (searchDrinkerF846, .prop 1 searchDrinkerF20 searchDrinkerF829 searchDrinkerF235),
  (searchDrinkerF848, .prop 0 searchDrinkerF846 searchDrinkerF795 searchDrinkerF846),
  (searchDrinkerF847, .mp 679 680),
  (searchDrinkerF851, .prop 1 searchDrinkerF795 searchDrinkerF841 searchDrinkerF845),
  (searchDrinkerF850, .mp 681 682),
  (searchDrinkerF849, .mp 678 683),
  (searchDrinkerF853, .prop 0 searchDrinkerF849 searchDrinkerF23 searchDrinkerF849),
  (searchDrinkerF852, .mp 684 685),
  (searchDrinkerF856, .prop 1 searchDrinkerF23 searchDrinkerF795 searchDrinkerF845),
  (searchDrinkerF855, .mp 686 687),
  (searchDrinkerF859, .prop 1 searchDrinkerF23 searchDrinkerF831 searchDrinkerF844),
  (searchDrinkerF861, .prop 0 searchDrinkerF859 searchDrinkerF808 searchDrinkerF859),
  (searchDrinkerF860, .mp 689 690),
  (searchDrinkerF864, .prop 1 searchDrinkerF808 searchDrinkerF854 searchDrinkerF858),
  (searchDrinkerF863, .mp 691 692),
  (searchDrinkerF862, .mp 688 693),
  (searchDrinkerF866, .prop 0 searchDrinkerF862 searchDrinkerF27 searchDrinkerF862),
  (searchDrinkerF865, .mp 694 695),
  (searchDrinkerF869, .prop 1 searchDrinkerF27 searchDrinkerF808 searchDrinkerF858),
  (searchDrinkerF868, .mp 696 697),
  (searchDrinkerF872, .prop 1 searchDrinkerF27 searchDrinkerF833 searchDrinkerF857)]

set_option maxRecDepth 100000 in
def searchDrinkerC7 : List (Formula × Just) := [
  (searchDrinkerF874, .prop 0 searchDrinkerF872 searchDrinkerF821 searchDrinkerF872),
  (searchDrinkerF873, .mp 699 700),
  (searchDrinkerF877, .prop 1 searchDrinkerF821 searchDrinkerF867 searchDrinkerF871),
  (searchDrinkerF876, .mp 701 702),
  (searchDrinkerF875, .mp 698 703),
  (searchDrinkerF871, .mp 665 704),
  (searchDrinkerF870, .mp 673 705),
  (searchDrinkerF878, .gen 706),
  (searchDrinkerF881, .allD searchDrinkerF27 searchDrinkerF857),
  (searchDrinkerF884, .allD searchDrinkerF23 searchDrinkerF844),
  (searchDrinkerF887, .allD searchDrinkerF9 searchDrinkerF235),
  (searchDrinkerF889, .allD searchDrinkerF15 searchDrinkerF0),
  (searchDrinkerF891, .prop 0 searchDrinkerF889 searchDrinkerF9 searchDrinkerF889),
  (searchDrinkerF890, .mp 711 712),
  (searchDrinkerF894, .prop 1 searchDrinkerF9 searchDrinkerF885 searchDrinkerF888),
  (searchDrinkerF893, .mp 713 714),
  (searchDrinkerF896, .prop 0 searchDrinkerF893 searchDrinkerF882 searchDrinkerF893),
  (searchDrinkerF895, .mp 715 716),
  (searchDrinkerF899, .prop 1 searchDrinkerF882 searchDrinkerF886 searchDrinkerF892),
  (searchDrinkerF898, .mp 717 718),
  (searchDrinkerF897, .mp 710 719),
  (searchDrinkerF901, .prop 0 searchDrinkerF897 searchDrinkerF23 searchDrinkerF897),
  (searchDrinkerF900, .mp 720 721),
  (searchDrinkerF904, .prop 1 searchDrinkerF23 searchDrinkerF882 searchDrinkerF892),
  (searchDrinkerF903, .mp 722 723),
  (searchDrinkerF906, .prop 0 searchDrinkerF903 searchDrinkerF879 searchDrinkerF903),
  (searchDrinkerF905, .mp 724 725),
  (searchDrinkerF909, .prop 1 searchDrinkerF879 searchDrinkerF883 searchDrinkerF902),
  (searchDrinkerF908, .mp 726 727),
  (searchDrinkerF907, .mp 709 728),
  (searchDrinkerF911, .prop 0 searchDrinkerF907 searchDrinkerF27 searchDrinkerF907),
  (searchDrinkerF910, .mp 729 730),
  (searchDrinkerF914, .prop 1 searchDrinkerF27 searchDrinkerF879 searchDrinkerF902),
  (searchDrinkerF913, .mp 731 732),
  (searchDrinkerF916, .prop 0 searchDrinkerF913 searchDrinkerF878 searchDrinkerF913),
  (searchDrinkerF915, .mp 733 734),
  (searchDrinkerF919, .prop 1 searchDrinkerF878 searchDrinkerF880 searchDrinkerF912),
  (searchDrinkerF918, .mp 735 736),
  (searchDrinkerF917, .mp 708 737),
  (searchDrinkerF912, .mp 707 738),
  (searchDrinkerF925, .prop 1 searchDrinkerF15 searchDrinkerF920 searchDrinkerF15),
  (searchDrinkerF922, .prop 0 searchDrinkerF15 searchDrinkerF920 searchDrinkerF15),
  (searchDrinkerF923, .prop 0 searchDrinkerF15 searchDrinkerF15 searchDrinkerF15),
  (searchDrinkerF924, .mp 741 740),
  (searchDrinkerF920, .mp 742 743),
  (searchDrinkerF927, .prop 0 searchDrinkerF920 searchDrinkerF9 searchDrinkerF920),
  (searchDrinkerF926, .mp 744 745),
  (searchDrinkerF929, .prop 0 searchDrinkerF926 searchDrinkerF23 searchDrinkerF926),
  (searchDrinkerF928, .mp 746 747),
  (searchDrinkerF931, .prop 0 searchDrinkerF928 searchDrinkerF27 searchDrinkerF928),
  (searchDrinkerF930, .mp 748 749),
  (searchDrinkerF933, .prop 0 searchDrinkerF15 searchDrinkerF50 searchDrinkerF15),
  (searchDrinkerF935, .prop 2 searchDrinkerF7 searchDrinkerF49 searchDrinkerF7),
  (searchDrinkerF937, .prop 0 searchDrinkerF935 searchDrinkerF15 searchDrinkerF935),
  (searchDrinkerF936, .mp 752 753),
  (searchDrinkerF940, .prop 1 searchDrinkerF15 searchDrinkerF932 searchDrinkerF934),
  (searchDrinkerF939, .mp 754 755),
  (searchDrinkerF938, .mp 751 756),
  (searchDrinkerF942, .prop 0 searchDrinkerF938 searchDrinkerF15 searchDrinkerF938),
  (searchDrinkerF941, .mp 757 758),
  (searchDrinkerF944, .prop 0 searchDrinkerF941 searchDrinkerF9 searchDrinkerF941),
  (searchDrinkerF943, .mp 759 760),
  (searchDrinkerF946, .prop 0 searchDrinkerF943 searchDrinkerF23 searchDrinkerF943),
  (searchDrinkerF945, .mp 761 762),
  (searchDrinkerF948, .prop 0 searchDrinkerF945 searchDrinkerF27 searchDrinkerF945),
  (searchDrinkerF947, .mp 763 764),
  (searchDrinkerF950, .prop 1 searchDrinkerF15 searchDrinkerF15 searchDrinkerF934),
  (searchDrinkerF952, .prop 0 searchDrinkerF950 searchDrinkerF9 searchDrinkerF950),
  (searchDrinkerF951, .mp 766 767),
  (searchDrinkerF955, .prop 1 searchDrinkerF9 searchDrinkerF941 searchDrinkerF949),
  (searchDrinkerF954, .mp 768 769),
  (searchDrinkerF958, .prop 1 searchDrinkerF9 searchDrinkerF920 searchDrinkerF938),
  (searchDrinkerF960, .prop 0 searchDrinkerF958 searchDrinkerF943 searchDrinkerF958),
  (searchDrinkerF959, .mp 771 772),
  (searchDrinkerF963, .prop 1 searchDrinkerF943 searchDrinkerF953 searchDrinkerF957),
  (searchDrinkerF962, .mp 773 774),
  (searchDrinkerF961, .mp 770 775),
  (searchDrinkerF965, .prop 0 searchDrinkerF961 searchDrinkerF23 searchDrinkerF961),
  (searchDrinkerF964, .mp 776 777),
  (searchDrinkerF968, .prop 1 searchDrinkerF23 searchDrinkerF943 searchDrinkerF957),
  (searchDrinkerF967, .mp 778 779),
  (searchDrinkerF971, .prop 1 searchDrinkerF23 searchDrinkerF926 searchDrinkerF956),
  (searchDrinkerF973, .prop 0 searchDrinkerF971 searchDrinkerF945 searchDrinkerF971),
  (searchDrinkerF972, .mp 781 782),
  (searchDrinkerF976, .prop 1 searchDrinkerF945 searchDrinkerF966 searchDrinkerF970),
  (searchDrinkerF975, .mp 783 784),
  (searchDrinkerF974, .mp 780 785),
  (searchDrinkerF978, .prop 0 searchDrinkerF974 searchDrinkerF27 searchDrinkerF974),
  (searchDrinkerF977, .mp 786 787),
  (searchDrinkerF981, .prop 1 searchDrinkerF27 searchDrinkerF945 searchDrinkerF970),
  (searchDrinkerF980, .mp 788 789),
  (searchDrinkerF984, .prop 1 searchDrinkerF27 searchDrinkerF928 searchDrinkerF969),
  (searchDrinkerF986, .prop 0 searchDrinkerF984 searchDrinkerF947 searchDrinkerF984),
  (searchDrinkerF985, .mp 791 792),
  (searchDrinkerF989, .prop 1 searchDrinkerF947 searchDrinkerF979 searchDrinkerF983),
  (searchDrinkerF988, .mp 793 794),
  (searchDrinkerF987, .mp 790 795),
  (searchDrinkerF983, .mp 765 796),
  (searchDrinkerF982, .mp 750 797),
  (searchDrinkerF991, .prop 1 searchDrinkerF15 searchDrinkerF7 searchDrinkerF49)]

set_option maxRecDepth 100000 in
def searchDrinkerC8 : List (Formula × Just) := [
  (searchDrinkerF993, .prop 0 searchDrinkerF991 searchDrinkerF9 searchDrinkerF991),
  (searchDrinkerF992, .mp 799 800),
  (searchDrinkerF996, .prop 1 searchDrinkerF9 searchDrinkerF938 searchDrinkerF990),
  (searchDrinkerF995, .mp 801 802),
  (searchDrinkerF999, .prop 1 searchDrinkerF9 searchDrinkerF888 searchDrinkerF302),
  (searchDrinkerF1001, .prop 0 searchDrinkerF999 searchDrinkerF956 searchDrinkerF999),
  (searchDrinkerF1000, .mp 804 805),
  (searchDrinkerF1004, .prop 1 searchDrinkerF956 searchDrinkerF994 searchDrinkerF998),
  (searchDrinkerF1003, .mp 806 807),
  (searchDrinkerF1002, .mp 803 808),
  (searchDrinkerF1006, .prop 0 searchDrinkerF1002 searchDrinkerF23 searchDrinkerF1002),
  (searchDrinkerF1005, .mp 809 810),
  (searchDrinkerF1009, .prop 1 searchDrinkerF23 searchDrinkerF956 searchDrinkerF998),
  (searchDrinkerF1008, .mp 811 812),
  (searchDrinkerF1012, .prop 1 searchDrinkerF23 searchDrinkerF892 searchDrinkerF997),
  (searchDrinkerF1014, .prop 0 searchDrinkerF1012 searchDrinkerF969 searchDrinkerF1012),
  (searchDrinkerF1013, .mp 814 815),
  (searchDrinkerF1017, .prop 1 searchDrinkerF969 searchDrinkerF1007 searchDrinkerF1011),
  (searchDrinkerF1016, .mp 816 817),
  (searchDrinkerF1015, .mp 813 818),
  (searchDrinkerF1019, .prop 0 searchDrinkerF1015 searchDrinkerF27 searchDrinkerF1015),
  (searchDrinkerF1018, .mp 819 820),
  (searchDrinkerF1022, .prop 1 searchDrinkerF27 searchDrinkerF969 searchDrinkerF1011),
  (searchDrinkerF1021, .mp 821 822),
  (searchDrinkerF1025, .prop 1 searchDrinkerF27 searchDrinkerF902 searchDrinkerF1010),
  (searchDrinkerF1027, .prop 0 searchDrinkerF1025 searchDrinkerF982 searchDrinkerF1025),
  (searchDrinkerF1026, .mp 824 825),
  (searchDrinkerF1030, .prop 1 searchDrinkerF982 searchDrinkerF1020 searchDrinkerF1024),
  (searchDrinkerF1029, .mp 826 827),
  (searchDrinkerF1028, .mp 823 828),
  (searchDrinkerF1024, .mp 798 829),
  (searchDrinkerF1023, .mp 739 830),
  (searchDrinkerF1032, .prop 0 searchDrinkerF920 searchDrinkerF0 searchDrinkerF920),
  (searchDrinkerF1031, .mp 744 832),
  (searchDrinkerF1035, .prop 0 searchDrinkerF1031 searchDrinkerF1033 searchDrinkerF1031),
  (searchDrinkerF1034, .mp 833 834),
  (searchDrinkerF1037, .prop 0 searchDrinkerF1034 searchDrinkerF9 searchDrinkerF1034),
  (searchDrinkerF1036, .mp 835 836),
  (searchDrinkerF1039, .prop 0 searchDrinkerF1033 searchDrinkerF15 searchDrinkerF1033),
  (searchDrinkerF1041, .prop 0 searchDrinkerF1038 searchDrinkerF0 searchDrinkerF1038),
  (searchDrinkerF1043, .prop 0 searchDrinkerF1041 searchDrinkerF1033 searchDrinkerF1041),
  (searchDrinkerF1042, .mp 839 840),
  (searchDrinkerF1046, .prop 1 searchDrinkerF1033 searchDrinkerF1038 searchDrinkerF1040),
  (searchDrinkerF1045, .mp 841 842),
  (searchDrinkerF1044, .mp 838 843),
  (searchDrinkerF1048, .prop 0 searchDrinkerF1044 searchDrinkerF9 searchDrinkerF1044),
  (searchDrinkerF1047, .mp 844 845),
  (searchDrinkerF1050, .prop 0 searchDrinkerF1033 searchDrinkerF50 searchDrinkerF1033),
  (searchDrinkerF1051, .prop 2 searchDrinkerF15 searchDrinkerF49 searchDrinkerF15),
  (searchDrinkerF1053, .prop 0 searchDrinkerF1051 searchDrinkerF1033 searchDrinkerF1051),
  (searchDrinkerF1052, .mp 848 849),
  (searchDrinkerF1056, .prop 1 searchDrinkerF1033 searchDrinkerF1049 searchDrinkerF302),
  (searchDrinkerF1055, .mp 850 851),
  (searchDrinkerF1054, .mp 847 852),
  (searchDrinkerF1058, .prop 0 searchDrinkerF1054 searchDrinkerF15 searchDrinkerF1054),
  (searchDrinkerF1057, .mp 853 854),
  (searchDrinkerF1060, .prop 0 searchDrinkerF1057 searchDrinkerF0 searchDrinkerF1057),
  (searchDrinkerF1059, .mp 855 856),
  (searchDrinkerF1062, .prop 0 searchDrinkerF1059 searchDrinkerF1033 searchDrinkerF1059),
  (searchDrinkerF1061, .mp 857 858),
  (searchDrinkerF1064, .prop 0 searchDrinkerF1061 searchDrinkerF9 searchDrinkerF1061),
  (searchDrinkerF1063, .mp 859 860),
  (searchDrinkerF1067, .prop 1 searchDrinkerF15 searchDrinkerF1033 searchDrinkerF302),
  (searchDrinkerF1069, .prop 0 searchDrinkerF1067 searchDrinkerF0 searchDrinkerF1067),
  (searchDrinkerF1068, .mp 862 863),
  (searchDrinkerF1072, .prop 1 searchDrinkerF0 searchDrinkerF1057 searchDrinkerF1066),
  (searchDrinkerF1071, .mp 864 865),
  (searchDrinkerF1075, .prop 1 searchDrinkerF0 searchDrinkerF1038 searchDrinkerF1065),
  (searchDrinkerF1077, .prop 0 searchDrinkerF1075 searchDrinkerF1059 searchDrinkerF1075),
  (searchDrinkerF1076, .mp 867 868),
  (searchDrinkerF1080, .prop 1 searchDrinkerF1059 searchDrinkerF1070 searchDrinkerF1074),
  (searchDrinkerF1079, .mp 869 870),
  (searchDrinkerF1078, .mp 866 871),
  (searchDrinkerF1082, .prop 0 searchDrinkerF1078 searchDrinkerF1033 searchDrinkerF1078),
  (searchDrinkerF1081, .mp 872 873),
  (searchDrinkerF1085, .prop 1 searchDrinkerF1033 searchDrinkerF1059 searchDrinkerF1074),
  (searchDrinkerF1084, .mp 874 875),
  (searchDrinkerF1088, .prop 1 searchDrinkerF1033 searchDrinkerF1040 searchDrinkerF1073),
  (searchDrinkerF1090, .prop 0 searchDrinkerF1088 searchDrinkerF1061 searchDrinkerF1088),
  (searchDrinkerF1089, .mp 877 878),
  (searchDrinkerF1093, .prop 1 searchDrinkerF1061 searchDrinkerF1083 searchDrinkerF1087),
  (searchDrinkerF1092, .mp 879 880),
  (searchDrinkerF1091, .mp 876 881),
  (searchDrinkerF1095, .prop 0 searchDrinkerF1091 searchDrinkerF9 searchDrinkerF1091),
  (searchDrinkerF1094, .mp 882 883),
  (searchDrinkerF1098, .prop 1 searchDrinkerF9 searchDrinkerF1061 searchDrinkerF1087),
  (searchDrinkerF1097, .mp 884 885),
  (searchDrinkerF1101, .prop 1 searchDrinkerF9 searchDrinkerF1044 searchDrinkerF1086),
  (searchDrinkerF1103, .prop 0 searchDrinkerF1101 searchDrinkerF1063 searchDrinkerF1101),
  (searchDrinkerF1102, .mp 887 888),
  (searchDrinkerF1106, .prop 1 searchDrinkerF1063 searchDrinkerF1096 searchDrinkerF1100),
  (searchDrinkerF1105, .mp 889 890),
  (searchDrinkerF1104, .mp 886 891),
  (searchDrinkerF1100, .mp 861 892),
  (searchDrinkerF1099, .mp 846 893),
  (searchDrinkerF1108, .prop 1 searchDrinkerF15 searchDrinkerF15 searchDrinkerF49),
  (searchDrinkerF1110, .prop 0 searchDrinkerF1108 searchDrinkerF0 searchDrinkerF1108),
  (searchDrinkerF1109, .mp 895 896),
  (searchDrinkerF1113, .prop 1 searchDrinkerF0 searchDrinkerF1065 searchDrinkerF1107),
  (searchDrinkerF1112, .mp 897 898)]

set_option maxRecDepth 100000 in
def searchDrinkerC9 : List (Formula × Just) := [
  (searchDrinkerF1115, .prop 1 searchDrinkerF0 searchDrinkerF920 searchDrinkerF302),
  (searchDrinkerF1117, .prop 0 searchDrinkerF1115 searchDrinkerF1073 searchDrinkerF1115),
  (searchDrinkerF1116, .mp 900 901),
  (searchDrinkerF1120, .prop 1 searchDrinkerF1073 searchDrinkerF1111 searchDrinkerF1114),
  (searchDrinkerF1119, .mp 902 903),
  (searchDrinkerF1118, .mp 899 904),
  (searchDrinkerF1122, .prop 0 searchDrinkerF1118 searchDrinkerF1033 searchDrinkerF1118),
  (searchDrinkerF1121, .mp 905 906),
  (searchDrinkerF1125, .prop 1 searchDrinkerF1033 searchDrinkerF1073 searchDrinkerF1114),
  (searchDrinkerF1124, .mp 907 908),
  (searchDrinkerF1128, .prop 1 searchDrinkerF1033 searchDrinkerF1031 searchDrinkerF310),
  (searchDrinkerF1130, .prop 0 searchDrinkerF1128 searchDrinkerF1086 searchDrinkerF1128),
  (searchDrinkerF1129, .mp 910 911),
  (searchDrinkerF1133, .prop 1 searchDrinkerF1086 searchDrinkerF1123 searchDrinkerF1127),
  (searchDrinkerF1132, .mp 912 913),
  (searchDrinkerF1131, .mp 909 914),
  (searchDrinkerF1135, .prop 0 searchDrinkerF1131 searchDrinkerF9 searchDrinkerF1131),
  (searchDrinkerF1134, .mp 915 916),
  (searchDrinkerF1138, .prop 1 searchDrinkerF9 searchDrinkerF1086 searchDrinkerF1127),
  (searchDrinkerF1137, .mp 917 918),
  (searchDrinkerF1141, .prop 1 searchDrinkerF9 searchDrinkerF1034 searchDrinkerF1126),
  (searchDrinkerF1143, .prop 0 searchDrinkerF1141 searchDrinkerF1099 searchDrinkerF1141),
  (searchDrinkerF1142, .mp 920 921),
  (searchDrinkerF1146, .prop 1 searchDrinkerF1099 searchDrinkerF1136 searchDrinkerF1140),
  (searchDrinkerF1145, .mp 922 923),
  (searchDrinkerF1144, .mp 919 924),
  (searchDrinkerF1140, .mp 894 925),
  (searchDrinkerF1139, .mp 837 926),
  (searchDrinkerF1148, .prop 0 searchDrinkerF346 searchDrinkerF1033 searchDrinkerF346),
  (searchDrinkerF1147, .mp 269 928),
  (searchDrinkerF1150, .prop 0 searchDrinkerF1147 searchDrinkerF9 searchDrinkerF1147),
  (searchDrinkerF1149, .mp 929 930),
  (searchDrinkerF1152, .prop 0 searchDrinkerF354 searchDrinkerF1033 searchDrinkerF354),
  (searchDrinkerF1151, .mp 274 932),
  (searchDrinkerF1155, .prop 1 searchDrinkerF1033 searchDrinkerF346 searchDrinkerF353),
  (searchDrinkerF1154, .mp 933 934),
  (searchDrinkerF1158, .prop 1 searchDrinkerF1033 searchDrinkerF310 searchDrinkerF352),
  (searchDrinkerF1160, .prop 0 searchDrinkerF1158 searchDrinkerF1147 searchDrinkerF1158),
  (searchDrinkerF1159, .mp 936 937),
  (searchDrinkerF1163, .prop 1 searchDrinkerF1147 searchDrinkerF1153 searchDrinkerF1157),
  (searchDrinkerF1162, .mp 938 939),
  (searchDrinkerF1161, .mp 935 940),
  (searchDrinkerF1165, .prop 0 searchDrinkerF1161 searchDrinkerF9 searchDrinkerF1161),
  (searchDrinkerF1164, .mp 941 942),
  (searchDrinkerF1168, .prop 1 searchDrinkerF9 searchDrinkerF1147 searchDrinkerF1157),
  (searchDrinkerF1167, .mp 943 944),
  (searchDrinkerF1171, .prop 1 searchDrinkerF9 searchDrinkerF1126 searchDrinkerF1156),
  (searchDrinkerF1173, .prop 0 searchDrinkerF1171 searchDrinkerF1149 searchDrinkerF1171),
  (searchDrinkerF1172, .mp 946 947),
  (searchDrinkerF1176, .prop 1 searchDrinkerF1149 searchDrinkerF1166 searchDrinkerF1170),
  (searchDrinkerF1175, .mp 948 949),
  (searchDrinkerF1174, .mp 945 950),
  (searchDrinkerF1170, .mp 931 951),
  (searchDrinkerF1169, .mp 927 952),
  (searchDrinkerF1178, .prop 0 searchDrinkerF386 searchDrinkerF1033 searchDrinkerF386),
  (searchDrinkerF1177, .mp 303 954),
  (searchDrinkerF1180, .prop 0 searchDrinkerF1177 searchDrinkerF9 searchDrinkerF1177),
  (searchDrinkerF1179, .mp 955 956),
  (searchDrinkerF1182, .prop 0 searchDrinkerF393 searchDrinkerF1033 searchDrinkerF393),
  (searchDrinkerF1181, .mp 308 958),
  (searchDrinkerF1185, .prop 1 searchDrinkerF1033 searchDrinkerF352 searchDrinkerF392),
  (searchDrinkerF1184, .mp 959 960),
  (searchDrinkerF1188, .prop 1 searchDrinkerF1033 searchDrinkerF386 searchDrinkerF8),
  (searchDrinkerF1190, .prop 0 searchDrinkerF1188 searchDrinkerF1156 searchDrinkerF1188),
  (searchDrinkerF1189, .mp 962 963),
  (searchDrinkerF1193, .prop 1 searchDrinkerF1156 searchDrinkerF1183 searchDrinkerF1187),
  (searchDrinkerF1192, .mp 964 965),
  (searchDrinkerF1191, .mp 961 966),
  (searchDrinkerF1195, .prop 0 searchDrinkerF1191 searchDrinkerF9 searchDrinkerF1191),
  (searchDrinkerF1194, .mp 967 968),
  (searchDrinkerF1198, .prop 1 searchDrinkerF9 searchDrinkerF1156 searchDrinkerF1187),
  (searchDrinkerF1197, .mp 969 970),
  (searchDrinkerF1201, .prop 1 searchDrinkerF9 searchDrinkerF1177 searchDrinkerF1186),
  (searchDrinkerF1203, .prop 0 searchDrinkerF1201 searchDrinkerF1169 searchDrinkerF1201),
  (searchDrinkerF1202, .mp 972 973),
  (searchDrinkerF1206, .prop 1 searchDrinkerF1169 searchDrinkerF1196 searchDrinkerF1200),
  (searchDrinkerF1205, .mp 974 975),
  (searchDrinkerF1204, .mp 971 976),
  (searchDrinkerF1200, .mp 953 977),
  (searchDrinkerF1199, .mp 957 978),
  (searchDrinkerF1208, .prop 0 searchDrinkerF9 searchDrinkerF1033 searchDrinkerF9),
  (searchDrinkerF1210, .prop 0 searchDrinkerF428 searchDrinkerF1033 searchDrinkerF428),
  (searchDrinkerF1209, .mp 338 981),
  (searchDrinkerF1212, .prop 0 searchDrinkerF1209 searchDrinkerF9 searchDrinkerF1209),
  (searchDrinkerF1211, .mp 982 983),
  (searchDrinkerF1215, .prop 1 searchDrinkerF1033 searchDrinkerF9 searchDrinkerF424),
  (searchDrinkerF1217, .prop 0 searchDrinkerF1215 searchDrinkerF9 searchDrinkerF1215),
  (searchDrinkerF1216, .mp 985 986),
  (searchDrinkerF1220, .prop 1 searchDrinkerF9 searchDrinkerF1209 searchDrinkerF1214),
  (searchDrinkerF1219, .mp 987 988),
  (searchDrinkerF1223, .prop 1 searchDrinkerF9 searchDrinkerF1207 searchDrinkerF1213),
  (searchDrinkerF1225, .prop 0 searchDrinkerF1223 searchDrinkerF1211 searchDrinkerF1223),
  (searchDrinkerF1224, .mp 990 991),
  (searchDrinkerF1228, .prop 1 searchDrinkerF1211 searchDrinkerF1218 searchDrinkerF1222),
  (searchDrinkerF1227, .mp 992 993),
  (searchDrinkerF1226, .mp 989 994),
  (searchDrinkerF1222, .mp 984 995),
  (searchDrinkerF1221, .mp 980 996),
  (searchDrinkerF1231, .prop 1 searchDrinkerF1033 searchDrinkerF8 searchDrinkerF49),
  (searchDrinkerF1233, .prop 0 searchDrinkerF1231 searchDrinkerF9 searchDrinkerF1231)]

set_option maxRecDepth 100000 in
def searchDrinkerC10 : List (Formula × Just) := [
  (searchDrinkerF1232, .mp 998 999),
  (searchDrinkerF1236, .prop 1 searchDrinkerF9 searchDrinkerF1213 searchDrinkerF1230),
  (searchDrinkerF1235, .mp 1000 1001),
  (searchDrinkerF1239, .prop 1 searchDrinkerF9 searchDrinkerF1186 searchDrinkerF1229),
  (searchDrinkerF1241, .prop 0 searchDrinkerF1239 searchDrinkerF1221 searchDrinkerF1239),
  (searchDrinkerF1240, .mp 1003 1004),
  (searchDrinkerF1244, .prop 1 searchDrinkerF1221 searchDrinkerF1234 searchDrinkerF1238),
  (searchDrinkerF1243, .mp 1005 1006),
  (searchDrinkerF1242, .mp 1002 1007),
  (searchDrinkerF1238, .mp 997 1008),
  (searchDrinkerF1237, .mp 979 1009),
  (searchDrinkerF1246, .prop 2 searchDrinkerF48 searchDrinkerF15 searchDrinkerF48),
  (searchDrinkerF1248, .prop 0 searchDrinkerF1246 searchDrinkerF9 searchDrinkerF1246),
  (searchDrinkerF1247, .mp 1011 1012),
  (searchDrinkerF1251, .prop 1 searchDrinkerF9 searchDrinkerF1229 searchDrinkerF1245),
  (searchDrinkerF1250, .mp 1013 1014),
  (searchDrinkerF1249, .mp 1010 1015),
  (searchDrinkerF1254, .prop 1 searchDrinkerF9 searchDrinkerF48 searchDrinkerF15),
  (searchDrinkerF1253, .mp 1016 1017),
  (searchDrinkerF1252, .mp 376 1018),
  (searchDrinkerF1256, .prop 0 searchDrinkerF1252 searchDrinkerF9 searchDrinkerF1252),
  (searchDrinkerF1255, .mp 1019 1020),
  (searchDrinkerF1258, .prop 0 searchDrinkerF1255 searchDrinkerF23 searchDrinkerF1255),
  (searchDrinkerF1257, .mp 1021 1022),
  (searchDrinkerF1260, .prop 0 searchDrinkerF1257 searchDrinkerF27 searchDrinkerF1257),
  (searchDrinkerF1259, .mp 1023 1024),
  (searchDrinkerF1262, .prop 0 searchDrinkerF491 searchDrinkerF23 searchDrinkerF491),
  (searchDrinkerF1261, .mp 396 1026),
  (searchDrinkerF1264, .prop 0 searchDrinkerF1261 searchDrinkerF27 searchDrinkerF1261),
  (searchDrinkerF1263, .mp 1027 1028),
  (searchDrinkerF1266, .prop 1 searchDrinkerF9 searchDrinkerF9 searchDrinkerF15),
  (searchDrinkerF1268, .prop 0 searchDrinkerF1266 searchDrinkerF23 searchDrinkerF1266),
  (searchDrinkerF1267, .mp 1030 1031),
  (searchDrinkerF1271, .prop 1 searchDrinkerF23 searchDrinkerF1255 searchDrinkerF1265),
  (searchDrinkerF1270, .mp 1032 1033),
  (searchDrinkerF1274, .prop 1 searchDrinkerF23 searchDrinkerF491 searchDrinkerF1252),
  (searchDrinkerF1276, .prop 0 searchDrinkerF1274 searchDrinkerF1257 searchDrinkerF1274),
  (searchDrinkerF1275, .mp 1035 1036),
  (searchDrinkerF1279, .prop 1 searchDrinkerF1257 searchDrinkerF1269 searchDrinkerF1273),
  (searchDrinkerF1278, .mp 1037 1038),
  (searchDrinkerF1277, .mp 1034 1039),
  (searchDrinkerF1281, .prop 0 searchDrinkerF1277 searchDrinkerF27 searchDrinkerF1277),
  (searchDrinkerF1280, .mp 1040 1041),
  (searchDrinkerF1284, .prop 1 searchDrinkerF27 searchDrinkerF1257 searchDrinkerF1273),
  (searchDrinkerF1283, .mp 1042 1043),
  (searchDrinkerF1287, .prop 1 searchDrinkerF27 searchDrinkerF1261 searchDrinkerF1272),
  (searchDrinkerF1289, .prop 0 searchDrinkerF1287 searchDrinkerF1259 searchDrinkerF1287),
  (searchDrinkerF1288, .mp 1045 1046),
  (searchDrinkerF1292, .prop 1 searchDrinkerF1259 searchDrinkerF1282 searchDrinkerF1286),
  (searchDrinkerF1291, .mp 1047 1048),
  (searchDrinkerF1290, .mp 1044 1049),
  (searchDrinkerF1286, .mp 1025 1050),
  (searchDrinkerF1285, .mp 1029 1051),
  (searchDrinkerF1294, .prop 1 searchDrinkerF9 searchDrinkerF15 searchDrinkerF49),
  (searchDrinkerF1296, .prop 0 searchDrinkerF1294 searchDrinkerF23 searchDrinkerF1294),
  (searchDrinkerF1295, .mp 1053 1054),
  (searchDrinkerF1299, .prop 1 searchDrinkerF23 searchDrinkerF997 searchDrinkerF1293),
  (searchDrinkerF1298, .mp 1055 1056),
  (searchDrinkerF1302, .prop 1 searchDrinkerF23 searchDrinkerF1252 searchDrinkerF574),
  (searchDrinkerF1304, .prop 0 searchDrinkerF1302 searchDrinkerF1010 searchDrinkerF1302),
  (searchDrinkerF1303, .mp 1058 1059),
  (searchDrinkerF1307, .prop 1 searchDrinkerF1010 searchDrinkerF1297 searchDrinkerF1301),
  (searchDrinkerF1306, .mp 1060 1061),
  (searchDrinkerF1305, .mp 1057 1062),
  (searchDrinkerF1309, .prop 0 searchDrinkerF1305 searchDrinkerF27 searchDrinkerF1305),
  (searchDrinkerF1308, .mp 1063 1064),
  (searchDrinkerF1312, .prop 1 searchDrinkerF27 searchDrinkerF1010 searchDrinkerF1301),
  (searchDrinkerF1311, .mp 1065 1066),
  (searchDrinkerF1315, .prop 1 searchDrinkerF27 searchDrinkerF1272 searchDrinkerF1300),
  (searchDrinkerF1317, .prop 0 searchDrinkerF1315 searchDrinkerF1023 searchDrinkerF1315),
  (searchDrinkerF1316, .mp 1068 1069),
  (searchDrinkerF1320, .prop 1 searchDrinkerF1023 searchDrinkerF1310 searchDrinkerF1314),
  (searchDrinkerF1319, .mp 1070 1071),
  (searchDrinkerF1318, .mp 1067 1072),
  (searchDrinkerF1314, .mp 831 1073),
  (searchDrinkerF1313, .mp 1052 1074),
  (searchDrinkerF1322, .prop 0 searchDrinkerF642 searchDrinkerF23 searchDrinkerF642),
  (searchDrinkerF1321, .mp 513 1076),
  (searchDrinkerF1324, .prop 0 searchDrinkerF1321 searchDrinkerF27 searchDrinkerF1321),
  (searchDrinkerF1323, .mp 1077 1078),
  (searchDrinkerF1330, .prop 1 searchDrinkerF23 searchDrinkerF1325 searchDrinkerF23),
  (searchDrinkerF1327, .prop 0 searchDrinkerF23 searchDrinkerF1325 searchDrinkerF23),
  (searchDrinkerF1328, .prop 0 searchDrinkerF23 searchDrinkerF23 searchDrinkerF23),
  (searchDrinkerF1329, .mp 1081 1080),
  (searchDrinkerF1325, .mp 1082 1083),
  (searchDrinkerF1332, .prop 0 searchDrinkerF1325 searchDrinkerF27 searchDrinkerF1325),
  (searchDrinkerF1331, .mp 1084 1085),
  (searchDrinkerF1334, .prop 1 searchDrinkerF23 searchDrinkerF23 searchDrinkerF9),
  (searchDrinkerF1336, .prop 0 searchDrinkerF1334 searchDrinkerF27 searchDrinkerF1334),
  (searchDrinkerF1335, .mp 1087 1088),
  (searchDrinkerF1339, .prop 1 searchDrinkerF27 searchDrinkerF1321 searchDrinkerF1333),
  (searchDrinkerF1338, .mp 1089 1090),
  (searchDrinkerF1342, .prop 1 searchDrinkerF27 searchDrinkerF1325 searchDrinkerF642),
  (searchDrinkerF1344, .prop 0 searchDrinkerF1342 searchDrinkerF1323 searchDrinkerF1342),
  (searchDrinkerF1343, .mp 1092 1093),
  (searchDrinkerF1347, .prop 1 searchDrinkerF1323 searchDrinkerF1337 searchDrinkerF1341),
  (searchDrinkerF1346, .mp 1094 1095),
  (searchDrinkerF1345, .mp 1091 1096),
  (searchDrinkerF1341, .mp 1079 1097),
  (searchDrinkerF1340, .mp 1086 1098)]

set_option maxRecDepth 100000 in
def searchDrinkerC11 : List (Formula × Just) := [
  (searchDrinkerF1350, .prop 1 searchDrinkerF23 searchDrinkerF9 searchDrinkerF49),
  (searchDrinkerF1352, .prop 0 searchDrinkerF1350 searchDrinkerF27 searchDrinkerF1350),
  (searchDrinkerF1351, .mp 1100 1101),
  (searchDrinkerF1355, .prop 1 searchDrinkerF27 searchDrinkerF1300 searchDrinkerF1349),
  (searchDrinkerF1354, .mp 1102 1103),
  (searchDrinkerF1358, .prop 1 searchDrinkerF27 searchDrinkerF642 searchDrinkerF1348),
  (searchDrinkerF1360, .prop 0 searchDrinkerF1358 searchDrinkerF1313 searchDrinkerF1358),
  (searchDrinkerF1359, .mp 1105 1106),
  (searchDrinkerF1363, .prop 1 searchDrinkerF1313 searchDrinkerF1353 searchDrinkerF1357),
  (searchDrinkerF1362, .mp 1107 1108),
  (searchDrinkerF1361, .mp 1104 1109),
  (searchDrinkerF1357, .mp 1075 1110),
  (searchDrinkerF1356, .mp 1099 1111),
  (searchDrinkerF1365, .prop 0 searchDrinkerF27 searchDrinkerF50 searchDrinkerF27),
  (searchDrinkerF1367, .prop 2 searchDrinkerF26 searchDrinkerF49 searchDrinkerF26),
  (searchDrinkerF1369, .prop 0 searchDrinkerF1367 searchDrinkerF27 searchDrinkerF1367),
  (searchDrinkerF1368, .mp 1114 1115),
  (searchDrinkerF1372, .prop 1 searchDrinkerF27 searchDrinkerF1364 searchDrinkerF1366),
  (searchDrinkerF1371, .mp 1116 1117),
  (searchDrinkerF1370, .mp 1113 1118),
  (searchDrinkerF1374, .prop 2 searchDrinkerF48 searchDrinkerF23 searchDrinkerF48),
  (searchDrinkerF1376, .prop 0 searchDrinkerF1374 searchDrinkerF27 searchDrinkerF1374),
  (searchDrinkerF1375, .mp 1120 1121),
  (searchDrinkerF1379, .prop 1 searchDrinkerF27 searchDrinkerF1366 searchDrinkerF1373),
  (searchDrinkerF1378, .mp 1122 1123),
  (searchDrinkerF1377, .mp 1119 1124),
  (searchDrinkerF1381, .prop 0 searchDrinkerF48 searchDrinkerF27 searchDrinkerF48),
  (searchDrinkerF1380, .mp 301 1126),
  (searchDrinkerF1384, .prop 1 searchDrinkerF27 searchDrinkerF48 searchDrinkerF23),
  (searchDrinkerF1383, .mp 1125 1128),
  (searchDrinkerF1382, .mp 1127 1129),
  (searchDrinkerF1387, .prop 1 searchDrinkerF27 searchDrinkerF23 searchDrinkerF49),
  (searchDrinkerF1386, .mp 1112 1131),
  (searchDrinkerF1385, .mp 1130 1132),
  (searchDrinkerF1389, .prop 2 searchDrinkerF48 searchDrinkerF26 searchDrinkerF48),
  (searchDrinkerF1388, .mp 1133 1134),
  (searchDrinkerF26, .mp 301 1135)]

def searchDrinkerP0 : List Formula := []
def searchDrinkerP1 : List Formula := searchDrinkerP0 ++ searchDrinkerC0.map Prod.fst
def searchDrinkerP2 : List Formula := searchDrinkerP1 ++ searchDrinkerC1.map Prod.fst
def searchDrinkerP3 : List Formula := searchDrinkerP2 ++ searchDrinkerC2.map Prod.fst
def searchDrinkerP4 : List Formula := searchDrinkerP3 ++ searchDrinkerC3.map Prod.fst
def searchDrinkerP5 : List Formula := searchDrinkerP4 ++ searchDrinkerC4.map Prod.fst
def searchDrinkerP6 : List Formula := searchDrinkerP5 ++ searchDrinkerC5.map Prod.fst
def searchDrinkerP7 : List Formula := searchDrinkerP6 ++ searchDrinkerC6.map Prod.fst
def searchDrinkerP8 : List Formula := searchDrinkerP7 ++ searchDrinkerC7.map Prod.fst
def searchDrinkerP9 : List Formula := searchDrinkerP8 ++ searchDrinkerC8.map Prod.fst
def searchDrinkerP10 : List Formula := searchDrinkerP9 ++ searchDrinkerC9.map Prod.fst
def searchDrinkerP11 : List Formula := searchDrinkerP10 ++ searchDrinkerC10.map Prod.fst

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok0 : checkDeriv searchDrinkerP0 searchDrinkerC0 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok1 : checkDeriv searchDrinkerP1 searchDrinkerC1 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok2 : checkDeriv searchDrinkerP2 searchDrinkerC2 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok3 : checkDeriv searchDrinkerP3 searchDrinkerC3 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok4 : checkDeriv searchDrinkerP4 searchDrinkerC4 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok5 : checkDeriv searchDrinkerP5 searchDrinkerC5 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok6 : checkDeriv searchDrinkerP6 searchDrinkerC6 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok7 : checkDeriv searchDrinkerP7 searchDrinkerC7 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok8 : checkDeriv searchDrinkerP8 searchDrinkerC8 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok9 : checkDeriv searchDrinkerP9 searchDrinkerC9 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok10 : checkDeriv searchDrinkerP10 searchDrinkerC10 = true :=
    by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 37 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok11 : checkDeriv searchDrinkerP11 searchDrinkerC11 = true :=
    by decide +kernel

def searchDrinkerT11 : List (Formula × Just) := searchDrinkerC11
def searchDrinkerT10 : List (Formula × Just) := searchDrinkerC10 ++ searchDrinkerT11
def searchDrinkerT9 : List (Formula × Just) := searchDrinkerC9 ++ searchDrinkerT10
def searchDrinkerT8 : List (Formula × Just) := searchDrinkerC8 ++ searchDrinkerT9
def searchDrinkerT7 : List (Formula × Just) := searchDrinkerC7 ++ searchDrinkerT8
def searchDrinkerT6 : List (Formula × Just) := searchDrinkerC6 ++ searchDrinkerT7
def searchDrinkerT5 : List (Formula × Just) := searchDrinkerC5 ++ searchDrinkerT6
def searchDrinkerT4 : List (Formula × Just) := searchDrinkerC4 ++ searchDrinkerT5
def searchDrinkerT3 : List (Formula × Just) := searchDrinkerC3 ++ searchDrinkerT4
def searchDrinkerT2 : List (Formula × Just) := searchDrinkerC2 ++ searchDrinkerT3
def searchDrinkerT1 : List (Formula × Just) := searchDrinkerC1 ++ searchDrinkerT2
def searchDrinkerT0 : List (Formula × Just) := searchDrinkerC0 ++ searchDrinkerT1

theorem searchDrinker_tail11 : checkDeriv searchDrinkerP11 searchDrinkerT11 = true :=
    searchDrinker_ok11
theorem searchDrinker_tail10 : checkDeriv searchDrinkerP10 searchDrinkerT10 = true := by
  rw [searchDrinkerT10, checkDeriv_append, searchDrinker_ok10, Bool.true_and]
  exact searchDrinker_tail11
theorem searchDrinker_tail9 : checkDeriv searchDrinkerP9 searchDrinkerT9 = true := by
  rw [searchDrinkerT9, checkDeriv_append, searchDrinker_ok9, Bool.true_and]
  exact searchDrinker_tail10
theorem searchDrinker_tail8 : checkDeriv searchDrinkerP8 searchDrinkerT8 = true := by
  rw [searchDrinkerT8, checkDeriv_append, searchDrinker_ok8, Bool.true_and]
  exact searchDrinker_tail9
theorem searchDrinker_tail7 : checkDeriv searchDrinkerP7 searchDrinkerT7 = true := by
  rw [searchDrinkerT7, checkDeriv_append, searchDrinker_ok7, Bool.true_and]
  exact searchDrinker_tail8
theorem searchDrinker_tail6 : checkDeriv searchDrinkerP6 searchDrinkerT6 = true := by
  rw [searchDrinkerT6, checkDeriv_append, searchDrinker_ok6, Bool.true_and]
  exact searchDrinker_tail7
theorem searchDrinker_tail5 : checkDeriv searchDrinkerP5 searchDrinkerT5 = true := by
  rw [searchDrinkerT5, checkDeriv_append, searchDrinker_ok5, Bool.true_and]
  exact searchDrinker_tail6
theorem searchDrinker_tail4 : checkDeriv searchDrinkerP4 searchDrinkerT4 = true := by
  rw [searchDrinkerT4, checkDeriv_append, searchDrinker_ok4, Bool.true_and]
  exact searchDrinker_tail5
theorem searchDrinker_tail3 : checkDeriv searchDrinkerP3 searchDrinkerT3 = true := by
  rw [searchDrinkerT3, checkDeriv_append, searchDrinker_ok3, Bool.true_and]
  exact searchDrinker_tail4
theorem searchDrinker_tail2 : checkDeriv searchDrinkerP2 searchDrinkerT2 = true := by
  rw [searchDrinkerT2, checkDeriv_append, searchDrinker_ok2, Bool.true_and]
  exact searchDrinker_tail3
theorem searchDrinker_tail1 : checkDeriv searchDrinkerP1 searchDrinkerT1 = true := by
  rw [searchDrinkerT1, checkDeriv_append, searchDrinker_ok1, Bool.true_and]
  exact searchDrinker_tail2
theorem searchDrinker_tail0 : checkDeriv searchDrinkerP0 searchDrinkerT0 = true := by
  rw [searchDrinkerT0, checkDeriv_append, searchDrinker_ok0, Bool.true_and]
  exact searchDrinker_tail1

set_option maxRecDepth 100000 in
/-- The formula above, found by the search and checked by the kernel. -/
theorem searchDrinker_checks : Derives searchDrinkerT0 searchDrinkerF26 :=
  ⟨searchDrinker_tail0, by decide +kernel⟩

end Ant.FOL
