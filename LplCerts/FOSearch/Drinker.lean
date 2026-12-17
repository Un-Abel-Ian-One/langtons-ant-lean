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
-- found by tools/fo_search.py: 241 lines, 302 formulas, checked in 3 chunks

def searchDrinkerF0 : Formula := .atom 1 [0]
def searchDrinkerF1 : Formula := .neg searchDrinkerF0
def searchDrinkerF2 : Formula := .atom 0 []
def searchDrinkerF3 : Formula := .imp searchDrinkerF2 searchDrinkerF2
def searchDrinkerF4 : Formula := .neg searchDrinkerF3
def searchDrinkerF5 : Formula := .neg searchDrinkerF4
def searchDrinkerF6 : Formula := .imp searchDrinkerF5 searchDrinkerF1
def searchDrinkerF7 : Formula := .imp searchDrinkerF1 searchDrinkerF6
def searchDrinkerF8 : Formula := .imp searchDrinkerF0 searchDrinkerF4
def searchDrinkerF9 : Formula := .imp searchDrinkerF6 searchDrinkerF8
def searchDrinkerF10 : Formula := .imp searchDrinkerF1 searchDrinkerF9
def searchDrinkerF11 : Formula := .imp searchDrinkerF9 searchDrinkerF10
def searchDrinkerF12 : Formula := .imp searchDrinkerF1 searchDrinkerF8
def searchDrinkerF13 : Formula := .imp searchDrinkerF7 searchDrinkerF12
def searchDrinkerF14 : Formula := .imp searchDrinkerF10 searchDrinkerF13
def searchDrinkerF15 : Formula := .all searchDrinkerF0
def searchDrinkerF16 : Formula := .imp searchDrinkerF0 searchDrinkerF15
def searchDrinkerF17 : Formula := .neg searchDrinkerF16
def searchDrinkerF18 : Formula := .imp searchDrinkerF17 searchDrinkerF8
def searchDrinkerF19 : Formula := .imp searchDrinkerF8 searchDrinkerF18
def searchDrinkerF20 : Formula := .imp searchDrinkerF1 searchDrinkerF19
def searchDrinkerF21 : Formula := .imp searchDrinkerF19 searchDrinkerF20
def searchDrinkerF22 : Formula := .imp searchDrinkerF1 searchDrinkerF18
def searchDrinkerF23 : Formula := .imp searchDrinkerF12 searchDrinkerF22
def searchDrinkerF24 : Formula := .imp searchDrinkerF20 searchDrinkerF23
def searchDrinkerF25 : Formula := .neg searchDrinkerF15
def searchDrinkerF26 : Formula := .imp searchDrinkerF25 searchDrinkerF1
def searchDrinkerF27 : Formula := .imp searchDrinkerF1 searchDrinkerF26
def searchDrinkerF28 : Formula := .imp searchDrinkerF26 searchDrinkerF16
def searchDrinkerF29 : Formula := .imp searchDrinkerF1 searchDrinkerF28
def searchDrinkerF30 : Formula := .imp searchDrinkerF28 searchDrinkerF29
def searchDrinkerF31 : Formula := .imp searchDrinkerF1 searchDrinkerF16
def searchDrinkerF32 : Formula := .imp searchDrinkerF27 searchDrinkerF31
def searchDrinkerF33 : Formula := .imp searchDrinkerF29 searchDrinkerF32
def searchDrinkerF34 : Formula := .neg searchDrinkerF17
def searchDrinkerF35 : Formula := .neg searchDrinkerF34
def searchDrinkerF36 : Formula := .imp searchDrinkerF16 searchDrinkerF35
def searchDrinkerF37 : Formula := .imp searchDrinkerF35 searchDrinkerF36
def searchDrinkerF38 : Formula := .neg searchDrinkerF36
def searchDrinkerF39 : Formula := .neg searchDrinkerF38
def searchDrinkerF40 : Formula := .imp searchDrinkerF39 searchDrinkerF35
def searchDrinkerF41 : Formula := .imp searchDrinkerF35 searchDrinkerF40
def searchDrinkerF42 : Formula := .imp searchDrinkerF34 searchDrinkerF38
def searchDrinkerF43 : Formula := .imp searchDrinkerF40 searchDrinkerF42
def searchDrinkerF44 : Formula := .imp searchDrinkerF35 searchDrinkerF43
def searchDrinkerF45 : Formula := .imp searchDrinkerF43 searchDrinkerF44
def searchDrinkerF46 : Formula := .imp searchDrinkerF35 searchDrinkerF42
def searchDrinkerF47 : Formula := .imp searchDrinkerF41 searchDrinkerF46
def searchDrinkerF48 : Formula := .imp searchDrinkerF44 searchDrinkerF47
def searchDrinkerF49 : Formula := .imp searchDrinkerF36 searchDrinkerF17
def searchDrinkerF50 : Formula := .imp searchDrinkerF42 searchDrinkerF49
def searchDrinkerF51 : Formula := .imp searchDrinkerF35 searchDrinkerF50
def searchDrinkerF52 : Formula := .imp searchDrinkerF50 searchDrinkerF51
def searchDrinkerF53 : Formula := .imp searchDrinkerF35 searchDrinkerF49
def searchDrinkerF54 : Formula := .imp searchDrinkerF46 searchDrinkerF53
def searchDrinkerF55 : Formula := .imp searchDrinkerF51 searchDrinkerF54
def searchDrinkerF56 : Formula := .imp searchDrinkerF35 searchDrinkerF17
def searchDrinkerF57 : Formula := .imp searchDrinkerF37 searchDrinkerF56
def searchDrinkerF58 : Formula := .imp searchDrinkerF53 searchDrinkerF57
def searchDrinkerF59 : Formula := .imp searchDrinkerF16 searchDrinkerF34
def searchDrinkerF60 : Formula := .imp searchDrinkerF56 searchDrinkerF59
def searchDrinkerF61 : Formula := .imp searchDrinkerF1 searchDrinkerF59
def searchDrinkerF62 : Formula := .imp searchDrinkerF59 searchDrinkerF61
def searchDrinkerF63 : Formula := .imp searchDrinkerF1 searchDrinkerF34
def searchDrinkerF64 : Formula := .imp searchDrinkerF31 searchDrinkerF63
def searchDrinkerF65 : Formula := .imp searchDrinkerF61 searchDrinkerF64
def searchDrinkerF66 : Formula := .imp searchDrinkerF17 searchDrinkerF0
def searchDrinkerF67 : Formula := .imp searchDrinkerF63 searchDrinkerF66
def searchDrinkerF68 : Formula := .imp searchDrinkerF1 searchDrinkerF66
def searchDrinkerF69 : Formula := .imp searchDrinkerF66 searchDrinkerF68
def searchDrinkerF70 : Formula := .imp searchDrinkerF17 searchDrinkerF4
def searchDrinkerF71 : Formula := .imp searchDrinkerF66 searchDrinkerF70
def searchDrinkerF72 : Formula := .imp searchDrinkerF18 searchDrinkerF71
def searchDrinkerF73 : Formula := .imp searchDrinkerF1 searchDrinkerF72
def searchDrinkerF74 : Formula := .imp searchDrinkerF72 searchDrinkerF73
def searchDrinkerF75 : Formula := .imp searchDrinkerF1 searchDrinkerF71
def searchDrinkerF76 : Formula := .imp searchDrinkerF22 searchDrinkerF75
def searchDrinkerF77 : Formula := .imp searchDrinkerF73 searchDrinkerF76
def searchDrinkerF78 : Formula := .imp searchDrinkerF1 searchDrinkerF70
def searchDrinkerF79 : Formula := .imp searchDrinkerF68 searchDrinkerF78
def searchDrinkerF80 : Formula := .imp searchDrinkerF75 searchDrinkerF79
def searchDrinkerF81 : Formula := .all searchDrinkerF17
def searchDrinkerF82 : Formula := .imp searchDrinkerF81 searchDrinkerF78
def searchDrinkerF83 : Formula := .imp searchDrinkerF78 searchDrinkerF82
def searchDrinkerF84 : Formula := .imp searchDrinkerF81 searchDrinkerF17
def searchDrinkerF85 : Formula := .imp searchDrinkerF1 searchDrinkerF84
def searchDrinkerF86 : Formula := .imp searchDrinkerF84 searchDrinkerF85
def searchDrinkerF87 : Formula := .imp searchDrinkerF81 searchDrinkerF85
def searchDrinkerF88 : Formula := .imp searchDrinkerF85 searchDrinkerF87
def searchDrinkerF89 : Formula := .imp searchDrinkerF1 searchDrinkerF81
def searchDrinkerF90 : Formula := .imp searchDrinkerF81 searchDrinkerF89
def searchDrinkerF91 : Formula := .imp searchDrinkerF1 searchDrinkerF17
def searchDrinkerF92 : Formula := .imp searchDrinkerF89 searchDrinkerF91
def searchDrinkerF93 : Formula := .imp searchDrinkerF85 searchDrinkerF92
def searchDrinkerF94 : Formula := .imp searchDrinkerF81 searchDrinkerF93
def searchDrinkerF95 : Formula := .imp searchDrinkerF93 searchDrinkerF94
def searchDrinkerF96 : Formula := .imp searchDrinkerF81 searchDrinkerF92
def searchDrinkerF97 : Formula := .imp searchDrinkerF87 searchDrinkerF96
def searchDrinkerF98 : Formula := .imp searchDrinkerF94 searchDrinkerF97
def searchDrinkerF99 : Formula := .imp searchDrinkerF81 searchDrinkerF91
def searchDrinkerF100 : Formula := .imp searchDrinkerF90 searchDrinkerF99
def searchDrinkerF101 : Formula := .imp searchDrinkerF96 searchDrinkerF100
def searchDrinkerF102 : Formula := .imp searchDrinkerF1 searchDrinkerF4
def searchDrinkerF103 : Formula := .imp searchDrinkerF91 searchDrinkerF102
def searchDrinkerF104 : Formula := .imp searchDrinkerF78 searchDrinkerF103
def searchDrinkerF105 : Formula := .imp searchDrinkerF81 searchDrinkerF104
def searchDrinkerF106 : Formula := .imp searchDrinkerF104 searchDrinkerF105
def searchDrinkerF107 : Formula := .imp searchDrinkerF81 searchDrinkerF103
def searchDrinkerF108 : Formula := .imp searchDrinkerF82 searchDrinkerF107
def searchDrinkerF109 : Formula := .imp searchDrinkerF105 searchDrinkerF108
def searchDrinkerF110 : Formula := .imp searchDrinkerF81 searchDrinkerF102
def searchDrinkerF111 : Formula := .imp searchDrinkerF99 searchDrinkerF110
def searchDrinkerF112 : Formula := .imp searchDrinkerF107 searchDrinkerF111
def searchDrinkerF113 : Formula := .imp searchDrinkerF25 searchDrinkerF102
def searchDrinkerF114 : Formula := .imp searchDrinkerF102 searchDrinkerF113
def searchDrinkerF115 : Formula := .imp searchDrinkerF81 searchDrinkerF114
def searchDrinkerF116 : Formula := .imp searchDrinkerF114 searchDrinkerF115
def searchDrinkerF117 : Formula := .imp searchDrinkerF81 searchDrinkerF113
def searchDrinkerF118 : Formula := .imp searchDrinkerF110 searchDrinkerF117
def searchDrinkerF119 : Formula := .imp searchDrinkerF115 searchDrinkerF118
def searchDrinkerF120 : Formula := .imp searchDrinkerF0 searchDrinkerF2
def searchDrinkerF121 : Formula := .imp searchDrinkerF2 searchDrinkerF120
def searchDrinkerF122 : Formula := .imp searchDrinkerF120 searchDrinkerF2
def searchDrinkerF123 : Formula := .imp searchDrinkerF2 searchDrinkerF122
def searchDrinkerF124 : Formula := .imp searchDrinkerF121 searchDrinkerF3
def searchDrinkerF125 : Formula := .imp searchDrinkerF123 searchDrinkerF124
def searchDrinkerF126 : Formula := .imp searchDrinkerF102 searchDrinkerF3
def searchDrinkerF127 : Formula := .imp searchDrinkerF3 searchDrinkerF126
def searchDrinkerF128 : Formula := .imp searchDrinkerF3 searchDrinkerF0
def searchDrinkerF129 : Formula := .imp searchDrinkerF102 searchDrinkerF128
def searchDrinkerF130 : Formula := .imp searchDrinkerF102 searchDrinkerF0
def searchDrinkerF131 : Formula := .imp searchDrinkerF126 searchDrinkerF130
def searchDrinkerF132 : Formula := .imp searchDrinkerF129 searchDrinkerF131
def searchDrinkerF133 : Formula := .imp searchDrinkerF25 searchDrinkerF130
def searchDrinkerF134 : Formula := .imp searchDrinkerF130 searchDrinkerF133
def searchDrinkerF135 : Formula := .imp searchDrinkerF81 searchDrinkerF133
def searchDrinkerF136 : Formula := .imp searchDrinkerF133 searchDrinkerF135
def searchDrinkerF137 : Formula := .imp searchDrinkerF25 searchDrinkerF0
def searchDrinkerF138 : Formula := .imp searchDrinkerF113 searchDrinkerF137
def searchDrinkerF139 : Formula := .imp searchDrinkerF133 searchDrinkerF138
def searchDrinkerF140 : Formula := .imp searchDrinkerF81 searchDrinkerF139
def searchDrinkerF141 : Formula := .imp searchDrinkerF139 searchDrinkerF140
def searchDrinkerF142 : Formula := .imp searchDrinkerF81 searchDrinkerF138
def searchDrinkerF143 : Formula := .imp searchDrinkerF135 searchDrinkerF142
def searchDrinkerF144 : Formula := .imp searchDrinkerF140 searchDrinkerF143
def searchDrinkerF145 : Formula := .imp searchDrinkerF81 searchDrinkerF137
def searchDrinkerF146 : Formula := .imp searchDrinkerF117 searchDrinkerF145
def searchDrinkerF147 : Formula := .imp searchDrinkerF142 searchDrinkerF146
def searchDrinkerF148 : Formula := .all searchDrinkerF145
def searchDrinkerF149 : Formula := .all searchDrinkerF137
def searchDrinkerF150 : Formula := .imp searchDrinkerF81 searchDrinkerF149
def searchDrinkerF151 : Formula := .imp searchDrinkerF148 searchDrinkerF150
def searchDrinkerF152 : Formula := .imp searchDrinkerF25 searchDrinkerF15
def searchDrinkerF153 : Formula := .imp searchDrinkerF149 searchDrinkerF152
def searchDrinkerF154 : Formula := .imp searchDrinkerF81 searchDrinkerF153
def searchDrinkerF155 : Formula := .imp searchDrinkerF153 searchDrinkerF154
def searchDrinkerF156 : Formula := .imp searchDrinkerF81 searchDrinkerF152
def searchDrinkerF157 : Formula := .imp searchDrinkerF150 searchDrinkerF156
def searchDrinkerF158 : Formula := .imp searchDrinkerF154 searchDrinkerF157
def searchDrinkerF159 : Formula := .imp searchDrinkerF148 searchDrinkerF157
def searchDrinkerF160 : Formula := .imp searchDrinkerF157 searchDrinkerF159
def searchDrinkerF161 : Formula := .imp searchDrinkerF148 searchDrinkerF156
def searchDrinkerF162 : Formula := .imp searchDrinkerF151 searchDrinkerF161
def searchDrinkerF163 : Formula := .imp searchDrinkerF159 searchDrinkerF162
def searchDrinkerF164 : Formula := .imp searchDrinkerF25 searchDrinkerF25
def searchDrinkerF165 : Formula := .imp searchDrinkerF25 searchDrinkerF164
def searchDrinkerF166 : Formula := .imp searchDrinkerF164 searchDrinkerF25
def searchDrinkerF167 : Formula := .imp searchDrinkerF25 searchDrinkerF166
def searchDrinkerF168 : Formula := .imp searchDrinkerF165 searchDrinkerF164
def searchDrinkerF169 : Formula := .imp searchDrinkerF167 searchDrinkerF168
def searchDrinkerF170 : Formula := .imp searchDrinkerF81 searchDrinkerF164
def searchDrinkerF171 : Formula := .imp searchDrinkerF164 searchDrinkerF170
def searchDrinkerF172 : Formula := .imp searchDrinkerF5 searchDrinkerF25
def searchDrinkerF173 : Formula := .imp searchDrinkerF25 searchDrinkerF172
def searchDrinkerF174 : Formula := .imp searchDrinkerF15 searchDrinkerF4
def searchDrinkerF175 : Formula := .imp searchDrinkerF172 searchDrinkerF174
def searchDrinkerF176 : Formula := .imp searchDrinkerF25 searchDrinkerF175
def searchDrinkerF177 : Formula := .imp searchDrinkerF175 searchDrinkerF176
def searchDrinkerF178 : Formula := .imp searchDrinkerF25 searchDrinkerF174
def searchDrinkerF179 : Formula := .imp searchDrinkerF173 searchDrinkerF178
def searchDrinkerF180 : Formula := .imp searchDrinkerF176 searchDrinkerF179
def searchDrinkerF181 : Formula := .imp searchDrinkerF25 searchDrinkerF178
def searchDrinkerF182 : Formula := .imp searchDrinkerF178 searchDrinkerF181
def searchDrinkerF183 : Formula := .imp searchDrinkerF81 searchDrinkerF181
def searchDrinkerF184 : Formula := .imp searchDrinkerF181 searchDrinkerF183
def searchDrinkerF185 : Formula := .imp searchDrinkerF164 searchDrinkerF178
def searchDrinkerF186 : Formula := .imp searchDrinkerF181 searchDrinkerF185
def searchDrinkerF187 : Formula := .imp searchDrinkerF81 searchDrinkerF186
def searchDrinkerF188 : Formula := .imp searchDrinkerF186 searchDrinkerF187
def searchDrinkerF189 : Formula := .imp searchDrinkerF81 searchDrinkerF185
def searchDrinkerF190 : Formula := .imp searchDrinkerF183 searchDrinkerF189
def searchDrinkerF191 : Formula := .imp searchDrinkerF187 searchDrinkerF190
def searchDrinkerF192 : Formula := .imp searchDrinkerF81 searchDrinkerF178
def searchDrinkerF193 : Formula := .imp searchDrinkerF170 searchDrinkerF192
def searchDrinkerF194 : Formula := .imp searchDrinkerF189 searchDrinkerF193
def searchDrinkerF195 : Formula := .imp searchDrinkerF25 searchDrinkerF4
def searchDrinkerF196 : Formula := .imp searchDrinkerF152 searchDrinkerF195
def searchDrinkerF197 : Formula := .imp searchDrinkerF178 searchDrinkerF196
def searchDrinkerF198 : Formula := .imp searchDrinkerF81 searchDrinkerF197
def searchDrinkerF199 : Formula := .imp searchDrinkerF197 searchDrinkerF198
def searchDrinkerF200 : Formula := .imp searchDrinkerF81 searchDrinkerF196
def searchDrinkerF201 : Formula := .imp searchDrinkerF192 searchDrinkerF200
def searchDrinkerF202 : Formula := .imp searchDrinkerF198 searchDrinkerF201
def searchDrinkerF203 : Formula := .imp searchDrinkerF81 searchDrinkerF195
def searchDrinkerF204 : Formula := .imp searchDrinkerF156 searchDrinkerF203
def searchDrinkerF205 : Formula := .imp searchDrinkerF200 searchDrinkerF204
def searchDrinkerF206 : Formula := .imp searchDrinkerF17 searchDrinkerF195
def searchDrinkerF207 : Formula := .imp searchDrinkerF195 searchDrinkerF206
def searchDrinkerF208 : Formula := .imp searchDrinkerF81 searchDrinkerF207
def searchDrinkerF209 : Formula := .imp searchDrinkerF207 searchDrinkerF208
def searchDrinkerF210 : Formula := .imp searchDrinkerF81 searchDrinkerF206
def searchDrinkerF211 : Formula := .imp searchDrinkerF203 searchDrinkerF210
def searchDrinkerF212 : Formula := .imp searchDrinkerF208 searchDrinkerF211
def searchDrinkerF213 : Formula := .neg searchDrinkerF25
def searchDrinkerF214 : Formula := .imp searchDrinkerF15 searchDrinkerF213
def searchDrinkerF215 : Formula := .imp searchDrinkerF213 searchDrinkerF214
def searchDrinkerF216 : Formula := .neg searchDrinkerF214
def searchDrinkerF217 : Formula := .neg searchDrinkerF216
def searchDrinkerF218 : Formula := .imp searchDrinkerF217 searchDrinkerF213
def searchDrinkerF219 : Formula := .imp searchDrinkerF213 searchDrinkerF218
def searchDrinkerF220 : Formula := .imp searchDrinkerF25 searchDrinkerF216
def searchDrinkerF221 : Formula := .imp searchDrinkerF218 searchDrinkerF220
def searchDrinkerF222 : Formula := .imp searchDrinkerF213 searchDrinkerF221
def searchDrinkerF223 : Formula := .imp searchDrinkerF221 searchDrinkerF222
def searchDrinkerF224 : Formula := .imp searchDrinkerF213 searchDrinkerF220
def searchDrinkerF225 : Formula := .imp searchDrinkerF219 searchDrinkerF224
def searchDrinkerF226 : Formula := .imp searchDrinkerF222 searchDrinkerF225
def searchDrinkerF227 : Formula := .imp searchDrinkerF214 searchDrinkerF15
def searchDrinkerF228 : Formula := .imp searchDrinkerF220 searchDrinkerF227
def searchDrinkerF229 : Formula := .imp searchDrinkerF213 searchDrinkerF228
def searchDrinkerF230 : Formula := .imp searchDrinkerF228 searchDrinkerF229
def searchDrinkerF231 : Formula := .imp searchDrinkerF213 searchDrinkerF227
def searchDrinkerF232 : Formula := .imp searchDrinkerF224 searchDrinkerF231
def searchDrinkerF233 : Formula := .imp searchDrinkerF229 searchDrinkerF232
def searchDrinkerF234 : Formula := .imp searchDrinkerF213 searchDrinkerF15
def searchDrinkerF235 : Formula := .imp searchDrinkerF215 searchDrinkerF234
def searchDrinkerF236 : Formula := .imp searchDrinkerF231 searchDrinkerF235
def searchDrinkerF237 : Formula := .imp searchDrinkerF15 searchDrinkerF16
def searchDrinkerF238 : Formula := .imp searchDrinkerF213 searchDrinkerF237
def searchDrinkerF239 : Formula := .imp searchDrinkerF237 searchDrinkerF238
def searchDrinkerF240 : Formula := .imp searchDrinkerF213 searchDrinkerF16
def searchDrinkerF241 : Formula := .imp searchDrinkerF234 searchDrinkerF240
def searchDrinkerF242 : Formula := .imp searchDrinkerF238 searchDrinkerF241
def searchDrinkerF243 : Formula := .imp searchDrinkerF213 searchDrinkerF59
def searchDrinkerF244 : Formula := .imp searchDrinkerF59 searchDrinkerF243
def searchDrinkerF245 : Formula := .imp searchDrinkerF213 searchDrinkerF34
def searchDrinkerF246 : Formula := .imp searchDrinkerF240 searchDrinkerF245
def searchDrinkerF247 : Formula := .imp searchDrinkerF243 searchDrinkerF246
def searchDrinkerF248 : Formula := .imp searchDrinkerF17 searchDrinkerF25
def searchDrinkerF249 : Formula := .imp searchDrinkerF245 searchDrinkerF248
def searchDrinkerF250 : Formula := .imp searchDrinkerF81 searchDrinkerF248
def searchDrinkerF251 : Formula := .imp searchDrinkerF248 searchDrinkerF250
def searchDrinkerF252 : Formula := .imp searchDrinkerF248 searchDrinkerF70
def searchDrinkerF253 : Formula := .imp searchDrinkerF206 searchDrinkerF252
def searchDrinkerF254 : Formula := .imp searchDrinkerF81 searchDrinkerF253
def searchDrinkerF255 : Formula := .imp searchDrinkerF253 searchDrinkerF254
def searchDrinkerF256 : Formula := .imp searchDrinkerF81 searchDrinkerF252
def searchDrinkerF257 : Formula := .imp searchDrinkerF210 searchDrinkerF256
def searchDrinkerF258 : Formula := .imp searchDrinkerF254 searchDrinkerF257
def searchDrinkerF259 : Formula := .imp searchDrinkerF81 searchDrinkerF70
def searchDrinkerF260 : Formula := .imp searchDrinkerF250 searchDrinkerF259
def searchDrinkerF261 : Formula := .imp searchDrinkerF256 searchDrinkerF260
def searchDrinkerF262 : Formula := .imp searchDrinkerF81 searchDrinkerF4
def searchDrinkerF263 : Formula := .imp searchDrinkerF84 searchDrinkerF262
def searchDrinkerF264 : Formula := .imp searchDrinkerF259 searchDrinkerF263
def searchDrinkerF265 : Formula := .neg searchDrinkerF81
def searchDrinkerF266 : Formula := .neg searchDrinkerF265
def searchDrinkerF267 : Formula := .imp searchDrinkerF266 searchDrinkerF262
def searchDrinkerF268 : Formula := .imp searchDrinkerF262 searchDrinkerF267
def searchDrinkerF269 : Formula := .imp searchDrinkerF81 searchDrinkerF266
def searchDrinkerF270 : Formula := .imp searchDrinkerF266 searchDrinkerF269
def searchDrinkerF271 : Formula := .neg searchDrinkerF269
def searchDrinkerF272 : Formula := .neg searchDrinkerF271
def searchDrinkerF273 : Formula := .imp searchDrinkerF272 searchDrinkerF266
def searchDrinkerF274 : Formula := .imp searchDrinkerF266 searchDrinkerF273
def searchDrinkerF275 : Formula := .imp searchDrinkerF265 searchDrinkerF271
def searchDrinkerF276 : Formula := .imp searchDrinkerF273 searchDrinkerF275
def searchDrinkerF277 : Formula := .imp searchDrinkerF266 searchDrinkerF276
def searchDrinkerF278 : Formula := .imp searchDrinkerF276 searchDrinkerF277
def searchDrinkerF279 : Formula := .imp searchDrinkerF266 searchDrinkerF275
def searchDrinkerF280 : Formula := .imp searchDrinkerF274 searchDrinkerF279
def searchDrinkerF281 : Formula := .imp searchDrinkerF277 searchDrinkerF280
def searchDrinkerF282 : Formula := .imp searchDrinkerF269 searchDrinkerF81
def searchDrinkerF283 : Formula := .imp searchDrinkerF275 searchDrinkerF282
def searchDrinkerF284 : Formula := .imp searchDrinkerF266 searchDrinkerF283
def searchDrinkerF285 : Formula := .imp searchDrinkerF283 searchDrinkerF284
def searchDrinkerF286 : Formula := .imp searchDrinkerF266 searchDrinkerF282
def searchDrinkerF287 : Formula := .imp searchDrinkerF279 searchDrinkerF286
def searchDrinkerF288 : Formula := .imp searchDrinkerF284 searchDrinkerF287
def searchDrinkerF289 : Formula := .imp searchDrinkerF266 searchDrinkerF81
def searchDrinkerF290 : Formula := .imp searchDrinkerF270 searchDrinkerF289
def searchDrinkerF291 : Formula := .imp searchDrinkerF286 searchDrinkerF290
def searchDrinkerF292 : Formula := .imp searchDrinkerF266 searchDrinkerF4
def searchDrinkerF293 : Formula := .imp searchDrinkerF289 searchDrinkerF292
def searchDrinkerF294 : Formula := .imp searchDrinkerF267 searchDrinkerF293
def searchDrinkerF295 : Formula := .imp searchDrinkerF292 searchDrinkerF3
def searchDrinkerF296 : Formula := .imp searchDrinkerF3 searchDrinkerF295
def searchDrinkerF297 : Formula := .imp searchDrinkerF3 searchDrinkerF265
def searchDrinkerF298 : Formula := .imp searchDrinkerF292 searchDrinkerF297
def searchDrinkerF299 : Formula := .imp searchDrinkerF292 searchDrinkerF265
def searchDrinkerF300 : Formula := .imp searchDrinkerF295 searchDrinkerF299
def searchDrinkerF301 : Formula := .imp searchDrinkerF298 searchDrinkerF300

set_option maxRecDepth 100000 in
def searchDrinkerC0 : List (Formula × Just) := [
  (searchDrinkerF7, .prop 0 searchDrinkerF1 searchDrinkerF5 searchDrinkerF0),
  (searchDrinkerF9, .prop 2 searchDrinkerF0 searchDrinkerF4 searchDrinkerF0),
  (searchDrinkerF11, .prop 0 searchDrinkerF9 searchDrinkerF1 searchDrinkerF0),
  (searchDrinkerF10, .mp 1 2),
  (searchDrinkerF14, .prop 1 searchDrinkerF1 searchDrinkerF6 searchDrinkerF8),
  (searchDrinkerF13, .mp 3 4),
  (searchDrinkerF12, .mp 0 5),
  (searchDrinkerF19, .prop 0 searchDrinkerF8 searchDrinkerF17 searchDrinkerF8),
  (searchDrinkerF21, .prop 0 searchDrinkerF19 searchDrinkerF1 searchDrinkerF19),
  (searchDrinkerF20, .mp 7 8),
  (searchDrinkerF24, .prop 1 searchDrinkerF1 searchDrinkerF8 searchDrinkerF18),
  (searchDrinkerF23, .mp 9 10),
  (searchDrinkerF22, .mp 6 11),
  (searchDrinkerF27, .prop 0 searchDrinkerF1 searchDrinkerF25 searchDrinkerF0),
  (searchDrinkerF28, .prop 2 searchDrinkerF0 searchDrinkerF15 searchDrinkerF0),
  (searchDrinkerF30, .prop 0 searchDrinkerF28 searchDrinkerF1 searchDrinkerF0),
  (searchDrinkerF29, .mp 14 15),
  (searchDrinkerF33, .prop 1 searchDrinkerF1 searchDrinkerF26 searchDrinkerF16),
  (searchDrinkerF32, .mp 16 17),
  (searchDrinkerF31, .mp 13 18),
  (searchDrinkerF37, .prop 0 searchDrinkerF35 searchDrinkerF16 searchDrinkerF16),
  (searchDrinkerF41, .prop 0 searchDrinkerF35 searchDrinkerF39 searchDrinkerF16),
  (searchDrinkerF43, .prop 2 searchDrinkerF34 searchDrinkerF38 searchDrinkerF16),
  (searchDrinkerF45, .prop 0 searchDrinkerF43 searchDrinkerF35 searchDrinkerF16),
  (searchDrinkerF44, .mp 22 23),
  (searchDrinkerF48, .prop 1 searchDrinkerF35 searchDrinkerF40 searchDrinkerF42),
  (searchDrinkerF47, .mp 24 25),
  (searchDrinkerF46, .mp 21 26),
  (searchDrinkerF50, .prop 2 searchDrinkerF36 searchDrinkerF17 searchDrinkerF16),
  (searchDrinkerF52, .prop 0 searchDrinkerF50 searchDrinkerF35 searchDrinkerF16),
  (searchDrinkerF51, .mp 28 29),
  (searchDrinkerF55, .prop 1 searchDrinkerF35 searchDrinkerF42 searchDrinkerF49),
  (searchDrinkerF54, .mp 30 31),
  (searchDrinkerF53, .mp 27 32),
  (searchDrinkerF58, .prop 1 searchDrinkerF35 searchDrinkerF36 searchDrinkerF17),
  (searchDrinkerF57, .mp 33 34),
  (searchDrinkerF56, .mp 20 35),
  (searchDrinkerF60, .prop 2 searchDrinkerF16 searchDrinkerF34 searchDrinkerF16),
  (searchDrinkerF59, .mp 36 37),
  (searchDrinkerF62, .prop 0 searchDrinkerF59 searchDrinkerF1 searchDrinkerF59),
  (searchDrinkerF61, .mp 38 39),
  (searchDrinkerF65, .prop 1 searchDrinkerF1 searchDrinkerF16 searchDrinkerF34),
  (searchDrinkerF64, .mp 40 41),
  (searchDrinkerF63, .mp 19 42),
  (searchDrinkerF67, .prop 2 searchDrinkerF17 searchDrinkerF0 searchDrinkerF17),
  (searchDrinkerF66, .mp 43 44),
  (searchDrinkerF69, .prop 0 searchDrinkerF66 searchDrinkerF1 searchDrinkerF66),
  (searchDrinkerF68, .mp 45 46),
  (searchDrinkerF72, .prop 1 searchDrinkerF17 searchDrinkerF0 searchDrinkerF4),
  (searchDrinkerF74, .prop 0 searchDrinkerF72 searchDrinkerF1 searchDrinkerF72),
  (searchDrinkerF73, .mp 48 49),
  (searchDrinkerF77, .prop 1 searchDrinkerF1 searchDrinkerF18 searchDrinkerF71),
  (searchDrinkerF76, .mp 50 51),
  (searchDrinkerF75, .mp 12 52),
  (searchDrinkerF80, .prop 1 searchDrinkerF1 searchDrinkerF66 searchDrinkerF70),
  (searchDrinkerF79, .mp 53 54),
  (searchDrinkerF78, .mp 47 55),
  (searchDrinkerF83, .prop 0 searchDrinkerF78 searchDrinkerF81 searchDrinkerF78),
  (searchDrinkerF82, .mp 56 57),
  (searchDrinkerF84, .allE searchDrinkerF17 0),
  (searchDrinkerF86, .prop 0 searchDrinkerF84 searchDrinkerF1 searchDrinkerF84),
  (searchDrinkerF85, .mp 59 60),
  (searchDrinkerF88, .prop 0 searchDrinkerF85 searchDrinkerF81 searchDrinkerF85),
  (searchDrinkerF87, .mp 61 62),
  (searchDrinkerF90, .prop 0 searchDrinkerF81 searchDrinkerF1 searchDrinkerF81),
  (searchDrinkerF93, .prop 1 searchDrinkerF1 searchDrinkerF81 searchDrinkerF17),
  (searchDrinkerF95, .prop 0 searchDrinkerF93 searchDrinkerF81 searchDrinkerF93),
  (searchDrinkerF94, .mp 65 66),
  (searchDrinkerF98, .prop 1 searchDrinkerF81 searchDrinkerF85 searchDrinkerF92),
  (searchDrinkerF97, .mp 67 68),
  (searchDrinkerF96, .mp 63 69),
  (searchDrinkerF101, .prop 1 searchDrinkerF81 searchDrinkerF89 searchDrinkerF91),
  (searchDrinkerF100, .mp 70 71),
  (searchDrinkerF99, .mp 64 72),
  (searchDrinkerF104, .prop 1 searchDrinkerF1 searchDrinkerF17 searchDrinkerF4),
  (searchDrinkerF106, .prop 0 searchDrinkerF104 searchDrinkerF81 searchDrinkerF104),
  (searchDrinkerF105, .mp 74 75),
  (searchDrinkerF109, .prop 1 searchDrinkerF81 searchDrinkerF78 searchDrinkerF103),
  (searchDrinkerF108, .mp 76 77),
  (searchDrinkerF107, .mp 58 78),
  (searchDrinkerF112, .prop 1 searchDrinkerF81 searchDrinkerF91 searchDrinkerF102),
  (searchDrinkerF111, .mp 79 80),
  (searchDrinkerF110, .mp 73 81),
  (searchDrinkerF114, .prop 0 searchDrinkerF102 searchDrinkerF25 searchDrinkerF102),
  (searchDrinkerF116, .prop 0 searchDrinkerF114 searchDrinkerF81 searchDrinkerF114),
  (searchDrinkerF115, .mp 83 84),
  (searchDrinkerF119, .prop 1 searchDrinkerF81 searchDrinkerF102 searchDrinkerF113),
  (searchDrinkerF118, .mp 85 86),
  (searchDrinkerF117, .mp 82 87),
  (searchDrinkerF121, .prop 0 searchDrinkerF2 searchDrinkerF0 searchDrinkerF0),
  (searchDrinkerF123, .prop 0 searchDrinkerF2 searchDrinkerF120 searchDrinkerF0),
  (searchDrinkerF125, .prop 1 searchDrinkerF2 searchDrinkerF120 searchDrinkerF2),
  (searchDrinkerF124, .mp 90 91),
  (searchDrinkerF3, .mp 89 92),
  (searchDrinkerF127, .prop 0 searchDrinkerF3 searchDrinkerF102 searchDrinkerF0),
  (searchDrinkerF126, .mp 93 94),
  (searchDrinkerF129, .prop 2 searchDrinkerF3 searchDrinkerF0 searchDrinkerF0),
  (searchDrinkerF132, .prop 1 searchDrinkerF102 searchDrinkerF3 searchDrinkerF0),
  (searchDrinkerF131, .mp 96 97),
  (searchDrinkerF130, .mp 95 98)]

set_option maxRecDepth 100000 in
def searchDrinkerC1 : List (Formula × Just) := [
  (searchDrinkerF134, .prop 0 searchDrinkerF130 searchDrinkerF25 searchDrinkerF130),
  (searchDrinkerF133, .mp 99 100),
  (searchDrinkerF136, .prop 0 searchDrinkerF133 searchDrinkerF81 searchDrinkerF133),
  (searchDrinkerF135, .mp 101 102),
  (searchDrinkerF139, .prop 1 searchDrinkerF25 searchDrinkerF102 searchDrinkerF0),
  (searchDrinkerF141, .prop 0 searchDrinkerF139 searchDrinkerF81 searchDrinkerF139),
  (searchDrinkerF140, .mp 104 105),
  (searchDrinkerF144, .prop 1 searchDrinkerF81 searchDrinkerF133 searchDrinkerF138),
  (searchDrinkerF143, .mp 106 107),
  (searchDrinkerF142, .mp 103 108),
  (searchDrinkerF147, .prop 1 searchDrinkerF81 searchDrinkerF113 searchDrinkerF137),
  (searchDrinkerF146, .mp 109 110),
  (searchDrinkerF145, .mp 88 111),
  (searchDrinkerF148, .gen 112),
  (searchDrinkerF151, .allD searchDrinkerF81 searchDrinkerF137),
  (searchDrinkerF153, .allD searchDrinkerF25 searchDrinkerF0),
  (searchDrinkerF155, .prop 0 searchDrinkerF153 searchDrinkerF81 searchDrinkerF153),
  (searchDrinkerF154, .mp 115 116),
  (searchDrinkerF158, .prop 1 searchDrinkerF81 searchDrinkerF149 searchDrinkerF152),
  (searchDrinkerF157, .mp 117 118),
  (searchDrinkerF160, .prop 0 searchDrinkerF157 searchDrinkerF148 searchDrinkerF157),
  (searchDrinkerF159, .mp 119 120),
  (searchDrinkerF163, .prop 1 searchDrinkerF148 searchDrinkerF150 searchDrinkerF156),
  (searchDrinkerF162, .mp 121 122),
  (searchDrinkerF161, .mp 114 123),
  (searchDrinkerF156, .mp 113 124),
  (searchDrinkerF165, .prop 0 searchDrinkerF25 searchDrinkerF25 searchDrinkerF25),
  (searchDrinkerF167, .prop 0 searchDrinkerF25 searchDrinkerF164 searchDrinkerF25),
  (searchDrinkerF169, .prop 1 searchDrinkerF25 searchDrinkerF164 searchDrinkerF25),
  (searchDrinkerF168, .mp 127 128),
  (searchDrinkerF164, .mp 126 129),
  (searchDrinkerF171, .prop 0 searchDrinkerF164 searchDrinkerF81 searchDrinkerF164),
  (searchDrinkerF170, .mp 130 131),
  (searchDrinkerF173, .prop 0 searchDrinkerF25 searchDrinkerF5 searchDrinkerF15),
  (searchDrinkerF175, .prop 2 searchDrinkerF15 searchDrinkerF4 searchDrinkerF15),
  (searchDrinkerF177, .prop 0 searchDrinkerF175 searchDrinkerF25 searchDrinkerF15),
  (searchDrinkerF176, .mp 134 135),
  (searchDrinkerF180, .prop 1 searchDrinkerF25 searchDrinkerF172 searchDrinkerF174),
  (searchDrinkerF179, .mp 136 137),
  (searchDrinkerF178, .mp 133 138),
  (searchDrinkerF182, .prop 0 searchDrinkerF178 searchDrinkerF25 searchDrinkerF178),
  (searchDrinkerF181, .mp 139 140),
  (searchDrinkerF184, .prop 0 searchDrinkerF181 searchDrinkerF81 searchDrinkerF181),
  (searchDrinkerF183, .mp 141 142),
  (searchDrinkerF186, .prop 1 searchDrinkerF25 searchDrinkerF25 searchDrinkerF174),
  (searchDrinkerF188, .prop 0 searchDrinkerF186 searchDrinkerF81 searchDrinkerF186),
  (searchDrinkerF187, .mp 144 145),
  (searchDrinkerF191, .prop 1 searchDrinkerF81 searchDrinkerF181 searchDrinkerF185),
  (searchDrinkerF190, .mp 146 147),
  (searchDrinkerF189, .mp 143 148),
  (searchDrinkerF194, .prop 1 searchDrinkerF81 searchDrinkerF164 searchDrinkerF178),
  (searchDrinkerF193, .mp 149 150),
  (searchDrinkerF192, .mp 132 151),
  (searchDrinkerF197, .prop 1 searchDrinkerF25 searchDrinkerF15 searchDrinkerF4),
  (searchDrinkerF199, .prop 0 searchDrinkerF197 searchDrinkerF81 searchDrinkerF197),
  (searchDrinkerF198, .mp 153 154),
  (searchDrinkerF202, .prop 1 searchDrinkerF81 searchDrinkerF178 searchDrinkerF196),
  (searchDrinkerF201, .mp 155 156),
  (searchDrinkerF200, .mp 152 157),
  (searchDrinkerF205, .prop 1 searchDrinkerF81 searchDrinkerF152 searchDrinkerF195),
  (searchDrinkerF204, .mp 158 159),
  (searchDrinkerF203, .mp 125 160),
  (searchDrinkerF207, .prop 0 searchDrinkerF195 searchDrinkerF17 searchDrinkerF195),
  (searchDrinkerF209, .prop 0 searchDrinkerF207 searchDrinkerF81 searchDrinkerF207),
  (searchDrinkerF208, .mp 162 163),
  (searchDrinkerF212, .prop 1 searchDrinkerF81 searchDrinkerF195 searchDrinkerF206),
  (searchDrinkerF211, .mp 164 165),
  (searchDrinkerF210, .mp 161 166),
  (searchDrinkerF215, .prop 0 searchDrinkerF213 searchDrinkerF15 searchDrinkerF15),
  (searchDrinkerF219, .prop 0 searchDrinkerF213 searchDrinkerF217 searchDrinkerF15),
  (searchDrinkerF221, .prop 2 searchDrinkerF25 searchDrinkerF216 searchDrinkerF15),
  (searchDrinkerF223, .prop 0 searchDrinkerF221 searchDrinkerF213 searchDrinkerF15),
  (searchDrinkerF222, .mp 170 171),
  (searchDrinkerF226, .prop 1 searchDrinkerF213 searchDrinkerF218 searchDrinkerF220),
  (searchDrinkerF225, .mp 172 173),
  (searchDrinkerF224, .mp 169 174),
  (searchDrinkerF228, .prop 2 searchDrinkerF214 searchDrinkerF15 searchDrinkerF15),
  (searchDrinkerF230, .prop 0 searchDrinkerF228 searchDrinkerF213 searchDrinkerF15),
  (searchDrinkerF229, .mp 176 177),
  (searchDrinkerF233, .prop 1 searchDrinkerF213 searchDrinkerF220 searchDrinkerF227),
  (searchDrinkerF232, .mp 178 179),
  (searchDrinkerF231, .mp 175 180),
  (searchDrinkerF236, .prop 1 searchDrinkerF213 searchDrinkerF214 searchDrinkerF15),
  (searchDrinkerF235, .mp 181 182),
  (searchDrinkerF234, .mp 168 183),
  (searchDrinkerF237, .prop 0 searchDrinkerF15 searchDrinkerF0 searchDrinkerF15),
  (searchDrinkerF239, .prop 0 searchDrinkerF237 searchDrinkerF213 searchDrinkerF237),
  (searchDrinkerF238, .mp 185 186),
  (searchDrinkerF242, .prop 1 searchDrinkerF213 searchDrinkerF15 searchDrinkerF16),
  (searchDrinkerF241, .mp 187 188),
  (searchDrinkerF240, .mp 184 189),
  (searchDrinkerF244, .prop 0 searchDrinkerF59 searchDrinkerF213 searchDrinkerF59),
  (searchDrinkerF243, .mp 38 191),
  (searchDrinkerF247, .prop 1 searchDrinkerF213 searchDrinkerF16 searchDrinkerF34),
  (searchDrinkerF246, .mp 192 193),
  (searchDrinkerF245, .mp 190 194),
  (searchDrinkerF249, .prop 2 searchDrinkerF17 searchDrinkerF25 searchDrinkerF17),
  (searchDrinkerF248, .mp 195 196),
  (searchDrinkerF251, .prop 0 searchDrinkerF248 searchDrinkerF81 searchDrinkerF248),
  (searchDrinkerF250, .mp 197 198)]

set_option maxRecDepth 100000 in
def searchDrinkerC2 : List (Formula × Just) := [
  (searchDrinkerF253, .prop 1 searchDrinkerF17 searchDrinkerF25 searchDrinkerF4),
  (searchDrinkerF255, .prop 0 searchDrinkerF253 searchDrinkerF81 searchDrinkerF253),
  (searchDrinkerF254, .mp 200 201),
  (searchDrinkerF258, .prop 1 searchDrinkerF81 searchDrinkerF206 searchDrinkerF252),
  (searchDrinkerF257, .mp 202 203),
  (searchDrinkerF256, .mp 167 204),
  (searchDrinkerF261, .prop 1 searchDrinkerF81 searchDrinkerF248 searchDrinkerF70),
  (searchDrinkerF260, .mp 205 206),
  (searchDrinkerF259, .mp 199 207),
  (searchDrinkerF264, .prop 1 searchDrinkerF81 searchDrinkerF17 searchDrinkerF4),
  (searchDrinkerF263, .mp 208 209),
  (searchDrinkerF262, .mp 59 210),
  (searchDrinkerF268, .prop 0 searchDrinkerF262 searchDrinkerF266 searchDrinkerF262),
  (searchDrinkerF267, .mp 211 212),
  (searchDrinkerF270, .prop 0 searchDrinkerF266 searchDrinkerF81 searchDrinkerF81),
  (searchDrinkerF274, .prop 0 searchDrinkerF266 searchDrinkerF272 searchDrinkerF81),
  (searchDrinkerF276, .prop 2 searchDrinkerF265 searchDrinkerF271 searchDrinkerF81),
  (searchDrinkerF278, .prop 0 searchDrinkerF276 searchDrinkerF266 searchDrinkerF81),
  (searchDrinkerF277, .mp 216 217),
  (searchDrinkerF281, .prop 1 searchDrinkerF266 searchDrinkerF273 searchDrinkerF275),
  (searchDrinkerF280, .mp 218 219),
  (searchDrinkerF279, .mp 215 220),
  (searchDrinkerF283, .prop 2 searchDrinkerF269 searchDrinkerF81 searchDrinkerF81),
  (searchDrinkerF285, .prop 0 searchDrinkerF283 searchDrinkerF266 searchDrinkerF81),
  (searchDrinkerF284, .mp 222 223),
  (searchDrinkerF288, .prop 1 searchDrinkerF266 searchDrinkerF275 searchDrinkerF282),
  (searchDrinkerF287, .mp 224 225),
  (searchDrinkerF286, .mp 221 226),
  (searchDrinkerF291, .prop 1 searchDrinkerF266 searchDrinkerF269 searchDrinkerF81),
  (searchDrinkerF290, .mp 227 228),
  (searchDrinkerF289, .mp 214 229),
  (searchDrinkerF294, .prop 1 searchDrinkerF266 searchDrinkerF81 searchDrinkerF4),
  (searchDrinkerF293, .mp 213 231),
  (searchDrinkerF292, .mp 230 232),
  (searchDrinkerF296, .prop 0 searchDrinkerF3 searchDrinkerF292 searchDrinkerF265),
  (searchDrinkerF295, .mp 93 234),
  (searchDrinkerF298, .prop 2 searchDrinkerF3 searchDrinkerF265 searchDrinkerF265),
  (searchDrinkerF301, .prop 1 searchDrinkerF292 searchDrinkerF3 searchDrinkerF265),
  (searchDrinkerF300, .mp 236 237),
  (searchDrinkerF299, .mp 235 238),
  (searchDrinkerF265, .mp 233 239)]

def searchDrinkerP0 : List Formula := []
def searchDrinkerP1 : List Formula := searchDrinkerP0 ++ searchDrinkerC0.map Prod.fst
def searchDrinkerP2 : List Formula := searchDrinkerP1 ++ searchDrinkerC1.map Prod.fst

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok0 : checkDeriv searchDrinkerP0 searchDrinkerC0 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok1 : checkDeriv searchDrinkerP1 searchDrinkerC1 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 41 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok2 : checkDeriv searchDrinkerP2 searchDrinkerC2 = true := by decide +kernel

def searchDrinkerT2 : List (Formula × Just) := searchDrinkerC2
def searchDrinkerT1 : List (Formula × Just) := searchDrinkerC1 ++ searchDrinkerT2
def searchDrinkerT0 : List (Formula × Just) := searchDrinkerC0 ++ searchDrinkerT1

theorem searchDrinker_tail2 : checkDeriv searchDrinkerP2 searchDrinkerT2 = true := searchDrinker_ok2
theorem searchDrinker_tail1 : checkDeriv searchDrinkerP1 searchDrinkerT1 = true := by
  rw [searchDrinkerT1, checkDeriv_append, searchDrinker_ok1, Bool.true_and]
  exact searchDrinker_tail2
theorem searchDrinker_tail0 : checkDeriv searchDrinkerP0 searchDrinkerT0 = true := by
  rw [searchDrinkerT0, checkDeriv_append, searchDrinker_ok0, Bool.true_and]
  exact searchDrinker_tail1

set_option maxRecDepth 100000 in
/-- The formula above, found by the search and checked by the kernel. -/
theorem searchDrinker_checks : Derives searchDrinkerT0 searchDrinkerF265 :=
  ⟨searchDrinker_tail0, by decide +kernel⟩

end Ant.FOL
