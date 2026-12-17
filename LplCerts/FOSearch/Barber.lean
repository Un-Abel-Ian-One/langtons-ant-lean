/-
A first-order proof found by `tools/fo_search.py`:

    ~(exists x. forall y. (R(y,x) <-> ~R(y,y)))

The derivation is for the checker of `Lpl/FOL.lean`; the kernel checks it in chunks
(`checkDeriv_append`). By `provable_iff_ant` (`Lpl/FOLAnt.lean`) the ant accepts it.
Generated: do not edit.
-/
import Lpl.FOL

namespace Ant.FOL
-- ~(exists x. forall y. (R(y,x) <-> ~R(y,y)))
-- found by tools/fo_search.py: 257 lines, 331 formulas, checked in 3 chunks

def searchBarberF0 : Formula := .atom 1 [0, 0]
def searchBarberF1 : Formula := .neg searchBarberF0
def searchBarberF2 : Formula := .neg searchBarberF1
def searchBarberF3 : Formula := .imp searchBarberF2 searchBarberF1
def searchBarberF4 : Formula := .imp searchBarberF1 searchBarberF3
def searchBarberF5 : Formula := .atom 0 []
def searchBarberF6 : Formula := .imp searchBarberF5 searchBarberF5
def searchBarberF7 : Formula := .neg searchBarberF6
def searchBarberF8 : Formula := .neg searchBarberF7
def searchBarberF9 : Formula := .imp searchBarberF8 searchBarberF2
def searchBarberF10 : Formula := .imp searchBarberF2 searchBarberF9
def searchBarberF11 : Formula := .imp searchBarberF1 searchBarberF7
def searchBarberF12 : Formula := .imp searchBarberF9 searchBarberF11
def searchBarberF13 : Formula := .imp searchBarberF2 searchBarberF12
def searchBarberF14 : Formula := .imp searchBarberF12 searchBarberF13
def searchBarberF15 : Formula := .imp searchBarberF2 searchBarberF11
def searchBarberF16 : Formula := .imp searchBarberF10 searchBarberF15
def searchBarberF17 : Formula := .imp searchBarberF13 searchBarberF16
def searchBarberF18 : Formula := .imp searchBarberF2 searchBarberF7
def searchBarberF19 : Formula := .imp searchBarberF3 searchBarberF18
def searchBarberF20 : Formula := .imp searchBarberF15 searchBarberF19
def searchBarberF21 : Formula := .imp searchBarberF1 searchBarberF19
def searchBarberF22 : Formula := .imp searchBarberF19 searchBarberF21
def searchBarberF23 : Formula := .imp searchBarberF1 searchBarberF18
def searchBarberF24 : Formula := .imp searchBarberF4 searchBarberF23
def searchBarberF25 : Formula := .imp searchBarberF21 searchBarberF24
def searchBarberF26 : Formula := .imp searchBarberF1 searchBarberF0
def searchBarberF27 : Formula := .imp searchBarberF26 searchBarberF23
def searchBarberF28 : Formula := .imp searchBarberF23 searchBarberF27
def searchBarberF29 : Formula := .imp searchBarberF8 searchBarberF1
def searchBarberF30 : Formula := .imp searchBarberF1 searchBarberF29
def searchBarberF31 : Formula := .imp searchBarberF0 searchBarberF7
def searchBarberF32 : Formula := .imp searchBarberF29 searchBarberF31
def searchBarberF33 : Formula := .imp searchBarberF1 searchBarberF32
def searchBarberF34 : Formula := .imp searchBarberF32 searchBarberF33
def searchBarberF35 : Formula := .imp searchBarberF1 searchBarberF31
def searchBarberF36 : Formula := .imp searchBarberF30 searchBarberF35
def searchBarberF37 : Formula := .imp searchBarberF33 searchBarberF36
def searchBarberF38 : Formula := .imp searchBarberF26 searchBarberF35
def searchBarberF39 : Formula := .imp searchBarberF35 searchBarberF38
def searchBarberF40 : Formula := .imp searchBarberF1 searchBarberF26
def searchBarberF41 : Formula := .imp searchBarberF26 searchBarberF40
def searchBarberF42 : Formula := .imp searchBarberF1 searchBarberF5
def searchBarberF43 : Formula := .imp searchBarberF5 searchBarberF42
def searchBarberF44 : Formula := .imp searchBarberF42 searchBarberF5
def searchBarberF45 : Formula := .imp searchBarberF5 searchBarberF44
def searchBarberF46 : Formula := .imp searchBarberF43 searchBarberF6
def searchBarberF47 : Formula := .imp searchBarberF45 searchBarberF46
def searchBarberF48 : Formula := .imp searchBarberF18 searchBarberF6
def searchBarberF49 : Formula := .imp searchBarberF6 searchBarberF48
def searchBarberF50 : Formula := .imp searchBarberF6 searchBarberF1
def searchBarberF51 : Formula := .imp searchBarberF18 searchBarberF50
def searchBarberF52 : Formula := .imp searchBarberF18 searchBarberF1
def searchBarberF53 : Formula := .imp searchBarberF48 searchBarberF52
def searchBarberF54 : Formula := .imp searchBarberF51 searchBarberF53
def searchBarberF55 : Formula := .imp searchBarberF1 searchBarberF52
def searchBarberF56 : Formula := .imp searchBarberF52 searchBarberF55
def searchBarberF57 : Formula := .imp searchBarberF26 searchBarberF55
def searchBarberF58 : Formula := .imp searchBarberF55 searchBarberF57
def searchBarberF59 : Formula := .imp searchBarberF1 searchBarberF1
def searchBarberF60 : Formula := .imp searchBarberF23 searchBarberF59
def searchBarberF61 : Formula := .imp searchBarberF55 searchBarberF60
def searchBarberF62 : Formula := .imp searchBarberF26 searchBarberF61
def searchBarberF63 : Formula := .imp searchBarberF61 searchBarberF62
def searchBarberF64 : Formula := .imp searchBarberF26 searchBarberF60
def searchBarberF65 : Formula := .imp searchBarberF57 searchBarberF64
def searchBarberF66 : Formula := .imp searchBarberF62 searchBarberF65
def searchBarberF67 : Formula := .imp searchBarberF26 searchBarberF59
def searchBarberF68 : Formula := .imp searchBarberF27 searchBarberF67
def searchBarberF69 : Formula := .imp searchBarberF64 searchBarberF68
def searchBarberF70 : Formula := .imp searchBarberF59 searchBarberF26
def searchBarberF71 : Formula := .imp searchBarberF40 searchBarberF70
def searchBarberF72 : Formula := .imp searchBarberF26 searchBarberF71
def searchBarberF73 : Formula := .imp searchBarberF71 searchBarberF72
def searchBarberF74 : Formula := .imp searchBarberF26 searchBarberF70
def searchBarberF75 : Formula := .imp searchBarberF41 searchBarberF74
def searchBarberF76 : Formula := .imp searchBarberF72 searchBarberF75
def searchBarberF77 : Formula := .imp searchBarberF26 searchBarberF26
def searchBarberF78 : Formula := .imp searchBarberF67 searchBarberF77
def searchBarberF79 : Formula := .imp searchBarberF74 searchBarberF78
def searchBarberF80 : Formula := .imp searchBarberF26 searchBarberF11
def searchBarberF81 : Formula := .imp searchBarberF35 searchBarberF80
def searchBarberF82 : Formula := .imp searchBarberF26 searchBarberF81
def searchBarberF83 : Formula := .imp searchBarberF81 searchBarberF82
def searchBarberF84 : Formula := .imp searchBarberF26 searchBarberF80
def searchBarberF85 : Formula := .imp searchBarberF38 searchBarberF84
def searchBarberF86 : Formula := .imp searchBarberF82 searchBarberF85
def searchBarberF87 : Formula := .imp searchBarberF77 searchBarberF80
def searchBarberF88 : Formula := .imp searchBarberF84 searchBarberF87
def searchBarberF89 : Formula := .imp searchBarberF0 searchBarberF1
def searchBarberF90 : Formula := .imp searchBarberF89 searchBarberF80
def searchBarberF91 : Formula := .imp searchBarberF80 searchBarberF90
def searchBarberF92 : Formula := .imp searchBarberF26 searchBarberF89
def searchBarberF93 : Formula := .imp searchBarberF89 searchBarberF92
def searchBarberF94 : Formula := .imp searchBarberF11 searchBarberF6
def searchBarberF95 : Formula := .imp searchBarberF6 searchBarberF94
def searchBarberF96 : Formula := .imp searchBarberF6 searchBarberF0
def searchBarberF97 : Formula := .imp searchBarberF11 searchBarberF96
def searchBarberF98 : Formula := .imp searchBarberF11 searchBarberF0
def searchBarberF99 : Formula := .imp searchBarberF94 searchBarberF98
def searchBarberF100 : Formula := .imp searchBarberF97 searchBarberF99
def searchBarberF101 : Formula := .imp searchBarberF26 searchBarberF98
def searchBarberF102 : Formula := .imp searchBarberF98 searchBarberF101
def searchBarberF103 : Formula := .imp searchBarberF89 searchBarberF101
def searchBarberF104 : Formula := .imp searchBarberF101 searchBarberF103
def searchBarberF105 : Formula := .imp searchBarberF26 searchBarberF0
def searchBarberF106 : Formula := .imp searchBarberF80 searchBarberF105
def searchBarberF107 : Formula := .imp searchBarberF101 searchBarberF106
def searchBarberF108 : Formula := .imp searchBarberF89 searchBarberF107
def searchBarberF109 : Formula := .imp searchBarberF107 searchBarberF108
def searchBarberF110 : Formula := .imp searchBarberF89 searchBarberF106
def searchBarberF111 : Formula := .imp searchBarberF103 searchBarberF110
def searchBarberF112 : Formula := .imp searchBarberF108 searchBarberF111
def searchBarberF113 : Formula := .imp searchBarberF89 searchBarberF105
def searchBarberF114 : Formula := .imp searchBarberF90 searchBarberF113
def searchBarberF115 : Formula := .imp searchBarberF110 searchBarberF114
def searchBarberF116 : Formula := .imp searchBarberF26 searchBarberF1
def searchBarberF117 : Formula := .imp searchBarberF105 searchBarberF116
def searchBarberF118 : Formula := .imp searchBarberF92 searchBarberF117
def searchBarberF119 : Formula := .imp searchBarberF89 searchBarberF118
def searchBarberF120 : Formula := .imp searchBarberF118 searchBarberF119
def searchBarberF121 : Formula := .imp searchBarberF89 searchBarberF117
def searchBarberF122 : Formula := .imp searchBarberF93 searchBarberF121
def searchBarberF123 : Formula := .imp searchBarberF119 searchBarberF122
def searchBarberF124 : Formula := .imp searchBarberF89 searchBarberF116
def searchBarberF125 : Formula := .imp searchBarberF113 searchBarberF124
def searchBarberF126 : Formula := .imp searchBarberF121 searchBarberF125
def searchBarberF127 : Formula := .imp searchBarberF26 searchBarberF7
def searchBarberF128 : Formula := .imp searchBarberF116 searchBarberF127
def searchBarberF129 : Formula := .imp searchBarberF80 searchBarberF128
def searchBarberF130 : Formula := .imp searchBarberF89 searchBarberF129
def searchBarberF131 : Formula := .imp searchBarberF129 searchBarberF130
def searchBarberF132 : Formula := .imp searchBarberF89 searchBarberF128
def searchBarberF133 : Formula := .imp searchBarberF90 searchBarberF132
def searchBarberF134 : Formula := .imp searchBarberF130 searchBarberF133
def searchBarberF135 : Formula := .imp searchBarberF89 searchBarberF127
def searchBarberF136 : Formula := .imp searchBarberF124 searchBarberF135
def searchBarberF137 : Formula := .imp searchBarberF132 searchBarberF136
def searchBarberF138 : Formula := .neg searchBarberF26
def searchBarberF139 : Formula := .neg searchBarberF138
def searchBarberF140 : Formula := .imp searchBarberF139 searchBarberF127
def searchBarberF141 : Formula := .imp searchBarberF127 searchBarberF140
def searchBarberF142 : Formula := .imp searchBarberF89 searchBarberF141
def searchBarberF143 : Formula := .imp searchBarberF141 searchBarberF142
def searchBarberF144 : Formula := .imp searchBarberF89 searchBarberF140
def searchBarberF145 : Formula := .imp searchBarberF135 searchBarberF144
def searchBarberF146 : Formula := .imp searchBarberF142 searchBarberF145
def searchBarberF147 : Formula := .imp searchBarberF26 searchBarberF139
def searchBarberF148 : Formula := .imp searchBarberF139 searchBarberF147
def searchBarberF149 : Formula := .neg searchBarberF147
def searchBarberF150 : Formula := .neg searchBarberF149
def searchBarberF151 : Formula := .imp searchBarberF150 searchBarberF139
def searchBarberF152 : Formula := .imp searchBarberF139 searchBarberF151
def searchBarberF153 : Formula := .imp searchBarberF138 searchBarberF149
def searchBarberF154 : Formula := .imp searchBarberF151 searchBarberF153
def searchBarberF155 : Formula := .imp searchBarberF139 searchBarberF154
def searchBarberF156 : Formula := .imp searchBarberF154 searchBarberF155
def searchBarberF157 : Formula := .imp searchBarberF139 searchBarberF153
def searchBarberF158 : Formula := .imp searchBarberF152 searchBarberF157
def searchBarberF159 : Formula := .imp searchBarberF155 searchBarberF158
def searchBarberF160 : Formula := .imp searchBarberF147 searchBarberF26
def searchBarberF161 : Formula := .imp searchBarberF153 searchBarberF160
def searchBarberF162 : Formula := .imp searchBarberF139 searchBarberF161
def searchBarberF163 : Formula := .imp searchBarberF161 searchBarberF162
def searchBarberF164 : Formula := .imp searchBarberF139 searchBarberF160
def searchBarberF165 : Formula := .imp searchBarberF157 searchBarberF164
def searchBarberF166 : Formula := .imp searchBarberF162 searchBarberF165
def searchBarberF167 : Formula := .imp searchBarberF139 searchBarberF26
def searchBarberF168 : Formula := .imp searchBarberF148 searchBarberF167
def searchBarberF169 : Formula := .imp searchBarberF164 searchBarberF168
def searchBarberF170 : Formula := .imp searchBarberF89 searchBarberF167
def searchBarberF171 : Formula := .imp searchBarberF167 searchBarberF170
def searchBarberF172 : Formula := .imp searchBarberF139 searchBarberF7
def searchBarberF173 : Formula := .imp searchBarberF167 searchBarberF172
def searchBarberF174 : Formula := .imp searchBarberF140 searchBarberF173
def searchBarberF175 : Formula := .imp searchBarberF89 searchBarberF174
def searchBarberF176 : Formula := .imp searchBarberF174 searchBarberF175
def searchBarberF177 : Formula := .imp searchBarberF89 searchBarberF173
def searchBarberF178 : Formula := .imp searchBarberF144 searchBarberF177
def searchBarberF179 : Formula := .imp searchBarberF175 searchBarberF178
def searchBarberF180 : Formula := .imp searchBarberF89 searchBarberF172
def searchBarberF181 : Formula := .imp searchBarberF170 searchBarberF180
def searchBarberF182 : Formula := .imp searchBarberF177 searchBarberF181
def searchBarberF183 : Formula := .imp searchBarberF89 searchBarberF138
def searchBarberF184 : Formula := .neg searchBarberF183
def searchBarberF185 : Formula := .imp searchBarberF184 searchBarberF180
def searchBarberF186 : Formula := .imp searchBarberF180 searchBarberF185
def searchBarberF187 : Formula := .imp searchBarberF172 searchBarberF6
def searchBarberF188 : Formula := .imp searchBarberF6 searchBarberF187
def searchBarberF189 : Formula := .imp searchBarberF6 searchBarberF138
def searchBarberF190 : Formula := .imp searchBarberF172 searchBarberF189
def searchBarberF191 : Formula := .imp searchBarberF172 searchBarberF138
def searchBarberF192 : Formula := .imp searchBarberF187 searchBarberF191
def searchBarberF193 : Formula := .imp searchBarberF190 searchBarberF192
def searchBarberF194 : Formula := .imp searchBarberF89 searchBarberF191
def searchBarberF195 : Formula := .imp searchBarberF191 searchBarberF194
def searchBarberF196 : Formula := .imp searchBarberF184 searchBarberF194
def searchBarberF197 : Formula := .imp searchBarberF194 searchBarberF196
def searchBarberF198 : Formula := .imp searchBarberF180 searchBarberF183
def searchBarberF199 : Formula := .imp searchBarberF194 searchBarberF198
def searchBarberF200 : Formula := .imp searchBarberF184 searchBarberF199
def searchBarberF201 : Formula := .imp searchBarberF199 searchBarberF200
def searchBarberF202 : Formula := .imp searchBarberF184 searchBarberF198
def searchBarberF203 : Formula := .imp searchBarberF196 searchBarberF202
def searchBarberF204 : Formula := .imp searchBarberF200 searchBarberF203
def searchBarberF205 : Formula := .imp searchBarberF184 searchBarberF183
def searchBarberF206 : Formula := .imp searchBarberF185 searchBarberF205
def searchBarberF207 : Formula := .imp searchBarberF202 searchBarberF206
def searchBarberF208 : Formula := .imp searchBarberF8 searchBarberF184
def searchBarberF209 : Formula := .imp searchBarberF184 searchBarberF208
def searchBarberF210 : Formula := .imp searchBarberF183 searchBarberF7
def searchBarberF211 : Formula := .imp searchBarberF208 searchBarberF210
def searchBarberF212 : Formula := .imp searchBarberF184 searchBarberF211
def searchBarberF213 : Formula := .imp searchBarberF211 searchBarberF212
def searchBarberF214 : Formula := .imp searchBarberF184 searchBarberF210
def searchBarberF215 : Formula := .imp searchBarberF209 searchBarberF214
def searchBarberF216 : Formula := .imp searchBarberF212 searchBarberF215
def searchBarberF217 : Formula := .imp searchBarberF184 searchBarberF7
def searchBarberF218 : Formula := .imp searchBarberF205 searchBarberF217
def searchBarberF219 : Formula := .imp searchBarberF214 searchBarberF218
def searchBarberF220 : Formula := .atom 1 [0, 1]
def searchBarberF221 : Formula := .imp searchBarberF220 searchBarberF1
def searchBarberF222 : Formula := .imp searchBarberF1 searchBarberF220
def searchBarberF223 : Formula := .neg searchBarberF222
def searchBarberF224 : Formula := .imp searchBarberF221 searchBarberF223
def searchBarberF225 : Formula := .neg searchBarberF224
def searchBarberF226 : Formula := .all searchBarberF225
def searchBarberF227 : Formula := .imp searchBarberF226 searchBarberF217
def searchBarberF228 : Formula := .imp searchBarberF217 searchBarberF227
def searchBarberF229 : Formula := .imp searchBarberF226 searchBarberF184
def searchBarberF230 : Formula := .imp searchBarberF226 searchBarberF7
def searchBarberF231 : Formula := .imp searchBarberF229 searchBarberF230
def searchBarberF232 : Formula := .imp searchBarberF227 searchBarberF231
def searchBarberF233 : Formula := .neg searchBarberF226
def searchBarberF234 : Formula := .neg searchBarberF233
def searchBarberF235 : Formula := .imp searchBarberF234 searchBarberF230
def searchBarberF236 : Formula := .imp searchBarberF230 searchBarberF235
def searchBarberF237 : Formula := .imp searchBarberF226 searchBarberF234
def searchBarberF238 : Formula := .imp searchBarberF234 searchBarberF237
def searchBarberF239 : Formula := .neg searchBarberF237
def searchBarberF240 : Formula := .neg searchBarberF239
def searchBarberF241 : Formula := .imp searchBarberF240 searchBarberF234
def searchBarberF242 : Formula := .imp searchBarberF234 searchBarberF241
def searchBarberF243 : Formula := .imp searchBarberF233 searchBarberF239
def searchBarberF244 : Formula := .imp searchBarberF241 searchBarberF243
def searchBarberF245 : Formula := .imp searchBarberF234 searchBarberF244
def searchBarberF246 : Formula := .imp searchBarberF244 searchBarberF245
def searchBarberF247 : Formula := .imp searchBarberF234 searchBarberF243
def searchBarberF248 : Formula := .imp searchBarberF242 searchBarberF247
def searchBarberF249 : Formula := .imp searchBarberF245 searchBarberF248
def searchBarberF250 : Formula := .imp searchBarberF237 searchBarberF226
def searchBarberF251 : Formula := .imp searchBarberF243 searchBarberF250
def searchBarberF252 : Formula := .imp searchBarberF234 searchBarberF251
def searchBarberF253 : Formula := .imp searchBarberF251 searchBarberF252
def searchBarberF254 : Formula := .imp searchBarberF234 searchBarberF250
def searchBarberF255 : Formula := .imp searchBarberF247 searchBarberF254
def searchBarberF256 : Formula := .imp searchBarberF252 searchBarberF255
def searchBarberF257 : Formula := .imp searchBarberF234 searchBarberF226
def searchBarberF258 : Formula := .imp searchBarberF238 searchBarberF257
def searchBarberF259 : Formula := .imp searchBarberF254 searchBarberF258
def searchBarberF260 : Formula := .imp searchBarberF234 searchBarberF7
def searchBarberF261 : Formula := .imp searchBarberF257 searchBarberF260
def searchBarberF262 : Formula := .imp searchBarberF235 searchBarberF261
def searchBarberF263 : Formula := .all searchBarberF233
def searchBarberF264 : Formula := .neg searchBarberF263
def searchBarberF265 : Formula := .imp searchBarberF264 searchBarberF260
def searchBarberF266 : Formula := .imp searchBarberF260 searchBarberF265
def searchBarberF267 : Formula := .imp searchBarberF260 searchBarberF6
def searchBarberF268 : Formula := .imp searchBarberF6 searchBarberF267
def searchBarberF269 : Formula := .imp searchBarberF6 searchBarberF233
def searchBarberF270 : Formula := .imp searchBarberF260 searchBarberF269
def searchBarberF271 : Formula := .imp searchBarberF260 searchBarberF233
def searchBarberF272 : Formula := .imp searchBarberF267 searchBarberF271
def searchBarberF273 : Formula := .imp searchBarberF270 searchBarberF272
def searchBarberF274 : Formula := .imp searchBarberF264 searchBarberF271
def searchBarberF275 : Formula := .imp searchBarberF271 searchBarberF274
def searchBarberF276 : Formula := .imp searchBarberF264 searchBarberF233
def searchBarberF277 : Formula := .imp searchBarberF265 searchBarberF276
def searchBarberF278 : Formula := .imp searchBarberF274 searchBarberF277
def searchBarberF279 : Formula := .all searchBarberF276
def searchBarberF280 : Formula := .imp searchBarberF264 searchBarberF263
def searchBarberF281 : Formula := .imp searchBarberF279 searchBarberF280
def searchBarberF282 : Formula := .imp searchBarberF8 searchBarberF264
def searchBarberF283 : Formula := .imp searchBarberF264 searchBarberF282
def searchBarberF284 : Formula := .imp searchBarberF263 searchBarberF7
def searchBarberF285 : Formula := .imp searchBarberF282 searchBarberF284
def searchBarberF286 : Formula := .imp searchBarberF264 searchBarberF285
def searchBarberF287 : Formula := .imp searchBarberF285 searchBarberF286
def searchBarberF288 : Formula := .imp searchBarberF264 searchBarberF284
def searchBarberF289 : Formula := .imp searchBarberF283 searchBarberF288
def searchBarberF290 : Formula := .imp searchBarberF286 searchBarberF289
def searchBarberF291 : Formula := .imp searchBarberF264 searchBarberF7
def searchBarberF292 : Formula := .imp searchBarberF280 searchBarberF291
def searchBarberF293 : Formula := .imp searchBarberF288 searchBarberF292
def searchBarberF294 : Formula := .neg searchBarberF264
def searchBarberF295 : Formula := .neg searchBarberF294
def searchBarberF296 : Formula := .imp searchBarberF295 searchBarberF291
def searchBarberF297 : Formula := .imp searchBarberF291 searchBarberF296
def searchBarberF298 : Formula := .imp searchBarberF264 searchBarberF295
def searchBarberF299 : Formula := .imp searchBarberF295 searchBarberF298
def searchBarberF300 : Formula := .neg searchBarberF298
def searchBarberF301 : Formula := .neg searchBarberF300
def searchBarberF302 : Formula := .imp searchBarberF301 searchBarberF295
def searchBarberF303 : Formula := .imp searchBarberF295 searchBarberF302
def searchBarberF304 : Formula := .imp searchBarberF294 searchBarberF300
def searchBarberF305 : Formula := .imp searchBarberF302 searchBarberF304
def searchBarberF306 : Formula := .imp searchBarberF295 searchBarberF305
def searchBarberF307 : Formula := .imp searchBarberF305 searchBarberF306
def searchBarberF308 : Formula := .imp searchBarberF295 searchBarberF304
def searchBarberF309 : Formula := .imp searchBarberF303 searchBarberF308
def searchBarberF310 : Formula := .imp searchBarberF306 searchBarberF309
def searchBarberF311 : Formula := .imp searchBarberF298 searchBarberF264
def searchBarberF312 : Formula := .imp searchBarberF304 searchBarberF311
def searchBarberF313 : Formula := .imp searchBarberF295 searchBarberF312
def searchBarberF314 : Formula := .imp searchBarberF312 searchBarberF313
def searchBarberF315 : Formula := .imp searchBarberF295 searchBarberF311
def searchBarberF316 : Formula := .imp searchBarberF308 searchBarberF315
def searchBarberF317 : Formula := .imp searchBarberF313 searchBarberF316
def searchBarberF318 : Formula := .imp searchBarberF295 searchBarberF264
def searchBarberF319 : Formula := .imp searchBarberF299 searchBarberF318
def searchBarberF320 : Formula := .imp searchBarberF315 searchBarberF319
def searchBarberF321 : Formula := .imp searchBarberF295 searchBarberF7
def searchBarberF322 : Formula := .imp searchBarberF318 searchBarberF321
def searchBarberF323 : Formula := .imp searchBarberF296 searchBarberF322
def searchBarberF324 : Formula := .imp searchBarberF321 searchBarberF6
def searchBarberF325 : Formula := .imp searchBarberF6 searchBarberF324
def searchBarberF326 : Formula := .imp searchBarberF6 searchBarberF294
def searchBarberF327 : Formula := .imp searchBarberF321 searchBarberF326
def searchBarberF328 : Formula := .imp searchBarberF321 searchBarberF294
def searchBarberF329 : Formula := .imp searchBarberF324 searchBarberF328
def searchBarberF330 : Formula := .imp searchBarberF327 searchBarberF329

set_option maxRecDepth 100000 in
def searchBarberC0 : List (Formula × Just) := [
  (searchBarberF4, .prop 0 searchBarberF1 searchBarberF2 searchBarberF1),
  (searchBarberF10, .prop 0 searchBarberF2 searchBarberF8 searchBarberF1),
  (searchBarberF12, .prop 2 searchBarberF1 searchBarberF7 searchBarberF1),
  (searchBarberF14, .prop 0 searchBarberF12 searchBarberF2 searchBarberF1),
  (searchBarberF13, .mp 2 3),
  (searchBarberF17, .prop 1 searchBarberF2 searchBarberF9 searchBarberF11),
  (searchBarberF16, .mp 4 5),
  (searchBarberF15, .mp 1 6),
  (searchBarberF20, .prop 1 searchBarberF2 searchBarberF1 searchBarberF7),
  (searchBarberF19, .mp 7 8),
  (searchBarberF22, .prop 0 searchBarberF19 searchBarberF1 searchBarberF1),
  (searchBarberF21, .mp 9 10),
  (searchBarberF25, .prop 1 searchBarberF1 searchBarberF3 searchBarberF18),
  (searchBarberF24, .mp 11 12),
  (searchBarberF23, .mp 0 13),
  (searchBarberF28, .prop 0 searchBarberF23 searchBarberF26 searchBarberF23),
  (searchBarberF27, .mp 14 15),
  (searchBarberF30, .prop 0 searchBarberF1 searchBarberF8 searchBarberF0),
  (searchBarberF32, .prop 2 searchBarberF0 searchBarberF7 searchBarberF0),
  (searchBarberF34, .prop 0 searchBarberF32 searchBarberF1 searchBarberF0),
  (searchBarberF33, .mp 18 19),
  (searchBarberF37, .prop 1 searchBarberF1 searchBarberF29 searchBarberF31),
  (searchBarberF36, .mp 20 21),
  (searchBarberF35, .mp 17 22),
  (searchBarberF39, .prop 0 searchBarberF35 searchBarberF26 searchBarberF35),
  (searchBarberF38, .mp 23 24),
  (searchBarberF41, .prop 0 searchBarberF26 searchBarberF1 searchBarberF26),
  (searchBarberF43, .prop 0 searchBarberF5 searchBarberF1 searchBarberF1),
  (searchBarberF45, .prop 0 searchBarberF5 searchBarberF42 searchBarberF1),
  (searchBarberF47, .prop 1 searchBarberF5 searchBarberF42 searchBarberF5),
  (searchBarberF46, .mp 28 29),
  (searchBarberF6, .mp 27 30),
  (searchBarberF49, .prop 0 searchBarberF6 searchBarberF18 searchBarberF1),
  (searchBarberF48, .mp 31 32),
  (searchBarberF51, .prop 2 searchBarberF6 searchBarberF1 searchBarberF1),
  (searchBarberF54, .prop 1 searchBarberF18 searchBarberF6 searchBarberF1),
  (searchBarberF53, .mp 34 35),
  (searchBarberF52, .mp 33 36),
  (searchBarberF56, .prop 0 searchBarberF52 searchBarberF1 searchBarberF52),
  (searchBarberF55, .mp 37 38),
  (searchBarberF58, .prop 0 searchBarberF55 searchBarberF26 searchBarberF55),
  (searchBarberF57, .mp 39 40),
  (searchBarberF61, .prop 1 searchBarberF1 searchBarberF18 searchBarberF1),
  (searchBarberF63, .prop 0 searchBarberF61 searchBarberF26 searchBarberF61),
  (searchBarberF62, .mp 42 43),
  (searchBarberF66, .prop 1 searchBarberF26 searchBarberF55 searchBarberF60),
  (searchBarberF65, .mp 44 45),
  (searchBarberF64, .mp 41 46),
  (searchBarberF69, .prop 1 searchBarberF26 searchBarberF23 searchBarberF59),
  (searchBarberF68, .mp 47 48),
  (searchBarberF67, .mp 16 49),
  (searchBarberF71, .prop 1 searchBarberF1 searchBarberF1 searchBarberF0),
  (searchBarberF73, .prop 0 searchBarberF71 searchBarberF26 searchBarberF71),
  (searchBarberF72, .mp 51 52),
  (searchBarberF76, .prop 1 searchBarberF26 searchBarberF40 searchBarberF70),
  (searchBarberF75, .mp 53 54),
  (searchBarberF74, .mp 26 55),
  (searchBarberF79, .prop 1 searchBarberF26 searchBarberF59 searchBarberF26),
  (searchBarberF78, .mp 56 57),
  (searchBarberF77, .mp 50 58),
  (searchBarberF81, .prop 1 searchBarberF1 searchBarberF0 searchBarberF7),
  (searchBarberF83, .prop 0 searchBarberF81 searchBarberF26 searchBarberF81),
  (searchBarberF82, .mp 60 61),
  (searchBarberF86, .prop 1 searchBarberF26 searchBarberF35 searchBarberF80),
  (searchBarberF85, .mp 62 63),
  (searchBarberF84, .mp 25 64),
  (searchBarberF88, .prop 1 searchBarberF26 searchBarberF26 searchBarberF11),
  (searchBarberF87, .mp 65 66),
  (searchBarberF80, .mp 59 67),
  (searchBarberF91, .prop 0 searchBarberF80 searchBarberF89 searchBarberF80),
  (searchBarberF90, .mp 68 69),
  (searchBarberF93, .prop 0 searchBarberF89 searchBarberF26 searchBarberF89),
  (searchBarberF95, .prop 0 searchBarberF6 searchBarberF11 searchBarberF0),
  (searchBarberF94, .mp 31 72),
  (searchBarberF97, .prop 2 searchBarberF6 searchBarberF0 searchBarberF0),
  (searchBarberF100, .prop 1 searchBarberF11 searchBarberF6 searchBarberF0),
  (searchBarberF99, .mp 74 75),
  (searchBarberF98, .mp 73 76),
  (searchBarberF102, .prop 0 searchBarberF98 searchBarberF26 searchBarberF98),
  (searchBarberF101, .mp 77 78),
  (searchBarberF104, .prop 0 searchBarberF101 searchBarberF89 searchBarberF101),
  (searchBarberF103, .mp 79 80),
  (searchBarberF107, .prop 1 searchBarberF26 searchBarberF11 searchBarberF0),
  (searchBarberF109, .prop 0 searchBarberF107 searchBarberF89 searchBarberF107),
  (searchBarberF108, .mp 82 83),
  (searchBarberF112, .prop 1 searchBarberF89 searchBarberF101 searchBarberF106),
  (searchBarberF111, .mp 84 85),
  (searchBarberF110, .mp 81 86),
  (searchBarberF115, .prop 1 searchBarberF89 searchBarberF80 searchBarberF105),
  (searchBarberF114, .mp 87 88),
  (searchBarberF113, .mp 70 89),
  (searchBarberF118, .prop 1 searchBarberF26 searchBarberF0 searchBarberF1),
  (searchBarberF120, .prop 0 searchBarberF118 searchBarberF89 searchBarberF118),
  (searchBarberF119, .mp 91 92),
  (searchBarberF123, .prop 1 searchBarberF89 searchBarberF92 searchBarberF117),
  (searchBarberF122, .mp 93 94),
  (searchBarberF121, .mp 71 95),
  (searchBarberF126, .prop 1 searchBarberF89 searchBarberF105 searchBarberF116),
  (searchBarberF125, .mp 96 97),
  (searchBarberF124, .mp 90 98)]

set_option maxRecDepth 100000 in
def searchBarberC1 : List (Formula × Just) := [
  (searchBarberF129, .prop 1 searchBarberF26 searchBarberF1 searchBarberF7),
  (searchBarberF131, .prop 0 searchBarberF129 searchBarberF89 searchBarberF129),
  (searchBarberF130, .mp 100 101),
  (searchBarberF134, .prop 1 searchBarberF89 searchBarberF80 searchBarberF128),
  (searchBarberF133, .mp 102 103),
  (searchBarberF132, .mp 70 104),
  (searchBarberF137, .prop 1 searchBarberF89 searchBarberF116 searchBarberF127),
  (searchBarberF136, .mp 105 106),
  (searchBarberF135, .mp 99 107),
  (searchBarberF141, .prop 0 searchBarberF127 searchBarberF139 searchBarberF127),
  (searchBarberF143, .prop 0 searchBarberF141 searchBarberF89 searchBarberF141),
  (searchBarberF142, .mp 109 110),
  (searchBarberF146, .prop 1 searchBarberF89 searchBarberF127 searchBarberF140),
  (searchBarberF145, .mp 111 112),
  (searchBarberF144, .mp 108 113),
  (searchBarberF148, .prop 0 searchBarberF139 searchBarberF26 searchBarberF26),
  (searchBarberF152, .prop 0 searchBarberF139 searchBarberF150 searchBarberF26),
  (searchBarberF154, .prop 2 searchBarberF138 searchBarberF149 searchBarberF26),
  (searchBarberF156, .prop 0 searchBarberF154 searchBarberF139 searchBarberF26),
  (searchBarberF155, .mp 117 118),
  (searchBarberF159, .prop 1 searchBarberF139 searchBarberF151 searchBarberF153),
  (searchBarberF158, .mp 119 120),
  (searchBarberF157, .mp 116 121),
  (searchBarberF161, .prop 2 searchBarberF147 searchBarberF26 searchBarberF26),
  (searchBarberF163, .prop 0 searchBarberF161 searchBarberF139 searchBarberF26),
  (searchBarberF162, .mp 123 124),
  (searchBarberF166, .prop 1 searchBarberF139 searchBarberF153 searchBarberF160),
  (searchBarberF165, .mp 125 126),
  (searchBarberF164, .mp 122 127),
  (searchBarberF169, .prop 1 searchBarberF139 searchBarberF147 searchBarberF26),
  (searchBarberF168, .mp 128 129),
  (searchBarberF167, .mp 115 130),
  (searchBarberF171, .prop 0 searchBarberF167 searchBarberF89 searchBarberF167),
  (searchBarberF170, .mp 131 132),
  (searchBarberF174, .prop 1 searchBarberF139 searchBarberF26 searchBarberF7),
  (searchBarberF176, .prop 0 searchBarberF174 searchBarberF89 searchBarberF174),
  (searchBarberF175, .mp 134 135),
  (searchBarberF179, .prop 1 searchBarberF89 searchBarberF140 searchBarberF173),
  (searchBarberF178, .mp 136 137),
  (searchBarberF177, .mp 114 138),
  (searchBarberF182, .prop 1 searchBarberF89 searchBarberF167 searchBarberF172),
  (searchBarberF181, .mp 139 140),
  (searchBarberF180, .mp 133 141),
  (searchBarberF186, .prop 0 searchBarberF180 searchBarberF184 searchBarberF180),
  (searchBarberF185, .mp 142 143),
  (searchBarberF188, .prop 0 searchBarberF6 searchBarberF172 searchBarberF138),
  (searchBarberF187, .mp 31 145),
  (searchBarberF190, .prop 2 searchBarberF6 searchBarberF138 searchBarberF138),
  (searchBarberF193, .prop 1 searchBarberF172 searchBarberF6 searchBarberF138),
  (searchBarberF192, .mp 147 148),
  (searchBarberF191, .mp 146 149),
  (searchBarberF195, .prop 0 searchBarberF191 searchBarberF89 searchBarberF191),
  (searchBarberF194, .mp 150 151),
  (searchBarberF197, .prop 0 searchBarberF194 searchBarberF184 searchBarberF194),
  (searchBarberF196, .mp 152 153),
  (searchBarberF199, .prop 1 searchBarberF89 searchBarberF172 searchBarberF138),
  (searchBarberF201, .prop 0 searchBarberF199 searchBarberF184 searchBarberF199),
  (searchBarberF200, .mp 155 156),
  (searchBarberF204, .prop 1 searchBarberF184 searchBarberF194 searchBarberF198),
  (searchBarberF203, .mp 157 158),
  (searchBarberF202, .mp 154 159),
  (searchBarberF207, .prop 1 searchBarberF184 searchBarberF180 searchBarberF183),
  (searchBarberF206, .mp 160 161),
  (searchBarberF205, .mp 144 162),
  (searchBarberF209, .prop 0 searchBarberF184 searchBarberF8 searchBarberF183),
  (searchBarberF211, .prop 2 searchBarberF183 searchBarberF7 searchBarberF183),
  (searchBarberF213, .prop 0 searchBarberF211 searchBarberF184 searchBarberF183),
  (searchBarberF212, .mp 165 166),
  (searchBarberF216, .prop 1 searchBarberF184 searchBarberF208 searchBarberF210),
  (searchBarberF215, .mp 167 168),
  (searchBarberF214, .mp 164 169),
  (searchBarberF219, .prop 1 searchBarberF184 searchBarberF183 searchBarberF7),
  (searchBarberF218, .mp 170 171),
  (searchBarberF217, .mp 163 172),
  (searchBarberF228, .prop 0 searchBarberF217 searchBarberF226 searchBarberF217),
  (searchBarberF227, .mp 173 174),
  (searchBarberF229, .allE searchBarberF225 0),
  (searchBarberF232, .prop 1 searchBarberF226 searchBarberF184 searchBarberF7),
  (searchBarberF231, .mp 175 177),
  (searchBarberF230, .mp 176 178),
  (searchBarberF236, .prop 0 searchBarberF230 searchBarberF234 searchBarberF230),
  (searchBarberF235, .mp 179 180),
  (searchBarberF238, .prop 0 searchBarberF234 searchBarberF226 searchBarberF226),
  (searchBarberF242, .prop 0 searchBarberF234 searchBarberF240 searchBarberF226),
  (searchBarberF244, .prop 2 searchBarberF233 searchBarberF239 searchBarberF226),
  (searchBarberF246, .prop 0 searchBarberF244 searchBarberF234 searchBarberF226),
  (searchBarberF245, .mp 184 185),
  (searchBarberF249, .prop 1 searchBarberF234 searchBarberF241 searchBarberF243),
  (searchBarberF248, .mp 186 187),
  (searchBarberF247, .mp 183 188),
  (searchBarberF251, .prop 2 searchBarberF237 searchBarberF226 searchBarberF226),
  (searchBarberF253, .prop 0 searchBarberF251 searchBarberF234 searchBarberF226),
  (searchBarberF252, .mp 190 191),
  (searchBarberF256, .prop 1 searchBarberF234 searchBarberF243 searchBarberF250),
  (searchBarberF255, .mp 192 193),
  (searchBarberF254, .mp 189 194),
  (searchBarberF259, .prop 1 searchBarberF234 searchBarberF237 searchBarberF226),
  (searchBarberF258, .mp 195 196),
  (searchBarberF257, .mp 182 197),
  (searchBarberF262, .prop 1 searchBarberF234 searchBarberF226 searchBarberF7)]

set_option maxRecDepth 100000 in
def searchBarberC2 : List (Formula × Just) := [
  (searchBarberF261, .mp 181 199),
  (searchBarberF260, .mp 198 200),
  (searchBarberF266, .prop 0 searchBarberF260 searchBarberF264 searchBarberF260),
  (searchBarberF265, .mp 201 202),
  (searchBarberF268, .prop 0 searchBarberF6 searchBarberF260 searchBarberF233),
  (searchBarberF267, .mp 31 204),
  (searchBarberF270, .prop 2 searchBarberF6 searchBarberF233 searchBarberF233),
  (searchBarberF273, .prop 1 searchBarberF260 searchBarberF6 searchBarberF233),
  (searchBarberF272, .mp 206 207),
  (searchBarberF271, .mp 205 208),
  (searchBarberF275, .prop 0 searchBarberF271 searchBarberF264 searchBarberF271),
  (searchBarberF274, .mp 209 210),
  (searchBarberF278, .prop 1 searchBarberF264 searchBarberF260 searchBarberF233),
  (searchBarberF277, .mp 211 212),
  (searchBarberF276, .mp 203 213),
  (searchBarberF279, .gen 214),
  (searchBarberF281, .allD searchBarberF264 searchBarberF233),
  (searchBarberF280, .mp 215 216),
  (searchBarberF283, .prop 0 searchBarberF264 searchBarberF8 searchBarberF263),
  (searchBarberF285, .prop 2 searchBarberF263 searchBarberF7 searchBarberF263),
  (searchBarberF287, .prop 0 searchBarberF285 searchBarberF264 searchBarberF263),
  (searchBarberF286, .mp 219 220),
  (searchBarberF290, .prop 1 searchBarberF264 searchBarberF282 searchBarberF284),
  (searchBarberF289, .mp 221 222),
  (searchBarberF288, .mp 218 223),
  (searchBarberF293, .prop 1 searchBarberF264 searchBarberF263 searchBarberF7),
  (searchBarberF292, .mp 224 225),
  (searchBarberF291, .mp 217 226),
  (searchBarberF297, .prop 0 searchBarberF291 searchBarberF295 searchBarberF291),
  (searchBarberF296, .mp 227 228),
  (searchBarberF299, .prop 0 searchBarberF295 searchBarberF264 searchBarberF264),
  (searchBarberF303, .prop 0 searchBarberF295 searchBarberF301 searchBarberF264),
  (searchBarberF305, .prop 2 searchBarberF294 searchBarberF300 searchBarberF264),
  (searchBarberF307, .prop 0 searchBarberF305 searchBarberF295 searchBarberF264),
  (searchBarberF306, .mp 232 233),
  (searchBarberF310, .prop 1 searchBarberF295 searchBarberF302 searchBarberF304),
  (searchBarberF309, .mp 234 235),
  (searchBarberF308, .mp 231 236),
  (searchBarberF312, .prop 2 searchBarberF298 searchBarberF264 searchBarberF264),
  (searchBarberF314, .prop 0 searchBarberF312 searchBarberF295 searchBarberF264),
  (searchBarberF313, .mp 238 239),
  (searchBarberF317, .prop 1 searchBarberF295 searchBarberF304 searchBarberF311),
  (searchBarberF316, .mp 240 241),
  (searchBarberF315, .mp 237 242),
  (searchBarberF320, .prop 1 searchBarberF295 searchBarberF298 searchBarberF264),
  (searchBarberF319, .mp 243 244),
  (searchBarberF318, .mp 230 245),
  (searchBarberF323, .prop 1 searchBarberF295 searchBarberF264 searchBarberF7),
  (searchBarberF322, .mp 229 247),
  (searchBarberF321, .mp 246 248),
  (searchBarberF325, .prop 0 searchBarberF6 searchBarberF321 searchBarberF294),
  (searchBarberF324, .mp 31 250),
  (searchBarberF327, .prop 2 searchBarberF6 searchBarberF294 searchBarberF294),
  (searchBarberF330, .prop 1 searchBarberF321 searchBarberF6 searchBarberF294),
  (searchBarberF329, .mp 252 253),
  (searchBarberF328, .mp 251 254),
  (searchBarberF294, .mp 249 255)]

def searchBarberP0 : List Formula := []
def searchBarberP1 : List Formula := searchBarberP0 ++ searchBarberC0.map Prod.fst
def searchBarberP2 : List Formula := searchBarberP1 ++ searchBarberC1.map Prod.fst

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchBarber_ok0 : checkDeriv searchBarberP0 searchBarberC0 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchBarber_ok1 : checkDeriv searchBarberP1 searchBarberC1 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 57 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchBarber_ok2 : checkDeriv searchBarberP2 searchBarberC2 = true := by decide +kernel

def searchBarberT2 : List (Formula × Just) := searchBarberC2
def searchBarberT1 : List (Formula × Just) := searchBarberC1 ++ searchBarberT2
def searchBarberT0 : List (Formula × Just) := searchBarberC0 ++ searchBarberT1

theorem searchBarber_tail2 : checkDeriv searchBarberP2 searchBarberT2 = true := searchBarber_ok2
theorem searchBarber_tail1 : checkDeriv searchBarberP1 searchBarberT1 = true := by
  rw [searchBarberT1, checkDeriv_append, searchBarber_ok1, Bool.true_and]
  exact searchBarber_tail2
theorem searchBarber_tail0 : checkDeriv searchBarberP0 searchBarberT0 = true := by
  rw [searchBarberT0, checkDeriv_append, searchBarber_ok0, Bool.true_and]
  exact searchBarber_tail1

set_option maxRecDepth 100000 in
/-- The formula above, found by the search and checked by the kernel. -/
theorem searchBarber_checks : Derives searchBarberT0 searchBarberF294 :=
  ⟨searchBarber_tail0, by decide +kernel⟩

end Ant.FOL
