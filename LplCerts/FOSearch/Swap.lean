/-
A first-order proof found by `tools/fo_search.py`:

    (forall x. forall y. R(x,y)) -> forall y. forall x. R(x,y)

The derivation is for the checker of `Lpl/FOL.lean`; the kernel checks it in chunks
(`checkDeriv_append`). By `provable_iff_ant` (`Lpl/FOLAnt.lean`) the ant accepts it.
Generated: do not edit.
-/
import Lpl.FOL

namespace Ant.FOL
-- (forall x. forall y. R(x,y)) -> forall y. forall x. R(x,y)
-- found by tools/fo_search.py: 1186 lines, 1461 formulas, checked in 12 chunks

def searchSwapF0 : Formula := .atom 1 [0, 1]
def searchSwapF1 : Formula := .imp searchSwapF0 searchSwapF0
def searchSwapF2 : Formula := .imp searchSwapF1 searchSwapF0
def searchSwapF3 : Formula := .imp searchSwapF0 searchSwapF2
def searchSwapF4 : Formula := .imp searchSwapF0 searchSwapF1
def searchSwapF5 : Formula := .imp searchSwapF4 searchSwapF1
def searchSwapF6 : Formula := .imp searchSwapF3 searchSwapF5
def searchSwapF7 : Formula := .atom 1 [1, 0]
def searchSwapF8 : Formula := .all searchSwapF7
def searchSwapF9 : Formula := .imp searchSwapF8 searchSwapF1
def searchSwapF10 : Formula := .imp searchSwapF1 searchSwapF9
def searchSwapF11 : Formula := .neg searchSwapF0
def searchSwapF12 : Formula := .imp searchSwapF11 searchSwapF9
def searchSwapF13 : Formula := .imp searchSwapF9 searchSwapF12
def searchSwapF14 : Formula := .atom 1 [0, 2]
def searchSwapF15 : Formula := .all searchSwapF14
def searchSwapF16 : Formula := .neg searchSwapF15
def searchSwapF17 : Formula := .imp searchSwapF16 searchSwapF12
def searchSwapF18 : Formula := .imp searchSwapF12 searchSwapF17
def searchSwapF19 : Formula := .all searchSwapF0
def searchSwapF20 : Formula := .all searchSwapF19
def searchSwapF21 : Formula := .neg searchSwapF20
def searchSwapF22 : Formula := .imp searchSwapF21 searchSwapF17
def searchSwapF23 : Formula := .imp searchSwapF17 searchSwapF22
def searchSwapF24 : Formula := .all searchSwapF8
def searchSwapF25 : Formula := .imp searchSwapF24 searchSwapF22
def searchSwapF26 : Formula := .imp searchSwapF22 searchSwapF25
def searchSwapF27 : Formula := .imp searchSwapF24 searchSwapF20
def searchSwapF28 : Formula := .neg searchSwapF27
def searchSwapF29 : Formula := .imp searchSwapF28 searchSwapF25
def searchSwapF30 : Formula := .imp searchSwapF25 searchSwapF29
def searchSwapF31 : Formula := .imp searchSwapF0 searchSwapF11
def searchSwapF32 : Formula := .imp searchSwapF11 searchSwapF31
def searchSwapF33 : Formula := .imp searchSwapF8 searchSwapF31
def searchSwapF34 : Formula := .imp searchSwapF31 searchSwapF33
def searchSwapF35 : Formula := .imp searchSwapF11 searchSwapF34
def searchSwapF36 : Formula := .imp searchSwapF34 searchSwapF35
def searchSwapF37 : Formula := .imp searchSwapF11 searchSwapF33
def searchSwapF38 : Formula := .imp searchSwapF32 searchSwapF37
def searchSwapF39 : Formula := .imp searchSwapF35 searchSwapF38
def searchSwapF40 : Formula := .imp searchSwapF16 searchSwapF37
def searchSwapF41 : Formula := .imp searchSwapF37 searchSwapF40
def searchSwapF42 : Formula := .imp searchSwapF21 searchSwapF40
def searchSwapF43 : Formula := .imp searchSwapF40 searchSwapF42
def searchSwapF44 : Formula := .imp searchSwapF24 searchSwapF42
def searchSwapF45 : Formula := .imp searchSwapF42 searchSwapF44
def searchSwapF46 : Formula := .imp searchSwapF28 searchSwapF44
def searchSwapF47 : Formula := .imp searchSwapF44 searchSwapF46
def searchSwapF48 : Formula := .atom 0 []
def searchSwapF49 : Formula := .imp searchSwapF48 searchSwapF48
def searchSwapF50 : Formula := .neg searchSwapF49
def searchSwapF51 : Formula := .neg searchSwapF50
def searchSwapF52 : Formula := .imp searchSwapF51 searchSwapF11
def searchSwapF53 : Formula := .imp searchSwapF11 searchSwapF52
def searchSwapF54 : Formula := .imp searchSwapF0 searchSwapF50
def searchSwapF55 : Formula := .imp searchSwapF52 searchSwapF54
def searchSwapF56 : Formula := .imp searchSwapF11 searchSwapF55
def searchSwapF57 : Formula := .imp searchSwapF55 searchSwapF56
def searchSwapF58 : Formula := .imp searchSwapF11 searchSwapF54
def searchSwapF59 : Formula := .imp searchSwapF53 searchSwapF58
def searchSwapF60 : Formula := .imp searchSwapF56 searchSwapF59
def searchSwapF61 : Formula := .imp searchSwapF0 searchSwapF58
def searchSwapF62 : Formula := .imp searchSwapF58 searchSwapF61
def searchSwapF63 : Formula := .imp searchSwapF8 searchSwapF61
def searchSwapF64 : Formula := .imp searchSwapF61 searchSwapF63
def searchSwapF65 : Formula := .imp searchSwapF11 searchSwapF63
def searchSwapF66 : Formula := .imp searchSwapF63 searchSwapF65
def searchSwapF67 : Formula := .imp searchSwapF16 searchSwapF65
def searchSwapF68 : Formula := .imp searchSwapF65 searchSwapF67
def searchSwapF69 : Formula := .imp searchSwapF21 searchSwapF67
def searchSwapF70 : Formula := .imp searchSwapF67 searchSwapF69
def searchSwapF71 : Formula := .imp searchSwapF24 searchSwapF69
def searchSwapF72 : Formula := .imp searchSwapF69 searchSwapF71
def searchSwapF73 : Formula := .imp searchSwapF28 searchSwapF71
def searchSwapF74 : Formula := .imp searchSwapF71 searchSwapF73
def searchSwapF75 : Formula := .imp searchSwapF0 searchSwapF54
def searchSwapF76 : Formula := .imp searchSwapF31 searchSwapF75
def searchSwapF77 : Formula := .imp searchSwapF61 searchSwapF76
def searchSwapF78 : Formula := .imp searchSwapF8 searchSwapF77
def searchSwapF79 : Formula := .imp searchSwapF77 searchSwapF78
def searchSwapF80 : Formula := .imp searchSwapF8 searchSwapF76
def searchSwapF81 : Formula := .imp searchSwapF63 searchSwapF80
def searchSwapF82 : Formula := .imp searchSwapF78 searchSwapF81
def searchSwapF83 : Formula := .imp searchSwapF8 searchSwapF75
def searchSwapF84 : Formula := .imp searchSwapF33 searchSwapF83
def searchSwapF85 : Formula := .imp searchSwapF80 searchSwapF84
def searchSwapF86 : Formula := .imp searchSwapF63 searchSwapF85
def searchSwapF87 : Formula := .imp searchSwapF85 searchSwapF86
def searchSwapF88 : Formula := .imp searchSwapF63 searchSwapF84
def searchSwapF89 : Formula := .imp searchSwapF81 searchSwapF88
def searchSwapF90 : Formula := .imp searchSwapF86 searchSwapF89
def searchSwapF91 : Formula := .imp searchSwapF11 searchSwapF88
def searchSwapF92 : Formula := .imp searchSwapF88 searchSwapF91
def searchSwapF93 : Formula := .imp searchSwapF11 searchSwapF84
def searchSwapF94 : Formula := .imp searchSwapF65 searchSwapF93
def searchSwapF95 : Formula := .imp searchSwapF91 searchSwapF94
def searchSwapF96 : Formula := .imp searchSwapF11 searchSwapF83
def searchSwapF97 : Formula := .imp searchSwapF37 searchSwapF96
def searchSwapF98 : Formula := .imp searchSwapF93 searchSwapF97
def searchSwapF99 : Formula := .imp searchSwapF65 searchSwapF98
def searchSwapF100 : Formula := .imp searchSwapF98 searchSwapF99
def searchSwapF101 : Formula := .imp searchSwapF65 searchSwapF97
def searchSwapF102 : Formula := .imp searchSwapF94 searchSwapF101
def searchSwapF103 : Formula := .imp searchSwapF99 searchSwapF102
def searchSwapF104 : Formula := .imp searchSwapF16 searchSwapF101
def searchSwapF105 : Formula := .imp searchSwapF101 searchSwapF104
def searchSwapF106 : Formula := .imp searchSwapF16 searchSwapF97
def searchSwapF107 : Formula := .imp searchSwapF67 searchSwapF106
def searchSwapF108 : Formula := .imp searchSwapF104 searchSwapF107
def searchSwapF109 : Formula := .imp searchSwapF16 searchSwapF96
def searchSwapF110 : Formula := .imp searchSwapF40 searchSwapF109
def searchSwapF111 : Formula := .imp searchSwapF106 searchSwapF110
def searchSwapF112 : Formula := .imp searchSwapF67 searchSwapF111
def searchSwapF113 : Formula := .imp searchSwapF111 searchSwapF112
def searchSwapF114 : Formula := .imp searchSwapF67 searchSwapF110
def searchSwapF115 : Formula := .imp searchSwapF107 searchSwapF114
def searchSwapF116 : Formula := .imp searchSwapF112 searchSwapF115
def searchSwapF117 : Formula := .imp searchSwapF21 searchSwapF114
def searchSwapF118 : Formula := .imp searchSwapF114 searchSwapF117
def searchSwapF119 : Formula := .imp searchSwapF21 searchSwapF110
def searchSwapF120 : Formula := .imp searchSwapF69 searchSwapF119
def searchSwapF121 : Formula := .imp searchSwapF117 searchSwapF120
def searchSwapF122 : Formula := .imp searchSwapF21 searchSwapF109
def searchSwapF123 : Formula := .imp searchSwapF42 searchSwapF122
def searchSwapF124 : Formula := .imp searchSwapF119 searchSwapF123
def searchSwapF125 : Formula := .imp searchSwapF69 searchSwapF124
def searchSwapF126 : Formula := .imp searchSwapF124 searchSwapF125
def searchSwapF127 : Formula := .imp searchSwapF69 searchSwapF123
def searchSwapF128 : Formula := .imp searchSwapF120 searchSwapF127
def searchSwapF129 : Formula := .imp searchSwapF125 searchSwapF128
def searchSwapF130 : Formula := .imp searchSwapF24 searchSwapF127
def searchSwapF131 : Formula := .imp searchSwapF127 searchSwapF130
def searchSwapF132 : Formula := .imp searchSwapF24 searchSwapF123
def searchSwapF133 : Formula := .imp searchSwapF71 searchSwapF132
def searchSwapF134 : Formula := .imp searchSwapF130 searchSwapF133
def searchSwapF135 : Formula := .imp searchSwapF24 searchSwapF122
def searchSwapF136 : Formula := .imp searchSwapF44 searchSwapF135
def searchSwapF137 : Formula := .imp searchSwapF132 searchSwapF136
def searchSwapF138 : Formula := .imp searchSwapF71 searchSwapF137
def searchSwapF139 : Formula := .imp searchSwapF137 searchSwapF138
def searchSwapF140 : Formula := .imp searchSwapF71 searchSwapF136
def searchSwapF141 : Formula := .imp searchSwapF133 searchSwapF140
def searchSwapF142 : Formula := .imp searchSwapF138 searchSwapF141
def searchSwapF143 : Formula := .imp searchSwapF28 searchSwapF140
def searchSwapF144 : Formula := .imp searchSwapF140 searchSwapF143
def searchSwapF145 : Formula := .imp searchSwapF28 searchSwapF136
def searchSwapF146 : Formula := .imp searchSwapF73 searchSwapF145
def searchSwapF147 : Formula := .imp searchSwapF143 searchSwapF146
def searchSwapF148 : Formula := .imp searchSwapF28 searchSwapF135
def searchSwapF149 : Formula := .imp searchSwapF46 searchSwapF148
def searchSwapF150 : Formula := .imp searchSwapF145 searchSwapF149
def searchSwapF151 : Formula := .imp searchSwapF73 searchSwapF150
def searchSwapF152 : Formula := .imp searchSwapF150 searchSwapF151
def searchSwapF153 : Formula := .imp searchSwapF73 searchSwapF149
def searchSwapF154 : Formula := .imp searchSwapF146 searchSwapF153
def searchSwapF155 : Formula := .imp searchSwapF151 searchSwapF154
def searchSwapF156 : Formula := .imp searchSwapF1 searchSwapF54
def searchSwapF157 : Formula := .imp searchSwapF75 searchSwapF156
def searchSwapF158 : Formula := .imp searchSwapF8 searchSwapF157
def searchSwapF159 : Formula := .imp searchSwapF157 searchSwapF158
def searchSwapF160 : Formula := .imp searchSwapF8 searchSwapF156
def searchSwapF161 : Formula := .imp searchSwapF83 searchSwapF160
def searchSwapF162 : Formula := .imp searchSwapF158 searchSwapF161
def searchSwapF163 : Formula := .imp searchSwapF8 searchSwapF54
def searchSwapF164 : Formula := .imp searchSwapF9 searchSwapF163
def searchSwapF165 : Formula := .imp searchSwapF160 searchSwapF164
def searchSwapF166 : Formula := .imp searchSwapF83 searchSwapF165
def searchSwapF167 : Formula := .imp searchSwapF165 searchSwapF166
def searchSwapF168 : Formula := .imp searchSwapF83 searchSwapF164
def searchSwapF169 : Formula := .imp searchSwapF161 searchSwapF168
def searchSwapF170 : Formula := .imp searchSwapF166 searchSwapF169
def searchSwapF171 : Formula := .imp searchSwapF11 searchSwapF168
def searchSwapF172 : Formula := .imp searchSwapF168 searchSwapF171
def searchSwapF173 : Formula := .imp searchSwapF11 searchSwapF164
def searchSwapF174 : Formula := .imp searchSwapF96 searchSwapF173
def searchSwapF175 : Formula := .imp searchSwapF171 searchSwapF174
def searchSwapF176 : Formula := .imp searchSwapF11 searchSwapF163
def searchSwapF177 : Formula := .imp searchSwapF12 searchSwapF176
def searchSwapF178 : Formula := .imp searchSwapF173 searchSwapF177
def searchSwapF179 : Formula := .imp searchSwapF96 searchSwapF178
def searchSwapF180 : Formula := .imp searchSwapF178 searchSwapF179
def searchSwapF181 : Formula := .imp searchSwapF96 searchSwapF177
def searchSwapF182 : Formula := .imp searchSwapF174 searchSwapF181
def searchSwapF183 : Formula := .imp searchSwapF179 searchSwapF182
def searchSwapF184 : Formula := .imp searchSwapF16 searchSwapF181
def searchSwapF185 : Formula := .imp searchSwapF181 searchSwapF184
def searchSwapF186 : Formula := .imp searchSwapF16 searchSwapF177
def searchSwapF187 : Formula := .imp searchSwapF109 searchSwapF186
def searchSwapF188 : Formula := .imp searchSwapF184 searchSwapF187
def searchSwapF189 : Formula := .imp searchSwapF16 searchSwapF176
def searchSwapF190 : Formula := .imp searchSwapF17 searchSwapF189
def searchSwapF191 : Formula := .imp searchSwapF186 searchSwapF190
def searchSwapF192 : Formula := .imp searchSwapF109 searchSwapF191
def searchSwapF193 : Formula := .imp searchSwapF191 searchSwapF192
def searchSwapF194 : Formula := .imp searchSwapF109 searchSwapF190
def searchSwapF195 : Formula := .imp searchSwapF187 searchSwapF194
def searchSwapF196 : Formula := .imp searchSwapF192 searchSwapF195
def searchSwapF197 : Formula := .imp searchSwapF21 searchSwapF194
def searchSwapF198 : Formula := .imp searchSwapF194 searchSwapF197
def searchSwapF199 : Formula := .imp searchSwapF21 searchSwapF190
def searchSwapF200 : Formula := .imp searchSwapF122 searchSwapF199
def searchSwapF201 : Formula := .imp searchSwapF197 searchSwapF200
def searchSwapF202 : Formula := .imp searchSwapF21 searchSwapF189
def searchSwapF203 : Formula := .imp searchSwapF22 searchSwapF202
def searchSwapF204 : Formula := .imp searchSwapF199 searchSwapF203
def searchSwapF205 : Formula := .imp searchSwapF122 searchSwapF204
def searchSwapF206 : Formula := .imp searchSwapF204 searchSwapF205
def searchSwapF207 : Formula := .imp searchSwapF122 searchSwapF203
def searchSwapF208 : Formula := .imp searchSwapF200 searchSwapF207
def searchSwapF209 : Formula := .imp searchSwapF205 searchSwapF208
def searchSwapF210 : Formula := .imp searchSwapF24 searchSwapF207
def searchSwapF211 : Formula := .imp searchSwapF207 searchSwapF210
def searchSwapF212 : Formula := .imp searchSwapF24 searchSwapF203
def searchSwapF213 : Formula := .imp searchSwapF135 searchSwapF212
def searchSwapF214 : Formula := .imp searchSwapF210 searchSwapF213
def searchSwapF215 : Formula := .imp searchSwapF24 searchSwapF202
def searchSwapF216 : Formula := .imp searchSwapF25 searchSwapF215
def searchSwapF217 : Formula := .imp searchSwapF212 searchSwapF216
def searchSwapF218 : Formula := .imp searchSwapF135 searchSwapF217
def searchSwapF219 : Formula := .imp searchSwapF217 searchSwapF218
def searchSwapF220 : Formula := .imp searchSwapF135 searchSwapF216
def searchSwapF221 : Formula := .imp searchSwapF213 searchSwapF220
def searchSwapF222 : Formula := .imp searchSwapF218 searchSwapF221
def searchSwapF223 : Formula := .imp searchSwapF28 searchSwapF220
def searchSwapF224 : Formula := .imp searchSwapF220 searchSwapF223
def searchSwapF225 : Formula := .imp searchSwapF28 searchSwapF216
def searchSwapF226 : Formula := .imp searchSwapF148 searchSwapF225
def searchSwapF227 : Formula := .imp searchSwapF223 searchSwapF226
def searchSwapF228 : Formula := .imp searchSwapF28 searchSwapF215
def searchSwapF229 : Formula := .imp searchSwapF29 searchSwapF228
def searchSwapF230 : Formula := .imp searchSwapF225 searchSwapF229
def searchSwapF231 : Formula := .imp searchSwapF148 searchSwapF230
def searchSwapF232 : Formula := .imp searchSwapF230 searchSwapF231
def searchSwapF233 : Formula := .imp searchSwapF148 searchSwapF229
def searchSwapF234 : Formula := .imp searchSwapF226 searchSwapF233
def searchSwapF235 : Formula := .imp searchSwapF231 searchSwapF234
def searchSwapF236 : Formula := .imp searchSwapF8 searchSwapF0
def searchSwapF237 : Formula := .imp searchSwapF8 searchSwapF236
def searchSwapF238 : Formula := .imp searchSwapF236 searchSwapF237
def searchSwapF239 : Formula := .imp searchSwapF11 searchSwapF237
def searchSwapF240 : Formula := .imp searchSwapF237 searchSwapF239
def searchSwapF241 : Formula := .imp searchSwapF16 searchSwapF239
def searchSwapF242 : Formula := .imp searchSwapF239 searchSwapF241
def searchSwapF243 : Formula := .imp searchSwapF21 searchSwapF241
def searchSwapF244 : Formula := .imp searchSwapF241 searchSwapF243
def searchSwapF245 : Formula := .imp searchSwapF24 searchSwapF243
def searchSwapF246 : Formula := .imp searchSwapF243 searchSwapF245
def searchSwapF247 : Formula := .imp searchSwapF28 searchSwapF245
def searchSwapF248 : Formula := .imp searchSwapF245 searchSwapF247
def searchSwapF249 : Formula := .imp searchSwapF8 searchSwapF8
def searchSwapF250 : Formula := .imp searchSwapF249 searchSwapF8
def searchSwapF251 : Formula := .imp searchSwapF8 searchSwapF250
def searchSwapF252 : Formula := .imp searchSwapF8 searchSwapF249
def searchSwapF253 : Formula := .imp searchSwapF252 searchSwapF249
def searchSwapF254 : Formula := .imp searchSwapF251 searchSwapF253
def searchSwapF255 : Formula := .imp searchSwapF11 searchSwapF249
def searchSwapF256 : Formula := .imp searchSwapF249 searchSwapF255
def searchSwapF257 : Formula := .imp searchSwapF16 searchSwapF255
def searchSwapF258 : Formula := .imp searchSwapF255 searchSwapF257
def searchSwapF259 : Formula := .imp searchSwapF21 searchSwapF257
def searchSwapF260 : Formula := .imp searchSwapF257 searchSwapF259
def searchSwapF261 : Formula := .imp searchSwapF24 searchSwapF259
def searchSwapF262 : Formula := .imp searchSwapF259 searchSwapF261
def searchSwapF263 : Formula := .imp searchSwapF28 searchSwapF261
def searchSwapF264 : Formula := .imp searchSwapF261 searchSwapF263
def searchSwapF265 : Formula := .imp searchSwapF249 searchSwapF236
def searchSwapF266 : Formula := .imp searchSwapF237 searchSwapF265
def searchSwapF267 : Formula := .imp searchSwapF11 searchSwapF266
def searchSwapF268 : Formula := .imp searchSwapF266 searchSwapF267
def searchSwapF269 : Formula := .imp searchSwapF11 searchSwapF265
def searchSwapF270 : Formula := .imp searchSwapF239 searchSwapF269
def searchSwapF271 : Formula := .imp searchSwapF267 searchSwapF270
def searchSwapF272 : Formula := .imp searchSwapF11 searchSwapF236
def searchSwapF273 : Formula := .imp searchSwapF255 searchSwapF272
def searchSwapF274 : Formula := .imp searchSwapF269 searchSwapF273
def searchSwapF275 : Formula := .imp searchSwapF239 searchSwapF274
def searchSwapF276 : Formula := .imp searchSwapF274 searchSwapF275
def searchSwapF277 : Formula := .imp searchSwapF239 searchSwapF273
def searchSwapF278 : Formula := .imp searchSwapF270 searchSwapF277
def searchSwapF279 : Formula := .imp searchSwapF275 searchSwapF278
def searchSwapF280 : Formula := .imp searchSwapF16 searchSwapF277
def searchSwapF281 : Formula := .imp searchSwapF277 searchSwapF280
def searchSwapF282 : Formula := .imp searchSwapF16 searchSwapF273
def searchSwapF283 : Formula := .imp searchSwapF241 searchSwapF282
def searchSwapF284 : Formula := .imp searchSwapF280 searchSwapF283
def searchSwapF285 : Formula := .imp searchSwapF16 searchSwapF272
def searchSwapF286 : Formula := .imp searchSwapF257 searchSwapF285
def searchSwapF287 : Formula := .imp searchSwapF282 searchSwapF286
def searchSwapF288 : Formula := .imp searchSwapF241 searchSwapF287
def searchSwapF289 : Formula := .imp searchSwapF287 searchSwapF288
def searchSwapF290 : Formula := .imp searchSwapF241 searchSwapF286
def searchSwapF291 : Formula := .imp searchSwapF283 searchSwapF290
def searchSwapF292 : Formula := .imp searchSwapF288 searchSwapF291
def searchSwapF293 : Formula := .imp searchSwapF21 searchSwapF290
def searchSwapF294 : Formula := .imp searchSwapF290 searchSwapF293
def searchSwapF295 : Formula := .imp searchSwapF21 searchSwapF286
def searchSwapF296 : Formula := .imp searchSwapF243 searchSwapF295
def searchSwapF297 : Formula := .imp searchSwapF293 searchSwapF296
def searchSwapF298 : Formula := .imp searchSwapF21 searchSwapF285
def searchSwapF299 : Formula := .imp searchSwapF259 searchSwapF298
def searchSwapF300 : Formula := .imp searchSwapF295 searchSwapF299
def searchSwapF301 : Formula := .imp searchSwapF243 searchSwapF300
def searchSwapF302 : Formula := .imp searchSwapF300 searchSwapF301
def searchSwapF303 : Formula := .imp searchSwapF243 searchSwapF299
def searchSwapF304 : Formula := .imp searchSwapF296 searchSwapF303
def searchSwapF305 : Formula := .imp searchSwapF301 searchSwapF304
def searchSwapF306 : Formula := .imp searchSwapF24 searchSwapF303
def searchSwapF307 : Formula := .imp searchSwapF303 searchSwapF306
def searchSwapF308 : Formula := .imp searchSwapF24 searchSwapF299
def searchSwapF309 : Formula := .imp searchSwapF245 searchSwapF308
def searchSwapF310 : Formula := .imp searchSwapF306 searchSwapF309
def searchSwapF311 : Formula := .imp searchSwapF24 searchSwapF298
def searchSwapF312 : Formula := .imp searchSwapF261 searchSwapF311
def searchSwapF313 : Formula := .imp searchSwapF308 searchSwapF312
def searchSwapF314 : Formula := .imp searchSwapF245 searchSwapF313
def searchSwapF315 : Formula := .imp searchSwapF313 searchSwapF314
def searchSwapF316 : Formula := .imp searchSwapF245 searchSwapF312
def searchSwapF317 : Formula := .imp searchSwapF309 searchSwapF316
def searchSwapF318 : Formula := .imp searchSwapF314 searchSwapF317
def searchSwapF319 : Formula := .imp searchSwapF28 searchSwapF316
def searchSwapF320 : Formula := .imp searchSwapF316 searchSwapF319
def searchSwapF321 : Formula := .imp searchSwapF28 searchSwapF312
def searchSwapF322 : Formula := .imp searchSwapF247 searchSwapF321
def searchSwapF323 : Formula := .imp searchSwapF319 searchSwapF322
def searchSwapF324 : Formula := .imp searchSwapF28 searchSwapF311
def searchSwapF325 : Formula := .imp searchSwapF263 searchSwapF324
def searchSwapF326 : Formula := .imp searchSwapF321 searchSwapF325
def searchSwapF327 : Formula := .imp searchSwapF247 searchSwapF326
def searchSwapF328 : Formula := .imp searchSwapF326 searchSwapF327
def searchSwapF329 : Formula := .imp searchSwapF247 searchSwapF325
def searchSwapF330 : Formula := .imp searchSwapF322 searchSwapF329
def searchSwapF331 : Formula := .imp searchSwapF327 searchSwapF330
def searchSwapF332 : Formula := .imp searchSwapF8 searchSwapF50
def searchSwapF333 : Formula := .imp searchSwapF236 searchSwapF332
def searchSwapF334 : Formula := .imp searchSwapF163 searchSwapF333
def searchSwapF335 : Formula := .imp searchSwapF11 searchSwapF334
def searchSwapF336 : Formula := .imp searchSwapF334 searchSwapF335
def searchSwapF337 : Formula := .imp searchSwapF11 searchSwapF333
def searchSwapF338 : Formula := .imp searchSwapF176 searchSwapF337
def searchSwapF339 : Formula := .imp searchSwapF335 searchSwapF338
def searchSwapF340 : Formula := .imp searchSwapF11 searchSwapF332
def searchSwapF341 : Formula := .imp searchSwapF272 searchSwapF340
def searchSwapF342 : Formula := .imp searchSwapF337 searchSwapF341
def searchSwapF343 : Formula := .imp searchSwapF176 searchSwapF342
def searchSwapF344 : Formula := .imp searchSwapF342 searchSwapF343
def searchSwapF345 : Formula := .imp searchSwapF176 searchSwapF341
def searchSwapF346 : Formula := .imp searchSwapF338 searchSwapF345
def searchSwapF347 : Formula := .imp searchSwapF343 searchSwapF346
def searchSwapF348 : Formula := .imp searchSwapF16 searchSwapF345
def searchSwapF349 : Formula := .imp searchSwapF345 searchSwapF348
def searchSwapF350 : Formula := .imp searchSwapF16 searchSwapF341
def searchSwapF351 : Formula := .imp searchSwapF189 searchSwapF350
def searchSwapF352 : Formula := .imp searchSwapF348 searchSwapF351
def searchSwapF353 : Formula := .imp searchSwapF16 searchSwapF340
def searchSwapF354 : Formula := .imp searchSwapF285 searchSwapF353
def searchSwapF355 : Formula := .imp searchSwapF350 searchSwapF354
def searchSwapF356 : Formula := .imp searchSwapF189 searchSwapF355
def searchSwapF357 : Formula := .imp searchSwapF355 searchSwapF356
def searchSwapF358 : Formula := .imp searchSwapF189 searchSwapF354
def searchSwapF359 : Formula := .imp searchSwapF351 searchSwapF358
def searchSwapF360 : Formula := .imp searchSwapF356 searchSwapF359
def searchSwapF361 : Formula := .imp searchSwapF21 searchSwapF358
def searchSwapF362 : Formula := .imp searchSwapF358 searchSwapF361
def searchSwapF363 : Formula := .imp searchSwapF21 searchSwapF354
def searchSwapF364 : Formula := .imp searchSwapF202 searchSwapF363
def searchSwapF365 : Formula := .imp searchSwapF361 searchSwapF364
def searchSwapF366 : Formula := .imp searchSwapF21 searchSwapF353
def searchSwapF367 : Formula := .imp searchSwapF298 searchSwapF366
def searchSwapF368 : Formula := .imp searchSwapF363 searchSwapF367
def searchSwapF369 : Formula := .imp searchSwapF202 searchSwapF368
def searchSwapF370 : Formula := .imp searchSwapF368 searchSwapF369
def searchSwapF371 : Formula := .imp searchSwapF202 searchSwapF367
def searchSwapF372 : Formula := .imp searchSwapF364 searchSwapF371
def searchSwapF373 : Formula := .imp searchSwapF369 searchSwapF372
def searchSwapF374 : Formula := .imp searchSwapF24 searchSwapF371
def searchSwapF375 : Formula := .imp searchSwapF371 searchSwapF374
def searchSwapF376 : Formula := .imp searchSwapF24 searchSwapF367
def searchSwapF377 : Formula := .imp searchSwapF215 searchSwapF376
def searchSwapF378 : Formula := .imp searchSwapF374 searchSwapF377
def searchSwapF379 : Formula := .imp searchSwapF24 searchSwapF366
def searchSwapF380 : Formula := .imp searchSwapF311 searchSwapF379
def searchSwapF381 : Formula := .imp searchSwapF376 searchSwapF380
def searchSwapF382 : Formula := .imp searchSwapF215 searchSwapF381
def searchSwapF383 : Formula := .imp searchSwapF381 searchSwapF382
def searchSwapF384 : Formula := .imp searchSwapF215 searchSwapF380
def searchSwapF385 : Formula := .imp searchSwapF377 searchSwapF384
def searchSwapF386 : Formula := .imp searchSwapF382 searchSwapF385
def searchSwapF387 : Formula := .imp searchSwapF28 searchSwapF384
def searchSwapF388 : Formula := .imp searchSwapF384 searchSwapF387
def searchSwapF389 : Formula := .imp searchSwapF28 searchSwapF380
def searchSwapF390 : Formula := .imp searchSwapF228 searchSwapF389
def searchSwapF391 : Formula := .imp searchSwapF387 searchSwapF390
def searchSwapF392 : Formula := .imp searchSwapF28 searchSwapF379
def searchSwapF393 : Formula := .imp searchSwapF324 searchSwapF392
def searchSwapF394 : Formula := .imp searchSwapF389 searchSwapF393
def searchSwapF395 : Formula := .imp searchSwapF228 searchSwapF394
def searchSwapF396 : Formula := .imp searchSwapF394 searchSwapF395
def searchSwapF397 : Formula := .imp searchSwapF228 searchSwapF393
def searchSwapF398 : Formula := .imp searchSwapF390 searchSwapF397
def searchSwapF399 : Formula := .imp searchSwapF395 searchSwapF398
def searchSwapF400 : Formula := .imp searchSwapF24 searchSwapF8
def searchSwapF401 : Formula := .imp searchSwapF11 searchSwapF400
def searchSwapF402 : Formula := .imp searchSwapF400 searchSwapF401
def searchSwapF403 : Formula := .imp searchSwapF16 searchSwapF401
def searchSwapF404 : Formula := .imp searchSwapF401 searchSwapF403
def searchSwapF405 : Formula := .imp searchSwapF21 searchSwapF403
def searchSwapF406 : Formula := .imp searchSwapF403 searchSwapF405
def searchSwapF407 : Formula := .imp searchSwapF24 searchSwapF405
def searchSwapF408 : Formula := .imp searchSwapF405 searchSwapF407
def searchSwapF409 : Formula := .imp searchSwapF28 searchSwapF407
def searchSwapF410 : Formula := .imp searchSwapF407 searchSwapF409
def searchSwapF411 : Formula := .imp searchSwapF11 searchSwapF24
def searchSwapF412 : Formula := .imp searchSwapF24 searchSwapF411
def searchSwapF413 : Formula := .imp searchSwapF16 searchSwapF411
def searchSwapF414 : Formula := .imp searchSwapF411 searchSwapF413
def searchSwapF415 : Formula := .imp searchSwapF24 searchSwapF414
def searchSwapF416 : Formula := .imp searchSwapF414 searchSwapF415
def searchSwapF417 : Formula := .imp searchSwapF24 searchSwapF413
def searchSwapF418 : Formula := .imp searchSwapF412 searchSwapF417
def searchSwapF419 : Formula := .imp searchSwapF415 searchSwapF418
def searchSwapF420 : Formula := .imp searchSwapF21 searchSwapF413
def searchSwapF421 : Formula := .imp searchSwapF413 searchSwapF420
def searchSwapF422 : Formula := .imp searchSwapF24 searchSwapF421
def searchSwapF423 : Formula := .imp searchSwapF421 searchSwapF422
def searchSwapF424 : Formula := .imp searchSwapF24 searchSwapF420
def searchSwapF425 : Formula := .imp searchSwapF417 searchSwapF424
def searchSwapF426 : Formula := .imp searchSwapF422 searchSwapF425
def searchSwapF427 : Formula := .imp searchSwapF28 searchSwapF424
def searchSwapF428 : Formula := .imp searchSwapF424 searchSwapF427
def searchSwapF429 : Formula := .imp searchSwapF11 searchSwapF8
def searchSwapF430 : Formula := .imp searchSwapF411 searchSwapF429
def searchSwapF431 : Formula := .imp searchSwapF401 searchSwapF430
def searchSwapF432 : Formula := .imp searchSwapF16 searchSwapF431
def searchSwapF433 : Formula := .imp searchSwapF431 searchSwapF432
def searchSwapF434 : Formula := .imp searchSwapF16 searchSwapF430
def searchSwapF435 : Formula := .imp searchSwapF403 searchSwapF434
def searchSwapF436 : Formula := .imp searchSwapF432 searchSwapF435
def searchSwapF437 : Formula := .imp searchSwapF16 searchSwapF429
def searchSwapF438 : Formula := .imp searchSwapF413 searchSwapF437
def searchSwapF439 : Formula := .imp searchSwapF434 searchSwapF438
def searchSwapF440 : Formula := .imp searchSwapF403 searchSwapF439
def searchSwapF441 : Formula := .imp searchSwapF439 searchSwapF440
def searchSwapF442 : Formula := .imp searchSwapF403 searchSwapF438
def searchSwapF443 : Formula := .imp searchSwapF435 searchSwapF442
def searchSwapF444 : Formula := .imp searchSwapF440 searchSwapF443
def searchSwapF445 : Formula := .imp searchSwapF21 searchSwapF442
def searchSwapF446 : Formula := .imp searchSwapF442 searchSwapF445
def searchSwapF447 : Formula := .imp searchSwapF21 searchSwapF438
def searchSwapF448 : Formula := .imp searchSwapF405 searchSwapF447
def searchSwapF449 : Formula := .imp searchSwapF445 searchSwapF448
def searchSwapF450 : Formula := .imp searchSwapF21 searchSwapF437
def searchSwapF451 : Formula := .imp searchSwapF420 searchSwapF450
def searchSwapF452 : Formula := .imp searchSwapF447 searchSwapF451
def searchSwapF453 : Formula := .imp searchSwapF405 searchSwapF452
def searchSwapF454 : Formula := .imp searchSwapF452 searchSwapF453
def searchSwapF455 : Formula := .imp searchSwapF405 searchSwapF451
def searchSwapF456 : Formula := .imp searchSwapF448 searchSwapF455
def searchSwapF457 : Formula := .imp searchSwapF453 searchSwapF456
def searchSwapF458 : Formula := .imp searchSwapF24 searchSwapF455
def searchSwapF459 : Formula := .imp searchSwapF455 searchSwapF458
def searchSwapF460 : Formula := .imp searchSwapF24 searchSwapF451
def searchSwapF461 : Formula := .imp searchSwapF407 searchSwapF460
def searchSwapF462 : Formula := .imp searchSwapF458 searchSwapF461
def searchSwapF463 : Formula := .imp searchSwapF24 searchSwapF450
def searchSwapF464 : Formula := .imp searchSwapF424 searchSwapF463
def searchSwapF465 : Formula := .imp searchSwapF460 searchSwapF464
def searchSwapF466 : Formula := .imp searchSwapF407 searchSwapF465
def searchSwapF467 : Formula := .imp searchSwapF465 searchSwapF466
def searchSwapF468 : Formula := .imp searchSwapF407 searchSwapF464
def searchSwapF469 : Formula := .imp searchSwapF461 searchSwapF468
def searchSwapF470 : Formula := .imp searchSwapF466 searchSwapF469
def searchSwapF471 : Formula := .imp searchSwapF28 searchSwapF468
def searchSwapF472 : Formula := .imp searchSwapF468 searchSwapF471
def searchSwapF473 : Formula := .imp searchSwapF28 searchSwapF464
def searchSwapF474 : Formula := .imp searchSwapF409 searchSwapF473
def searchSwapF475 : Formula := .imp searchSwapF471 searchSwapF474
def searchSwapF476 : Formula := .imp searchSwapF28 searchSwapF463
def searchSwapF477 : Formula := .imp searchSwapF427 searchSwapF476
def searchSwapF478 : Formula := .imp searchSwapF473 searchSwapF477
def searchSwapF479 : Formula := .imp searchSwapF409 searchSwapF478
def searchSwapF480 : Formula := .imp searchSwapF478 searchSwapF479
def searchSwapF481 : Formula := .imp searchSwapF409 searchSwapF477
def searchSwapF482 : Formula := .imp searchSwapF474 searchSwapF481
def searchSwapF483 : Formula := .imp searchSwapF479 searchSwapF482
def searchSwapF484 : Formula := .imp searchSwapF11 searchSwapF50
def searchSwapF485 : Formula := .imp searchSwapF429 searchSwapF484
def searchSwapF486 : Formula := .imp searchSwapF340 searchSwapF485
def searchSwapF487 : Formula := .imp searchSwapF16 searchSwapF486
def searchSwapF488 : Formula := .imp searchSwapF486 searchSwapF487
def searchSwapF489 : Formula := .imp searchSwapF16 searchSwapF485
def searchSwapF490 : Formula := .imp searchSwapF353 searchSwapF489
def searchSwapF491 : Formula := .imp searchSwapF487 searchSwapF490
def searchSwapF492 : Formula := .imp searchSwapF16 searchSwapF484
def searchSwapF493 : Formula := .imp searchSwapF437 searchSwapF492
def searchSwapF494 : Formula := .imp searchSwapF489 searchSwapF493
def searchSwapF495 : Formula := .imp searchSwapF353 searchSwapF494
def searchSwapF496 : Formula := .imp searchSwapF494 searchSwapF495
def searchSwapF497 : Formula := .imp searchSwapF353 searchSwapF493
def searchSwapF498 : Formula := .imp searchSwapF490 searchSwapF497
def searchSwapF499 : Formula := .imp searchSwapF495 searchSwapF498
def searchSwapF500 : Formula := .imp searchSwapF21 searchSwapF497
def searchSwapF501 : Formula := .imp searchSwapF497 searchSwapF500
def searchSwapF502 : Formula := .imp searchSwapF21 searchSwapF493
def searchSwapF503 : Formula := .imp searchSwapF366 searchSwapF502
def searchSwapF504 : Formula := .imp searchSwapF500 searchSwapF503
def searchSwapF505 : Formula := .imp searchSwapF21 searchSwapF492
def searchSwapF506 : Formula := .imp searchSwapF450 searchSwapF505
def searchSwapF507 : Formula := .imp searchSwapF502 searchSwapF506
def searchSwapF508 : Formula := .imp searchSwapF366 searchSwapF507
def searchSwapF509 : Formula := .imp searchSwapF507 searchSwapF508
def searchSwapF510 : Formula := .imp searchSwapF366 searchSwapF506
def searchSwapF511 : Formula := .imp searchSwapF503 searchSwapF510
def searchSwapF512 : Formula := .imp searchSwapF508 searchSwapF511
def searchSwapF513 : Formula := .imp searchSwapF24 searchSwapF510
def searchSwapF514 : Formula := .imp searchSwapF510 searchSwapF513
def searchSwapF515 : Formula := .imp searchSwapF24 searchSwapF506
def searchSwapF516 : Formula := .imp searchSwapF379 searchSwapF515
def searchSwapF517 : Formula := .imp searchSwapF513 searchSwapF516
def searchSwapF518 : Formula := .imp searchSwapF24 searchSwapF505
def searchSwapF519 : Formula := .imp searchSwapF463 searchSwapF518
def searchSwapF520 : Formula := .imp searchSwapF515 searchSwapF519
def searchSwapF521 : Formula := .imp searchSwapF379 searchSwapF520
def searchSwapF522 : Formula := .imp searchSwapF520 searchSwapF521
def searchSwapF523 : Formula := .imp searchSwapF379 searchSwapF519
def searchSwapF524 : Formula := .imp searchSwapF516 searchSwapF523
def searchSwapF525 : Formula := .imp searchSwapF521 searchSwapF524
def searchSwapF526 : Formula := .imp searchSwapF28 searchSwapF523
def searchSwapF527 : Formula := .imp searchSwapF523 searchSwapF526
def searchSwapF528 : Formula := .imp searchSwapF28 searchSwapF519
def searchSwapF529 : Formula := .imp searchSwapF392 searchSwapF528
def searchSwapF530 : Formula := .imp searchSwapF526 searchSwapF529
def searchSwapF531 : Formula := .imp searchSwapF28 searchSwapF518
def searchSwapF532 : Formula := .imp searchSwapF476 searchSwapF531
def searchSwapF533 : Formula := .imp searchSwapF528 searchSwapF532
def searchSwapF534 : Formula := .imp searchSwapF392 searchSwapF533
def searchSwapF535 : Formula := .imp searchSwapF533 searchSwapF534
def searchSwapF536 : Formula := .imp searchSwapF392 searchSwapF532
def searchSwapF537 : Formula := .imp searchSwapF529 searchSwapF536
def searchSwapF538 : Formula := .imp searchSwapF534 searchSwapF537
def searchSwapF539 : Formula := .imp searchSwapF49 searchSwapF0
def searchSwapF540 : Formula := .imp searchSwapF484 searchSwapF539
def searchSwapF541 : Formula := .imp searchSwapF16 searchSwapF540
def searchSwapF542 : Formula := .imp searchSwapF540 searchSwapF541
def searchSwapF543 : Formula := .imp searchSwapF21 searchSwapF541
def searchSwapF544 : Formula := .imp searchSwapF541 searchSwapF543
def searchSwapF545 : Formula := .imp searchSwapF24 searchSwapF543
def searchSwapF546 : Formula := .imp searchSwapF543 searchSwapF545
def searchSwapF547 : Formula := .imp searchSwapF28 searchSwapF545
def searchSwapF548 : Formula := .imp searchSwapF545 searchSwapF547
def searchSwapF549 : Formula := .imp searchSwapF16 searchSwapF539
def searchSwapF550 : Formula := .imp searchSwapF492 searchSwapF549
def searchSwapF551 : Formula := .imp searchSwapF541 searchSwapF550
def searchSwapF552 : Formula := .imp searchSwapF21 searchSwapF551
def searchSwapF553 : Formula := .imp searchSwapF551 searchSwapF552
def searchSwapF554 : Formula := .imp searchSwapF21 searchSwapF550
def searchSwapF555 : Formula := .imp searchSwapF543 searchSwapF554
def searchSwapF556 : Formula := .imp searchSwapF552 searchSwapF555
def searchSwapF557 : Formula := .imp searchSwapF21 searchSwapF549
def searchSwapF558 : Formula := .imp searchSwapF505 searchSwapF557
def searchSwapF559 : Formula := .imp searchSwapF554 searchSwapF558
def searchSwapF560 : Formula := .imp searchSwapF543 searchSwapF559
def searchSwapF561 : Formula := .imp searchSwapF559 searchSwapF560
def searchSwapF562 : Formula := .imp searchSwapF543 searchSwapF558
def searchSwapF563 : Formula := .imp searchSwapF555 searchSwapF562
def searchSwapF564 : Formula := .imp searchSwapF560 searchSwapF563
def searchSwapF565 : Formula := .imp searchSwapF24 searchSwapF562
def searchSwapF566 : Formula := .imp searchSwapF562 searchSwapF565
def searchSwapF567 : Formula := .imp searchSwapF24 searchSwapF558
def searchSwapF568 : Formula := .imp searchSwapF545 searchSwapF567
def searchSwapF569 : Formula := .imp searchSwapF565 searchSwapF568
def searchSwapF570 : Formula := .imp searchSwapF24 searchSwapF557
def searchSwapF571 : Formula := .imp searchSwapF518 searchSwapF570
def searchSwapF572 : Formula := .imp searchSwapF567 searchSwapF571
def searchSwapF573 : Formula := .imp searchSwapF545 searchSwapF572
def searchSwapF574 : Formula := .imp searchSwapF572 searchSwapF573
def searchSwapF575 : Formula := .imp searchSwapF545 searchSwapF571
def searchSwapF576 : Formula := .imp searchSwapF568 searchSwapF575
def searchSwapF577 : Formula := .imp searchSwapF573 searchSwapF576
def searchSwapF578 : Formula := .imp searchSwapF28 searchSwapF575
def searchSwapF579 : Formula := .imp searchSwapF575 searchSwapF578
def searchSwapF580 : Formula := .imp searchSwapF28 searchSwapF571
def searchSwapF581 : Formula := .imp searchSwapF547 searchSwapF580
def searchSwapF582 : Formula := .imp searchSwapF578 searchSwapF581
def searchSwapF583 : Formula := .imp searchSwapF28 searchSwapF570
def searchSwapF584 : Formula := .imp searchSwapF531 searchSwapF583
def searchSwapF585 : Formula := .imp searchSwapF580 searchSwapF584
def searchSwapF586 : Formula := .imp searchSwapF547 searchSwapF585
def searchSwapF587 : Formula := .imp searchSwapF585 searchSwapF586
def searchSwapF588 : Formula := .imp searchSwapF547 searchSwapF584
def searchSwapF589 : Formula := .imp searchSwapF581 searchSwapF588
def searchSwapF590 : Formula := .imp searchSwapF586 searchSwapF589
def searchSwapF591 : Formula := .imp searchSwapF49 searchSwapF48
def searchSwapF592 : Formula := .imp searchSwapF48 searchSwapF591
def searchSwapF593 : Formula := .imp searchSwapF48 searchSwapF49
def searchSwapF594 : Formula := .imp searchSwapF593 searchSwapF49
def searchSwapF595 : Formula := .imp searchSwapF592 searchSwapF594
def searchSwapF596 : Formula := .imp searchSwapF16 searchSwapF49
def searchSwapF597 : Formula := .imp searchSwapF49 searchSwapF596
def searchSwapF598 : Formula := .imp searchSwapF21 searchSwapF596
def searchSwapF599 : Formula := .imp searchSwapF596 searchSwapF598
def searchSwapF600 : Formula := .imp searchSwapF24 searchSwapF598
def searchSwapF601 : Formula := .imp searchSwapF598 searchSwapF600
def searchSwapF602 : Formula := .imp searchSwapF28 searchSwapF600
def searchSwapF603 : Formula := .imp searchSwapF600 searchSwapF602
def searchSwapF604 : Formula := .imp searchSwapF16 searchSwapF0
def searchSwapF605 : Formula := .imp searchSwapF596 searchSwapF604
def searchSwapF606 : Formula := .imp searchSwapF549 searchSwapF605
def searchSwapF607 : Formula := .imp searchSwapF21 searchSwapF606
def searchSwapF608 : Formula := .imp searchSwapF606 searchSwapF607
def searchSwapF609 : Formula := .imp searchSwapF21 searchSwapF605
def searchSwapF610 : Formula := .imp searchSwapF557 searchSwapF609
def searchSwapF611 : Formula := .imp searchSwapF607 searchSwapF610
def searchSwapF612 : Formula := .imp searchSwapF21 searchSwapF604
def searchSwapF613 : Formula := .imp searchSwapF598 searchSwapF612
def searchSwapF614 : Formula := .imp searchSwapF609 searchSwapF613
def searchSwapF615 : Formula := .imp searchSwapF557 searchSwapF614
def searchSwapF616 : Formula := .imp searchSwapF614 searchSwapF615
def searchSwapF617 : Formula := .imp searchSwapF557 searchSwapF613
def searchSwapF618 : Formula := .imp searchSwapF610 searchSwapF617
def searchSwapF619 : Formula := .imp searchSwapF615 searchSwapF618
def searchSwapF620 : Formula := .imp searchSwapF24 searchSwapF617
def searchSwapF621 : Formula := .imp searchSwapF617 searchSwapF620
def searchSwapF622 : Formula := .imp searchSwapF24 searchSwapF613
def searchSwapF623 : Formula := .imp searchSwapF570 searchSwapF622
def searchSwapF624 : Formula := .imp searchSwapF620 searchSwapF623
def searchSwapF625 : Formula := .imp searchSwapF24 searchSwapF612
def searchSwapF626 : Formula := .imp searchSwapF600 searchSwapF625
def searchSwapF627 : Formula := .imp searchSwapF622 searchSwapF626
def searchSwapF628 : Formula := .imp searchSwapF570 searchSwapF627
def searchSwapF629 : Formula := .imp searchSwapF627 searchSwapF628
def searchSwapF630 : Formula := .imp searchSwapF570 searchSwapF626
def searchSwapF631 : Formula := .imp searchSwapF623 searchSwapF630
def searchSwapF632 : Formula := .imp searchSwapF628 searchSwapF631
def searchSwapF633 : Formula := .imp searchSwapF28 searchSwapF630
def searchSwapF634 : Formula := .imp searchSwapF630 searchSwapF633
def searchSwapF635 : Formula := .imp searchSwapF28 searchSwapF626
def searchSwapF636 : Formula := .imp searchSwapF583 searchSwapF635
def searchSwapF637 : Formula := .imp searchSwapF633 searchSwapF636
def searchSwapF638 : Formula := .imp searchSwapF28 searchSwapF625
def searchSwapF639 : Formula := .imp searchSwapF602 searchSwapF638
def searchSwapF640 : Formula := .imp searchSwapF635 searchSwapF639
def searchSwapF641 : Formula := .imp searchSwapF583 searchSwapF640
def searchSwapF642 : Formula := .imp searchSwapF640 searchSwapF641
def searchSwapF643 : Formula := .imp searchSwapF583 searchSwapF639
def searchSwapF644 : Formula := .imp searchSwapF636 searchSwapF643
def searchSwapF645 : Formula := .imp searchSwapF641 searchSwapF644
def searchSwapF646 : Formula := .all searchSwapF638
def searchSwapF647 : Formula := .all searchSwapF625
def searchSwapF648 : Formula := .imp searchSwapF28 searchSwapF647
def searchSwapF649 : Formula := .imp searchSwapF646 searchSwapF648
def searchSwapF650 : Formula := .all searchSwapF612
def searchSwapF651 : Formula := .imp searchSwapF24 searchSwapF650
def searchSwapF652 : Formula := .imp searchSwapF647 searchSwapF651
def searchSwapF653 : Formula := .all searchSwapF604
def searchSwapF654 : Formula := .imp searchSwapF21 searchSwapF653
def searchSwapF655 : Formula := .imp searchSwapF650 searchSwapF654
def searchSwapF656 : Formula := .neg searchSwapF19
def searchSwapF657 : Formula := .imp searchSwapF656 searchSwapF19
def searchSwapF658 : Formula := .imp searchSwapF653 searchSwapF657
def searchSwapF659 : Formula := .imp searchSwapF21 searchSwapF658
def searchSwapF660 : Formula := .imp searchSwapF658 searchSwapF659
def searchSwapF661 : Formula := .imp searchSwapF21 searchSwapF657
def searchSwapF662 : Formula := .imp searchSwapF654 searchSwapF661
def searchSwapF663 : Formula := .imp searchSwapF659 searchSwapF662
def searchSwapF664 : Formula := .imp searchSwapF650 searchSwapF662
def searchSwapF665 : Formula := .imp searchSwapF662 searchSwapF664
def searchSwapF666 : Formula := .imp searchSwapF650 searchSwapF661
def searchSwapF667 : Formula := .imp searchSwapF655 searchSwapF666
def searchSwapF668 : Formula := .imp searchSwapF664 searchSwapF667
def searchSwapF669 : Formula := .imp searchSwapF24 searchSwapF666
def searchSwapF670 : Formula := .imp searchSwapF666 searchSwapF669
def searchSwapF671 : Formula := .imp searchSwapF24 searchSwapF661
def searchSwapF672 : Formula := .imp searchSwapF651 searchSwapF671
def searchSwapF673 : Formula := .imp searchSwapF669 searchSwapF672
def searchSwapF674 : Formula := .imp searchSwapF647 searchSwapF672
def searchSwapF675 : Formula := .imp searchSwapF672 searchSwapF674
def searchSwapF676 : Formula := .imp searchSwapF647 searchSwapF671
def searchSwapF677 : Formula := .imp searchSwapF652 searchSwapF676
def searchSwapF678 : Formula := .imp searchSwapF674 searchSwapF677
def searchSwapF679 : Formula := .imp searchSwapF28 searchSwapF676
def searchSwapF680 : Formula := .imp searchSwapF676 searchSwapF679
def searchSwapF681 : Formula := .imp searchSwapF28 searchSwapF671
def searchSwapF682 : Formula := .imp searchSwapF648 searchSwapF681
def searchSwapF683 : Formula := .imp searchSwapF679 searchSwapF682
def searchSwapF684 : Formula := .imp searchSwapF646 searchSwapF682
def searchSwapF685 : Formula := .imp searchSwapF682 searchSwapF684
def searchSwapF686 : Formula := .imp searchSwapF646 searchSwapF681
def searchSwapF687 : Formula := .imp searchSwapF649 searchSwapF686
def searchSwapF688 : Formula := .imp searchSwapF684 searchSwapF687
def searchSwapF689 : Formula := .imp searchSwapF656 searchSwapF656
def searchSwapF690 : Formula := .imp searchSwapF689 searchSwapF656
def searchSwapF691 : Formula := .imp searchSwapF656 searchSwapF690
def searchSwapF692 : Formula := .imp searchSwapF656 searchSwapF689
def searchSwapF693 : Formula := .imp searchSwapF692 searchSwapF689
def searchSwapF694 : Formula := .imp searchSwapF691 searchSwapF693
def searchSwapF695 : Formula := .imp searchSwapF21 searchSwapF689
def searchSwapF696 : Formula := .imp searchSwapF689 searchSwapF695
def searchSwapF697 : Formula := .imp searchSwapF24 searchSwapF695
def searchSwapF698 : Formula := .imp searchSwapF695 searchSwapF697
def searchSwapF699 : Formula := .imp searchSwapF28 searchSwapF697
def searchSwapF700 : Formula := .imp searchSwapF697 searchSwapF699
def searchSwapF701 : Formula := .imp searchSwapF51 searchSwapF656
def searchSwapF702 : Formula := .imp searchSwapF656 searchSwapF701
def searchSwapF703 : Formula := .imp searchSwapF19 searchSwapF50
def searchSwapF704 : Formula := .imp searchSwapF701 searchSwapF703
def searchSwapF705 : Formula := .imp searchSwapF656 searchSwapF704
def searchSwapF706 : Formula := .imp searchSwapF704 searchSwapF705
def searchSwapF707 : Formula := .imp searchSwapF656 searchSwapF703
def searchSwapF708 : Formula := .imp searchSwapF702 searchSwapF707
def searchSwapF709 : Formula := .imp searchSwapF705 searchSwapF708
def searchSwapF710 : Formula := .imp searchSwapF656 searchSwapF707
def searchSwapF711 : Formula := .imp searchSwapF707 searchSwapF710
def searchSwapF712 : Formula := .imp searchSwapF21 searchSwapF710
def searchSwapF713 : Formula := .imp searchSwapF710 searchSwapF712
def searchSwapF714 : Formula := .imp searchSwapF24 searchSwapF712
def searchSwapF715 : Formula := .imp searchSwapF712 searchSwapF714
def searchSwapF716 : Formula := .imp searchSwapF28 searchSwapF714
def searchSwapF717 : Formula := .imp searchSwapF714 searchSwapF716
def searchSwapF718 : Formula := .imp searchSwapF689 searchSwapF707
def searchSwapF719 : Formula := .imp searchSwapF710 searchSwapF718
def searchSwapF720 : Formula := .imp searchSwapF21 searchSwapF719
def searchSwapF721 : Formula := .imp searchSwapF719 searchSwapF720
def searchSwapF722 : Formula := .imp searchSwapF21 searchSwapF718
def searchSwapF723 : Formula := .imp searchSwapF712 searchSwapF722
def searchSwapF724 : Formula := .imp searchSwapF720 searchSwapF723
def searchSwapF725 : Formula := .imp searchSwapF21 searchSwapF707
def searchSwapF726 : Formula := .imp searchSwapF695 searchSwapF725
def searchSwapF727 : Formula := .imp searchSwapF722 searchSwapF726
def searchSwapF728 : Formula := .imp searchSwapF712 searchSwapF727
def searchSwapF729 : Formula := .imp searchSwapF727 searchSwapF728
def searchSwapF730 : Formula := .imp searchSwapF712 searchSwapF726
def searchSwapF731 : Formula := .imp searchSwapF723 searchSwapF730
def searchSwapF732 : Formula := .imp searchSwapF728 searchSwapF731
def searchSwapF733 : Formula := .imp searchSwapF24 searchSwapF730
def searchSwapF734 : Formula := .imp searchSwapF730 searchSwapF733
def searchSwapF735 : Formula := .imp searchSwapF24 searchSwapF726
def searchSwapF736 : Formula := .imp searchSwapF714 searchSwapF735
def searchSwapF737 : Formula := .imp searchSwapF733 searchSwapF736
def searchSwapF738 : Formula := .imp searchSwapF24 searchSwapF725
def searchSwapF739 : Formula := .imp searchSwapF697 searchSwapF738
def searchSwapF740 : Formula := .imp searchSwapF735 searchSwapF739
def searchSwapF741 : Formula := .imp searchSwapF714 searchSwapF740
def searchSwapF742 : Formula := .imp searchSwapF740 searchSwapF741
def searchSwapF743 : Formula := .imp searchSwapF714 searchSwapF739
def searchSwapF744 : Formula := .imp searchSwapF736 searchSwapF743
def searchSwapF745 : Formula := .imp searchSwapF741 searchSwapF744
def searchSwapF746 : Formula := .imp searchSwapF28 searchSwapF743
def searchSwapF747 : Formula := .imp searchSwapF743 searchSwapF746
def searchSwapF748 : Formula := .imp searchSwapF28 searchSwapF739
def searchSwapF749 : Formula := .imp searchSwapF716 searchSwapF748
def searchSwapF750 : Formula := .imp searchSwapF746 searchSwapF749
def searchSwapF751 : Formula := .imp searchSwapF28 searchSwapF738
def searchSwapF752 : Formula := .imp searchSwapF699 searchSwapF751
def searchSwapF753 : Formula := .imp searchSwapF748 searchSwapF752
def searchSwapF754 : Formula := .imp searchSwapF716 searchSwapF753
def searchSwapF755 : Formula := .imp searchSwapF753 searchSwapF754
def searchSwapF756 : Formula := .imp searchSwapF716 searchSwapF752
def searchSwapF757 : Formula := .imp searchSwapF749 searchSwapF756
def searchSwapF758 : Formula := .imp searchSwapF754 searchSwapF757
def searchSwapF759 : Formula := .imp searchSwapF656 searchSwapF50
def searchSwapF760 : Formula := .imp searchSwapF657 searchSwapF759
def searchSwapF761 : Formula := .imp searchSwapF707 searchSwapF760
def searchSwapF762 : Formula := .imp searchSwapF21 searchSwapF761
def searchSwapF763 : Formula := .imp searchSwapF761 searchSwapF762
def searchSwapF764 : Formula := .imp searchSwapF21 searchSwapF760
def searchSwapF765 : Formula := .imp searchSwapF725 searchSwapF764
def searchSwapF766 : Formula := .imp searchSwapF762 searchSwapF765
def searchSwapF767 : Formula := .imp searchSwapF21 searchSwapF759
def searchSwapF768 : Formula := .imp searchSwapF661 searchSwapF767
def searchSwapF769 : Formula := .imp searchSwapF764 searchSwapF768
def searchSwapF770 : Formula := .imp searchSwapF725 searchSwapF769
def searchSwapF771 : Formula := .imp searchSwapF769 searchSwapF770
def searchSwapF772 : Formula := .imp searchSwapF725 searchSwapF768
def searchSwapF773 : Formula := .imp searchSwapF765 searchSwapF772
def searchSwapF774 : Formula := .imp searchSwapF770 searchSwapF773
def searchSwapF775 : Formula := .imp searchSwapF24 searchSwapF772
def searchSwapF776 : Formula := .imp searchSwapF772 searchSwapF775
def searchSwapF777 : Formula := .imp searchSwapF24 searchSwapF768
def searchSwapF778 : Formula := .imp searchSwapF738 searchSwapF777
def searchSwapF779 : Formula := .imp searchSwapF775 searchSwapF778
def searchSwapF780 : Formula := .imp searchSwapF24 searchSwapF767
def searchSwapF781 : Formula := .imp searchSwapF671 searchSwapF780
def searchSwapF782 : Formula := .imp searchSwapF777 searchSwapF781
def searchSwapF783 : Formula := .imp searchSwapF738 searchSwapF782
def searchSwapF784 : Formula := .imp searchSwapF782 searchSwapF783
def searchSwapF785 : Formula := .imp searchSwapF738 searchSwapF781
def searchSwapF786 : Formula := .imp searchSwapF778 searchSwapF785
def searchSwapF787 : Formula := .imp searchSwapF783 searchSwapF786
def searchSwapF788 : Formula := .imp searchSwapF28 searchSwapF785
def searchSwapF789 : Formula := .imp searchSwapF785 searchSwapF788
def searchSwapF790 : Formula := .imp searchSwapF28 searchSwapF781
def searchSwapF791 : Formula := .imp searchSwapF751 searchSwapF790
def searchSwapF792 : Formula := .imp searchSwapF788 searchSwapF791
def searchSwapF793 : Formula := .imp searchSwapF28 searchSwapF780
def searchSwapF794 : Formula := .imp searchSwapF681 searchSwapF793
def searchSwapF795 : Formula := .imp searchSwapF790 searchSwapF794
def searchSwapF796 : Formula := .imp searchSwapF751 searchSwapF795
def searchSwapF797 : Formula := .imp searchSwapF795 searchSwapF796
def searchSwapF798 : Formula := .imp searchSwapF751 searchSwapF794
def searchSwapF799 : Formula := .imp searchSwapF791 searchSwapF798
def searchSwapF800 : Formula := .imp searchSwapF796 searchSwapF799
def searchSwapF801 : Formula := .imp searchSwapF49 searchSwapF19
def searchSwapF802 : Formula := .imp searchSwapF759 searchSwapF801
def searchSwapF803 : Formula := .imp searchSwapF21 searchSwapF802
def searchSwapF804 : Formula := .imp searchSwapF802 searchSwapF803
def searchSwapF805 : Formula := .imp searchSwapF24 searchSwapF803
def searchSwapF806 : Formula := .imp searchSwapF803 searchSwapF805
def searchSwapF807 : Formula := .imp searchSwapF28 searchSwapF805
def searchSwapF808 : Formula := .imp searchSwapF805 searchSwapF807
def searchSwapF809 : Formula := .imp searchSwapF21 searchSwapF801
def searchSwapF810 : Formula := .imp searchSwapF767 searchSwapF809
def searchSwapF811 : Formula := .imp searchSwapF803 searchSwapF810
def searchSwapF812 : Formula := .imp searchSwapF24 searchSwapF811
def searchSwapF813 : Formula := .imp searchSwapF811 searchSwapF812
def searchSwapF814 : Formula := .imp searchSwapF24 searchSwapF810
def searchSwapF815 : Formula := .imp searchSwapF805 searchSwapF814
def searchSwapF816 : Formula := .imp searchSwapF812 searchSwapF815
def searchSwapF817 : Formula := .imp searchSwapF24 searchSwapF809
def searchSwapF818 : Formula := .imp searchSwapF780 searchSwapF817
def searchSwapF819 : Formula := .imp searchSwapF814 searchSwapF818
def searchSwapF820 : Formula := .imp searchSwapF805 searchSwapF819
def searchSwapF821 : Formula := .imp searchSwapF819 searchSwapF820
def searchSwapF822 : Formula := .imp searchSwapF805 searchSwapF818
def searchSwapF823 : Formula := .imp searchSwapF815 searchSwapF822
def searchSwapF824 : Formula := .imp searchSwapF820 searchSwapF823
def searchSwapF825 : Formula := .imp searchSwapF28 searchSwapF822
def searchSwapF826 : Formula := .imp searchSwapF822 searchSwapF825
def searchSwapF827 : Formula := .imp searchSwapF28 searchSwapF818
def searchSwapF828 : Formula := .imp searchSwapF807 searchSwapF827
def searchSwapF829 : Formula := .imp searchSwapF825 searchSwapF828
def searchSwapF830 : Formula := .imp searchSwapF28 searchSwapF817
def searchSwapF831 : Formula := .imp searchSwapF793 searchSwapF830
def searchSwapF832 : Formula := .imp searchSwapF827 searchSwapF831
def searchSwapF833 : Formula := .imp searchSwapF807 searchSwapF832
def searchSwapF834 : Formula := .imp searchSwapF832 searchSwapF833
def searchSwapF835 : Formula := .imp searchSwapF807 searchSwapF831
def searchSwapF836 : Formula := .imp searchSwapF828 searchSwapF835
def searchSwapF837 : Formula := .imp searchSwapF833 searchSwapF836
def searchSwapF838 : Formula := .imp searchSwapF21 searchSwapF49
def searchSwapF839 : Formula := .imp searchSwapF49 searchSwapF838
def searchSwapF840 : Formula := .imp searchSwapF24 searchSwapF838
def searchSwapF841 : Formula := .imp searchSwapF838 searchSwapF840
def searchSwapF842 : Formula := .imp searchSwapF28 searchSwapF840
def searchSwapF843 : Formula := .imp searchSwapF840 searchSwapF842
def searchSwapF844 : Formula := .imp searchSwapF21 searchSwapF19
def searchSwapF845 : Formula := .imp searchSwapF838 searchSwapF844
def searchSwapF846 : Formula := .imp searchSwapF809 searchSwapF845
def searchSwapF847 : Formula := .imp searchSwapF24 searchSwapF846
def searchSwapF848 : Formula := .imp searchSwapF846 searchSwapF847
def searchSwapF849 : Formula := .imp searchSwapF24 searchSwapF845
def searchSwapF850 : Formula := .imp searchSwapF817 searchSwapF849
def searchSwapF851 : Formula := .imp searchSwapF847 searchSwapF850
def searchSwapF852 : Formula := .imp searchSwapF24 searchSwapF844
def searchSwapF853 : Formula := .imp searchSwapF840 searchSwapF852
def searchSwapF854 : Formula := .imp searchSwapF849 searchSwapF853
def searchSwapF855 : Formula := .imp searchSwapF817 searchSwapF854
def searchSwapF856 : Formula := .imp searchSwapF854 searchSwapF855
def searchSwapF857 : Formula := .imp searchSwapF817 searchSwapF853
def searchSwapF858 : Formula := .imp searchSwapF850 searchSwapF857
def searchSwapF859 : Formula := .imp searchSwapF855 searchSwapF858
def searchSwapF860 : Formula := .imp searchSwapF28 searchSwapF857
def searchSwapF861 : Formula := .imp searchSwapF857 searchSwapF860
def searchSwapF862 : Formula := .imp searchSwapF28 searchSwapF853
def searchSwapF863 : Formula := .imp searchSwapF830 searchSwapF862
def searchSwapF864 : Formula := .imp searchSwapF860 searchSwapF863
def searchSwapF865 : Formula := .imp searchSwapF28 searchSwapF852
def searchSwapF866 : Formula := .imp searchSwapF842 searchSwapF865
def searchSwapF867 : Formula := .imp searchSwapF862 searchSwapF866
def searchSwapF868 : Formula := .imp searchSwapF830 searchSwapF867
def searchSwapF869 : Formula := .imp searchSwapF867 searchSwapF868
def searchSwapF870 : Formula := .imp searchSwapF830 searchSwapF866
def searchSwapF871 : Formula := .imp searchSwapF863 searchSwapF870
def searchSwapF872 : Formula := .imp searchSwapF868 searchSwapF871
def searchSwapF873 : Formula := .all searchSwapF865
def searchSwapF874 : Formula := .all searchSwapF852
def searchSwapF875 : Formula := .imp searchSwapF28 searchSwapF874
def searchSwapF876 : Formula := .imp searchSwapF873 searchSwapF875
def searchSwapF877 : Formula := .all searchSwapF844
def searchSwapF878 : Formula := .imp searchSwapF24 searchSwapF877
def searchSwapF879 : Formula := .imp searchSwapF874 searchSwapF878
def searchSwapF880 : Formula := .imp searchSwapF21 searchSwapF20
def searchSwapF881 : Formula := .imp searchSwapF877 searchSwapF880
def searchSwapF882 : Formula := .imp searchSwapF24 searchSwapF881
def searchSwapF883 : Formula := .imp searchSwapF881 searchSwapF882
def searchSwapF884 : Formula := .imp searchSwapF24 searchSwapF880
def searchSwapF885 : Formula := .imp searchSwapF878 searchSwapF884
def searchSwapF886 : Formula := .imp searchSwapF882 searchSwapF885
def searchSwapF887 : Formula := .imp searchSwapF874 searchSwapF885
def searchSwapF888 : Formula := .imp searchSwapF885 searchSwapF887
def searchSwapF889 : Formula := .imp searchSwapF874 searchSwapF884
def searchSwapF890 : Formula := .imp searchSwapF879 searchSwapF889
def searchSwapF891 : Formula := .imp searchSwapF887 searchSwapF890
def searchSwapF892 : Formula := .imp searchSwapF28 searchSwapF889
def searchSwapF893 : Formula := .imp searchSwapF889 searchSwapF892
def searchSwapF894 : Formula := .imp searchSwapF28 searchSwapF884
def searchSwapF895 : Formula := .imp searchSwapF875 searchSwapF894
def searchSwapF896 : Formula := .imp searchSwapF892 searchSwapF895
def searchSwapF897 : Formula := .imp searchSwapF873 searchSwapF895
def searchSwapF898 : Formula := .imp searchSwapF895 searchSwapF897
def searchSwapF899 : Formula := .imp searchSwapF873 searchSwapF894
def searchSwapF900 : Formula := .imp searchSwapF876 searchSwapF899
def searchSwapF901 : Formula := .imp searchSwapF897 searchSwapF900
def searchSwapF902 : Formula := .imp searchSwapF21 searchSwapF21
def searchSwapF903 : Formula := .imp searchSwapF902 searchSwapF21
def searchSwapF904 : Formula := .imp searchSwapF21 searchSwapF903
def searchSwapF905 : Formula := .imp searchSwapF21 searchSwapF902
def searchSwapF906 : Formula := .imp searchSwapF905 searchSwapF902
def searchSwapF907 : Formula := .imp searchSwapF904 searchSwapF906
def searchSwapF908 : Formula := .imp searchSwapF24 searchSwapF902
def searchSwapF909 : Formula := .imp searchSwapF902 searchSwapF908
def searchSwapF910 : Formula := .imp searchSwapF28 searchSwapF908
def searchSwapF911 : Formula := .imp searchSwapF908 searchSwapF910
def searchSwapF912 : Formula := .imp searchSwapF51 searchSwapF21
def searchSwapF913 : Formula := .imp searchSwapF21 searchSwapF912
def searchSwapF914 : Formula := .imp searchSwapF20 searchSwapF50
def searchSwapF915 : Formula := .imp searchSwapF912 searchSwapF914
def searchSwapF916 : Formula := .imp searchSwapF21 searchSwapF915
def searchSwapF917 : Formula := .imp searchSwapF915 searchSwapF916
def searchSwapF918 : Formula := .imp searchSwapF21 searchSwapF914
def searchSwapF919 : Formula := .imp searchSwapF913 searchSwapF918
def searchSwapF920 : Formula := .imp searchSwapF916 searchSwapF919
def searchSwapF921 : Formula := .imp searchSwapF21 searchSwapF918
def searchSwapF922 : Formula := .imp searchSwapF918 searchSwapF921
def searchSwapF923 : Formula := .imp searchSwapF24 searchSwapF921
def searchSwapF924 : Formula := .imp searchSwapF921 searchSwapF923
def searchSwapF925 : Formula := .imp searchSwapF28 searchSwapF923
def searchSwapF926 : Formula := .imp searchSwapF923 searchSwapF925
def searchSwapF927 : Formula := .imp searchSwapF902 searchSwapF918
def searchSwapF928 : Formula := .imp searchSwapF921 searchSwapF927
def searchSwapF929 : Formula := .imp searchSwapF24 searchSwapF928
def searchSwapF930 : Formula := .imp searchSwapF928 searchSwapF929
def searchSwapF931 : Formula := .imp searchSwapF24 searchSwapF927
def searchSwapF932 : Formula := .imp searchSwapF923 searchSwapF931
def searchSwapF933 : Formula := .imp searchSwapF929 searchSwapF932
def searchSwapF934 : Formula := .imp searchSwapF24 searchSwapF918
def searchSwapF935 : Formula := .imp searchSwapF908 searchSwapF934
def searchSwapF936 : Formula := .imp searchSwapF931 searchSwapF935
def searchSwapF937 : Formula := .imp searchSwapF923 searchSwapF936
def searchSwapF938 : Formula := .imp searchSwapF936 searchSwapF937
def searchSwapF939 : Formula := .imp searchSwapF923 searchSwapF935
def searchSwapF940 : Formula := .imp searchSwapF932 searchSwapF939
def searchSwapF941 : Formula := .imp searchSwapF937 searchSwapF940
def searchSwapF942 : Formula := .imp searchSwapF28 searchSwapF939
def searchSwapF943 : Formula := .imp searchSwapF939 searchSwapF942
def searchSwapF944 : Formula := .imp searchSwapF28 searchSwapF935
def searchSwapF945 : Formula := .imp searchSwapF925 searchSwapF944
def searchSwapF946 : Formula := .imp searchSwapF942 searchSwapF945
def searchSwapF947 : Formula := .imp searchSwapF28 searchSwapF934
def searchSwapF948 : Formula := .imp searchSwapF910 searchSwapF947
def searchSwapF949 : Formula := .imp searchSwapF944 searchSwapF948
def searchSwapF950 : Formula := .imp searchSwapF925 searchSwapF949
def searchSwapF951 : Formula := .imp searchSwapF949 searchSwapF950
def searchSwapF952 : Formula := .imp searchSwapF925 searchSwapF948
def searchSwapF953 : Formula := .imp searchSwapF945 searchSwapF952
def searchSwapF954 : Formula := .imp searchSwapF950 searchSwapF953
def searchSwapF955 : Formula := .imp searchSwapF21 searchSwapF50
def searchSwapF956 : Formula := .imp searchSwapF880 searchSwapF955
def searchSwapF957 : Formula := .imp searchSwapF918 searchSwapF956
def searchSwapF958 : Formula := .imp searchSwapF24 searchSwapF957
def searchSwapF959 : Formula := .imp searchSwapF957 searchSwapF958
def searchSwapF960 : Formula := .imp searchSwapF24 searchSwapF956
def searchSwapF961 : Formula := .imp searchSwapF934 searchSwapF960
def searchSwapF962 : Formula := .imp searchSwapF958 searchSwapF961
def searchSwapF963 : Formula := .imp searchSwapF24 searchSwapF955
def searchSwapF964 : Formula := .imp searchSwapF884 searchSwapF963
def searchSwapF965 : Formula := .imp searchSwapF960 searchSwapF964
def searchSwapF966 : Formula := .imp searchSwapF934 searchSwapF965
def searchSwapF967 : Formula := .imp searchSwapF965 searchSwapF966
def searchSwapF968 : Formula := .imp searchSwapF934 searchSwapF964
def searchSwapF969 : Formula := .imp searchSwapF961 searchSwapF968
def searchSwapF970 : Formula := .imp searchSwapF966 searchSwapF969
def searchSwapF971 : Formula := .imp searchSwapF28 searchSwapF968
def searchSwapF972 : Formula := .imp searchSwapF968 searchSwapF971
def searchSwapF973 : Formula := .imp searchSwapF28 searchSwapF964
def searchSwapF974 : Formula := .imp searchSwapF947 searchSwapF973
def searchSwapF975 : Formula := .imp searchSwapF971 searchSwapF974
def searchSwapF976 : Formula := .imp searchSwapF28 searchSwapF963
def searchSwapF977 : Formula := .imp searchSwapF894 searchSwapF976
def searchSwapF978 : Formula := .imp searchSwapF973 searchSwapF977
def searchSwapF979 : Formula := .imp searchSwapF947 searchSwapF978
def searchSwapF980 : Formula := .imp searchSwapF978 searchSwapF979
def searchSwapF981 : Formula := .imp searchSwapF947 searchSwapF977
def searchSwapF982 : Formula := .imp searchSwapF974 searchSwapF981
def searchSwapF983 : Formula := .imp searchSwapF979 searchSwapF982
def searchSwapF984 : Formula := .imp searchSwapF21 searchSwapF24
def searchSwapF985 : Formula := .imp searchSwapF24 searchSwapF984
def searchSwapF986 : Formula := .neg searchSwapF24
def searchSwapF987 : Formula := .imp searchSwapF986 searchSwapF985
def searchSwapF988 : Formula := .imp searchSwapF985 searchSwapF987
def searchSwapF989 : Formula := .imp searchSwapF28 searchSwapF987
def searchSwapF990 : Formula := .imp searchSwapF987 searchSwapF989
def searchSwapF991 : Formula := .imp searchSwapF21 searchSwapF986
def searchSwapF992 : Formula := .imp searchSwapF986 searchSwapF991
def searchSwapF993 : Formula := .imp searchSwapF24 searchSwapF991
def searchSwapF994 : Formula := .imp searchSwapF991 searchSwapF993
def searchSwapF995 : Formula := .imp searchSwapF986 searchSwapF994
def searchSwapF996 : Formula := .imp searchSwapF994 searchSwapF995
def searchSwapF997 : Formula := .imp searchSwapF986 searchSwapF993
def searchSwapF998 : Formula := .imp searchSwapF992 searchSwapF997
def searchSwapF999 : Formula := .imp searchSwapF995 searchSwapF998
def searchSwapF1000 : Formula := .imp searchSwapF28 searchSwapF997
def searchSwapF1001 : Formula := .imp searchSwapF997 searchSwapF1000
def searchSwapF1002 : Formula := .imp searchSwapF51 searchSwapF986
def searchSwapF1003 : Formula := .imp searchSwapF986 searchSwapF1002
def searchSwapF1004 : Formula := .imp searchSwapF24 searchSwapF50
def searchSwapF1005 : Formula := .imp searchSwapF1002 searchSwapF1004
def searchSwapF1006 : Formula := .imp searchSwapF986 searchSwapF1005
def searchSwapF1007 : Formula := .imp searchSwapF1005 searchSwapF1006
def searchSwapF1008 : Formula := .imp searchSwapF986 searchSwapF1004
def searchSwapF1009 : Formula := .imp searchSwapF1003 searchSwapF1008
def searchSwapF1010 : Formula := .imp searchSwapF1006 searchSwapF1009
def searchSwapF1011 : Formula := .imp searchSwapF21 searchSwapF1008
def searchSwapF1012 : Formula := .imp searchSwapF1008 searchSwapF1011
def searchSwapF1013 : Formula := .imp searchSwapF24 searchSwapF1011
def searchSwapF1014 : Formula := .imp searchSwapF1011 searchSwapF1013
def searchSwapF1015 : Formula := .imp searchSwapF986 searchSwapF1013
def searchSwapF1016 : Formula := .imp searchSwapF1013 searchSwapF1015
def searchSwapF1017 : Formula := .imp searchSwapF28 searchSwapF1015
def searchSwapF1018 : Formula := .imp searchSwapF1015 searchSwapF1017
def searchSwapF1019 : Formula := .imp searchSwapF21 searchSwapF1004
def searchSwapF1020 : Formula := .imp searchSwapF991 searchSwapF1019
def searchSwapF1021 : Formula := .imp searchSwapF1011 searchSwapF1020
def searchSwapF1022 : Formula := .imp searchSwapF24 searchSwapF1021
def searchSwapF1023 : Formula := .imp searchSwapF1021 searchSwapF1022
def searchSwapF1024 : Formula := .imp searchSwapF24 searchSwapF1020
def searchSwapF1025 : Formula := .imp searchSwapF1013 searchSwapF1024
def searchSwapF1026 : Formula := .imp searchSwapF1022 searchSwapF1025
def searchSwapF1027 : Formula := .imp searchSwapF24 searchSwapF1019
def searchSwapF1028 : Formula := .imp searchSwapF993 searchSwapF1027
def searchSwapF1029 : Formula := .imp searchSwapF1024 searchSwapF1028
def searchSwapF1030 : Formula := .imp searchSwapF1013 searchSwapF1029
def searchSwapF1031 : Formula := .imp searchSwapF1029 searchSwapF1030
def searchSwapF1032 : Formula := .imp searchSwapF1013 searchSwapF1028
def searchSwapF1033 : Formula := .imp searchSwapF1025 searchSwapF1032
def searchSwapF1034 : Formula := .imp searchSwapF1030 searchSwapF1033
def searchSwapF1035 : Formula := .imp searchSwapF986 searchSwapF1032
def searchSwapF1036 : Formula := .imp searchSwapF1032 searchSwapF1035
def searchSwapF1037 : Formula := .imp searchSwapF986 searchSwapF1028
def searchSwapF1038 : Formula := .imp searchSwapF1015 searchSwapF1037
def searchSwapF1039 : Formula := .imp searchSwapF1035 searchSwapF1038
def searchSwapF1040 : Formula := .imp searchSwapF986 searchSwapF1027
def searchSwapF1041 : Formula := .imp searchSwapF997 searchSwapF1040
def searchSwapF1042 : Formula := .imp searchSwapF1037 searchSwapF1041
def searchSwapF1043 : Formula := .imp searchSwapF1015 searchSwapF1042
def searchSwapF1044 : Formula := .imp searchSwapF1042 searchSwapF1043
def searchSwapF1045 : Formula := .imp searchSwapF1015 searchSwapF1041
def searchSwapF1046 : Formula := .imp searchSwapF1038 searchSwapF1045
def searchSwapF1047 : Formula := .imp searchSwapF1043 searchSwapF1046
def searchSwapF1048 : Formula := .imp searchSwapF28 searchSwapF1045
def searchSwapF1049 : Formula := .imp searchSwapF1045 searchSwapF1048
def searchSwapF1050 : Formula := .imp searchSwapF28 searchSwapF1041
def searchSwapF1051 : Formula := .imp searchSwapF1017 searchSwapF1050
def searchSwapF1052 : Formula := .imp searchSwapF1048 searchSwapF1051
def searchSwapF1053 : Formula := .imp searchSwapF28 searchSwapF1040
def searchSwapF1054 : Formula := .imp searchSwapF1000 searchSwapF1053
def searchSwapF1055 : Formula := .imp searchSwapF1050 searchSwapF1054
def searchSwapF1056 : Formula := .imp searchSwapF1017 searchSwapF1055
def searchSwapF1057 : Formula := .imp searchSwapF1055 searchSwapF1056
def searchSwapF1058 : Formula := .imp searchSwapF1017 searchSwapF1054
def searchSwapF1059 : Formula := .imp searchSwapF1051 searchSwapF1058
def searchSwapF1060 : Formula := .imp searchSwapF1056 searchSwapF1059
def searchSwapF1061 : Formula := .imp searchSwapF984 searchSwapF955
def searchSwapF1062 : Formula := .imp searchSwapF1019 searchSwapF1061
def searchSwapF1063 : Formula := .imp searchSwapF24 searchSwapF1062
def searchSwapF1064 : Formula := .imp searchSwapF1062 searchSwapF1063
def searchSwapF1065 : Formula := .imp searchSwapF24 searchSwapF1061
def searchSwapF1066 : Formula := .imp searchSwapF1027 searchSwapF1065
def searchSwapF1067 : Formula := .imp searchSwapF1063 searchSwapF1066
def searchSwapF1068 : Formula := .imp searchSwapF985 searchSwapF963
def searchSwapF1069 : Formula := .imp searchSwapF1065 searchSwapF1068
def searchSwapF1070 : Formula := .imp searchSwapF1027 searchSwapF1069
def searchSwapF1071 : Formula := .imp searchSwapF1069 searchSwapF1070
def searchSwapF1072 : Formula := .imp searchSwapF1027 searchSwapF1068
def searchSwapF1073 : Formula := .imp searchSwapF1066 searchSwapF1072
def searchSwapF1074 : Formula := .imp searchSwapF1070 searchSwapF1073
def searchSwapF1075 : Formula := .imp searchSwapF986 searchSwapF1072
def searchSwapF1076 : Formula := .imp searchSwapF1072 searchSwapF1075
def searchSwapF1077 : Formula := .imp searchSwapF986 searchSwapF1068
def searchSwapF1078 : Formula := .imp searchSwapF1040 searchSwapF1077
def searchSwapF1079 : Formula := .imp searchSwapF1075 searchSwapF1078
def searchSwapF1080 : Formula := .imp searchSwapF986 searchSwapF963
def searchSwapF1081 : Formula := .imp searchSwapF987 searchSwapF1080
def searchSwapF1082 : Formula := .imp searchSwapF1077 searchSwapF1081
def searchSwapF1083 : Formula := .imp searchSwapF1040 searchSwapF1082
def searchSwapF1084 : Formula := .imp searchSwapF1082 searchSwapF1083
def searchSwapF1085 : Formula := .imp searchSwapF1040 searchSwapF1081
def searchSwapF1086 : Formula := .imp searchSwapF1078 searchSwapF1085
def searchSwapF1087 : Formula := .imp searchSwapF1083 searchSwapF1086
def searchSwapF1088 : Formula := .imp searchSwapF28 searchSwapF1085
def searchSwapF1089 : Formula := .imp searchSwapF1085 searchSwapF1088
def searchSwapF1090 : Formula := .imp searchSwapF28 searchSwapF1081
def searchSwapF1091 : Formula := .imp searchSwapF1053 searchSwapF1090
def searchSwapF1092 : Formula := .imp searchSwapF1088 searchSwapF1091
def searchSwapF1093 : Formula := .imp searchSwapF28 searchSwapF1080
def searchSwapF1094 : Formula := .imp searchSwapF989 searchSwapF1093
def searchSwapF1095 : Formula := .imp searchSwapF1090 searchSwapF1094
def searchSwapF1096 : Formula := .imp searchSwapF1053 searchSwapF1095
def searchSwapF1097 : Formula := .imp searchSwapF1095 searchSwapF1096
def searchSwapF1098 : Formula := .imp searchSwapF1053 searchSwapF1094
def searchSwapF1099 : Formula := .imp searchSwapF1091 searchSwapF1098
def searchSwapF1100 : Formula := .imp searchSwapF1096 searchSwapF1099
def searchSwapF1101 : Formula := .imp searchSwapF49 searchSwapF20
def searchSwapF1102 : Formula := .imp searchSwapF955 searchSwapF1101
def searchSwapF1103 : Formula := .imp searchSwapF24 searchSwapF1102
def searchSwapF1104 : Formula := .imp searchSwapF1102 searchSwapF1103
def searchSwapF1105 : Formula := .imp searchSwapF986 searchSwapF1103
def searchSwapF1106 : Formula := .imp searchSwapF1103 searchSwapF1105
def searchSwapF1107 : Formula := .imp searchSwapF28 searchSwapF1105
def searchSwapF1108 : Formula := .imp searchSwapF1105 searchSwapF1107
def searchSwapF1109 : Formula := .imp searchSwapF24 searchSwapF1101
def searchSwapF1110 : Formula := .imp searchSwapF963 searchSwapF1109
def searchSwapF1111 : Formula := .imp searchSwapF1103 searchSwapF1110
def searchSwapF1112 : Formula := .imp searchSwapF986 searchSwapF1111
def searchSwapF1113 : Formula := .imp searchSwapF1111 searchSwapF1112
def searchSwapF1114 : Formula := .imp searchSwapF986 searchSwapF1110
def searchSwapF1115 : Formula := .imp searchSwapF1105 searchSwapF1114
def searchSwapF1116 : Formula := .imp searchSwapF1112 searchSwapF1115
def searchSwapF1117 : Formula := .imp searchSwapF986 searchSwapF1109
def searchSwapF1118 : Formula := .imp searchSwapF1080 searchSwapF1117
def searchSwapF1119 : Formula := .imp searchSwapF1114 searchSwapF1118
def searchSwapF1120 : Formula := .imp searchSwapF1105 searchSwapF1119
def searchSwapF1121 : Formula := .imp searchSwapF1119 searchSwapF1120
def searchSwapF1122 : Formula := .imp searchSwapF1105 searchSwapF1118
def searchSwapF1123 : Formula := .imp searchSwapF1115 searchSwapF1122
def searchSwapF1124 : Formula := .imp searchSwapF1120 searchSwapF1123
def searchSwapF1125 : Formula := .imp searchSwapF28 searchSwapF1122
def searchSwapF1126 : Formula := .imp searchSwapF1122 searchSwapF1125
def searchSwapF1127 : Formula := .imp searchSwapF28 searchSwapF1118
def searchSwapF1128 : Formula := .imp searchSwapF1107 searchSwapF1127
def searchSwapF1129 : Formula := .imp searchSwapF1125 searchSwapF1128
def searchSwapF1130 : Formula := .imp searchSwapF28 searchSwapF1117
def searchSwapF1131 : Formula := .imp searchSwapF1093 searchSwapF1130
def searchSwapF1132 : Formula := .imp searchSwapF1127 searchSwapF1131
def searchSwapF1133 : Formula := .imp searchSwapF1107 searchSwapF1132
def searchSwapF1134 : Formula := .imp searchSwapF1132 searchSwapF1133
def searchSwapF1135 : Formula := .imp searchSwapF1107 searchSwapF1131
def searchSwapF1136 : Formula := .imp searchSwapF1128 searchSwapF1135
def searchSwapF1137 : Formula := .imp searchSwapF1133 searchSwapF1136
def searchSwapF1138 : Formula := .imp searchSwapF24 searchSwapF49
def searchSwapF1139 : Formula := .imp searchSwapF49 searchSwapF1138
def searchSwapF1140 : Formula := .imp searchSwapF986 searchSwapF1138
def searchSwapF1141 : Formula := .imp searchSwapF1138 searchSwapF1140
def searchSwapF1142 : Formula := .imp searchSwapF28 searchSwapF1140
def searchSwapF1143 : Formula := .imp searchSwapF1140 searchSwapF1142
def searchSwapF1144 : Formula := .imp searchSwapF1138 searchSwapF27
def searchSwapF1145 : Formula := .imp searchSwapF1109 searchSwapF1144
def searchSwapF1146 : Formula := .imp searchSwapF986 searchSwapF1145
def searchSwapF1147 : Formula := .imp searchSwapF1145 searchSwapF1146
def searchSwapF1148 : Formula := .imp searchSwapF986 searchSwapF1144
def searchSwapF1149 : Formula := .imp searchSwapF1117 searchSwapF1148
def searchSwapF1150 : Formula := .imp searchSwapF1146 searchSwapF1149
def searchSwapF1151 : Formula := .imp searchSwapF986 searchSwapF27
def searchSwapF1152 : Formula := .imp searchSwapF1140 searchSwapF1151
def searchSwapF1153 : Formula := .imp searchSwapF1148 searchSwapF1152
def searchSwapF1154 : Formula := .imp searchSwapF1117 searchSwapF1153
def searchSwapF1155 : Formula := .imp searchSwapF1153 searchSwapF1154
def searchSwapF1156 : Formula := .imp searchSwapF1117 searchSwapF1152
def searchSwapF1157 : Formula := .imp searchSwapF1149 searchSwapF1156
def searchSwapF1158 : Formula := .imp searchSwapF1154 searchSwapF1157
def searchSwapF1159 : Formula := .imp searchSwapF28 searchSwapF1156
def searchSwapF1160 : Formula := .imp searchSwapF1156 searchSwapF1159
def searchSwapF1161 : Formula := .imp searchSwapF28 searchSwapF1152
def searchSwapF1162 : Formula := .imp searchSwapF1130 searchSwapF1161
def searchSwapF1163 : Formula := .imp searchSwapF1159 searchSwapF1162
def searchSwapF1164 : Formula := .imp searchSwapF28 searchSwapF1151
def searchSwapF1165 : Formula := .imp searchSwapF1142 searchSwapF1164
def searchSwapF1166 : Formula := .imp searchSwapF1161 searchSwapF1165
def searchSwapF1167 : Formula := .imp searchSwapF1130 searchSwapF1166
def searchSwapF1168 : Formula := .imp searchSwapF1166 searchSwapF1167
def searchSwapF1169 : Formula := .imp searchSwapF1130 searchSwapF1165
def searchSwapF1170 : Formula := .imp searchSwapF1162 searchSwapF1169
def searchSwapF1171 : Formula := .imp searchSwapF1167 searchSwapF1170
def searchSwapF1172 : Formula := .imp searchSwapF986 searchSwapF28
def searchSwapF1173 : Formula := .imp searchSwapF28 searchSwapF1172
def searchSwapF1174 : Formula := .imp searchSwapF51 searchSwapF28
def searchSwapF1175 : Formula := .imp searchSwapF28 searchSwapF1174
def searchSwapF1176 : Formula := .imp searchSwapF27 searchSwapF50
def searchSwapF1177 : Formula := .imp searchSwapF1174 searchSwapF1176
def searchSwapF1178 : Formula := .imp searchSwapF28 searchSwapF1177
def searchSwapF1179 : Formula := .imp searchSwapF1177 searchSwapF1178
def searchSwapF1180 : Formula := .imp searchSwapF28 searchSwapF1176
def searchSwapF1181 : Formula := .imp searchSwapF1175 searchSwapF1180
def searchSwapF1182 : Formula := .imp searchSwapF1178 searchSwapF1181
def searchSwapF1183 : Formula := .imp searchSwapF986 searchSwapF1180
def searchSwapF1184 : Formula := .imp searchSwapF1180 searchSwapF1183
def searchSwapF1185 : Formula := .imp searchSwapF28 searchSwapF1183
def searchSwapF1186 : Formula := .imp searchSwapF1183 searchSwapF1185
def searchSwapF1187 : Formula := .imp searchSwapF986 searchSwapF1176
def searchSwapF1188 : Formula := .imp searchSwapF1172 searchSwapF1187
def searchSwapF1189 : Formula := .imp searchSwapF1183 searchSwapF1188
def searchSwapF1190 : Formula := .imp searchSwapF28 searchSwapF1189
def searchSwapF1191 : Formula := .imp searchSwapF1189 searchSwapF1190
def searchSwapF1192 : Formula := .imp searchSwapF28 searchSwapF1188
def searchSwapF1193 : Formula := .imp searchSwapF1185 searchSwapF1192
def searchSwapF1194 : Formula := .imp searchSwapF1190 searchSwapF1193
def searchSwapF1195 : Formula := .imp searchSwapF28 searchSwapF1187
def searchSwapF1196 : Formula := .imp searchSwapF1173 searchSwapF1195
def searchSwapF1197 : Formula := .imp searchSwapF1192 searchSwapF1196
def searchSwapF1198 : Formula := .imp searchSwapF1185 searchSwapF1197
def searchSwapF1199 : Formula := .imp searchSwapF1197 searchSwapF1198
def searchSwapF1200 : Formula := .imp searchSwapF1185 searchSwapF1196
def searchSwapF1201 : Formula := .imp searchSwapF1193 searchSwapF1200
def searchSwapF1202 : Formula := .imp searchSwapF1198 searchSwapF1201
def searchSwapF1203 : Formula := .imp searchSwapF986 searchSwapF50
def searchSwapF1204 : Formula := .imp searchSwapF1151 searchSwapF1203
def searchSwapF1205 : Formula := .imp searchSwapF1187 searchSwapF1204
def searchSwapF1206 : Formula := .imp searchSwapF28 searchSwapF1205
def searchSwapF1207 : Formula := .imp searchSwapF1205 searchSwapF1206
def searchSwapF1208 : Formula := .imp searchSwapF28 searchSwapF1204
def searchSwapF1209 : Formula := .imp searchSwapF1195 searchSwapF1208
def searchSwapF1210 : Formula := .imp searchSwapF1206 searchSwapF1209
def searchSwapF1211 : Formula := .imp searchSwapF28 searchSwapF1203
def searchSwapF1212 : Formula := .imp searchSwapF1164 searchSwapF1211
def searchSwapF1213 : Formula := .imp searchSwapF1208 searchSwapF1212
def searchSwapF1214 : Formula := .imp searchSwapF1195 searchSwapF1213
def searchSwapF1215 : Formula := .imp searchSwapF1213 searchSwapF1214
def searchSwapF1216 : Formula := .imp searchSwapF1195 searchSwapF1212
def searchSwapF1217 : Formula := .imp searchSwapF1209 searchSwapF1216
def searchSwapF1218 : Formula := .imp searchSwapF1214 searchSwapF1217
def searchSwapF1219 : Formula := .imp searchSwapF49 searchSwapF24
def searchSwapF1220 : Formula := .imp searchSwapF1203 searchSwapF1219
def searchSwapF1221 : Formula := .imp searchSwapF28 searchSwapF1220
def searchSwapF1222 : Formula := .imp searchSwapF1220 searchSwapF1221
def searchSwapF1223 : Formula := .imp searchSwapF28 searchSwapF1219
def searchSwapF1224 : Formula := .imp searchSwapF1211 searchSwapF1223
def searchSwapF1225 : Formula := .imp searchSwapF1221 searchSwapF1224
def searchSwapF1226 : Formula := .imp searchSwapF28 searchSwapF49
def searchSwapF1227 : Formula := .imp searchSwapF49 searchSwapF1226
def searchSwapF1228 : Formula := .imp searchSwapF28 searchSwapF24
def searchSwapF1229 : Formula := .imp searchSwapF1226 searchSwapF1228
def searchSwapF1230 : Formula := .imp searchSwapF1223 searchSwapF1229
def searchSwapF1231 : Formula := .imp searchSwapF28 searchSwapF955
def searchSwapF1232 : Formula := .imp searchSwapF1228 searchSwapF1231
def searchSwapF1233 : Formula := .imp searchSwapF976 searchSwapF1232
def searchSwapF1234 : Formula := .neg searchSwapF21
def searchSwapF1235 : Formula := .imp searchSwapF1234 searchSwapF908
def searchSwapF1236 : Formula := .imp searchSwapF908 searchSwapF1235
def searchSwapF1237 : Formula := .imp searchSwapF28 searchSwapF1235
def searchSwapF1238 : Formula := .imp searchSwapF1235 searchSwapF1237
def searchSwapF1239 : Formula := .imp searchSwapF21 searchSwapF1234
def searchSwapF1240 : Formula := .imp searchSwapF1234 searchSwapF1239
def searchSwapF1241 : Formula := .imp searchSwapF24 searchSwapF1239
def searchSwapF1242 : Formula := .imp searchSwapF1239 searchSwapF1241
def searchSwapF1243 : Formula := .imp searchSwapF1234 searchSwapF1242
def searchSwapF1244 : Formula := .imp searchSwapF1242 searchSwapF1243
def searchSwapF1245 : Formula := .imp searchSwapF1234 searchSwapF1241
def searchSwapF1246 : Formula := .imp searchSwapF1240 searchSwapF1245
def searchSwapF1247 : Formula := .imp searchSwapF1243 searchSwapF1246
def searchSwapF1248 : Formula := .imp searchSwapF28 searchSwapF1245
def searchSwapF1249 : Formula := .imp searchSwapF1245 searchSwapF1248
def searchSwapF1250 : Formula := .imp searchSwapF51 searchSwapF1234
def searchSwapF1251 : Formula := .imp searchSwapF1234 searchSwapF1250
def searchSwapF1252 : Formula := .imp searchSwapF1250 searchSwapF955
def searchSwapF1253 : Formula := .imp searchSwapF1234 searchSwapF1252
def searchSwapF1254 : Formula := .imp searchSwapF1252 searchSwapF1253
def searchSwapF1255 : Formula := .imp searchSwapF1234 searchSwapF955
def searchSwapF1256 : Formula := .imp searchSwapF1251 searchSwapF1255
def searchSwapF1257 : Formula := .imp searchSwapF1253 searchSwapF1256
def searchSwapF1258 : Formula := .imp searchSwapF21 searchSwapF1255
def searchSwapF1259 : Formula := .imp searchSwapF1255 searchSwapF1258
def searchSwapF1260 : Formula := .imp searchSwapF24 searchSwapF1258
def searchSwapF1261 : Formula := .imp searchSwapF1258 searchSwapF1260
def searchSwapF1262 : Formula := .imp searchSwapF1234 searchSwapF1260
def searchSwapF1263 : Formula := .imp searchSwapF1260 searchSwapF1262
def searchSwapF1264 : Formula := .imp searchSwapF28 searchSwapF1262
def searchSwapF1265 : Formula := .imp searchSwapF1262 searchSwapF1264
def searchSwapF1266 : Formula := .imp searchSwapF21 searchSwapF955
def searchSwapF1267 : Formula := .imp searchSwapF1239 searchSwapF1266
def searchSwapF1268 : Formula := .imp searchSwapF1258 searchSwapF1267
def searchSwapF1269 : Formula := .imp searchSwapF24 searchSwapF1268
def searchSwapF1270 : Formula := .imp searchSwapF1268 searchSwapF1269
def searchSwapF1271 : Formula := .imp searchSwapF24 searchSwapF1267
def searchSwapF1272 : Formula := .imp searchSwapF1260 searchSwapF1271
def searchSwapF1273 : Formula := .imp searchSwapF1269 searchSwapF1272
def searchSwapF1274 : Formula := .imp searchSwapF24 searchSwapF1266
def searchSwapF1275 : Formula := .imp searchSwapF1241 searchSwapF1274
def searchSwapF1276 : Formula := .imp searchSwapF1271 searchSwapF1275
def searchSwapF1277 : Formula := .imp searchSwapF1260 searchSwapF1276
def searchSwapF1278 : Formula := .imp searchSwapF1276 searchSwapF1277
def searchSwapF1279 : Formula := .imp searchSwapF1260 searchSwapF1275
def searchSwapF1280 : Formula := .imp searchSwapF1272 searchSwapF1279
def searchSwapF1281 : Formula := .imp searchSwapF1277 searchSwapF1280
def searchSwapF1282 : Formula := .imp searchSwapF1234 searchSwapF1279
def searchSwapF1283 : Formula := .imp searchSwapF1279 searchSwapF1282
def searchSwapF1284 : Formula := .imp searchSwapF1234 searchSwapF1275
def searchSwapF1285 : Formula := .imp searchSwapF1262 searchSwapF1284
def searchSwapF1286 : Formula := .imp searchSwapF1282 searchSwapF1285
def searchSwapF1287 : Formula := .imp searchSwapF1234 searchSwapF1274
def searchSwapF1288 : Formula := .imp searchSwapF1245 searchSwapF1287
def searchSwapF1289 : Formula := .imp searchSwapF1284 searchSwapF1288
def searchSwapF1290 : Formula := .imp searchSwapF1262 searchSwapF1289
def searchSwapF1291 : Formula := .imp searchSwapF1289 searchSwapF1290
def searchSwapF1292 : Formula := .imp searchSwapF1262 searchSwapF1288
def searchSwapF1293 : Formula := .imp searchSwapF1285 searchSwapF1292
def searchSwapF1294 : Formula := .imp searchSwapF1290 searchSwapF1293
def searchSwapF1295 : Formula := .imp searchSwapF28 searchSwapF1292
def searchSwapF1296 : Formula := .imp searchSwapF1292 searchSwapF1295
def searchSwapF1297 : Formula := .imp searchSwapF28 searchSwapF1288
def searchSwapF1298 : Formula := .imp searchSwapF1264 searchSwapF1297
def searchSwapF1299 : Formula := .imp searchSwapF1295 searchSwapF1298
def searchSwapF1300 : Formula := .imp searchSwapF28 searchSwapF1287
def searchSwapF1301 : Formula := .imp searchSwapF1248 searchSwapF1300
def searchSwapF1302 : Formula := .imp searchSwapF1297 searchSwapF1301
def searchSwapF1303 : Formula := .imp searchSwapF1264 searchSwapF1302
def searchSwapF1304 : Formula := .imp searchSwapF1302 searchSwapF1303
def searchSwapF1305 : Formula := .imp searchSwapF1264 searchSwapF1301
def searchSwapF1306 : Formula := .imp searchSwapF1298 searchSwapF1305
def searchSwapF1307 : Formula := .imp searchSwapF1303 searchSwapF1306
def searchSwapF1308 : Formula := .imp searchSwapF902 searchSwapF955
def searchSwapF1309 : Formula := .imp searchSwapF1266 searchSwapF1308
def searchSwapF1310 : Formula := .imp searchSwapF24 searchSwapF1309
def searchSwapF1311 : Formula := .imp searchSwapF1309 searchSwapF1310
def searchSwapF1312 : Formula := .imp searchSwapF24 searchSwapF1308
def searchSwapF1313 : Formula := .imp searchSwapF1274 searchSwapF1312
def searchSwapF1314 : Formula := .imp searchSwapF1310 searchSwapF1313
def searchSwapF1315 : Formula := .imp searchSwapF908 searchSwapF963
def searchSwapF1316 : Formula := .imp searchSwapF1312 searchSwapF1315
def searchSwapF1317 : Formula := .imp searchSwapF1274 searchSwapF1316
def searchSwapF1318 : Formula := .imp searchSwapF1316 searchSwapF1317
def searchSwapF1319 : Formula := .imp searchSwapF1274 searchSwapF1315
def searchSwapF1320 : Formula := .imp searchSwapF1313 searchSwapF1319
def searchSwapF1321 : Formula := .imp searchSwapF1317 searchSwapF1320
def searchSwapF1322 : Formula := .imp searchSwapF1234 searchSwapF1319
def searchSwapF1323 : Formula := .imp searchSwapF1319 searchSwapF1322
def searchSwapF1324 : Formula := .imp searchSwapF1234 searchSwapF1315
def searchSwapF1325 : Formula := .imp searchSwapF1287 searchSwapF1324
def searchSwapF1326 : Formula := .imp searchSwapF1322 searchSwapF1325
def searchSwapF1327 : Formula := .imp searchSwapF1234 searchSwapF963
def searchSwapF1328 : Formula := .imp searchSwapF1235 searchSwapF1327
def searchSwapF1329 : Formula := .imp searchSwapF1324 searchSwapF1328
def searchSwapF1330 : Formula := .imp searchSwapF1287 searchSwapF1329
def searchSwapF1331 : Formula := .imp searchSwapF1329 searchSwapF1330
def searchSwapF1332 : Formula := .imp searchSwapF1287 searchSwapF1328
def searchSwapF1333 : Formula := .imp searchSwapF1325 searchSwapF1332
def searchSwapF1334 : Formula := .imp searchSwapF1330 searchSwapF1333
def searchSwapF1335 : Formula := .imp searchSwapF28 searchSwapF1332
def searchSwapF1336 : Formula := .imp searchSwapF1332 searchSwapF1335
def searchSwapF1337 : Formula := .imp searchSwapF28 searchSwapF1328
def searchSwapF1338 : Formula := .imp searchSwapF1300 searchSwapF1337
def searchSwapF1339 : Formula := .imp searchSwapF1335 searchSwapF1338
def searchSwapF1340 : Formula := .imp searchSwapF28 searchSwapF1327
def searchSwapF1341 : Formula := .imp searchSwapF1237 searchSwapF1340
def searchSwapF1342 : Formula := .imp searchSwapF1337 searchSwapF1341
def searchSwapF1343 : Formula := .imp searchSwapF1300 searchSwapF1342
def searchSwapF1344 : Formula := .imp searchSwapF1342 searchSwapF1343
def searchSwapF1345 : Formula := .imp searchSwapF1300 searchSwapF1341
def searchSwapF1346 : Formula := .imp searchSwapF1338 searchSwapF1345
def searchSwapF1347 : Formula := .imp searchSwapF1343 searchSwapF1346
def searchSwapF1348 : Formula := .imp searchSwapF1234 searchSwapF1103
def searchSwapF1349 : Formula := .imp searchSwapF1103 searchSwapF1348
def searchSwapF1350 : Formula := .imp searchSwapF28 searchSwapF1348
def searchSwapF1351 : Formula := .imp searchSwapF1348 searchSwapF1350
def searchSwapF1352 : Formula := .imp searchSwapF1234 searchSwapF1111
def searchSwapF1353 : Formula := .imp searchSwapF1111 searchSwapF1352
def searchSwapF1354 : Formula := .imp searchSwapF1234 searchSwapF1110
def searchSwapF1355 : Formula := .imp searchSwapF1348 searchSwapF1354
def searchSwapF1356 : Formula := .imp searchSwapF1352 searchSwapF1355
def searchSwapF1357 : Formula := .imp searchSwapF1234 searchSwapF1109
def searchSwapF1358 : Formula := .imp searchSwapF1327 searchSwapF1357
def searchSwapF1359 : Formula := .imp searchSwapF1354 searchSwapF1358
def searchSwapF1360 : Formula := .imp searchSwapF1348 searchSwapF1359
def searchSwapF1361 : Formula := .imp searchSwapF1359 searchSwapF1360
def searchSwapF1362 : Formula := .imp searchSwapF1348 searchSwapF1358
def searchSwapF1363 : Formula := .imp searchSwapF1355 searchSwapF1362
def searchSwapF1364 : Formula := .imp searchSwapF1360 searchSwapF1363
def searchSwapF1365 : Formula := .imp searchSwapF28 searchSwapF1362
def searchSwapF1366 : Formula := .imp searchSwapF1362 searchSwapF1365
def searchSwapF1367 : Formula := .imp searchSwapF28 searchSwapF1358
def searchSwapF1368 : Formula := .imp searchSwapF1350 searchSwapF1367
def searchSwapF1369 : Formula := .imp searchSwapF1365 searchSwapF1368
def searchSwapF1370 : Formula := .imp searchSwapF28 searchSwapF1357
def searchSwapF1371 : Formula := .imp searchSwapF1340 searchSwapF1370
def searchSwapF1372 : Formula := .imp searchSwapF1367 searchSwapF1371
def searchSwapF1373 : Formula := .imp searchSwapF1350 searchSwapF1372
def searchSwapF1374 : Formula := .imp searchSwapF1372 searchSwapF1373
def searchSwapF1375 : Formula := .imp searchSwapF1350 searchSwapF1371
def searchSwapF1376 : Formula := .imp searchSwapF1368 searchSwapF1375
def searchSwapF1377 : Formula := .imp searchSwapF1373 searchSwapF1376
def searchSwapF1378 : Formula := .imp searchSwapF1234 searchSwapF1138
def searchSwapF1379 : Formula := .imp searchSwapF1138 searchSwapF1378
def searchSwapF1380 : Formula := .imp searchSwapF28 searchSwapF1378
def searchSwapF1381 : Formula := .imp searchSwapF1378 searchSwapF1380
def searchSwapF1382 : Formula := .imp searchSwapF1234 searchSwapF1145
def searchSwapF1383 : Formula := .imp searchSwapF1145 searchSwapF1382
def searchSwapF1384 : Formula := .imp searchSwapF1234 searchSwapF1144
def searchSwapF1385 : Formula := .imp searchSwapF1357 searchSwapF1384
def searchSwapF1386 : Formula := .imp searchSwapF1382 searchSwapF1385
def searchSwapF1387 : Formula := .imp searchSwapF1234 searchSwapF27
def searchSwapF1388 : Formula := .imp searchSwapF1378 searchSwapF1387
def searchSwapF1389 : Formula := .imp searchSwapF1384 searchSwapF1388
def searchSwapF1390 : Formula := .imp searchSwapF1357 searchSwapF1389
def searchSwapF1391 : Formula := .imp searchSwapF1389 searchSwapF1390
def searchSwapF1392 : Formula := .imp searchSwapF1357 searchSwapF1388
def searchSwapF1393 : Formula := .imp searchSwapF1385 searchSwapF1392
def searchSwapF1394 : Formula := .imp searchSwapF1390 searchSwapF1393
def searchSwapF1395 : Formula := .imp searchSwapF28 searchSwapF1392
def searchSwapF1396 : Formula := .imp searchSwapF1392 searchSwapF1395
def searchSwapF1397 : Formula := .imp searchSwapF28 searchSwapF1388
def searchSwapF1398 : Formula := .imp searchSwapF1370 searchSwapF1397
def searchSwapF1399 : Formula := .imp searchSwapF1395 searchSwapF1398
def searchSwapF1400 : Formula := .imp searchSwapF28 searchSwapF1387
def searchSwapF1401 : Formula := .imp searchSwapF1380 searchSwapF1400
def searchSwapF1402 : Formula := .imp searchSwapF1397 searchSwapF1401
def searchSwapF1403 : Formula := .imp searchSwapF1370 searchSwapF1402
def searchSwapF1404 : Formula := .imp searchSwapF1402 searchSwapF1403
def searchSwapF1405 : Formula := .imp searchSwapF1370 searchSwapF1401
def searchSwapF1406 : Formula := .imp searchSwapF1398 searchSwapF1405
def searchSwapF1407 : Formula := .imp searchSwapF1403 searchSwapF1406
def searchSwapF1408 : Formula := .imp searchSwapF1234 searchSwapF28
def searchSwapF1409 : Formula := .imp searchSwapF28 searchSwapF1408
def searchSwapF1410 : Formula := .imp searchSwapF1234 searchSwapF1180
def searchSwapF1411 : Formula := .imp searchSwapF1180 searchSwapF1410
def searchSwapF1412 : Formula := .imp searchSwapF28 searchSwapF1410
def searchSwapF1413 : Formula := .imp searchSwapF1410 searchSwapF1412
def searchSwapF1414 : Formula := .imp searchSwapF1234 searchSwapF1176
def searchSwapF1415 : Formula := .imp searchSwapF1408 searchSwapF1414
def searchSwapF1416 : Formula := .imp searchSwapF1410 searchSwapF1415
def searchSwapF1417 : Formula := .imp searchSwapF28 searchSwapF1416
def searchSwapF1418 : Formula := .imp searchSwapF1416 searchSwapF1417
def searchSwapF1419 : Formula := .imp searchSwapF28 searchSwapF1415
def searchSwapF1420 : Formula := .imp searchSwapF1412 searchSwapF1419
def searchSwapF1421 : Formula := .imp searchSwapF1417 searchSwapF1420
def searchSwapF1422 : Formula := .imp searchSwapF28 searchSwapF1414
def searchSwapF1423 : Formula := .imp searchSwapF1409 searchSwapF1422
def searchSwapF1424 : Formula := .imp searchSwapF1419 searchSwapF1423
def searchSwapF1425 : Formula := .imp searchSwapF1412 searchSwapF1424
def searchSwapF1426 : Formula := .imp searchSwapF1424 searchSwapF1425
def searchSwapF1427 : Formula := .imp searchSwapF1412 searchSwapF1423
def searchSwapF1428 : Formula := .imp searchSwapF1420 searchSwapF1427
def searchSwapF1429 : Formula := .imp searchSwapF1425 searchSwapF1428
def searchSwapF1430 : Formula := .imp searchSwapF1234 searchSwapF50
def searchSwapF1431 : Formula := .imp searchSwapF1387 searchSwapF1430
def searchSwapF1432 : Formula := .imp searchSwapF1414 searchSwapF1431
def searchSwapF1433 : Formula := .imp searchSwapF28 searchSwapF1432
def searchSwapF1434 : Formula := .imp searchSwapF1432 searchSwapF1433
def searchSwapF1435 : Formula := .imp searchSwapF28 searchSwapF1431
def searchSwapF1436 : Formula := .imp searchSwapF1422 searchSwapF1435
def searchSwapF1437 : Formula := .imp searchSwapF1433 searchSwapF1436
def searchSwapF1438 : Formula := .imp searchSwapF28 searchSwapF1430
def searchSwapF1439 : Formula := .imp searchSwapF1400 searchSwapF1438
def searchSwapF1440 : Formula := .imp searchSwapF1435 searchSwapF1439
def searchSwapF1441 : Formula := .imp searchSwapF1422 searchSwapF1440
def searchSwapF1442 : Formula := .imp searchSwapF1440 searchSwapF1441
def searchSwapF1443 : Formula := .imp searchSwapF1422 searchSwapF1439
def searchSwapF1444 : Formula := .imp searchSwapF1436 searchSwapF1443
def searchSwapF1445 : Formula := .imp searchSwapF1441 searchSwapF1444
def searchSwapF1446 : Formula := .imp searchSwapF49 searchSwapF21
def searchSwapF1447 : Formula := .imp searchSwapF1430 searchSwapF1446
def searchSwapF1448 : Formula := .imp searchSwapF28 searchSwapF1447
def searchSwapF1449 : Formula := .imp searchSwapF1447 searchSwapF1448
def searchSwapF1450 : Formula := .imp searchSwapF28 searchSwapF1446
def searchSwapF1451 : Formula := .imp searchSwapF1438 searchSwapF1450
def searchSwapF1452 : Formula := .imp searchSwapF1448 searchSwapF1451
def searchSwapF1453 : Formula := .imp searchSwapF28 searchSwapF21
def searchSwapF1454 : Formula := .imp searchSwapF1226 searchSwapF1453
def searchSwapF1455 : Formula := .imp searchSwapF1450 searchSwapF1454
def searchSwapF1456 : Formula := .imp searchSwapF28 searchSwapF50
def searchSwapF1457 : Formula := .imp searchSwapF1453 searchSwapF1456
def searchSwapF1458 : Formula := .imp searchSwapF1231 searchSwapF1457
def searchSwapF1459 : Formula := .imp searchSwapF49 searchSwapF27
def searchSwapF1460 : Formula := .imp searchSwapF1456 searchSwapF1459

set_option maxRecDepth 100000 in
def searchSwapC0 : List (Formula × Just) := [
  (searchSwapF6, .prop 1 searchSwapF0 searchSwapF1 searchSwapF0),
  (searchSwapF3, .prop 0 searchSwapF0 searchSwapF1 searchSwapF0),
  (searchSwapF4, .prop 0 searchSwapF0 searchSwapF0 searchSwapF0),
  (searchSwapF5, .mp 1 0),
  (searchSwapF1, .mp 2 3),
  (searchSwapF10, .prop 0 searchSwapF1 searchSwapF8 searchSwapF1),
  (searchSwapF9, .mp 4 5),
  (searchSwapF13, .prop 0 searchSwapF9 searchSwapF11 searchSwapF9),
  (searchSwapF12, .mp 6 7),
  (searchSwapF18, .prop 0 searchSwapF12 searchSwapF16 searchSwapF12),
  (searchSwapF17, .mp 8 9),
  (searchSwapF23, .prop 0 searchSwapF17 searchSwapF21 searchSwapF17),
  (searchSwapF22, .mp 10 11),
  (searchSwapF26, .prop 0 searchSwapF22 searchSwapF24 searchSwapF22),
  (searchSwapF25, .mp 12 13),
  (searchSwapF30, .prop 0 searchSwapF25 searchSwapF28 searchSwapF25),
  (searchSwapF29, .mp 14 15),
  (searchSwapF32, .prop 0 searchSwapF11 searchSwapF0 searchSwapF11),
  (searchSwapF34, .prop 0 searchSwapF31 searchSwapF8 searchSwapF31),
  (searchSwapF36, .prop 0 searchSwapF34 searchSwapF11 searchSwapF34),
  (searchSwapF35, .mp 18 19),
  (searchSwapF39, .prop 1 searchSwapF11 searchSwapF31 searchSwapF33),
  (searchSwapF38, .mp 20 21),
  (searchSwapF37, .mp 17 22),
  (searchSwapF41, .prop 0 searchSwapF37 searchSwapF16 searchSwapF37),
  (searchSwapF40, .mp 23 24),
  (searchSwapF43, .prop 0 searchSwapF40 searchSwapF21 searchSwapF40),
  (searchSwapF42, .mp 25 26),
  (searchSwapF45, .prop 0 searchSwapF42 searchSwapF24 searchSwapF42),
  (searchSwapF44, .mp 27 28),
  (searchSwapF47, .prop 0 searchSwapF44 searchSwapF28 searchSwapF44),
  (searchSwapF46, .mp 29 30),
  (searchSwapF53, .prop 0 searchSwapF11 searchSwapF51 searchSwapF11),
  (searchSwapF55, .prop 2 searchSwapF0 searchSwapF50 searchSwapF0),
  (searchSwapF57, .prop 0 searchSwapF55 searchSwapF11 searchSwapF55),
  (searchSwapF56, .mp 33 34),
  (searchSwapF60, .prop 1 searchSwapF11 searchSwapF52 searchSwapF54),
  (searchSwapF59, .mp 35 36),
  (searchSwapF58, .mp 32 37),
  (searchSwapF62, .prop 0 searchSwapF58 searchSwapF0 searchSwapF58),
  (searchSwapF61, .mp 38 39),
  (searchSwapF64, .prop 0 searchSwapF61 searchSwapF8 searchSwapF61),
  (searchSwapF63, .mp 40 41),
  (searchSwapF66, .prop 0 searchSwapF63 searchSwapF11 searchSwapF63),
  (searchSwapF65, .mp 42 43),
  (searchSwapF68, .prop 0 searchSwapF65 searchSwapF16 searchSwapF65),
  (searchSwapF67, .mp 44 45),
  (searchSwapF70, .prop 0 searchSwapF67 searchSwapF21 searchSwapF67),
  (searchSwapF69, .mp 46 47),
  (searchSwapF72, .prop 0 searchSwapF69 searchSwapF24 searchSwapF69),
  (searchSwapF71, .mp 48 49),
  (searchSwapF74, .prop 0 searchSwapF71 searchSwapF28 searchSwapF71),
  (searchSwapF73, .mp 50 51),
  (searchSwapF77, .prop 1 searchSwapF0 searchSwapF11 searchSwapF54),
  (searchSwapF79, .prop 0 searchSwapF77 searchSwapF8 searchSwapF77),
  (searchSwapF78, .mp 53 54),
  (searchSwapF82, .prop 1 searchSwapF8 searchSwapF61 searchSwapF76),
  (searchSwapF81, .mp 55 56),
  (searchSwapF85, .prop 1 searchSwapF8 searchSwapF31 searchSwapF75),
  (searchSwapF87, .prop 0 searchSwapF85 searchSwapF63 searchSwapF85),
  (searchSwapF86, .mp 58 59),
  (searchSwapF90, .prop 1 searchSwapF63 searchSwapF80 searchSwapF84),
  (searchSwapF89, .mp 60 61),
  (searchSwapF88, .mp 57 62),
  (searchSwapF92, .prop 0 searchSwapF88 searchSwapF11 searchSwapF88),
  (searchSwapF91, .mp 63 64),
  (searchSwapF95, .prop 1 searchSwapF11 searchSwapF63 searchSwapF84),
  (searchSwapF94, .mp 65 66),
  (searchSwapF98, .prop 1 searchSwapF11 searchSwapF33 searchSwapF83),
  (searchSwapF100, .prop 0 searchSwapF98 searchSwapF65 searchSwapF98),
  (searchSwapF99, .mp 68 69),
  (searchSwapF103, .prop 1 searchSwapF65 searchSwapF93 searchSwapF97),
  (searchSwapF102, .mp 70 71),
  (searchSwapF101, .mp 67 72),
  (searchSwapF105, .prop 0 searchSwapF101 searchSwapF16 searchSwapF101),
  (searchSwapF104, .mp 73 74),
  (searchSwapF108, .prop 1 searchSwapF16 searchSwapF65 searchSwapF97),
  (searchSwapF107, .mp 75 76),
  (searchSwapF111, .prop 1 searchSwapF16 searchSwapF37 searchSwapF96),
  (searchSwapF113, .prop 0 searchSwapF111 searchSwapF67 searchSwapF111),
  (searchSwapF112, .mp 78 79),
  (searchSwapF116, .prop 1 searchSwapF67 searchSwapF106 searchSwapF110),
  (searchSwapF115, .mp 80 81),
  (searchSwapF114, .mp 77 82),
  (searchSwapF118, .prop 0 searchSwapF114 searchSwapF21 searchSwapF114),
  (searchSwapF117, .mp 83 84),
  (searchSwapF121, .prop 1 searchSwapF21 searchSwapF67 searchSwapF110),
  (searchSwapF120, .mp 85 86),
  (searchSwapF124, .prop 1 searchSwapF21 searchSwapF40 searchSwapF109),
  (searchSwapF126, .prop 0 searchSwapF124 searchSwapF69 searchSwapF124),
  (searchSwapF125, .mp 88 89),
  (searchSwapF129, .prop 1 searchSwapF69 searchSwapF119 searchSwapF123),
  (searchSwapF128, .mp 90 91),
  (searchSwapF127, .mp 87 92),
  (searchSwapF131, .prop 0 searchSwapF127 searchSwapF24 searchSwapF127),
  (searchSwapF130, .mp 93 94),
  (searchSwapF134, .prop 1 searchSwapF24 searchSwapF69 searchSwapF123),
  (searchSwapF133, .mp 95 96),
  (searchSwapF137, .prop 1 searchSwapF24 searchSwapF42 searchSwapF122),
  (searchSwapF139, .prop 0 searchSwapF137 searchSwapF71 searchSwapF137)]

set_option maxRecDepth 100000 in
def searchSwapC1 : List (Formula × Just) := [
  (searchSwapF138, .mp 98 99),
  (searchSwapF142, .prop 1 searchSwapF71 searchSwapF132 searchSwapF136),
  (searchSwapF141, .mp 100 101),
  (searchSwapF140, .mp 97 102),
  (searchSwapF144, .prop 0 searchSwapF140 searchSwapF28 searchSwapF140),
  (searchSwapF143, .mp 103 104),
  (searchSwapF147, .prop 1 searchSwapF28 searchSwapF71 searchSwapF136),
  (searchSwapF146, .mp 105 106),
  (searchSwapF150, .prop 1 searchSwapF28 searchSwapF44 searchSwapF135),
  (searchSwapF152, .prop 0 searchSwapF150 searchSwapF73 searchSwapF150),
  (searchSwapF151, .mp 108 109),
  (searchSwapF155, .prop 1 searchSwapF73 searchSwapF145 searchSwapF149),
  (searchSwapF154, .mp 110 111),
  (searchSwapF153, .mp 107 112),
  (searchSwapF149, .mp 52 113),
  (searchSwapF148, .mp 31 114),
  (searchSwapF157, .prop 1 searchSwapF0 searchSwapF0 searchSwapF50),
  (searchSwapF159, .prop 0 searchSwapF157 searchSwapF8 searchSwapF157),
  (searchSwapF158, .mp 116 117),
  (searchSwapF162, .prop 1 searchSwapF8 searchSwapF75 searchSwapF156),
  (searchSwapF161, .mp 118 119),
  (searchSwapF165, .prop 1 searchSwapF8 searchSwapF1 searchSwapF54),
  (searchSwapF167, .prop 0 searchSwapF165 searchSwapF83 searchSwapF165),
  (searchSwapF166, .mp 121 122),
  (searchSwapF170, .prop 1 searchSwapF83 searchSwapF160 searchSwapF164),
  (searchSwapF169, .mp 123 124),
  (searchSwapF168, .mp 120 125),
  (searchSwapF172, .prop 0 searchSwapF168 searchSwapF11 searchSwapF168),
  (searchSwapF171, .mp 126 127),
  (searchSwapF175, .prop 1 searchSwapF11 searchSwapF83 searchSwapF164),
  (searchSwapF174, .mp 128 129),
  (searchSwapF178, .prop 1 searchSwapF11 searchSwapF9 searchSwapF163),
  (searchSwapF180, .prop 0 searchSwapF178 searchSwapF96 searchSwapF178),
  (searchSwapF179, .mp 131 132),
  (searchSwapF183, .prop 1 searchSwapF96 searchSwapF173 searchSwapF177),
  (searchSwapF182, .mp 133 134),
  (searchSwapF181, .mp 130 135),
  (searchSwapF185, .prop 0 searchSwapF181 searchSwapF16 searchSwapF181),
  (searchSwapF184, .mp 136 137),
  (searchSwapF188, .prop 1 searchSwapF16 searchSwapF96 searchSwapF177),
  (searchSwapF187, .mp 138 139),
  (searchSwapF191, .prop 1 searchSwapF16 searchSwapF12 searchSwapF176),
  (searchSwapF193, .prop 0 searchSwapF191 searchSwapF109 searchSwapF191),
  (searchSwapF192, .mp 141 142),
  (searchSwapF196, .prop 1 searchSwapF109 searchSwapF186 searchSwapF190),
  (searchSwapF195, .mp 143 144),
  (searchSwapF194, .mp 140 145),
  (searchSwapF198, .prop 0 searchSwapF194 searchSwapF21 searchSwapF194),
  (searchSwapF197, .mp 146 147),
  (searchSwapF201, .prop 1 searchSwapF21 searchSwapF109 searchSwapF190),
  (searchSwapF200, .mp 148 149),
  (searchSwapF204, .prop 1 searchSwapF21 searchSwapF17 searchSwapF189),
  (searchSwapF206, .prop 0 searchSwapF204 searchSwapF122 searchSwapF204),
  (searchSwapF205, .mp 151 152),
  (searchSwapF209, .prop 1 searchSwapF122 searchSwapF199 searchSwapF203),
  (searchSwapF208, .mp 153 154),
  (searchSwapF207, .mp 150 155),
  (searchSwapF211, .prop 0 searchSwapF207 searchSwapF24 searchSwapF207),
  (searchSwapF210, .mp 156 157),
  (searchSwapF214, .prop 1 searchSwapF24 searchSwapF122 searchSwapF203),
  (searchSwapF213, .mp 158 159),
  (searchSwapF217, .prop 1 searchSwapF24 searchSwapF22 searchSwapF202),
  (searchSwapF219, .prop 0 searchSwapF217 searchSwapF135 searchSwapF217),
  (searchSwapF218, .mp 161 162),
  (searchSwapF222, .prop 1 searchSwapF135 searchSwapF212 searchSwapF216),
  (searchSwapF221, .mp 163 164),
  (searchSwapF220, .mp 160 165),
  (searchSwapF224, .prop 0 searchSwapF220 searchSwapF28 searchSwapF220),
  (searchSwapF223, .mp 166 167),
  (searchSwapF227, .prop 1 searchSwapF28 searchSwapF135 searchSwapF216),
  (searchSwapF226, .mp 168 169),
  (searchSwapF230, .prop 1 searchSwapF28 searchSwapF25 searchSwapF215),
  (searchSwapF232, .prop 0 searchSwapF230 searchSwapF148 searchSwapF230),
  (searchSwapF231, .mp 171 172),
  (searchSwapF235, .prop 1 searchSwapF148 searchSwapF225 searchSwapF229),
  (searchSwapF234, .mp 173 174),
  (searchSwapF233, .mp 170 175),
  (searchSwapF229, .mp 115 176),
  (searchSwapF228, .mp 16 177),
  (searchSwapF236, .allE searchSwapF7 1),
  (searchSwapF238, .prop 0 searchSwapF236 searchSwapF8 searchSwapF236),
  (searchSwapF237, .mp 179 180),
  (searchSwapF240, .prop 0 searchSwapF237 searchSwapF11 searchSwapF237),
  (searchSwapF239, .mp 181 182),
  (searchSwapF242, .prop 0 searchSwapF239 searchSwapF16 searchSwapF239),
  (searchSwapF241, .mp 183 184),
  (searchSwapF244, .prop 0 searchSwapF241 searchSwapF21 searchSwapF241),
  (searchSwapF243, .mp 185 186),
  (searchSwapF246, .prop 0 searchSwapF243 searchSwapF24 searchSwapF243),
  (searchSwapF245, .mp 187 188),
  (searchSwapF248, .prop 0 searchSwapF245 searchSwapF28 searchSwapF245),
  (searchSwapF247, .mp 189 190),
  (searchSwapF254, .prop 1 searchSwapF8 searchSwapF249 searchSwapF8),
  (searchSwapF251, .prop 0 searchSwapF8 searchSwapF249 searchSwapF8),
  (searchSwapF252, .prop 0 searchSwapF8 searchSwapF8 searchSwapF8),
  (searchSwapF253, .mp 193 192),
  (searchSwapF249, .mp 194 195),
  (searchSwapF256, .prop 0 searchSwapF249 searchSwapF11 searchSwapF249),
  (searchSwapF255, .mp 196 197),
  (searchSwapF258, .prop 0 searchSwapF255 searchSwapF16 searchSwapF255)]

set_option maxRecDepth 100000 in
def searchSwapC2 : List (Formula × Just) := [
  (searchSwapF257, .mp 198 199),
  (searchSwapF260, .prop 0 searchSwapF257 searchSwapF21 searchSwapF257),
  (searchSwapF259, .mp 200 201),
  (searchSwapF262, .prop 0 searchSwapF259 searchSwapF24 searchSwapF259),
  (searchSwapF261, .mp 202 203),
  (searchSwapF264, .prop 0 searchSwapF261 searchSwapF28 searchSwapF261),
  (searchSwapF263, .mp 204 205),
  (searchSwapF266, .prop 1 searchSwapF8 searchSwapF8 searchSwapF0),
  (searchSwapF268, .prop 0 searchSwapF266 searchSwapF11 searchSwapF266),
  (searchSwapF267, .mp 207 208),
  (searchSwapF271, .prop 1 searchSwapF11 searchSwapF237 searchSwapF265),
  (searchSwapF270, .mp 209 210),
  (searchSwapF274, .prop 1 searchSwapF11 searchSwapF249 searchSwapF236),
  (searchSwapF276, .prop 0 searchSwapF274 searchSwapF239 searchSwapF274),
  (searchSwapF275, .mp 212 213),
  (searchSwapF279, .prop 1 searchSwapF239 searchSwapF269 searchSwapF273),
  (searchSwapF278, .mp 214 215),
  (searchSwapF277, .mp 211 216),
  (searchSwapF281, .prop 0 searchSwapF277 searchSwapF16 searchSwapF277),
  (searchSwapF280, .mp 217 218),
  (searchSwapF284, .prop 1 searchSwapF16 searchSwapF239 searchSwapF273),
  (searchSwapF283, .mp 219 220),
  (searchSwapF287, .prop 1 searchSwapF16 searchSwapF255 searchSwapF272),
  (searchSwapF289, .prop 0 searchSwapF287 searchSwapF241 searchSwapF287),
  (searchSwapF288, .mp 222 223),
  (searchSwapF292, .prop 1 searchSwapF241 searchSwapF282 searchSwapF286),
  (searchSwapF291, .mp 224 225),
  (searchSwapF290, .mp 221 226),
  (searchSwapF294, .prop 0 searchSwapF290 searchSwapF21 searchSwapF290),
  (searchSwapF293, .mp 227 228),
  (searchSwapF297, .prop 1 searchSwapF21 searchSwapF241 searchSwapF286),
  (searchSwapF296, .mp 229 230),
  (searchSwapF300, .prop 1 searchSwapF21 searchSwapF257 searchSwapF285),
  (searchSwapF302, .prop 0 searchSwapF300 searchSwapF243 searchSwapF300),
  (searchSwapF301, .mp 232 233),
  (searchSwapF305, .prop 1 searchSwapF243 searchSwapF295 searchSwapF299),
  (searchSwapF304, .mp 234 235),
  (searchSwapF303, .mp 231 236),
  (searchSwapF307, .prop 0 searchSwapF303 searchSwapF24 searchSwapF303),
  (searchSwapF306, .mp 237 238),
  (searchSwapF310, .prop 1 searchSwapF24 searchSwapF243 searchSwapF299),
  (searchSwapF309, .mp 239 240),
  (searchSwapF313, .prop 1 searchSwapF24 searchSwapF259 searchSwapF298),
  (searchSwapF315, .prop 0 searchSwapF313 searchSwapF245 searchSwapF313),
  (searchSwapF314, .mp 242 243),
  (searchSwapF318, .prop 1 searchSwapF245 searchSwapF308 searchSwapF312),
  (searchSwapF317, .mp 244 245),
  (searchSwapF316, .mp 241 246),
  (searchSwapF320, .prop 0 searchSwapF316 searchSwapF28 searchSwapF316),
  (searchSwapF319, .mp 247 248),
  (searchSwapF323, .prop 1 searchSwapF28 searchSwapF245 searchSwapF312),
  (searchSwapF322, .mp 249 250),
  (searchSwapF326, .prop 1 searchSwapF28 searchSwapF261 searchSwapF311),
  (searchSwapF328, .prop 0 searchSwapF326 searchSwapF247 searchSwapF326),
  (searchSwapF327, .mp 252 253),
  (searchSwapF331, .prop 1 searchSwapF247 searchSwapF321 searchSwapF325),
  (searchSwapF330, .mp 254 255),
  (searchSwapF329, .mp 251 256),
  (searchSwapF325, .mp 191 257),
  (searchSwapF324, .mp 206 258),
  (searchSwapF334, .prop 1 searchSwapF8 searchSwapF0 searchSwapF50),
  (searchSwapF336, .prop 0 searchSwapF334 searchSwapF11 searchSwapF334),
  (searchSwapF335, .mp 260 261),
  (searchSwapF339, .prop 1 searchSwapF11 searchSwapF163 searchSwapF333),
  (searchSwapF338, .mp 262 263),
  (searchSwapF342, .prop 1 searchSwapF11 searchSwapF236 searchSwapF332),
  (searchSwapF344, .prop 0 searchSwapF342 searchSwapF176 searchSwapF342),
  (searchSwapF343, .mp 265 266),
  (searchSwapF347, .prop 1 searchSwapF176 searchSwapF337 searchSwapF341),
  (searchSwapF346, .mp 267 268),
  (searchSwapF345, .mp 264 269),
  (searchSwapF349, .prop 0 searchSwapF345 searchSwapF16 searchSwapF345),
  (searchSwapF348, .mp 270 271),
  (searchSwapF352, .prop 1 searchSwapF16 searchSwapF176 searchSwapF341),
  (searchSwapF351, .mp 272 273),
  (searchSwapF355, .prop 1 searchSwapF16 searchSwapF272 searchSwapF340),
  (searchSwapF357, .prop 0 searchSwapF355 searchSwapF189 searchSwapF355),
  (searchSwapF356, .mp 275 276),
  (searchSwapF360, .prop 1 searchSwapF189 searchSwapF350 searchSwapF354),
  (searchSwapF359, .mp 277 278),
  (searchSwapF358, .mp 274 279),
  (searchSwapF362, .prop 0 searchSwapF358 searchSwapF21 searchSwapF358),
  (searchSwapF361, .mp 280 281),
  (searchSwapF365, .prop 1 searchSwapF21 searchSwapF189 searchSwapF354),
  (searchSwapF364, .mp 282 283),
  (searchSwapF368, .prop 1 searchSwapF21 searchSwapF285 searchSwapF353),
  (searchSwapF370, .prop 0 searchSwapF368 searchSwapF202 searchSwapF368),
  (searchSwapF369, .mp 285 286),
  (searchSwapF373, .prop 1 searchSwapF202 searchSwapF363 searchSwapF367),
  (searchSwapF372, .mp 287 288),
  (searchSwapF371, .mp 284 289),
  (searchSwapF375, .prop 0 searchSwapF371 searchSwapF24 searchSwapF371),
  (searchSwapF374, .mp 290 291),
  (searchSwapF378, .prop 1 searchSwapF24 searchSwapF202 searchSwapF367),
  (searchSwapF377, .mp 292 293),
  (searchSwapF381, .prop 1 searchSwapF24 searchSwapF298 searchSwapF366),
  (searchSwapF383, .prop 0 searchSwapF381 searchSwapF215 searchSwapF381),
  (searchSwapF382, .mp 295 296),
  (searchSwapF386, .prop 1 searchSwapF215 searchSwapF376 searchSwapF380),
  (searchSwapF385, .mp 297 298)]

set_option maxRecDepth 100000 in
def searchSwapC3 : List (Formula × Just) := [
  (searchSwapF384, .mp 294 299),
  (searchSwapF388, .prop 0 searchSwapF384 searchSwapF28 searchSwapF384),
  (searchSwapF387, .mp 300 301),
  (searchSwapF391, .prop 1 searchSwapF28 searchSwapF215 searchSwapF380),
  (searchSwapF390, .mp 302 303),
  (searchSwapF394, .prop 1 searchSwapF28 searchSwapF311 searchSwapF379),
  (searchSwapF396, .prop 0 searchSwapF394 searchSwapF228 searchSwapF394),
  (searchSwapF395, .mp 305 306),
  (searchSwapF399, .prop 1 searchSwapF228 searchSwapF389 searchSwapF393),
  (searchSwapF398, .mp 307 308),
  (searchSwapF397, .mp 304 309),
  (searchSwapF393, .mp 178 310),
  (searchSwapF392, .mp 259 311),
  (searchSwapF400, .allE searchSwapF8 0),
  (searchSwapF402, .prop 0 searchSwapF400 searchSwapF11 searchSwapF400),
  (searchSwapF401, .mp 313 314),
  (searchSwapF404, .prop 0 searchSwapF401 searchSwapF16 searchSwapF401),
  (searchSwapF403, .mp 315 316),
  (searchSwapF406, .prop 0 searchSwapF403 searchSwapF21 searchSwapF403),
  (searchSwapF405, .mp 317 318),
  (searchSwapF408, .prop 0 searchSwapF405 searchSwapF24 searchSwapF405),
  (searchSwapF407, .mp 319 320),
  (searchSwapF410, .prop 0 searchSwapF407 searchSwapF28 searchSwapF407),
  (searchSwapF409, .mp 321 322),
  (searchSwapF412, .prop 0 searchSwapF24 searchSwapF11 searchSwapF24),
  (searchSwapF414, .prop 0 searchSwapF411 searchSwapF16 searchSwapF411),
  (searchSwapF416, .prop 0 searchSwapF414 searchSwapF24 searchSwapF414),
  (searchSwapF415, .mp 325 326),
  (searchSwapF419, .prop 1 searchSwapF24 searchSwapF411 searchSwapF413),
  (searchSwapF418, .mp 327 328),
  (searchSwapF417, .mp 324 329),
  (searchSwapF421, .prop 0 searchSwapF413 searchSwapF21 searchSwapF413),
  (searchSwapF423, .prop 0 searchSwapF421 searchSwapF24 searchSwapF421),
  (searchSwapF422, .mp 331 332),
  (searchSwapF426, .prop 1 searchSwapF24 searchSwapF413 searchSwapF420),
  (searchSwapF425, .mp 333 334),
  (searchSwapF424, .mp 330 335),
  (searchSwapF428, .prop 0 searchSwapF424 searchSwapF28 searchSwapF424),
  (searchSwapF427, .mp 336 337),
  (searchSwapF431, .prop 1 searchSwapF11 searchSwapF24 searchSwapF8),
  (searchSwapF433, .prop 0 searchSwapF431 searchSwapF16 searchSwapF431),
  (searchSwapF432, .mp 339 340),
  (searchSwapF436, .prop 1 searchSwapF16 searchSwapF401 searchSwapF430),
  (searchSwapF435, .mp 341 342),
  (searchSwapF439, .prop 1 searchSwapF16 searchSwapF411 searchSwapF429),
  (searchSwapF441, .prop 0 searchSwapF439 searchSwapF403 searchSwapF439),
  (searchSwapF440, .mp 344 345),
  (searchSwapF444, .prop 1 searchSwapF403 searchSwapF434 searchSwapF438),
  (searchSwapF443, .mp 346 347),
  (searchSwapF442, .mp 343 348),
  (searchSwapF446, .prop 0 searchSwapF442 searchSwapF21 searchSwapF442),
  (searchSwapF445, .mp 349 350),
  (searchSwapF449, .prop 1 searchSwapF21 searchSwapF403 searchSwapF438),
  (searchSwapF448, .mp 351 352),
  (searchSwapF452, .prop 1 searchSwapF21 searchSwapF413 searchSwapF437),
  (searchSwapF454, .prop 0 searchSwapF452 searchSwapF405 searchSwapF452),
  (searchSwapF453, .mp 354 355),
  (searchSwapF457, .prop 1 searchSwapF405 searchSwapF447 searchSwapF451),
  (searchSwapF456, .mp 356 357),
  (searchSwapF455, .mp 353 358),
  (searchSwapF459, .prop 0 searchSwapF455 searchSwapF24 searchSwapF455),
  (searchSwapF458, .mp 359 360),
  (searchSwapF462, .prop 1 searchSwapF24 searchSwapF405 searchSwapF451),
  (searchSwapF461, .mp 361 362),
  (searchSwapF465, .prop 1 searchSwapF24 searchSwapF420 searchSwapF450),
  (searchSwapF467, .prop 0 searchSwapF465 searchSwapF407 searchSwapF465),
  (searchSwapF466, .mp 364 365),
  (searchSwapF470, .prop 1 searchSwapF407 searchSwapF460 searchSwapF464),
  (searchSwapF469, .mp 366 367),
  (searchSwapF468, .mp 363 368),
  (searchSwapF472, .prop 0 searchSwapF468 searchSwapF28 searchSwapF468),
  (searchSwapF471, .mp 369 370),
  (searchSwapF475, .prop 1 searchSwapF28 searchSwapF407 searchSwapF464),
  (searchSwapF474, .mp 371 372),
  (searchSwapF478, .prop 1 searchSwapF28 searchSwapF424 searchSwapF463),
  (searchSwapF480, .prop 0 searchSwapF478 searchSwapF409 searchSwapF478),
  (searchSwapF479, .mp 374 375),
  (searchSwapF483, .prop 1 searchSwapF409 searchSwapF473 searchSwapF477),
  (searchSwapF482, .mp 376 377),
  (searchSwapF481, .mp 373 378),
  (searchSwapF477, .mp 323 379),
  (searchSwapF476, .mp 338 380),
  (searchSwapF486, .prop 1 searchSwapF11 searchSwapF8 searchSwapF50),
  (searchSwapF488, .prop 0 searchSwapF486 searchSwapF16 searchSwapF486),
  (searchSwapF487, .mp 382 383),
  (searchSwapF491, .prop 1 searchSwapF16 searchSwapF340 searchSwapF485),
  (searchSwapF490, .mp 384 385),
  (searchSwapF494, .prop 1 searchSwapF16 searchSwapF429 searchSwapF484),
  (searchSwapF496, .prop 0 searchSwapF494 searchSwapF353 searchSwapF494),
  (searchSwapF495, .mp 387 388),
  (searchSwapF499, .prop 1 searchSwapF353 searchSwapF489 searchSwapF493),
  (searchSwapF498, .mp 389 390),
  (searchSwapF497, .mp 386 391),
  (searchSwapF501, .prop 0 searchSwapF497 searchSwapF21 searchSwapF497),
  (searchSwapF500, .mp 392 393),
  (searchSwapF504, .prop 1 searchSwapF21 searchSwapF353 searchSwapF493),
  (searchSwapF503, .mp 394 395),
  (searchSwapF507, .prop 1 searchSwapF21 searchSwapF437 searchSwapF492),
  (searchSwapF509, .prop 0 searchSwapF507 searchSwapF366 searchSwapF507),
  (searchSwapF508, .mp 397 398)]

set_option maxRecDepth 100000 in
def searchSwapC4 : List (Formula × Just) := [
  (searchSwapF512, .prop 1 searchSwapF366 searchSwapF502 searchSwapF506),
  (searchSwapF511, .mp 399 400),
  (searchSwapF510, .mp 396 401),
  (searchSwapF514, .prop 0 searchSwapF510 searchSwapF24 searchSwapF510),
  (searchSwapF513, .mp 402 403),
  (searchSwapF517, .prop 1 searchSwapF24 searchSwapF366 searchSwapF506),
  (searchSwapF516, .mp 404 405),
  (searchSwapF520, .prop 1 searchSwapF24 searchSwapF450 searchSwapF505),
  (searchSwapF522, .prop 0 searchSwapF520 searchSwapF379 searchSwapF520),
  (searchSwapF521, .mp 407 408),
  (searchSwapF525, .prop 1 searchSwapF379 searchSwapF515 searchSwapF519),
  (searchSwapF524, .mp 409 410),
  (searchSwapF523, .mp 406 411),
  (searchSwapF527, .prop 0 searchSwapF523 searchSwapF28 searchSwapF523),
  (searchSwapF526, .mp 412 413),
  (searchSwapF530, .prop 1 searchSwapF28 searchSwapF379 searchSwapF519),
  (searchSwapF529, .mp 414 415),
  (searchSwapF533, .prop 1 searchSwapF28 searchSwapF463 searchSwapF518),
  (searchSwapF535, .prop 0 searchSwapF533 searchSwapF392 searchSwapF533),
  (searchSwapF534, .mp 417 418),
  (searchSwapF538, .prop 1 searchSwapF392 searchSwapF528 searchSwapF532),
  (searchSwapF537, .mp 419 420),
  (searchSwapF536, .mp 416 421),
  (searchSwapF532, .mp 312 422),
  (searchSwapF531, .mp 381 423),
  (searchSwapF540, .prop 2 searchSwapF49 searchSwapF0 searchSwapF49),
  (searchSwapF542, .prop 0 searchSwapF540 searchSwapF16 searchSwapF540),
  (searchSwapF541, .mp 425 426),
  (searchSwapF544, .prop 0 searchSwapF541 searchSwapF21 searchSwapF541),
  (searchSwapF543, .mp 427 428),
  (searchSwapF546, .prop 0 searchSwapF543 searchSwapF24 searchSwapF543),
  (searchSwapF545, .mp 429 430),
  (searchSwapF548, .prop 0 searchSwapF545 searchSwapF28 searchSwapF545),
  (searchSwapF547, .mp 431 432),
  (searchSwapF551, .prop 1 searchSwapF16 searchSwapF484 searchSwapF539),
  (searchSwapF553, .prop 0 searchSwapF551 searchSwapF21 searchSwapF551),
  (searchSwapF552, .mp 434 435),
  (searchSwapF556, .prop 1 searchSwapF21 searchSwapF541 searchSwapF550),
  (searchSwapF555, .mp 436 437),
  (searchSwapF559, .prop 1 searchSwapF21 searchSwapF492 searchSwapF549),
  (searchSwapF561, .prop 0 searchSwapF559 searchSwapF543 searchSwapF559),
  (searchSwapF560, .mp 439 440),
  (searchSwapF564, .prop 1 searchSwapF543 searchSwapF554 searchSwapF558),
  (searchSwapF563, .mp 441 442),
  (searchSwapF562, .mp 438 443),
  (searchSwapF566, .prop 0 searchSwapF562 searchSwapF24 searchSwapF562),
  (searchSwapF565, .mp 444 445),
  (searchSwapF569, .prop 1 searchSwapF24 searchSwapF543 searchSwapF558),
  (searchSwapF568, .mp 446 447),
  (searchSwapF572, .prop 1 searchSwapF24 searchSwapF505 searchSwapF557),
  (searchSwapF574, .prop 0 searchSwapF572 searchSwapF545 searchSwapF572),
  (searchSwapF573, .mp 449 450),
  (searchSwapF577, .prop 1 searchSwapF545 searchSwapF567 searchSwapF571),
  (searchSwapF576, .mp 451 452),
  (searchSwapF575, .mp 448 453),
  (searchSwapF579, .prop 0 searchSwapF575 searchSwapF28 searchSwapF575),
  (searchSwapF578, .mp 454 455),
  (searchSwapF582, .prop 1 searchSwapF28 searchSwapF545 searchSwapF571),
  (searchSwapF581, .mp 456 457),
  (searchSwapF585, .prop 1 searchSwapF28 searchSwapF518 searchSwapF570),
  (searchSwapF587, .prop 0 searchSwapF585 searchSwapF547 searchSwapF585),
  (searchSwapF586, .mp 459 460),
  (searchSwapF590, .prop 1 searchSwapF547 searchSwapF580 searchSwapF584),
  (searchSwapF589, .mp 461 462),
  (searchSwapF588, .mp 458 463),
  (searchSwapF584, .mp 433 464),
  (searchSwapF583, .mp 424 465),
  (searchSwapF595, .prop 1 searchSwapF48 searchSwapF49 searchSwapF48),
  (searchSwapF592, .prop 0 searchSwapF48 searchSwapF49 searchSwapF48),
  (searchSwapF593, .prop 0 searchSwapF48 searchSwapF48 searchSwapF48),
  (searchSwapF594, .mp 468 467),
  (searchSwapF49, .mp 469 470),
  (searchSwapF597, .prop 0 searchSwapF49 searchSwapF16 searchSwapF49),
  (searchSwapF596, .mp 471 472),
  (searchSwapF599, .prop 0 searchSwapF596 searchSwapF21 searchSwapF596),
  (searchSwapF598, .mp 473 474),
  (searchSwapF601, .prop 0 searchSwapF598 searchSwapF24 searchSwapF598),
  (searchSwapF600, .mp 475 476),
  (searchSwapF603, .prop 0 searchSwapF600 searchSwapF28 searchSwapF600),
  (searchSwapF602, .mp 477 478),
  (searchSwapF606, .prop 1 searchSwapF16 searchSwapF49 searchSwapF0),
  (searchSwapF608, .prop 0 searchSwapF606 searchSwapF21 searchSwapF606),
  (searchSwapF607, .mp 480 481),
  (searchSwapF611, .prop 1 searchSwapF21 searchSwapF549 searchSwapF605),
  (searchSwapF610, .mp 482 483),
  (searchSwapF614, .prop 1 searchSwapF21 searchSwapF596 searchSwapF604),
  (searchSwapF616, .prop 0 searchSwapF614 searchSwapF557 searchSwapF614),
  (searchSwapF615, .mp 485 486),
  (searchSwapF619, .prop 1 searchSwapF557 searchSwapF609 searchSwapF613),
  (searchSwapF618, .mp 487 488),
  (searchSwapF617, .mp 484 489),
  (searchSwapF621, .prop 0 searchSwapF617 searchSwapF24 searchSwapF617),
  (searchSwapF620, .mp 490 491),
  (searchSwapF624, .prop 1 searchSwapF24 searchSwapF557 searchSwapF613),
  (searchSwapF623, .mp 492 493),
  (searchSwapF627, .prop 1 searchSwapF24 searchSwapF598 searchSwapF612),
  (searchSwapF629, .prop 0 searchSwapF627 searchSwapF570 searchSwapF627),
  (searchSwapF628, .mp 495 496),
  (searchSwapF632, .prop 1 searchSwapF570 searchSwapF622 searchSwapF626),
  (searchSwapF631, .mp 497 498)]

set_option maxRecDepth 100000 in
def searchSwapC5 : List (Formula × Just) := [
  (searchSwapF630, .mp 494 499),
  (searchSwapF634, .prop 0 searchSwapF630 searchSwapF28 searchSwapF630),
  (searchSwapF633, .mp 500 501),
  (searchSwapF637, .prop 1 searchSwapF28 searchSwapF570 searchSwapF626),
  (searchSwapF636, .mp 502 503),
  (searchSwapF640, .prop 1 searchSwapF28 searchSwapF600 searchSwapF625),
  (searchSwapF642, .prop 0 searchSwapF640 searchSwapF583 searchSwapF640),
  (searchSwapF641, .mp 505 506),
  (searchSwapF645, .prop 1 searchSwapF583 searchSwapF635 searchSwapF639),
  (searchSwapF644, .mp 507 508),
  (searchSwapF643, .mp 504 509),
  (searchSwapF639, .mp 466 510),
  (searchSwapF638, .mp 479 511),
  (searchSwapF646, .gen 512),
  (searchSwapF649, .allD searchSwapF28 searchSwapF625),
  (searchSwapF652, .allD searchSwapF24 searchSwapF612),
  (searchSwapF655, .allD searchSwapF21 searchSwapF604),
  (searchSwapF658, .allD searchSwapF656 searchSwapF0),
  (searchSwapF660, .prop 0 searchSwapF658 searchSwapF21 searchSwapF658),
  (searchSwapF659, .mp 517 518),
  (searchSwapF663, .prop 1 searchSwapF21 searchSwapF653 searchSwapF657),
  (searchSwapF662, .mp 519 520),
  (searchSwapF665, .prop 0 searchSwapF662 searchSwapF650 searchSwapF662),
  (searchSwapF664, .mp 521 522),
  (searchSwapF668, .prop 1 searchSwapF650 searchSwapF654 searchSwapF661),
  (searchSwapF667, .mp 523 524),
  (searchSwapF666, .mp 516 525),
  (searchSwapF670, .prop 0 searchSwapF666 searchSwapF24 searchSwapF666),
  (searchSwapF669, .mp 526 527),
  (searchSwapF673, .prop 1 searchSwapF24 searchSwapF650 searchSwapF661),
  (searchSwapF672, .mp 528 529),
  (searchSwapF675, .prop 0 searchSwapF672 searchSwapF647 searchSwapF672),
  (searchSwapF674, .mp 530 531),
  (searchSwapF678, .prop 1 searchSwapF647 searchSwapF651 searchSwapF671),
  (searchSwapF677, .mp 532 533),
  (searchSwapF676, .mp 515 534),
  (searchSwapF680, .prop 0 searchSwapF676 searchSwapF28 searchSwapF676),
  (searchSwapF679, .mp 535 536),
  (searchSwapF683, .prop 1 searchSwapF28 searchSwapF647 searchSwapF671),
  (searchSwapF682, .mp 537 538),
  (searchSwapF685, .prop 0 searchSwapF682 searchSwapF646 searchSwapF682),
  (searchSwapF684, .mp 539 540),
  (searchSwapF688, .prop 1 searchSwapF646 searchSwapF648 searchSwapF681),
  (searchSwapF687, .mp 541 542),
  (searchSwapF686, .mp 514 543),
  (searchSwapF681, .mp 513 544),
  (searchSwapF694, .prop 1 searchSwapF656 searchSwapF689 searchSwapF656),
  (searchSwapF691, .prop 0 searchSwapF656 searchSwapF689 searchSwapF656),
  (searchSwapF692, .prop 0 searchSwapF656 searchSwapF656 searchSwapF656),
  (searchSwapF693, .mp 547 546),
  (searchSwapF689, .mp 548 549),
  (searchSwapF696, .prop 0 searchSwapF689 searchSwapF21 searchSwapF689),
  (searchSwapF695, .mp 550 551),
  (searchSwapF698, .prop 0 searchSwapF695 searchSwapF24 searchSwapF695),
  (searchSwapF697, .mp 552 553),
  (searchSwapF700, .prop 0 searchSwapF697 searchSwapF28 searchSwapF697),
  (searchSwapF699, .mp 554 555),
  (searchSwapF702, .prop 0 searchSwapF656 searchSwapF51 searchSwapF656),
  (searchSwapF704, .prop 2 searchSwapF19 searchSwapF50 searchSwapF19),
  (searchSwapF706, .prop 0 searchSwapF704 searchSwapF656 searchSwapF704),
  (searchSwapF705, .mp 558 559),
  (searchSwapF709, .prop 1 searchSwapF656 searchSwapF701 searchSwapF703),
  (searchSwapF708, .mp 560 561),
  (searchSwapF707, .mp 557 562),
  (searchSwapF711, .prop 0 searchSwapF707 searchSwapF656 searchSwapF707),
  (searchSwapF710, .mp 563 564),
  (searchSwapF713, .prop 0 searchSwapF710 searchSwapF21 searchSwapF710),
  (searchSwapF712, .mp 565 566),
  (searchSwapF715, .prop 0 searchSwapF712 searchSwapF24 searchSwapF712),
  (searchSwapF714, .mp 567 568),
  (searchSwapF717, .prop 0 searchSwapF714 searchSwapF28 searchSwapF714),
  (searchSwapF716, .mp 569 570),
  (searchSwapF719, .prop 1 searchSwapF656 searchSwapF656 searchSwapF703),
  (searchSwapF721, .prop 0 searchSwapF719 searchSwapF21 searchSwapF719),
  (searchSwapF720, .mp 572 573),
  (searchSwapF724, .prop 1 searchSwapF21 searchSwapF710 searchSwapF718),
  (searchSwapF723, .mp 574 575),
  (searchSwapF727, .prop 1 searchSwapF21 searchSwapF689 searchSwapF707),
  (searchSwapF729, .prop 0 searchSwapF727 searchSwapF712 searchSwapF727),
  (searchSwapF728, .mp 577 578),
  (searchSwapF732, .prop 1 searchSwapF712 searchSwapF722 searchSwapF726),
  (searchSwapF731, .mp 579 580),
  (searchSwapF730, .mp 576 581),
  (searchSwapF734, .prop 0 searchSwapF730 searchSwapF24 searchSwapF730),
  (searchSwapF733, .mp 582 583),
  (searchSwapF737, .prop 1 searchSwapF24 searchSwapF712 searchSwapF726),
  (searchSwapF736, .mp 584 585),
  (searchSwapF740, .prop 1 searchSwapF24 searchSwapF695 searchSwapF725),
  (searchSwapF742, .prop 0 searchSwapF740 searchSwapF714 searchSwapF740),
  (searchSwapF741, .mp 587 588),
  (searchSwapF745, .prop 1 searchSwapF714 searchSwapF735 searchSwapF739),
  (searchSwapF744, .mp 589 590),
  (searchSwapF743, .mp 586 591),
  (searchSwapF747, .prop 0 searchSwapF743 searchSwapF28 searchSwapF743),
  (searchSwapF746, .mp 592 593),
  (searchSwapF750, .prop 1 searchSwapF28 searchSwapF714 searchSwapF739),
  (searchSwapF749, .mp 594 595),
  (searchSwapF753, .prop 1 searchSwapF28 searchSwapF697 searchSwapF738),
  (searchSwapF755, .prop 0 searchSwapF753 searchSwapF716 searchSwapF753),
  (searchSwapF754, .mp 597 598)]

set_option maxRecDepth 100000 in
def searchSwapC6 : List (Formula × Just) := [
  (searchSwapF758, .prop 1 searchSwapF716 searchSwapF748 searchSwapF752),
  (searchSwapF757, .mp 599 600),
  (searchSwapF756, .mp 596 601),
  (searchSwapF752, .mp 571 602),
  (searchSwapF751, .mp 556 603),
  (searchSwapF761, .prop 1 searchSwapF656 searchSwapF19 searchSwapF50),
  (searchSwapF763, .prop 0 searchSwapF761 searchSwapF21 searchSwapF761),
  (searchSwapF762, .mp 605 606),
  (searchSwapF766, .prop 1 searchSwapF21 searchSwapF707 searchSwapF760),
  (searchSwapF765, .mp 607 608),
  (searchSwapF769, .prop 1 searchSwapF21 searchSwapF657 searchSwapF759),
  (searchSwapF771, .prop 0 searchSwapF769 searchSwapF725 searchSwapF769),
  (searchSwapF770, .mp 610 611),
  (searchSwapF774, .prop 1 searchSwapF725 searchSwapF764 searchSwapF768),
  (searchSwapF773, .mp 612 613),
  (searchSwapF772, .mp 609 614),
  (searchSwapF776, .prop 0 searchSwapF772 searchSwapF24 searchSwapF772),
  (searchSwapF775, .mp 615 616),
  (searchSwapF779, .prop 1 searchSwapF24 searchSwapF725 searchSwapF768),
  (searchSwapF778, .mp 617 618),
  (searchSwapF782, .prop 1 searchSwapF24 searchSwapF661 searchSwapF767),
  (searchSwapF784, .prop 0 searchSwapF782 searchSwapF738 searchSwapF782),
  (searchSwapF783, .mp 620 621),
  (searchSwapF787, .prop 1 searchSwapF738 searchSwapF777 searchSwapF781),
  (searchSwapF786, .mp 622 623),
  (searchSwapF785, .mp 619 624),
  (searchSwapF789, .prop 0 searchSwapF785 searchSwapF28 searchSwapF785),
  (searchSwapF788, .mp 625 626),
  (searchSwapF792, .prop 1 searchSwapF28 searchSwapF738 searchSwapF781),
  (searchSwapF791, .mp 627 628),
  (searchSwapF795, .prop 1 searchSwapF28 searchSwapF671 searchSwapF780),
  (searchSwapF797, .prop 0 searchSwapF795 searchSwapF751 searchSwapF795),
  (searchSwapF796, .mp 630 631),
  (searchSwapF800, .prop 1 searchSwapF751 searchSwapF790 searchSwapF794),
  (searchSwapF799, .mp 632 633),
  (searchSwapF798, .mp 629 634),
  (searchSwapF794, .mp 604 635),
  (searchSwapF793, .mp 545 636),
  (searchSwapF802, .prop 2 searchSwapF49 searchSwapF19 searchSwapF49),
  (searchSwapF804, .prop 0 searchSwapF802 searchSwapF21 searchSwapF802),
  (searchSwapF803, .mp 638 639),
  (searchSwapF806, .prop 0 searchSwapF803 searchSwapF24 searchSwapF803),
  (searchSwapF805, .mp 640 641),
  (searchSwapF808, .prop 0 searchSwapF805 searchSwapF28 searchSwapF805),
  (searchSwapF807, .mp 642 643),
  (searchSwapF811, .prop 1 searchSwapF21 searchSwapF759 searchSwapF801),
  (searchSwapF813, .prop 0 searchSwapF811 searchSwapF24 searchSwapF811),
  (searchSwapF812, .mp 645 646),
  (searchSwapF816, .prop 1 searchSwapF24 searchSwapF803 searchSwapF810),
  (searchSwapF815, .mp 647 648),
  (searchSwapF819, .prop 1 searchSwapF24 searchSwapF767 searchSwapF809),
  (searchSwapF821, .prop 0 searchSwapF819 searchSwapF805 searchSwapF819),
  (searchSwapF820, .mp 650 651),
  (searchSwapF824, .prop 1 searchSwapF805 searchSwapF814 searchSwapF818),
  (searchSwapF823, .mp 652 653),
  (searchSwapF822, .mp 649 654),
  (searchSwapF826, .prop 0 searchSwapF822 searchSwapF28 searchSwapF822),
  (searchSwapF825, .mp 655 656),
  (searchSwapF829, .prop 1 searchSwapF28 searchSwapF805 searchSwapF818),
  (searchSwapF828, .mp 657 658),
  (searchSwapF832, .prop 1 searchSwapF28 searchSwapF780 searchSwapF817),
  (searchSwapF834, .prop 0 searchSwapF832 searchSwapF807 searchSwapF832),
  (searchSwapF833, .mp 660 661),
  (searchSwapF837, .prop 1 searchSwapF807 searchSwapF827 searchSwapF831),
  (searchSwapF836, .mp 662 663),
  (searchSwapF835, .mp 659 664),
  (searchSwapF831, .mp 644 665),
  (searchSwapF830, .mp 637 666),
  (searchSwapF839, .prop 0 searchSwapF49 searchSwapF21 searchSwapF49),
  (searchSwapF838, .mp 471 668),
  (searchSwapF841, .prop 0 searchSwapF838 searchSwapF24 searchSwapF838),
  (searchSwapF840, .mp 669 670),
  (searchSwapF843, .prop 0 searchSwapF840 searchSwapF28 searchSwapF840),
  (searchSwapF842, .mp 671 672),
  (searchSwapF846, .prop 1 searchSwapF21 searchSwapF49 searchSwapF19),
  (searchSwapF848, .prop 0 searchSwapF846 searchSwapF24 searchSwapF846),
  (searchSwapF847, .mp 674 675),
  (searchSwapF851, .prop 1 searchSwapF24 searchSwapF809 searchSwapF845),
  (searchSwapF850, .mp 676 677),
  (searchSwapF854, .prop 1 searchSwapF24 searchSwapF838 searchSwapF844),
  (searchSwapF856, .prop 0 searchSwapF854 searchSwapF817 searchSwapF854),
  (searchSwapF855, .mp 679 680),
  (searchSwapF859, .prop 1 searchSwapF817 searchSwapF849 searchSwapF853),
  (searchSwapF858, .mp 681 682),
  (searchSwapF857, .mp 678 683),
  (searchSwapF861, .prop 0 searchSwapF857 searchSwapF28 searchSwapF857),
  (searchSwapF860, .mp 684 685),
  (searchSwapF864, .prop 1 searchSwapF28 searchSwapF817 searchSwapF853),
  (searchSwapF863, .mp 686 687),
  (searchSwapF867, .prop 1 searchSwapF28 searchSwapF840 searchSwapF852),
  (searchSwapF869, .prop 0 searchSwapF867 searchSwapF830 searchSwapF867),
  (searchSwapF868, .mp 689 690),
  (searchSwapF872, .prop 1 searchSwapF830 searchSwapF862 searchSwapF866),
  (searchSwapF871, .mp 691 692),
  (searchSwapF870, .mp 688 693),
  (searchSwapF866, .mp 667 694),
  (searchSwapF865, .mp 673 695),
  (searchSwapF873, .gen 696),
  (searchSwapF876, .allD searchSwapF28 searchSwapF852),
  (searchSwapF879, .allD searchSwapF24 searchSwapF844)]

set_option maxRecDepth 100000 in
def searchSwapC7 : List (Formula × Just) := [
  (searchSwapF881, .allD searchSwapF21 searchSwapF19),
  (searchSwapF883, .prop 0 searchSwapF881 searchSwapF24 searchSwapF881),
  (searchSwapF882, .mp 700 701),
  (searchSwapF886, .prop 1 searchSwapF24 searchSwapF877 searchSwapF880),
  (searchSwapF885, .mp 702 703),
  (searchSwapF888, .prop 0 searchSwapF885 searchSwapF874 searchSwapF885),
  (searchSwapF887, .mp 704 705),
  (searchSwapF891, .prop 1 searchSwapF874 searchSwapF878 searchSwapF884),
  (searchSwapF890, .mp 706 707),
  (searchSwapF889, .mp 699 708),
  (searchSwapF893, .prop 0 searchSwapF889 searchSwapF28 searchSwapF889),
  (searchSwapF892, .mp 709 710),
  (searchSwapF896, .prop 1 searchSwapF28 searchSwapF874 searchSwapF884),
  (searchSwapF895, .mp 711 712),
  (searchSwapF898, .prop 0 searchSwapF895 searchSwapF873 searchSwapF895),
  (searchSwapF897, .mp 713 714),
  (searchSwapF901, .prop 1 searchSwapF873 searchSwapF875 searchSwapF894),
  (searchSwapF900, .mp 715 716),
  (searchSwapF899, .mp 698 717),
  (searchSwapF894, .mp 697 718),
  (searchSwapF907, .prop 1 searchSwapF21 searchSwapF902 searchSwapF21),
  (searchSwapF904, .prop 0 searchSwapF21 searchSwapF902 searchSwapF21),
  (searchSwapF905, .prop 0 searchSwapF21 searchSwapF21 searchSwapF21),
  (searchSwapF906, .mp 721 720),
  (searchSwapF902, .mp 722 723),
  (searchSwapF909, .prop 0 searchSwapF902 searchSwapF24 searchSwapF902),
  (searchSwapF908, .mp 724 725),
  (searchSwapF911, .prop 0 searchSwapF908 searchSwapF28 searchSwapF908),
  (searchSwapF910, .mp 726 727),
  (searchSwapF913, .prop 0 searchSwapF21 searchSwapF51 searchSwapF21),
  (searchSwapF915, .prop 2 searchSwapF20 searchSwapF50 searchSwapF20),
  (searchSwapF917, .prop 0 searchSwapF915 searchSwapF21 searchSwapF915),
  (searchSwapF916, .mp 730 731),
  (searchSwapF920, .prop 1 searchSwapF21 searchSwapF912 searchSwapF914),
  (searchSwapF919, .mp 732 733),
  (searchSwapF918, .mp 729 734),
  (searchSwapF922, .prop 0 searchSwapF918 searchSwapF21 searchSwapF918),
  (searchSwapF921, .mp 735 736),
  (searchSwapF924, .prop 0 searchSwapF921 searchSwapF24 searchSwapF921),
  (searchSwapF923, .mp 737 738),
  (searchSwapF926, .prop 0 searchSwapF923 searchSwapF28 searchSwapF923),
  (searchSwapF925, .mp 739 740),
  (searchSwapF928, .prop 1 searchSwapF21 searchSwapF21 searchSwapF914),
  (searchSwapF930, .prop 0 searchSwapF928 searchSwapF24 searchSwapF928),
  (searchSwapF929, .mp 742 743),
  (searchSwapF933, .prop 1 searchSwapF24 searchSwapF921 searchSwapF927),
  (searchSwapF932, .mp 744 745),
  (searchSwapF936, .prop 1 searchSwapF24 searchSwapF902 searchSwapF918),
  (searchSwapF938, .prop 0 searchSwapF936 searchSwapF923 searchSwapF936),
  (searchSwapF937, .mp 747 748),
  (searchSwapF941, .prop 1 searchSwapF923 searchSwapF931 searchSwapF935),
  (searchSwapF940, .mp 749 750),
  (searchSwapF939, .mp 746 751),
  (searchSwapF943, .prop 0 searchSwapF939 searchSwapF28 searchSwapF939),
  (searchSwapF942, .mp 752 753),
  (searchSwapF946, .prop 1 searchSwapF28 searchSwapF923 searchSwapF935),
  (searchSwapF945, .mp 754 755),
  (searchSwapF949, .prop 1 searchSwapF28 searchSwapF908 searchSwapF934),
  (searchSwapF951, .prop 0 searchSwapF949 searchSwapF925 searchSwapF949),
  (searchSwapF950, .mp 757 758),
  (searchSwapF954, .prop 1 searchSwapF925 searchSwapF944 searchSwapF948),
  (searchSwapF953, .mp 759 760),
  (searchSwapF952, .mp 756 761),
  (searchSwapF948, .mp 741 762),
  (searchSwapF947, .mp 728 763),
  (searchSwapF957, .prop 1 searchSwapF21 searchSwapF20 searchSwapF50),
  (searchSwapF959, .prop 0 searchSwapF957 searchSwapF24 searchSwapF957),
  (searchSwapF958, .mp 765 766),
  (searchSwapF962, .prop 1 searchSwapF24 searchSwapF918 searchSwapF956),
  (searchSwapF961, .mp 767 768),
  (searchSwapF965, .prop 1 searchSwapF24 searchSwapF880 searchSwapF955),
  (searchSwapF967, .prop 0 searchSwapF965 searchSwapF934 searchSwapF965),
  (searchSwapF966, .mp 770 771),
  (searchSwapF970, .prop 1 searchSwapF934 searchSwapF960 searchSwapF964),
  (searchSwapF969, .mp 772 773),
  (searchSwapF968, .mp 769 774),
  (searchSwapF972, .prop 0 searchSwapF968 searchSwapF28 searchSwapF968),
  (searchSwapF971, .mp 775 776),
  (searchSwapF975, .prop 1 searchSwapF28 searchSwapF934 searchSwapF964),
  (searchSwapF974, .mp 777 778),
  (searchSwapF978, .prop 1 searchSwapF28 searchSwapF884 searchSwapF963),
  (searchSwapF980, .prop 0 searchSwapF978 searchSwapF947 searchSwapF978),
  (searchSwapF979, .mp 780 781),
  (searchSwapF983, .prop 1 searchSwapF947 searchSwapF973 searchSwapF977),
  (searchSwapF982, .mp 782 783),
  (searchSwapF981, .mp 779 784),
  (searchSwapF977, .mp 764 785),
  (searchSwapF976, .mp 719 786),
  (searchSwapF985, .prop 0 searchSwapF24 searchSwapF21 searchSwapF24),
  (searchSwapF988, .prop 0 searchSwapF985 searchSwapF986 searchSwapF985),
  (searchSwapF987, .mp 788 789),
  (searchSwapF990, .prop 0 searchSwapF987 searchSwapF28 searchSwapF987),
  (searchSwapF989, .mp 790 791),
  (searchSwapF992, .prop 0 searchSwapF986 searchSwapF21 searchSwapF986),
  (searchSwapF994, .prop 0 searchSwapF991 searchSwapF24 searchSwapF991),
  (searchSwapF996, .prop 0 searchSwapF994 searchSwapF986 searchSwapF994),
  (searchSwapF995, .mp 794 795),
  (searchSwapF999, .prop 1 searchSwapF986 searchSwapF991 searchSwapF993),
  (searchSwapF998, .mp 796 797),
  (searchSwapF997, .mp 793 798)]

set_option maxRecDepth 100000 in
def searchSwapC8 : List (Formula × Just) := [
  (searchSwapF1001, .prop 0 searchSwapF997 searchSwapF28 searchSwapF997),
  (searchSwapF1000, .mp 799 800),
  (searchSwapF1003, .prop 0 searchSwapF986 searchSwapF51 searchSwapF986),
  (searchSwapF1005, .prop 2 searchSwapF24 searchSwapF50 searchSwapF24),
  (searchSwapF1007, .prop 0 searchSwapF1005 searchSwapF986 searchSwapF1005),
  (searchSwapF1006, .mp 803 804),
  (searchSwapF1010, .prop 1 searchSwapF986 searchSwapF1002 searchSwapF1004),
  (searchSwapF1009, .mp 805 806),
  (searchSwapF1008, .mp 802 807),
  (searchSwapF1012, .prop 0 searchSwapF1008 searchSwapF21 searchSwapF1008),
  (searchSwapF1011, .mp 808 809),
  (searchSwapF1014, .prop 0 searchSwapF1011 searchSwapF24 searchSwapF1011),
  (searchSwapF1013, .mp 810 811),
  (searchSwapF1016, .prop 0 searchSwapF1013 searchSwapF986 searchSwapF1013),
  (searchSwapF1015, .mp 812 813),
  (searchSwapF1018, .prop 0 searchSwapF1015 searchSwapF28 searchSwapF1015),
  (searchSwapF1017, .mp 814 815),
  (searchSwapF1021, .prop 1 searchSwapF21 searchSwapF986 searchSwapF1004),
  (searchSwapF1023, .prop 0 searchSwapF1021 searchSwapF24 searchSwapF1021),
  (searchSwapF1022, .mp 817 818),
  (searchSwapF1026, .prop 1 searchSwapF24 searchSwapF1011 searchSwapF1020),
  (searchSwapF1025, .mp 819 820),
  (searchSwapF1029, .prop 1 searchSwapF24 searchSwapF991 searchSwapF1019),
  (searchSwapF1031, .prop 0 searchSwapF1029 searchSwapF1013 searchSwapF1029),
  (searchSwapF1030, .mp 822 823),
  (searchSwapF1034, .prop 1 searchSwapF1013 searchSwapF1024 searchSwapF1028),
  (searchSwapF1033, .mp 824 825),
  (searchSwapF1032, .mp 821 826),
  (searchSwapF1036, .prop 0 searchSwapF1032 searchSwapF986 searchSwapF1032),
  (searchSwapF1035, .mp 827 828),
  (searchSwapF1039, .prop 1 searchSwapF986 searchSwapF1013 searchSwapF1028),
  (searchSwapF1038, .mp 829 830),
  (searchSwapF1042, .prop 1 searchSwapF986 searchSwapF993 searchSwapF1027),
  (searchSwapF1044, .prop 0 searchSwapF1042 searchSwapF1015 searchSwapF1042),
  (searchSwapF1043, .mp 832 833),
  (searchSwapF1047, .prop 1 searchSwapF1015 searchSwapF1037 searchSwapF1041),
  (searchSwapF1046, .mp 834 835),
  (searchSwapF1045, .mp 831 836),
  (searchSwapF1049, .prop 0 searchSwapF1045 searchSwapF28 searchSwapF1045),
  (searchSwapF1048, .mp 837 838),
  (searchSwapF1052, .prop 1 searchSwapF28 searchSwapF1015 searchSwapF1041),
  (searchSwapF1051, .mp 839 840),
  (searchSwapF1055, .prop 1 searchSwapF28 searchSwapF997 searchSwapF1040),
  (searchSwapF1057, .prop 0 searchSwapF1055 searchSwapF1017 searchSwapF1055),
  (searchSwapF1056, .mp 842 843),
  (searchSwapF1060, .prop 1 searchSwapF1017 searchSwapF1050 searchSwapF1054),
  (searchSwapF1059, .mp 844 845),
  (searchSwapF1058, .mp 841 846),
  (searchSwapF1054, .mp 816 847),
  (searchSwapF1053, .mp 801 848),
  (searchSwapF1062, .prop 1 searchSwapF21 searchSwapF24 searchSwapF50),
  (searchSwapF1064, .prop 0 searchSwapF1062 searchSwapF24 searchSwapF1062),
  (searchSwapF1063, .mp 850 851),
  (searchSwapF1067, .prop 1 searchSwapF24 searchSwapF1019 searchSwapF1061),
  (searchSwapF1066, .mp 852 853),
  (searchSwapF1069, .prop 1 searchSwapF24 searchSwapF984 searchSwapF955),
  (searchSwapF1071, .prop 0 searchSwapF1069 searchSwapF1027 searchSwapF1069),
  (searchSwapF1070, .mp 855 856),
  (searchSwapF1074, .prop 1 searchSwapF1027 searchSwapF1065 searchSwapF1068),
  (searchSwapF1073, .mp 857 858),
  (searchSwapF1072, .mp 854 859),
  (searchSwapF1076, .prop 0 searchSwapF1072 searchSwapF986 searchSwapF1072),
  (searchSwapF1075, .mp 860 861),
  (searchSwapF1079, .prop 1 searchSwapF986 searchSwapF1027 searchSwapF1068),
  (searchSwapF1078, .mp 862 863),
  (searchSwapF1082, .prop 1 searchSwapF986 searchSwapF985 searchSwapF963),
  (searchSwapF1084, .prop 0 searchSwapF1082 searchSwapF1040 searchSwapF1082),
  (searchSwapF1083, .mp 865 866),
  (searchSwapF1087, .prop 1 searchSwapF1040 searchSwapF1077 searchSwapF1081),
  (searchSwapF1086, .mp 867 868),
  (searchSwapF1085, .mp 864 869),
  (searchSwapF1089, .prop 0 searchSwapF1085 searchSwapF28 searchSwapF1085),
  (searchSwapF1088, .mp 870 871),
  (searchSwapF1092, .prop 1 searchSwapF28 searchSwapF1040 searchSwapF1081),
  (searchSwapF1091, .mp 872 873),
  (searchSwapF1095, .prop 1 searchSwapF28 searchSwapF987 searchSwapF1080),
  (searchSwapF1097, .prop 0 searchSwapF1095 searchSwapF1053 searchSwapF1095),
  (searchSwapF1096, .mp 875 876),
  (searchSwapF1100, .prop 1 searchSwapF1053 searchSwapF1090 searchSwapF1094),
  (searchSwapF1099, .mp 877 878),
  (searchSwapF1098, .mp 874 879),
  (searchSwapF1094, .mp 849 880),
  (searchSwapF1093, .mp 792 881),
  (searchSwapF1102, .prop 2 searchSwapF49 searchSwapF20 searchSwapF49),
  (searchSwapF1104, .prop 0 searchSwapF1102 searchSwapF24 searchSwapF1102),
  (searchSwapF1103, .mp 883 884),
  (searchSwapF1106, .prop 0 searchSwapF1103 searchSwapF986 searchSwapF1103),
  (searchSwapF1105, .mp 885 886),
  (searchSwapF1108, .prop 0 searchSwapF1105 searchSwapF28 searchSwapF1105),
  (searchSwapF1107, .mp 887 888),
  (searchSwapF1111, .prop 1 searchSwapF24 searchSwapF955 searchSwapF1101),
  (searchSwapF1113, .prop 0 searchSwapF1111 searchSwapF986 searchSwapF1111),
  (searchSwapF1112, .mp 890 891),
  (searchSwapF1116, .prop 1 searchSwapF986 searchSwapF1103 searchSwapF1110),
  (searchSwapF1115, .mp 892 893),
  (searchSwapF1119, .prop 1 searchSwapF986 searchSwapF963 searchSwapF1109),
  (searchSwapF1121, .prop 0 searchSwapF1119 searchSwapF1105 searchSwapF1119),
  (searchSwapF1120, .mp 895 896),
  (searchSwapF1124, .prop 1 searchSwapF1105 searchSwapF1114 searchSwapF1118),
  (searchSwapF1123, .mp 897 898)]

set_option maxRecDepth 100000 in
def searchSwapC9 : List (Formula × Just) := [
  (searchSwapF1122, .mp 894 899),
  (searchSwapF1126, .prop 0 searchSwapF1122 searchSwapF28 searchSwapF1122),
  (searchSwapF1125, .mp 900 901),
  (searchSwapF1129, .prop 1 searchSwapF28 searchSwapF1105 searchSwapF1118),
  (searchSwapF1128, .mp 902 903),
  (searchSwapF1132, .prop 1 searchSwapF28 searchSwapF1080 searchSwapF1117),
  (searchSwapF1134, .prop 0 searchSwapF1132 searchSwapF1107 searchSwapF1132),
  (searchSwapF1133, .mp 905 906),
  (searchSwapF1137, .prop 1 searchSwapF1107 searchSwapF1127 searchSwapF1131),
  (searchSwapF1136, .mp 907 908),
  (searchSwapF1135, .mp 904 909),
  (searchSwapF1131, .mp 889 910),
  (searchSwapF1130, .mp 882 911),
  (searchSwapF1139, .prop 0 searchSwapF49 searchSwapF24 searchSwapF49),
  (searchSwapF1138, .mp 471 913),
  (searchSwapF1141, .prop 0 searchSwapF1138 searchSwapF986 searchSwapF1138),
  (searchSwapF1140, .mp 914 915),
  (searchSwapF1143, .prop 0 searchSwapF1140 searchSwapF28 searchSwapF1140),
  (searchSwapF1142, .mp 916 917),
  (searchSwapF1145, .prop 1 searchSwapF24 searchSwapF49 searchSwapF20),
  (searchSwapF1147, .prop 0 searchSwapF1145 searchSwapF986 searchSwapF1145),
  (searchSwapF1146, .mp 919 920),
  (searchSwapF1150, .prop 1 searchSwapF986 searchSwapF1109 searchSwapF1144),
  (searchSwapF1149, .mp 921 922),
  (searchSwapF1153, .prop 1 searchSwapF986 searchSwapF1138 searchSwapF27),
  (searchSwapF1155, .prop 0 searchSwapF1153 searchSwapF1117 searchSwapF1153),
  (searchSwapF1154, .mp 924 925),
  (searchSwapF1158, .prop 1 searchSwapF1117 searchSwapF1148 searchSwapF1152),
  (searchSwapF1157, .mp 926 927),
  (searchSwapF1156, .mp 923 928),
  (searchSwapF1160, .prop 0 searchSwapF1156 searchSwapF28 searchSwapF1156),
  (searchSwapF1159, .mp 929 930),
  (searchSwapF1163, .prop 1 searchSwapF28 searchSwapF1117 searchSwapF1152),
  (searchSwapF1162, .mp 931 932),
  (searchSwapF1166, .prop 1 searchSwapF28 searchSwapF1140 searchSwapF1151),
  (searchSwapF1168, .prop 0 searchSwapF1166 searchSwapF1130 searchSwapF1166),
  (searchSwapF1167, .mp 934 935),
  (searchSwapF1171, .prop 1 searchSwapF1130 searchSwapF1161 searchSwapF1165),
  (searchSwapF1170, .mp 936 937),
  (searchSwapF1169, .mp 933 938),
  (searchSwapF1165, .mp 912 939),
  (searchSwapF1164, .mp 918 940),
  (searchSwapF1173, .prop 0 searchSwapF28 searchSwapF986 searchSwapF28),
  (searchSwapF1175, .prop 0 searchSwapF28 searchSwapF51 searchSwapF28),
  (searchSwapF1177, .prop 2 searchSwapF27 searchSwapF50 searchSwapF27),
  (searchSwapF1179, .prop 0 searchSwapF1177 searchSwapF28 searchSwapF1177),
  (searchSwapF1178, .mp 944 945),
  (searchSwapF1182, .prop 1 searchSwapF28 searchSwapF1174 searchSwapF1176),
  (searchSwapF1181, .mp 946 947),
  (searchSwapF1180, .mp 943 948),
  (searchSwapF1184, .prop 0 searchSwapF1180 searchSwapF986 searchSwapF1180),
  (searchSwapF1183, .mp 949 950),
  (searchSwapF1186, .prop 0 searchSwapF1183 searchSwapF28 searchSwapF1183),
  (searchSwapF1185, .mp 951 952),
  (searchSwapF1189, .prop 1 searchSwapF986 searchSwapF28 searchSwapF1176),
  (searchSwapF1191, .prop 0 searchSwapF1189 searchSwapF28 searchSwapF1189),
  (searchSwapF1190, .mp 954 955),
  (searchSwapF1194, .prop 1 searchSwapF28 searchSwapF1183 searchSwapF1188),
  (searchSwapF1193, .mp 956 957),
  (searchSwapF1197, .prop 1 searchSwapF28 searchSwapF1172 searchSwapF1187),
  (searchSwapF1199, .prop 0 searchSwapF1197 searchSwapF1185 searchSwapF1197),
  (searchSwapF1198, .mp 959 960),
  (searchSwapF1202, .prop 1 searchSwapF1185 searchSwapF1192 searchSwapF1196),
  (searchSwapF1201, .mp 961 962),
  (searchSwapF1200, .mp 958 963),
  (searchSwapF1196, .mp 953 964),
  (searchSwapF1195, .mp 942 965),
  (searchSwapF1205, .prop 1 searchSwapF986 searchSwapF27 searchSwapF50),
  (searchSwapF1207, .prop 0 searchSwapF1205 searchSwapF28 searchSwapF1205),
  (searchSwapF1206, .mp 967 968),
  (searchSwapF1210, .prop 1 searchSwapF28 searchSwapF1187 searchSwapF1204),
  (searchSwapF1209, .mp 969 970),
  (searchSwapF1213, .prop 1 searchSwapF28 searchSwapF1151 searchSwapF1203),
  (searchSwapF1215, .prop 0 searchSwapF1213 searchSwapF1195 searchSwapF1213),
  (searchSwapF1214, .mp 972 973),
  (searchSwapF1218, .prop 1 searchSwapF1195 searchSwapF1208 searchSwapF1212),
  (searchSwapF1217, .mp 974 975),
  (searchSwapF1216, .mp 971 976),
  (searchSwapF1212, .mp 966 977),
  (searchSwapF1211, .mp 941 978),
  (searchSwapF1220, .prop 2 searchSwapF49 searchSwapF24 searchSwapF49),
  (searchSwapF1222, .prop 0 searchSwapF1220 searchSwapF28 searchSwapF1220),
  (searchSwapF1221, .mp 980 981),
  (searchSwapF1225, .prop 1 searchSwapF28 searchSwapF1203 searchSwapF1219),
  (searchSwapF1224, .mp 982 983),
  (searchSwapF1223, .mp 979 984),
  (searchSwapF1227, .prop 0 searchSwapF49 searchSwapF28 searchSwapF49),
  (searchSwapF1226, .mp 471 986),
  (searchSwapF1230, .prop 1 searchSwapF28 searchSwapF49 searchSwapF24),
  (searchSwapF1229, .mp 985 988),
  (searchSwapF1228, .mp 987 989),
  (searchSwapF1233, .prop 1 searchSwapF28 searchSwapF24 searchSwapF955),
  (searchSwapF1232, .mp 787 991),
  (searchSwapF1231, .mp 990 992),
  (searchSwapF1236, .prop 0 searchSwapF908 searchSwapF1234 searchSwapF908),
  (searchSwapF1235, .mp 726 994),
  (searchSwapF1238, .prop 0 searchSwapF1235 searchSwapF28 searchSwapF1235),
  (searchSwapF1237, .mp 995 996),
  (searchSwapF1240, .prop 0 searchSwapF1234 searchSwapF21 searchSwapF1234),
  (searchSwapF1242, .prop 0 searchSwapF1239 searchSwapF24 searchSwapF1239)]

set_option maxRecDepth 100000 in
def searchSwapC10 : List (Formula × Just) := [
  (searchSwapF1244, .prop 0 searchSwapF1242 searchSwapF1234 searchSwapF1242),
  (searchSwapF1243, .mp 999 1000),
  (searchSwapF1247, .prop 1 searchSwapF1234 searchSwapF1239 searchSwapF1241),
  (searchSwapF1246, .mp 1001 1002),
  (searchSwapF1245, .mp 998 1003),
  (searchSwapF1249, .prop 0 searchSwapF1245 searchSwapF28 searchSwapF1245),
  (searchSwapF1248, .mp 1004 1005),
  (searchSwapF1251, .prop 0 searchSwapF1234 searchSwapF51 searchSwapF1234),
  (searchSwapF1252, .prop 2 searchSwapF21 searchSwapF50 searchSwapF21),
  (searchSwapF1254, .prop 0 searchSwapF1252 searchSwapF1234 searchSwapF1252),
  (searchSwapF1253, .mp 1008 1009),
  (searchSwapF1257, .prop 1 searchSwapF1234 searchSwapF1250 searchSwapF955),
  (searchSwapF1256, .mp 1010 1011),
  (searchSwapF1255, .mp 1007 1012),
  (searchSwapF1259, .prop 0 searchSwapF1255 searchSwapF21 searchSwapF1255),
  (searchSwapF1258, .mp 1013 1014),
  (searchSwapF1261, .prop 0 searchSwapF1258 searchSwapF24 searchSwapF1258),
  (searchSwapF1260, .mp 1015 1016),
  (searchSwapF1263, .prop 0 searchSwapF1260 searchSwapF1234 searchSwapF1260),
  (searchSwapF1262, .mp 1017 1018),
  (searchSwapF1265, .prop 0 searchSwapF1262 searchSwapF28 searchSwapF1262),
  (searchSwapF1264, .mp 1019 1020),
  (searchSwapF1268, .prop 1 searchSwapF21 searchSwapF1234 searchSwapF955),
  (searchSwapF1270, .prop 0 searchSwapF1268 searchSwapF24 searchSwapF1268),
  (searchSwapF1269, .mp 1022 1023),
  (searchSwapF1273, .prop 1 searchSwapF24 searchSwapF1258 searchSwapF1267),
  (searchSwapF1272, .mp 1024 1025),
  (searchSwapF1276, .prop 1 searchSwapF24 searchSwapF1239 searchSwapF1266),
  (searchSwapF1278, .prop 0 searchSwapF1276 searchSwapF1260 searchSwapF1276),
  (searchSwapF1277, .mp 1027 1028),
  (searchSwapF1281, .prop 1 searchSwapF1260 searchSwapF1271 searchSwapF1275),
  (searchSwapF1280, .mp 1029 1030),
  (searchSwapF1279, .mp 1026 1031),
  (searchSwapF1283, .prop 0 searchSwapF1279 searchSwapF1234 searchSwapF1279),
  (searchSwapF1282, .mp 1032 1033),
  (searchSwapF1286, .prop 1 searchSwapF1234 searchSwapF1260 searchSwapF1275),
  (searchSwapF1285, .mp 1034 1035),
  (searchSwapF1289, .prop 1 searchSwapF1234 searchSwapF1241 searchSwapF1274),
  (searchSwapF1291, .prop 0 searchSwapF1289 searchSwapF1262 searchSwapF1289),
  (searchSwapF1290, .mp 1037 1038),
  (searchSwapF1294, .prop 1 searchSwapF1262 searchSwapF1284 searchSwapF1288),
  (searchSwapF1293, .mp 1039 1040),
  (searchSwapF1292, .mp 1036 1041),
  (searchSwapF1296, .prop 0 searchSwapF1292 searchSwapF28 searchSwapF1292),
  (searchSwapF1295, .mp 1042 1043),
  (searchSwapF1299, .prop 1 searchSwapF28 searchSwapF1262 searchSwapF1288),
  (searchSwapF1298, .mp 1044 1045),
  (searchSwapF1302, .prop 1 searchSwapF28 searchSwapF1245 searchSwapF1287),
  (searchSwapF1304, .prop 0 searchSwapF1302 searchSwapF1264 searchSwapF1302),
  (searchSwapF1303, .mp 1047 1048),
  (searchSwapF1307, .prop 1 searchSwapF1264 searchSwapF1297 searchSwapF1301),
  (searchSwapF1306, .mp 1049 1050),
  (searchSwapF1305, .mp 1046 1051),
  (searchSwapF1301, .mp 1021 1052),
  (searchSwapF1300, .mp 1006 1053),
  (searchSwapF1309, .prop 1 searchSwapF21 searchSwapF21 searchSwapF50),
  (searchSwapF1311, .prop 0 searchSwapF1309 searchSwapF24 searchSwapF1309),
  (searchSwapF1310, .mp 1055 1056),
  (searchSwapF1314, .prop 1 searchSwapF24 searchSwapF1266 searchSwapF1308),
  (searchSwapF1313, .mp 1057 1058),
  (searchSwapF1316, .prop 1 searchSwapF24 searchSwapF902 searchSwapF955),
  (searchSwapF1318, .prop 0 searchSwapF1316 searchSwapF1274 searchSwapF1316),
  (searchSwapF1317, .mp 1060 1061),
  (searchSwapF1321, .prop 1 searchSwapF1274 searchSwapF1312 searchSwapF1315),
  (searchSwapF1320, .mp 1062 1063),
  (searchSwapF1319, .mp 1059 1064),
  (searchSwapF1323, .prop 0 searchSwapF1319 searchSwapF1234 searchSwapF1319),
  (searchSwapF1322, .mp 1065 1066),
  (searchSwapF1326, .prop 1 searchSwapF1234 searchSwapF1274 searchSwapF1315),
  (searchSwapF1325, .mp 1067 1068),
  (searchSwapF1329, .prop 1 searchSwapF1234 searchSwapF908 searchSwapF963),
  (searchSwapF1331, .prop 0 searchSwapF1329 searchSwapF1287 searchSwapF1329),
  (searchSwapF1330, .mp 1070 1071),
  (searchSwapF1334, .prop 1 searchSwapF1287 searchSwapF1324 searchSwapF1328),
  (searchSwapF1333, .mp 1072 1073),
  (searchSwapF1332, .mp 1069 1074),
  (searchSwapF1336, .prop 0 searchSwapF1332 searchSwapF28 searchSwapF1332),
  (searchSwapF1335, .mp 1075 1076),
  (searchSwapF1339, .prop 1 searchSwapF28 searchSwapF1287 searchSwapF1328),
  (searchSwapF1338, .mp 1077 1078),
  (searchSwapF1342, .prop 1 searchSwapF28 searchSwapF1235 searchSwapF1327),
  (searchSwapF1344, .prop 0 searchSwapF1342 searchSwapF1300 searchSwapF1342),
  (searchSwapF1343, .mp 1080 1081),
  (searchSwapF1347, .prop 1 searchSwapF1300 searchSwapF1337 searchSwapF1341),
  (searchSwapF1346, .mp 1082 1083),
  (searchSwapF1345, .mp 1079 1084),
  (searchSwapF1341, .mp 1054 1085),
  (searchSwapF1340, .mp 997 1086),
  (searchSwapF1349, .prop 0 searchSwapF1103 searchSwapF1234 searchSwapF1103),
  (searchSwapF1348, .mp 885 1088),
  (searchSwapF1351, .prop 0 searchSwapF1348 searchSwapF28 searchSwapF1348),
  (searchSwapF1350, .mp 1089 1090),
  (searchSwapF1353, .prop 0 searchSwapF1111 searchSwapF1234 searchSwapF1111),
  (searchSwapF1352, .mp 890 1092),
  (searchSwapF1356, .prop 1 searchSwapF1234 searchSwapF1103 searchSwapF1110),
  (searchSwapF1355, .mp 1093 1094),
  (searchSwapF1359, .prop 1 searchSwapF1234 searchSwapF963 searchSwapF1109),
  (searchSwapF1361, .prop 0 searchSwapF1359 searchSwapF1348 searchSwapF1359),
  (searchSwapF1360, .mp 1096 1097),
  (searchSwapF1364, .prop 1 searchSwapF1348 searchSwapF1354 searchSwapF1358)]

set_option maxRecDepth 100000 in
def searchSwapC11 : List (Formula × Just) := [
  (searchSwapF1363, .mp 1098 1099),
  (searchSwapF1362, .mp 1095 1100),
  (searchSwapF1366, .prop 0 searchSwapF1362 searchSwapF28 searchSwapF1362),
  (searchSwapF1365, .mp 1101 1102),
  (searchSwapF1369, .prop 1 searchSwapF28 searchSwapF1348 searchSwapF1358),
  (searchSwapF1368, .mp 1103 1104),
  (searchSwapF1372, .prop 1 searchSwapF28 searchSwapF1327 searchSwapF1357),
  (searchSwapF1374, .prop 0 searchSwapF1372 searchSwapF1350 searchSwapF1372),
  (searchSwapF1373, .mp 1106 1107),
  (searchSwapF1377, .prop 1 searchSwapF1350 searchSwapF1367 searchSwapF1371),
  (searchSwapF1376, .mp 1108 1109),
  (searchSwapF1375, .mp 1105 1110),
  (searchSwapF1371, .mp 1091 1111),
  (searchSwapF1370, .mp 1087 1112),
  (searchSwapF1379, .prop 0 searchSwapF1138 searchSwapF1234 searchSwapF1138),
  (searchSwapF1378, .mp 914 1114),
  (searchSwapF1381, .prop 0 searchSwapF1378 searchSwapF28 searchSwapF1378),
  (searchSwapF1380, .mp 1115 1116),
  (searchSwapF1383, .prop 0 searchSwapF1145 searchSwapF1234 searchSwapF1145),
  (searchSwapF1382, .mp 919 1118),
  (searchSwapF1386, .prop 1 searchSwapF1234 searchSwapF1109 searchSwapF1144),
  (searchSwapF1385, .mp 1119 1120),
  (searchSwapF1389, .prop 1 searchSwapF1234 searchSwapF1138 searchSwapF27),
  (searchSwapF1391, .prop 0 searchSwapF1389 searchSwapF1357 searchSwapF1389),
  (searchSwapF1390, .mp 1122 1123),
  (searchSwapF1394, .prop 1 searchSwapF1357 searchSwapF1384 searchSwapF1388),
  (searchSwapF1393, .mp 1124 1125),
  (searchSwapF1392, .mp 1121 1126),
  (searchSwapF1396, .prop 0 searchSwapF1392 searchSwapF28 searchSwapF1392),
  (searchSwapF1395, .mp 1127 1128),
  (searchSwapF1399, .prop 1 searchSwapF28 searchSwapF1357 searchSwapF1388),
  (searchSwapF1398, .mp 1129 1130),
  (searchSwapF1402, .prop 1 searchSwapF28 searchSwapF1378 searchSwapF1387),
  (searchSwapF1404, .prop 0 searchSwapF1402 searchSwapF1370 searchSwapF1402),
  (searchSwapF1403, .mp 1132 1133),
  (searchSwapF1407, .prop 1 searchSwapF1370 searchSwapF1397 searchSwapF1401),
  (searchSwapF1406, .mp 1134 1135),
  (searchSwapF1405, .mp 1131 1136),
  (searchSwapF1401, .mp 1113 1137),
  (searchSwapF1400, .mp 1117 1138),
  (searchSwapF1409, .prop 0 searchSwapF28 searchSwapF1234 searchSwapF28),
  (searchSwapF1411, .prop 0 searchSwapF1180 searchSwapF1234 searchSwapF1180),
  (searchSwapF1410, .mp 949 1141),
  (searchSwapF1413, .prop 0 searchSwapF1410 searchSwapF28 searchSwapF1410),
  (searchSwapF1412, .mp 1142 1143),
  (searchSwapF1416, .prop 1 searchSwapF1234 searchSwapF28 searchSwapF1176),
  (searchSwapF1418, .prop 0 searchSwapF1416 searchSwapF28 searchSwapF1416),
  (searchSwapF1417, .mp 1145 1146),
  (searchSwapF1421, .prop 1 searchSwapF28 searchSwapF1410 searchSwapF1415),
  (searchSwapF1420, .mp 1147 1148),
  (searchSwapF1424, .prop 1 searchSwapF28 searchSwapF1408 searchSwapF1414),
  (searchSwapF1426, .prop 0 searchSwapF1424 searchSwapF1412 searchSwapF1424),
  (searchSwapF1425, .mp 1150 1151),
  (searchSwapF1429, .prop 1 searchSwapF1412 searchSwapF1419 searchSwapF1423),
  (searchSwapF1428, .mp 1152 1153),
  (searchSwapF1427, .mp 1149 1154),
  (searchSwapF1423, .mp 1144 1155),
  (searchSwapF1422, .mp 1140 1156),
  (searchSwapF1432, .prop 1 searchSwapF1234 searchSwapF27 searchSwapF50),
  (searchSwapF1434, .prop 0 searchSwapF1432 searchSwapF28 searchSwapF1432),
  (searchSwapF1433, .mp 1158 1159),
  (searchSwapF1437, .prop 1 searchSwapF28 searchSwapF1414 searchSwapF1431),
  (searchSwapF1436, .mp 1160 1161),
  (searchSwapF1440, .prop 1 searchSwapF28 searchSwapF1387 searchSwapF1430),
  (searchSwapF1442, .prop 0 searchSwapF1440 searchSwapF1422 searchSwapF1440),
  (searchSwapF1441, .mp 1163 1164),
  (searchSwapF1445, .prop 1 searchSwapF1422 searchSwapF1435 searchSwapF1439),
  (searchSwapF1444, .mp 1165 1166),
  (searchSwapF1443, .mp 1162 1167),
  (searchSwapF1439, .mp 1157 1168),
  (searchSwapF1438, .mp 1139 1169),
  (searchSwapF1447, .prop 2 searchSwapF49 searchSwapF21 searchSwapF49),
  (searchSwapF1449, .prop 0 searchSwapF1447 searchSwapF28 searchSwapF1447),
  (searchSwapF1448, .mp 1171 1172),
  (searchSwapF1452, .prop 1 searchSwapF28 searchSwapF1430 searchSwapF1446),
  (searchSwapF1451, .mp 1173 1174),
  (searchSwapF1450, .mp 1170 1175),
  (searchSwapF1455, .prop 1 searchSwapF28 searchSwapF49 searchSwapF21),
  (searchSwapF1454, .mp 1176 1177),
  (searchSwapF1453, .mp 987 1178),
  (searchSwapF1458, .prop 1 searchSwapF28 searchSwapF21 searchSwapF50),
  (searchSwapF1457, .mp 993 1180),
  (searchSwapF1456, .mp 1179 1181),
  (searchSwapF1460, .prop 2 searchSwapF49 searchSwapF27 searchSwapF49),
  (searchSwapF1459, .mp 1182 1183),
  (searchSwapF27, .mp 471 1184)]

def searchSwapP0 : List Formula := []
def searchSwapP1 : List Formula := searchSwapP0 ++ searchSwapC0.map Prod.fst
def searchSwapP2 : List Formula := searchSwapP1 ++ searchSwapC1.map Prod.fst
def searchSwapP3 : List Formula := searchSwapP2 ++ searchSwapC2.map Prod.fst
def searchSwapP4 : List Formula := searchSwapP3 ++ searchSwapC3.map Prod.fst
def searchSwapP5 : List Formula := searchSwapP4 ++ searchSwapC4.map Prod.fst
def searchSwapP6 : List Formula := searchSwapP5 ++ searchSwapC5.map Prod.fst
def searchSwapP7 : List Formula := searchSwapP6 ++ searchSwapC6.map Prod.fst
def searchSwapP8 : List Formula := searchSwapP7 ++ searchSwapC7.map Prod.fst
def searchSwapP9 : List Formula := searchSwapP8 ++ searchSwapC8.map Prod.fst
def searchSwapP10 : List Formula := searchSwapP9 ++ searchSwapC9.map Prod.fst
def searchSwapP11 : List Formula := searchSwapP10 ++ searchSwapC10.map Prod.fst

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchSwap_ok0 : checkDeriv searchSwapP0 searchSwapC0 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchSwap_ok1 : checkDeriv searchSwapP1 searchSwapC1 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchSwap_ok2 : checkDeriv searchSwapP2 searchSwapC2 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchSwap_ok3 : checkDeriv searchSwapP3 searchSwapC3 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchSwap_ok4 : checkDeriv searchSwapP4 searchSwapC4 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchSwap_ok5 : checkDeriv searchSwapP5 searchSwapC5 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchSwap_ok6 : checkDeriv searchSwapP6 searchSwapC6 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchSwap_ok7 : checkDeriv searchSwapP7 searchSwapC7 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchSwap_ok8 : checkDeriv searchSwapP8 searchSwapC8 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchSwap_ok9 : checkDeriv searchSwapP9 searchSwapC9 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchSwap_ok10 : checkDeriv searchSwapP10 searchSwapC10 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 86 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchSwap_ok11 : checkDeriv searchSwapP11 searchSwapC11 = true := by decide +kernel

def searchSwapT11 : List (Formula × Just) := searchSwapC11
def searchSwapT10 : List (Formula × Just) := searchSwapC10 ++ searchSwapT11
def searchSwapT9 : List (Formula × Just) := searchSwapC9 ++ searchSwapT10
def searchSwapT8 : List (Formula × Just) := searchSwapC8 ++ searchSwapT9
def searchSwapT7 : List (Formula × Just) := searchSwapC7 ++ searchSwapT8
def searchSwapT6 : List (Formula × Just) := searchSwapC6 ++ searchSwapT7
def searchSwapT5 : List (Formula × Just) := searchSwapC5 ++ searchSwapT6
def searchSwapT4 : List (Formula × Just) := searchSwapC4 ++ searchSwapT5
def searchSwapT3 : List (Formula × Just) := searchSwapC3 ++ searchSwapT4
def searchSwapT2 : List (Formula × Just) := searchSwapC2 ++ searchSwapT3
def searchSwapT1 : List (Formula × Just) := searchSwapC1 ++ searchSwapT2
def searchSwapT0 : List (Formula × Just) := searchSwapC0 ++ searchSwapT1

theorem searchSwap_tail11 : checkDeriv searchSwapP11 searchSwapT11 = true := searchSwap_ok11
theorem searchSwap_tail10 : checkDeriv searchSwapP10 searchSwapT10 = true := by
  rw [searchSwapT10, checkDeriv_append, searchSwap_ok10, Bool.true_and]
  exact searchSwap_tail11
theorem searchSwap_tail9 : checkDeriv searchSwapP9 searchSwapT9 = true := by
  rw [searchSwapT9, checkDeriv_append, searchSwap_ok9, Bool.true_and]
  exact searchSwap_tail10
theorem searchSwap_tail8 : checkDeriv searchSwapP8 searchSwapT8 = true := by
  rw [searchSwapT8, checkDeriv_append, searchSwap_ok8, Bool.true_and]
  exact searchSwap_tail9
theorem searchSwap_tail7 : checkDeriv searchSwapP7 searchSwapT7 = true := by
  rw [searchSwapT7, checkDeriv_append, searchSwap_ok7, Bool.true_and]
  exact searchSwap_tail8
theorem searchSwap_tail6 : checkDeriv searchSwapP6 searchSwapT6 = true := by
  rw [searchSwapT6, checkDeriv_append, searchSwap_ok6, Bool.true_and]
  exact searchSwap_tail7
theorem searchSwap_tail5 : checkDeriv searchSwapP5 searchSwapT5 = true := by
  rw [searchSwapT5, checkDeriv_append, searchSwap_ok5, Bool.true_and]
  exact searchSwap_tail6
theorem searchSwap_tail4 : checkDeriv searchSwapP4 searchSwapT4 = true := by
  rw [searchSwapT4, checkDeriv_append, searchSwap_ok4, Bool.true_and]
  exact searchSwap_tail5
theorem searchSwap_tail3 : checkDeriv searchSwapP3 searchSwapT3 = true := by
  rw [searchSwapT3, checkDeriv_append, searchSwap_ok3, Bool.true_and]
  exact searchSwap_tail4
theorem searchSwap_tail2 : checkDeriv searchSwapP2 searchSwapT2 = true := by
  rw [searchSwapT2, checkDeriv_append, searchSwap_ok2, Bool.true_and]
  exact searchSwap_tail3
theorem searchSwap_tail1 : checkDeriv searchSwapP1 searchSwapT1 = true := by
  rw [searchSwapT1, checkDeriv_append, searchSwap_ok1, Bool.true_and]
  exact searchSwap_tail2
theorem searchSwap_tail0 : checkDeriv searchSwapP0 searchSwapT0 = true := by
  rw [searchSwapT0, checkDeriv_append, searchSwap_ok0, Bool.true_and]
  exact searchSwap_tail1

set_option maxRecDepth 100000 in
/-- The formula above, found by the search and checked by the kernel. -/
theorem searchSwap_checks : Derives searchSwapT0 searchSwapF27 :=
  ⟨searchSwap_tail0, by decide +kernel⟩

end Ant.FOL
