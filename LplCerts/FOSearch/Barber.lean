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
-- found by tools/fo_search.py: 239 lines, 308 formulas, checked in 3 chunks

def searchBarberF0 : Formula := .atom 1 [0, 0]
def searchBarberF1 : Formula := .neg searchBarberF0
def searchBarberF2 : Formula := .imp searchBarberF1 searchBarberF1
def searchBarberF3 : Formula := .imp searchBarberF1 searchBarberF2
def searchBarberF4 : Formula := .imp searchBarberF2 searchBarberF1
def searchBarberF5 : Formula := .imp searchBarberF1 searchBarberF4
def searchBarberF6 : Formula := .imp searchBarberF3 searchBarberF2
def searchBarberF7 : Formula := .imp searchBarberF5 searchBarberF6
def searchBarberF8 : Formula := .imp searchBarberF1 searchBarberF0
def searchBarberF9 : Formula := .imp searchBarberF8 searchBarberF2
def searchBarberF10 : Formula := .imp searchBarberF2 searchBarberF9
def searchBarberF11 : Formula := .imp searchBarberF1 searchBarberF8
def searchBarberF12 : Formula := .imp searchBarberF8 searchBarberF11
def searchBarberF13 : Formula := .imp searchBarberF2 searchBarberF8
def searchBarberF14 : Formula := .imp searchBarberF11 searchBarberF13
def searchBarberF15 : Formula := .imp searchBarberF8 searchBarberF14
def searchBarberF16 : Formula := .imp searchBarberF14 searchBarberF15
def searchBarberF17 : Formula := .imp searchBarberF8 searchBarberF13
def searchBarberF18 : Formula := .imp searchBarberF12 searchBarberF17
def searchBarberF19 : Formula := .imp searchBarberF15 searchBarberF18
def searchBarberF20 : Formula := .imp searchBarberF8 searchBarberF8
def searchBarberF21 : Formula := .imp searchBarberF9 searchBarberF20
def searchBarberF22 : Formula := .imp searchBarberF17 searchBarberF21
def searchBarberF23 : Formula := .atom 0 []
def searchBarberF24 : Formula := .imp searchBarberF23 searchBarberF23
def searchBarberF25 : Formula := .neg searchBarberF24
def searchBarberF26 : Formula := .neg searchBarberF25
def searchBarberF27 : Formula := .imp searchBarberF26 searchBarberF1
def searchBarberF28 : Formula := .imp searchBarberF1 searchBarberF27
def searchBarberF29 : Formula := .imp searchBarberF0 searchBarberF25
def searchBarberF30 : Formula := .imp searchBarberF27 searchBarberF29
def searchBarberF31 : Formula := .imp searchBarberF1 searchBarberF30
def searchBarberF32 : Formula := .imp searchBarberF30 searchBarberF31
def searchBarberF33 : Formula := .imp searchBarberF1 searchBarberF29
def searchBarberF34 : Formula := .imp searchBarberF28 searchBarberF33
def searchBarberF35 : Formula := .imp searchBarberF31 searchBarberF34
def searchBarberF36 : Formula := .imp searchBarberF1 searchBarberF33
def searchBarberF37 : Formula := .imp searchBarberF33 searchBarberF36
def searchBarberF38 : Formula := .imp searchBarberF8 searchBarberF36
def searchBarberF39 : Formula := .imp searchBarberF36 searchBarberF38
def searchBarberF40 : Formula := .imp searchBarberF2 searchBarberF33
def searchBarberF41 : Formula := .imp searchBarberF36 searchBarberF40
def searchBarberF42 : Formula := .imp searchBarberF8 searchBarberF41
def searchBarberF43 : Formula := .imp searchBarberF41 searchBarberF42
def searchBarberF44 : Formula := .imp searchBarberF8 searchBarberF40
def searchBarberF45 : Formula := .imp searchBarberF38 searchBarberF44
def searchBarberF46 : Formula := .imp searchBarberF42 searchBarberF45
def searchBarberF47 : Formula := .imp searchBarberF8 searchBarberF33
def searchBarberF48 : Formula := .imp searchBarberF9 searchBarberF47
def searchBarberF49 : Formula := .imp searchBarberF44 searchBarberF48
def searchBarberF50 : Formula := .imp searchBarberF1 searchBarberF25
def searchBarberF51 : Formula := .imp searchBarberF8 searchBarberF50
def searchBarberF52 : Formula := .imp searchBarberF33 searchBarberF51
def searchBarberF53 : Formula := .imp searchBarberF8 searchBarberF52
def searchBarberF54 : Formula := .imp searchBarberF52 searchBarberF53
def searchBarberF55 : Formula := .imp searchBarberF8 searchBarberF51
def searchBarberF56 : Formula := .imp searchBarberF47 searchBarberF55
def searchBarberF57 : Formula := .imp searchBarberF53 searchBarberF56
def searchBarberF58 : Formula := .imp searchBarberF20 searchBarberF51
def searchBarberF59 : Formula := .imp searchBarberF55 searchBarberF58
def searchBarberF60 : Formula := .imp searchBarberF0 searchBarberF1
def searchBarberF61 : Formula := .imp searchBarberF60 searchBarberF51
def searchBarberF62 : Formula := .imp searchBarberF51 searchBarberF61
def searchBarberF63 : Formula := .imp searchBarberF0 searchBarberF23
def searchBarberF64 : Formula := .imp searchBarberF23 searchBarberF63
def searchBarberF65 : Formula := .imp searchBarberF63 searchBarberF23
def searchBarberF66 : Formula := .imp searchBarberF23 searchBarberF65
def searchBarberF67 : Formula := .imp searchBarberF64 searchBarberF24
def searchBarberF68 : Formula := .imp searchBarberF66 searchBarberF67
def searchBarberF69 : Formula := .imp searchBarberF50 searchBarberF24
def searchBarberF70 : Formula := .imp searchBarberF24 searchBarberF69
def searchBarberF71 : Formula := .imp searchBarberF24 searchBarberF0
def searchBarberF72 : Formula := .imp searchBarberF50 searchBarberF71
def searchBarberF73 : Formula := .imp searchBarberF50 searchBarberF0
def searchBarberF74 : Formula := .imp searchBarberF69 searchBarberF73
def searchBarberF75 : Formula := .imp searchBarberF72 searchBarberF74
def searchBarberF76 : Formula := .imp searchBarberF8 searchBarberF73
def searchBarberF77 : Formula := .imp searchBarberF73 searchBarberF76
def searchBarberF78 : Formula := .imp searchBarberF60 searchBarberF76
def searchBarberF79 : Formula := .imp searchBarberF76 searchBarberF78
def searchBarberF80 : Formula := .imp searchBarberF8 searchBarberF0
def searchBarberF81 : Formula := .imp searchBarberF51 searchBarberF80
def searchBarberF82 : Formula := .imp searchBarberF76 searchBarberF81
def searchBarberF83 : Formula := .imp searchBarberF60 searchBarberF82
def searchBarberF84 : Formula := .imp searchBarberF82 searchBarberF83
def searchBarberF85 : Formula := .imp searchBarberF60 searchBarberF81
def searchBarberF86 : Formula := .imp searchBarberF78 searchBarberF85
def searchBarberF87 : Formula := .imp searchBarberF83 searchBarberF86
def searchBarberF88 : Formula := .imp searchBarberF60 searchBarberF80
def searchBarberF89 : Formula := .imp searchBarberF61 searchBarberF88
def searchBarberF90 : Formula := .imp searchBarberF85 searchBarberF89
def searchBarberF91 : Formula := .imp searchBarberF8 searchBarberF60
def searchBarberF92 : Formula := .imp searchBarberF60 searchBarberF91
def searchBarberF93 : Formula := .imp searchBarberF8 searchBarberF1
def searchBarberF94 : Formula := .imp searchBarberF80 searchBarberF93
def searchBarberF95 : Formula := .imp searchBarberF91 searchBarberF94
def searchBarberF96 : Formula := .imp searchBarberF60 searchBarberF95
def searchBarberF97 : Formula := .imp searchBarberF95 searchBarberF96
def searchBarberF98 : Formula := .imp searchBarberF60 searchBarberF94
def searchBarberF99 : Formula := .imp searchBarberF92 searchBarberF98
def searchBarberF100 : Formula := .imp searchBarberF96 searchBarberF99
def searchBarberF101 : Formula := .imp searchBarberF60 searchBarberF93
def searchBarberF102 : Formula := .imp searchBarberF88 searchBarberF101
def searchBarberF103 : Formula := .imp searchBarberF98 searchBarberF102
def searchBarberF104 : Formula := .imp searchBarberF8 searchBarberF25
def searchBarberF105 : Formula := .imp searchBarberF93 searchBarberF104
def searchBarberF106 : Formula := .imp searchBarberF51 searchBarberF105
def searchBarberF107 : Formula := .imp searchBarberF60 searchBarberF106
def searchBarberF108 : Formula := .imp searchBarberF106 searchBarberF107
def searchBarberF109 : Formula := .imp searchBarberF60 searchBarberF105
def searchBarberF110 : Formula := .imp searchBarberF61 searchBarberF109
def searchBarberF111 : Formula := .imp searchBarberF107 searchBarberF110
def searchBarberF112 : Formula := .imp searchBarberF60 searchBarberF104
def searchBarberF113 : Formula := .imp searchBarberF101 searchBarberF112
def searchBarberF114 : Formula := .imp searchBarberF109 searchBarberF113
def searchBarberF115 : Formula := .neg searchBarberF8
def searchBarberF116 : Formula := .neg searchBarberF115
def searchBarberF117 : Formula := .imp searchBarberF116 searchBarberF104
def searchBarberF118 : Formula := .imp searchBarberF104 searchBarberF117
def searchBarberF119 : Formula := .imp searchBarberF60 searchBarberF118
def searchBarberF120 : Formula := .imp searchBarberF118 searchBarberF119
def searchBarberF121 : Formula := .imp searchBarberF60 searchBarberF117
def searchBarberF122 : Formula := .imp searchBarberF112 searchBarberF121
def searchBarberF123 : Formula := .imp searchBarberF119 searchBarberF122
def searchBarberF124 : Formula := .imp searchBarberF8 searchBarberF116
def searchBarberF125 : Formula := .imp searchBarberF116 searchBarberF124
def searchBarberF126 : Formula := .neg searchBarberF124
def searchBarberF127 : Formula := .neg searchBarberF126
def searchBarberF128 : Formula := .imp searchBarberF127 searchBarberF116
def searchBarberF129 : Formula := .imp searchBarberF116 searchBarberF128
def searchBarberF130 : Formula := .imp searchBarberF115 searchBarberF126
def searchBarberF131 : Formula := .imp searchBarberF128 searchBarberF130
def searchBarberF132 : Formula := .imp searchBarberF116 searchBarberF131
def searchBarberF133 : Formula := .imp searchBarberF131 searchBarberF132
def searchBarberF134 : Formula := .imp searchBarberF116 searchBarberF130
def searchBarberF135 : Formula := .imp searchBarberF129 searchBarberF134
def searchBarberF136 : Formula := .imp searchBarberF132 searchBarberF135
def searchBarberF137 : Formula := .imp searchBarberF124 searchBarberF8
def searchBarberF138 : Formula := .imp searchBarberF130 searchBarberF137
def searchBarberF139 : Formula := .imp searchBarberF116 searchBarberF138
def searchBarberF140 : Formula := .imp searchBarberF138 searchBarberF139
def searchBarberF141 : Formula := .imp searchBarberF116 searchBarberF137
def searchBarberF142 : Formula := .imp searchBarberF134 searchBarberF141
def searchBarberF143 : Formula := .imp searchBarberF139 searchBarberF142
def searchBarberF144 : Formula := .imp searchBarberF116 searchBarberF8
def searchBarberF145 : Formula := .imp searchBarberF125 searchBarberF144
def searchBarberF146 : Formula := .imp searchBarberF141 searchBarberF145
def searchBarberF147 : Formula := .imp searchBarberF60 searchBarberF144
def searchBarberF148 : Formula := .imp searchBarberF144 searchBarberF147
def searchBarberF149 : Formula := .imp searchBarberF116 searchBarberF25
def searchBarberF150 : Formula := .imp searchBarberF144 searchBarberF149
def searchBarberF151 : Formula := .imp searchBarberF117 searchBarberF150
def searchBarberF152 : Formula := .imp searchBarberF60 searchBarberF151
def searchBarberF153 : Formula := .imp searchBarberF151 searchBarberF152
def searchBarberF154 : Formula := .imp searchBarberF60 searchBarberF150
def searchBarberF155 : Formula := .imp searchBarberF121 searchBarberF154
def searchBarberF156 : Formula := .imp searchBarberF152 searchBarberF155
def searchBarberF157 : Formula := .imp searchBarberF60 searchBarberF149
def searchBarberF158 : Formula := .imp searchBarberF147 searchBarberF157
def searchBarberF159 : Formula := .imp searchBarberF154 searchBarberF158
def searchBarberF160 : Formula := .imp searchBarberF60 searchBarberF115
def searchBarberF161 : Formula := .neg searchBarberF160
def searchBarberF162 : Formula := .imp searchBarberF161 searchBarberF157
def searchBarberF163 : Formula := .imp searchBarberF157 searchBarberF162
def searchBarberF164 : Formula := .imp searchBarberF149 searchBarberF24
def searchBarberF165 : Formula := .imp searchBarberF24 searchBarberF164
def searchBarberF166 : Formula := .imp searchBarberF24 searchBarberF115
def searchBarberF167 : Formula := .imp searchBarberF149 searchBarberF166
def searchBarberF168 : Formula := .imp searchBarberF149 searchBarberF115
def searchBarberF169 : Formula := .imp searchBarberF164 searchBarberF168
def searchBarberF170 : Formula := .imp searchBarberF167 searchBarberF169
def searchBarberF171 : Formula := .imp searchBarberF60 searchBarberF168
def searchBarberF172 : Formula := .imp searchBarberF168 searchBarberF171
def searchBarberF173 : Formula := .imp searchBarberF161 searchBarberF171
def searchBarberF174 : Formula := .imp searchBarberF171 searchBarberF173
def searchBarberF175 : Formula := .imp searchBarberF157 searchBarberF160
def searchBarberF176 : Formula := .imp searchBarberF171 searchBarberF175
def searchBarberF177 : Formula := .imp searchBarberF161 searchBarberF176
def searchBarberF178 : Formula := .imp searchBarberF176 searchBarberF177
def searchBarberF179 : Formula := .imp searchBarberF161 searchBarberF175
def searchBarberF180 : Formula := .imp searchBarberF173 searchBarberF179
def searchBarberF181 : Formula := .imp searchBarberF177 searchBarberF180
def searchBarberF182 : Formula := .imp searchBarberF161 searchBarberF160
def searchBarberF183 : Formula := .imp searchBarberF162 searchBarberF182
def searchBarberF184 : Formula := .imp searchBarberF179 searchBarberF183
def searchBarberF185 : Formula := .imp searchBarberF26 searchBarberF161
def searchBarberF186 : Formula := .imp searchBarberF161 searchBarberF185
def searchBarberF187 : Formula := .imp searchBarberF160 searchBarberF25
def searchBarberF188 : Formula := .imp searchBarberF185 searchBarberF187
def searchBarberF189 : Formula := .imp searchBarberF161 searchBarberF188
def searchBarberF190 : Formula := .imp searchBarberF188 searchBarberF189
def searchBarberF191 : Formula := .imp searchBarberF161 searchBarberF187
def searchBarberF192 : Formula := .imp searchBarberF186 searchBarberF191
def searchBarberF193 : Formula := .imp searchBarberF189 searchBarberF192
def searchBarberF194 : Formula := .imp searchBarberF161 searchBarberF25
def searchBarberF195 : Formula := .imp searchBarberF182 searchBarberF194
def searchBarberF196 : Formula := .imp searchBarberF191 searchBarberF195
def searchBarberF197 : Formula := .atom 1 [0, 1]
def searchBarberF198 : Formula := .imp searchBarberF197 searchBarberF1
def searchBarberF199 : Formula := .imp searchBarberF1 searchBarberF197
def searchBarberF200 : Formula := .neg searchBarberF199
def searchBarberF201 : Formula := .imp searchBarberF198 searchBarberF200
def searchBarberF202 : Formula := .neg searchBarberF201
def searchBarberF203 : Formula := .all searchBarberF202
def searchBarberF204 : Formula := .imp searchBarberF203 searchBarberF194
def searchBarberF205 : Formula := .imp searchBarberF194 searchBarberF204
def searchBarberF206 : Formula := .imp searchBarberF203 searchBarberF161
def searchBarberF207 : Formula := .imp searchBarberF203 searchBarberF25
def searchBarberF208 : Formula := .imp searchBarberF206 searchBarberF207
def searchBarberF209 : Formula := .imp searchBarberF204 searchBarberF208
def searchBarberF210 : Formula := .neg searchBarberF203
def searchBarberF211 : Formula := .neg searchBarberF210
def searchBarberF212 : Formula := .imp searchBarberF211 searchBarberF207
def searchBarberF213 : Formula := .imp searchBarberF207 searchBarberF212
def searchBarberF214 : Formula := .imp searchBarberF203 searchBarberF211
def searchBarberF215 : Formula := .imp searchBarberF211 searchBarberF214
def searchBarberF216 : Formula := .neg searchBarberF214
def searchBarberF217 : Formula := .neg searchBarberF216
def searchBarberF218 : Formula := .imp searchBarberF217 searchBarberF211
def searchBarberF219 : Formula := .imp searchBarberF211 searchBarberF218
def searchBarberF220 : Formula := .imp searchBarberF210 searchBarberF216
def searchBarberF221 : Formula := .imp searchBarberF218 searchBarberF220
def searchBarberF222 : Formula := .imp searchBarberF211 searchBarberF221
def searchBarberF223 : Formula := .imp searchBarberF221 searchBarberF222
def searchBarberF224 : Formula := .imp searchBarberF211 searchBarberF220
def searchBarberF225 : Formula := .imp searchBarberF219 searchBarberF224
def searchBarberF226 : Formula := .imp searchBarberF222 searchBarberF225
def searchBarberF227 : Formula := .imp searchBarberF214 searchBarberF203
def searchBarberF228 : Formula := .imp searchBarberF220 searchBarberF227
def searchBarberF229 : Formula := .imp searchBarberF211 searchBarberF228
def searchBarberF230 : Formula := .imp searchBarberF228 searchBarberF229
def searchBarberF231 : Formula := .imp searchBarberF211 searchBarberF227
def searchBarberF232 : Formula := .imp searchBarberF224 searchBarberF231
def searchBarberF233 : Formula := .imp searchBarberF229 searchBarberF232
def searchBarberF234 : Formula := .imp searchBarberF211 searchBarberF203
def searchBarberF235 : Formula := .imp searchBarberF215 searchBarberF234
def searchBarberF236 : Formula := .imp searchBarberF231 searchBarberF235
def searchBarberF237 : Formula := .imp searchBarberF211 searchBarberF25
def searchBarberF238 : Formula := .imp searchBarberF234 searchBarberF237
def searchBarberF239 : Formula := .imp searchBarberF212 searchBarberF238
def searchBarberF240 : Formula := .all searchBarberF210
def searchBarberF241 : Formula := .neg searchBarberF240
def searchBarberF242 : Formula := .imp searchBarberF241 searchBarberF237
def searchBarberF243 : Formula := .imp searchBarberF237 searchBarberF242
def searchBarberF244 : Formula := .imp searchBarberF237 searchBarberF24
def searchBarberF245 : Formula := .imp searchBarberF24 searchBarberF244
def searchBarberF246 : Formula := .imp searchBarberF24 searchBarberF210
def searchBarberF247 : Formula := .imp searchBarberF237 searchBarberF246
def searchBarberF248 : Formula := .imp searchBarberF237 searchBarberF210
def searchBarberF249 : Formula := .imp searchBarberF244 searchBarberF248
def searchBarberF250 : Formula := .imp searchBarberF247 searchBarberF249
def searchBarberF251 : Formula := .imp searchBarberF241 searchBarberF248
def searchBarberF252 : Formula := .imp searchBarberF248 searchBarberF251
def searchBarberF253 : Formula := .imp searchBarberF241 searchBarberF210
def searchBarberF254 : Formula := .imp searchBarberF242 searchBarberF253
def searchBarberF255 : Formula := .imp searchBarberF251 searchBarberF254
def searchBarberF256 : Formula := .all searchBarberF253
def searchBarberF257 : Formula := .imp searchBarberF241 searchBarberF240
def searchBarberF258 : Formula := .imp searchBarberF256 searchBarberF257
def searchBarberF259 : Formula := .imp searchBarberF26 searchBarberF241
def searchBarberF260 : Formula := .imp searchBarberF241 searchBarberF259
def searchBarberF261 : Formula := .imp searchBarberF240 searchBarberF25
def searchBarberF262 : Formula := .imp searchBarberF259 searchBarberF261
def searchBarberF263 : Formula := .imp searchBarberF241 searchBarberF262
def searchBarberF264 : Formula := .imp searchBarberF262 searchBarberF263
def searchBarberF265 : Formula := .imp searchBarberF241 searchBarberF261
def searchBarberF266 : Formula := .imp searchBarberF260 searchBarberF265
def searchBarberF267 : Formula := .imp searchBarberF263 searchBarberF266
def searchBarberF268 : Formula := .imp searchBarberF241 searchBarberF25
def searchBarberF269 : Formula := .imp searchBarberF257 searchBarberF268
def searchBarberF270 : Formula := .imp searchBarberF265 searchBarberF269
def searchBarberF271 : Formula := .neg searchBarberF241
def searchBarberF272 : Formula := .neg searchBarberF271
def searchBarberF273 : Formula := .imp searchBarberF272 searchBarberF268
def searchBarberF274 : Formula := .imp searchBarberF268 searchBarberF273
def searchBarberF275 : Formula := .imp searchBarberF241 searchBarberF272
def searchBarberF276 : Formula := .imp searchBarberF272 searchBarberF275
def searchBarberF277 : Formula := .neg searchBarberF275
def searchBarberF278 : Formula := .neg searchBarberF277
def searchBarberF279 : Formula := .imp searchBarberF278 searchBarberF272
def searchBarberF280 : Formula := .imp searchBarberF272 searchBarberF279
def searchBarberF281 : Formula := .imp searchBarberF271 searchBarberF277
def searchBarberF282 : Formula := .imp searchBarberF279 searchBarberF281
def searchBarberF283 : Formula := .imp searchBarberF272 searchBarberF282
def searchBarberF284 : Formula := .imp searchBarberF282 searchBarberF283
def searchBarberF285 : Formula := .imp searchBarberF272 searchBarberF281
def searchBarberF286 : Formula := .imp searchBarberF280 searchBarberF285
def searchBarberF287 : Formula := .imp searchBarberF283 searchBarberF286
def searchBarberF288 : Formula := .imp searchBarberF275 searchBarberF241
def searchBarberF289 : Formula := .imp searchBarberF281 searchBarberF288
def searchBarberF290 : Formula := .imp searchBarberF272 searchBarberF289
def searchBarberF291 : Formula := .imp searchBarberF289 searchBarberF290
def searchBarberF292 : Formula := .imp searchBarberF272 searchBarberF288
def searchBarberF293 : Formula := .imp searchBarberF285 searchBarberF292
def searchBarberF294 : Formula := .imp searchBarberF290 searchBarberF293
def searchBarberF295 : Formula := .imp searchBarberF272 searchBarberF241
def searchBarberF296 : Formula := .imp searchBarberF276 searchBarberF295
def searchBarberF297 : Formula := .imp searchBarberF292 searchBarberF296
def searchBarberF298 : Formula := .imp searchBarberF272 searchBarberF25
def searchBarberF299 : Formula := .imp searchBarberF295 searchBarberF298
def searchBarberF300 : Formula := .imp searchBarberF273 searchBarberF299
def searchBarberF301 : Formula := .imp searchBarberF298 searchBarberF24
def searchBarberF302 : Formula := .imp searchBarberF24 searchBarberF301
def searchBarberF303 : Formula := .imp searchBarberF24 searchBarberF271
def searchBarberF304 : Formula := .imp searchBarberF298 searchBarberF303
def searchBarberF305 : Formula := .imp searchBarberF298 searchBarberF271
def searchBarberF306 : Formula := .imp searchBarberF301 searchBarberF305
def searchBarberF307 : Formula := .imp searchBarberF304 searchBarberF306

set_option maxRecDepth 100000 in
def searchBarberC0 : List (Formula × Just) := [
  (searchBarberF3, .prop 0 searchBarberF1 searchBarberF1 searchBarberF1),
  (searchBarberF5, .prop 0 searchBarberF1 searchBarberF2 searchBarberF1),
  (searchBarberF7, .prop 1 searchBarberF1 searchBarberF2 searchBarberF1),
  (searchBarberF6, .mp 1 2),
  (searchBarberF2, .mp 0 3),
  (searchBarberF10, .prop 0 searchBarberF2 searchBarberF8 searchBarberF2),
  (searchBarberF9, .mp 4 5),
  (searchBarberF12, .prop 0 searchBarberF8 searchBarberF1 searchBarberF8),
  (searchBarberF14, .prop 1 searchBarberF1 searchBarberF1 searchBarberF0),
  (searchBarberF16, .prop 0 searchBarberF14 searchBarberF8 searchBarberF14),
  (searchBarberF15, .mp 8 9),
  (searchBarberF19, .prop 1 searchBarberF8 searchBarberF11 searchBarberF13),
  (searchBarberF18, .mp 10 11),
  (searchBarberF17, .mp 7 12),
  (searchBarberF22, .prop 1 searchBarberF8 searchBarberF2 searchBarberF8),
  (searchBarberF21, .mp 13 14),
  (searchBarberF20, .mp 6 15),
  (searchBarberF28, .prop 0 searchBarberF1 searchBarberF26 searchBarberF0),
  (searchBarberF30, .prop 2 searchBarberF0 searchBarberF25 searchBarberF0),
  (searchBarberF32, .prop 0 searchBarberF30 searchBarberF1 searchBarberF0),
  (searchBarberF31, .mp 18 19),
  (searchBarberF35, .prop 1 searchBarberF1 searchBarberF27 searchBarberF29),
  (searchBarberF34, .mp 20 21),
  (searchBarberF33, .mp 17 22),
  (searchBarberF37, .prop 0 searchBarberF33 searchBarberF1 searchBarberF33),
  (searchBarberF36, .mp 23 24),
  (searchBarberF39, .prop 0 searchBarberF36 searchBarberF8 searchBarberF36),
  (searchBarberF38, .mp 25 26),
  (searchBarberF41, .prop 1 searchBarberF1 searchBarberF1 searchBarberF29),
  (searchBarberF43, .prop 0 searchBarberF41 searchBarberF8 searchBarberF41),
  (searchBarberF42, .mp 28 29),
  (searchBarberF46, .prop 1 searchBarberF8 searchBarberF36 searchBarberF40),
  (searchBarberF45, .mp 30 31),
  (searchBarberF44, .mp 27 32),
  (searchBarberF49, .prop 1 searchBarberF8 searchBarberF2 searchBarberF33),
  (searchBarberF48, .mp 33 34),
  (searchBarberF47, .mp 6 35),
  (searchBarberF52, .prop 1 searchBarberF1 searchBarberF0 searchBarberF25),
  (searchBarberF54, .prop 0 searchBarberF52 searchBarberF8 searchBarberF52),
  (searchBarberF53, .mp 37 38),
  (searchBarberF57, .prop 1 searchBarberF8 searchBarberF33 searchBarberF51),
  (searchBarberF56, .mp 39 40),
  (searchBarberF55, .mp 36 41),
  (searchBarberF59, .prop 1 searchBarberF8 searchBarberF8 searchBarberF50),
  (searchBarberF58, .mp 42 43),
  (searchBarberF51, .mp 16 44),
  (searchBarberF62, .prop 0 searchBarberF51 searchBarberF60 searchBarberF51),
  (searchBarberF61, .mp 45 46),
  (searchBarberF64, .prop 0 searchBarberF23 searchBarberF0 searchBarberF0),
  (searchBarberF66, .prop 0 searchBarberF23 searchBarberF63 searchBarberF0),
  (searchBarberF68, .prop 1 searchBarberF23 searchBarberF63 searchBarberF23),
  (searchBarberF67, .mp 49 50),
  (searchBarberF24, .mp 48 51),
  (searchBarberF70, .prop 0 searchBarberF24 searchBarberF50 searchBarberF0),
  (searchBarberF69, .mp 52 53),
  (searchBarberF72, .prop 2 searchBarberF24 searchBarberF0 searchBarberF0),
  (searchBarberF75, .prop 1 searchBarberF50 searchBarberF24 searchBarberF0),
  (searchBarberF74, .mp 55 56),
  (searchBarberF73, .mp 54 57),
  (searchBarberF77, .prop 0 searchBarberF73 searchBarberF8 searchBarberF73),
  (searchBarberF76, .mp 58 59),
  (searchBarberF79, .prop 0 searchBarberF76 searchBarberF60 searchBarberF76),
  (searchBarberF78, .mp 60 61),
  (searchBarberF82, .prop 1 searchBarberF8 searchBarberF50 searchBarberF0),
  (searchBarberF84, .prop 0 searchBarberF82 searchBarberF60 searchBarberF82),
  (searchBarberF83, .mp 63 64),
  (searchBarberF87, .prop 1 searchBarberF60 searchBarberF76 searchBarberF81),
  (searchBarberF86, .mp 65 66),
  (searchBarberF85, .mp 62 67),
  (searchBarberF90, .prop 1 searchBarberF60 searchBarberF51 searchBarberF80),
  (searchBarberF89, .mp 68 69),
  (searchBarberF88, .mp 47 70),
  (searchBarberF92, .prop 0 searchBarberF60 searchBarberF8 searchBarberF60),
  (searchBarberF95, .prop 1 searchBarberF8 searchBarberF0 searchBarberF1),
  (searchBarberF97, .prop 0 searchBarberF95 searchBarberF60 searchBarberF95),
  (searchBarberF96, .mp 73 74),
  (searchBarberF100, .prop 1 searchBarberF60 searchBarberF91 searchBarberF94),
  (searchBarberF99, .mp 75 76),
  (searchBarberF98, .mp 72 77),
  (searchBarberF103, .prop 1 searchBarberF60 searchBarberF80 searchBarberF93),
  (searchBarberF102, .mp 78 79),
  (searchBarberF101, .mp 71 80),
  (searchBarberF106, .prop 1 searchBarberF8 searchBarberF1 searchBarberF25),
  (searchBarberF108, .prop 0 searchBarberF106 searchBarberF60 searchBarberF106),
  (searchBarberF107, .mp 82 83),
  (searchBarberF111, .prop 1 searchBarberF60 searchBarberF51 searchBarberF105),
  (searchBarberF110, .mp 84 85),
  (searchBarberF109, .mp 47 86),
  (searchBarberF114, .prop 1 searchBarberF60 searchBarberF93 searchBarberF104),
  (searchBarberF113, .mp 87 88),
  (searchBarberF112, .mp 81 89),
  (searchBarberF118, .prop 0 searchBarberF104 searchBarberF116 searchBarberF104),
  (searchBarberF120, .prop 0 searchBarberF118 searchBarberF60 searchBarberF118),
  (searchBarberF119, .mp 91 92),
  (searchBarberF123, .prop 1 searchBarberF60 searchBarberF104 searchBarberF117),
  (searchBarberF122, .mp 93 94),
  (searchBarberF121, .mp 90 95),
  (searchBarberF125, .prop 0 searchBarberF116 searchBarberF8 searchBarberF8),
  (searchBarberF129, .prop 0 searchBarberF116 searchBarberF127 searchBarberF8),
  (searchBarberF131, .prop 2 searchBarberF115 searchBarberF126 searchBarberF8)]

set_option maxRecDepth 100000 in
def searchBarberC1 : List (Formula × Just) := [
  (searchBarberF133, .prop 0 searchBarberF131 searchBarberF116 searchBarberF8),
  (searchBarberF132, .mp 99 100),
  (searchBarberF136, .prop 1 searchBarberF116 searchBarberF128 searchBarberF130),
  (searchBarberF135, .mp 101 102),
  (searchBarberF134, .mp 98 103),
  (searchBarberF138, .prop 2 searchBarberF124 searchBarberF8 searchBarberF8),
  (searchBarberF140, .prop 0 searchBarberF138 searchBarberF116 searchBarberF8),
  (searchBarberF139, .mp 105 106),
  (searchBarberF143, .prop 1 searchBarberF116 searchBarberF130 searchBarberF137),
  (searchBarberF142, .mp 107 108),
  (searchBarberF141, .mp 104 109),
  (searchBarberF146, .prop 1 searchBarberF116 searchBarberF124 searchBarberF8),
  (searchBarberF145, .mp 110 111),
  (searchBarberF144, .mp 97 112),
  (searchBarberF148, .prop 0 searchBarberF144 searchBarberF60 searchBarberF144),
  (searchBarberF147, .mp 113 114),
  (searchBarberF151, .prop 1 searchBarberF116 searchBarberF8 searchBarberF25),
  (searchBarberF153, .prop 0 searchBarberF151 searchBarberF60 searchBarberF151),
  (searchBarberF152, .mp 116 117),
  (searchBarberF156, .prop 1 searchBarberF60 searchBarberF117 searchBarberF150),
  (searchBarberF155, .mp 118 119),
  (searchBarberF154, .mp 96 120),
  (searchBarberF159, .prop 1 searchBarberF60 searchBarberF144 searchBarberF149),
  (searchBarberF158, .mp 121 122),
  (searchBarberF157, .mp 115 123),
  (searchBarberF163, .prop 0 searchBarberF157 searchBarberF161 searchBarberF157),
  (searchBarberF162, .mp 124 125),
  (searchBarberF165, .prop 0 searchBarberF24 searchBarberF149 searchBarberF115),
  (searchBarberF164, .mp 52 127),
  (searchBarberF167, .prop 2 searchBarberF24 searchBarberF115 searchBarberF115),
  (searchBarberF170, .prop 1 searchBarberF149 searchBarberF24 searchBarberF115),
  (searchBarberF169, .mp 129 130),
  (searchBarberF168, .mp 128 131),
  (searchBarberF172, .prop 0 searchBarberF168 searchBarberF60 searchBarberF168),
  (searchBarberF171, .mp 132 133),
  (searchBarberF174, .prop 0 searchBarberF171 searchBarberF161 searchBarberF171),
  (searchBarberF173, .mp 134 135),
  (searchBarberF176, .prop 1 searchBarberF60 searchBarberF149 searchBarberF115),
  (searchBarberF178, .prop 0 searchBarberF176 searchBarberF161 searchBarberF176),
  (searchBarberF177, .mp 137 138),
  (searchBarberF181, .prop 1 searchBarberF161 searchBarberF171 searchBarberF175),
  (searchBarberF180, .mp 139 140),
  (searchBarberF179, .mp 136 141),
  (searchBarberF184, .prop 1 searchBarberF161 searchBarberF157 searchBarberF160),
  (searchBarberF183, .mp 142 143),
  (searchBarberF182, .mp 126 144),
  (searchBarberF186, .prop 0 searchBarberF161 searchBarberF26 searchBarberF160),
  (searchBarberF188, .prop 2 searchBarberF160 searchBarberF25 searchBarberF160),
  (searchBarberF190, .prop 0 searchBarberF188 searchBarberF161 searchBarberF160),
  (searchBarberF189, .mp 147 148),
  (searchBarberF193, .prop 1 searchBarberF161 searchBarberF185 searchBarberF187),
  (searchBarberF192, .mp 149 150),
  (searchBarberF191, .mp 146 151),
  (searchBarberF196, .prop 1 searchBarberF161 searchBarberF160 searchBarberF25),
  (searchBarberF195, .mp 152 153),
  (searchBarberF194, .mp 145 154),
  (searchBarberF205, .prop 0 searchBarberF194 searchBarberF203 searchBarberF194),
  (searchBarberF204, .mp 155 156),
  (searchBarberF206, .allE searchBarberF202 0),
  (searchBarberF209, .prop 1 searchBarberF203 searchBarberF161 searchBarberF25),
  (searchBarberF208, .mp 157 159),
  (searchBarberF207, .mp 158 160),
  (searchBarberF213, .prop 0 searchBarberF207 searchBarberF211 searchBarberF207),
  (searchBarberF212, .mp 161 162),
  (searchBarberF215, .prop 0 searchBarberF211 searchBarberF203 searchBarberF203),
  (searchBarberF219, .prop 0 searchBarberF211 searchBarberF217 searchBarberF203),
  (searchBarberF221, .prop 2 searchBarberF210 searchBarberF216 searchBarberF203),
  (searchBarberF223, .prop 0 searchBarberF221 searchBarberF211 searchBarberF203),
  (searchBarberF222, .mp 166 167),
  (searchBarberF226, .prop 1 searchBarberF211 searchBarberF218 searchBarberF220),
  (searchBarberF225, .mp 168 169),
  (searchBarberF224, .mp 165 170),
  (searchBarberF228, .prop 2 searchBarberF214 searchBarberF203 searchBarberF203),
  (searchBarberF230, .prop 0 searchBarberF228 searchBarberF211 searchBarberF203),
  (searchBarberF229, .mp 172 173),
  (searchBarberF233, .prop 1 searchBarberF211 searchBarberF220 searchBarberF227),
  (searchBarberF232, .mp 174 175),
  (searchBarberF231, .mp 171 176),
  (searchBarberF236, .prop 1 searchBarberF211 searchBarberF214 searchBarberF203),
  (searchBarberF235, .mp 177 178),
  (searchBarberF234, .mp 164 179),
  (searchBarberF239, .prop 1 searchBarberF211 searchBarberF203 searchBarberF25),
  (searchBarberF238, .mp 163 181),
  (searchBarberF237, .mp 180 182),
  (searchBarberF243, .prop 0 searchBarberF237 searchBarberF241 searchBarberF237),
  (searchBarberF242, .mp 183 184),
  (searchBarberF245, .prop 0 searchBarberF24 searchBarberF237 searchBarberF210),
  (searchBarberF244, .mp 52 186),
  (searchBarberF247, .prop 2 searchBarberF24 searchBarberF210 searchBarberF210),
  (searchBarberF250, .prop 1 searchBarberF237 searchBarberF24 searchBarberF210),
  (searchBarberF249, .mp 188 189),
  (searchBarberF248, .mp 187 190),
  (searchBarberF252, .prop 0 searchBarberF248 searchBarberF241 searchBarberF248),
  (searchBarberF251, .mp 191 192),
  (searchBarberF255, .prop 1 searchBarberF241 searchBarberF237 searchBarberF210),
  (searchBarberF254, .mp 193 194),
  (searchBarberF253, .mp 185 195),
  (searchBarberF256, .gen 196),
  (searchBarberF258, .allD searchBarberF241 searchBarberF210),
  (searchBarberF257, .mp 197 198)]

set_option maxRecDepth 100000 in
def searchBarberC2 : List (Formula × Just) := [
  (searchBarberF260, .prop 0 searchBarberF241 searchBarberF26 searchBarberF240),
  (searchBarberF262, .prop 2 searchBarberF240 searchBarberF25 searchBarberF240),
  (searchBarberF264, .prop 0 searchBarberF262 searchBarberF241 searchBarberF240),
  (searchBarberF263, .mp 201 202),
  (searchBarberF267, .prop 1 searchBarberF241 searchBarberF259 searchBarberF261),
  (searchBarberF266, .mp 203 204),
  (searchBarberF265, .mp 200 205),
  (searchBarberF270, .prop 1 searchBarberF241 searchBarberF240 searchBarberF25),
  (searchBarberF269, .mp 206 207),
  (searchBarberF268, .mp 199 208),
  (searchBarberF274, .prop 0 searchBarberF268 searchBarberF272 searchBarberF268),
  (searchBarberF273, .mp 209 210),
  (searchBarberF276, .prop 0 searchBarberF272 searchBarberF241 searchBarberF241),
  (searchBarberF280, .prop 0 searchBarberF272 searchBarberF278 searchBarberF241),
  (searchBarberF282, .prop 2 searchBarberF271 searchBarberF277 searchBarberF241),
  (searchBarberF284, .prop 0 searchBarberF282 searchBarberF272 searchBarberF241),
  (searchBarberF283, .mp 214 215),
  (searchBarberF287, .prop 1 searchBarberF272 searchBarberF279 searchBarberF281),
  (searchBarberF286, .mp 216 217),
  (searchBarberF285, .mp 213 218),
  (searchBarberF289, .prop 2 searchBarberF275 searchBarberF241 searchBarberF241),
  (searchBarberF291, .prop 0 searchBarberF289 searchBarberF272 searchBarberF241),
  (searchBarberF290, .mp 220 221),
  (searchBarberF294, .prop 1 searchBarberF272 searchBarberF281 searchBarberF288),
  (searchBarberF293, .mp 222 223),
  (searchBarberF292, .mp 219 224),
  (searchBarberF297, .prop 1 searchBarberF272 searchBarberF275 searchBarberF241),
  (searchBarberF296, .mp 225 226),
  (searchBarberF295, .mp 212 227),
  (searchBarberF300, .prop 1 searchBarberF272 searchBarberF241 searchBarberF25),
  (searchBarberF299, .mp 211 229),
  (searchBarberF298, .mp 228 230),
  (searchBarberF302, .prop 0 searchBarberF24 searchBarberF298 searchBarberF271),
  (searchBarberF301, .mp 52 232),
  (searchBarberF304, .prop 2 searchBarberF24 searchBarberF271 searchBarberF271),
  (searchBarberF307, .prop 1 searchBarberF298 searchBarberF24 searchBarberF271),
  (searchBarberF306, .mp 234 235),
  (searchBarberF305, .mp 233 236),
  (searchBarberF271, .mp 231 237)]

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
-- the kernel evaluates the checker on 39 lines: no time limit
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
theorem searchBarber_checks : Derives searchBarberT0 searchBarberF271 :=
  ⟨searchBarber_tail0, by decide +kernel⟩

end Ant.FOL
