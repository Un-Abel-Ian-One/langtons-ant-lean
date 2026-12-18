/-
A first-order proof found by `tools/fo_search.py`:

    exists x. exists y. (P(x,y) -> forall x. forall y. P(x,y))

A proof for people, following the proof the search found (the derivation
below is a Hilbert proof of the same formula):

    We show ∃x ∃y (P(x, y) → ∀z ∀u P(z, u)). Suppose ∀x ¬(∃y (P(x, y) → ∀z ∀u P(z, u))).
    Taking an arbitrary a in ∀x ¬(∃y (P(x, y) → ∀z ∀u P(z, u))): ¬(∃x (P(a, x) → ∀y ∀z P(y, z))).
    So ∀x ¬(P(a, x) → ∀y ∀z P(y, z)).
    Taking a in ∀x ¬(P(a, x) → ∀y ∀z P(y, z)): ¬(P(a, a) → ∀x ∀y P(x, y)).
    From ¬(P(a, a) → ∀x ∀y P(x, y)): ¬∀x ∀y P(x, y).
    From ¬∀x ∀y P(x, y), take b with ¬∀x P(b, x).
    From ¬∀x P(b, x), take c with ¬P(b, c).
    Taking b in ∀x ¬(∃y (P(x, y) → ∀z ∀u P(z, u))): ¬(∃x (P(b, x) → ∀y ∀z P(y, z))).
    So ∀x ¬(P(b, x) → ∀y ∀z P(y, z)).
    Taking c in ∀x ¬(P(b, x) → ∀y ∀z P(y, z)): ¬(P(b, c) → ∀x ∀y P(x, y)).
    From ¬(P(b, c) → ∀x ∀y P(x, y)): P(b, c).
    This contradicts ¬P(b, c).
    This proves ∃x ∃y (P(x, y) → ∀z ∀u P(z, u)).

The derivation is for the checker of `Lpl/FOL.lean`; the kernel checks it in chunks
(`checkDeriv_append`). By `provable_iff_ant` (`Lpl/FOLAnt.lean`) the ant accepts it.
Generated: do not edit.
-/
import Lpl.FOL

namespace Ant.FOL
-- exists x. exists y. (P(x,y) -> forall x. forall y. P(x,y))
-- found by tools/fo_search.py: 580 lines, 754 formulas, checked in 6 chunks

def searchP35F0 : Formula := .atom 1 [5, 4]
def searchP35F1 : Formula := .neg searchP35F0
def searchP35F2 : Formula := .atom 0 []
def searchP35F3 : Formula := .imp searchP35F2 searchP35F2
def searchP35F4 : Formula := .neg searchP35F3
def searchP35F5 : Formula := .neg searchP35F4
def searchP35F6 : Formula := .imp searchP35F5 searchP35F1
def searchP35F7 : Formula := .imp searchP35F1 searchP35F6
def searchP35F8 : Formula := .imp searchP35F0 searchP35F4
def searchP35F9 : Formula := .imp searchP35F6 searchP35F8
def searchP35F10 : Formula := .imp searchP35F1 searchP35F9
def searchP35F11 : Formula := .imp searchP35F9 searchP35F10
def searchP35F12 : Formula := .imp searchP35F1 searchP35F8
def searchP35F13 : Formula := .imp searchP35F7 searchP35F12
def searchP35F14 : Formula := .imp searchP35F10 searchP35F13
def searchP35F15 : Formula := .atom 1 [1, 0]
def searchP35F16 : Formula := .all searchP35F15
def searchP35F17 : Formula := .all searchP35F16
def searchP35F18 : Formula := .imp searchP35F0 searchP35F17
def searchP35F19 : Formula := .neg searchP35F18
def searchP35F20 : Formula := .imp searchP35F19 searchP35F8
def searchP35F21 : Formula := .imp searchP35F8 searchP35F20
def searchP35F22 : Formula := .imp searchP35F1 searchP35F21
def searchP35F23 : Formula := .imp searchP35F21 searchP35F22
def searchP35F24 : Formula := .imp searchP35F1 searchP35F20
def searchP35F25 : Formula := .imp searchP35F12 searchP35F24
def searchP35F26 : Formula := .imp searchP35F22 searchP35F25
def searchP35F27 : Formula := .neg searchP35F17
def searchP35F28 : Formula := .imp searchP35F27 searchP35F1
def searchP35F29 : Formula := .imp searchP35F1 searchP35F28
def searchP35F30 : Formula := .imp searchP35F28 searchP35F18
def searchP35F31 : Formula := .imp searchP35F1 searchP35F30
def searchP35F32 : Formula := .imp searchP35F30 searchP35F31
def searchP35F33 : Formula := .imp searchP35F1 searchP35F18
def searchP35F34 : Formula := .imp searchP35F29 searchP35F33
def searchP35F35 : Formula := .imp searchP35F31 searchP35F34
def searchP35F36 : Formula := .neg searchP35F19
def searchP35F37 : Formula := .neg searchP35F36
def searchP35F38 : Formula := .imp searchP35F18 searchP35F37
def searchP35F39 : Formula := .imp searchP35F37 searchP35F38
def searchP35F40 : Formula := .neg searchP35F38
def searchP35F41 : Formula := .neg searchP35F40
def searchP35F42 : Formula := .imp searchP35F41 searchP35F37
def searchP35F43 : Formula := .imp searchP35F37 searchP35F42
def searchP35F44 : Formula := .imp searchP35F36 searchP35F40
def searchP35F45 : Formula := .imp searchP35F42 searchP35F44
def searchP35F46 : Formula := .imp searchP35F37 searchP35F45
def searchP35F47 : Formula := .imp searchP35F45 searchP35F46
def searchP35F48 : Formula := .imp searchP35F37 searchP35F44
def searchP35F49 : Formula := .imp searchP35F43 searchP35F48
def searchP35F50 : Formula := .imp searchP35F46 searchP35F49
def searchP35F51 : Formula := .imp searchP35F38 searchP35F19
def searchP35F52 : Formula := .imp searchP35F44 searchP35F51
def searchP35F53 : Formula := .imp searchP35F37 searchP35F52
def searchP35F54 : Formula := .imp searchP35F52 searchP35F53
def searchP35F55 : Formula := .imp searchP35F37 searchP35F51
def searchP35F56 : Formula := .imp searchP35F48 searchP35F55
def searchP35F57 : Formula := .imp searchP35F53 searchP35F56
def searchP35F58 : Formula := .imp searchP35F37 searchP35F19
def searchP35F59 : Formula := .imp searchP35F39 searchP35F58
def searchP35F60 : Formula := .imp searchP35F55 searchP35F59
def searchP35F61 : Formula := .imp searchP35F18 searchP35F36
def searchP35F62 : Formula := .imp searchP35F58 searchP35F61
def searchP35F63 : Formula := .imp searchP35F1 searchP35F61
def searchP35F64 : Formula := .imp searchP35F61 searchP35F63
def searchP35F65 : Formula := .imp searchP35F1 searchP35F36
def searchP35F66 : Formula := .imp searchP35F33 searchP35F65
def searchP35F67 : Formula := .imp searchP35F63 searchP35F66
def searchP35F68 : Formula := .imp searchP35F19 searchP35F0
def searchP35F69 : Formula := .imp searchP35F65 searchP35F68
def searchP35F70 : Formula := .imp searchP35F1 searchP35F68
def searchP35F71 : Formula := .imp searchP35F68 searchP35F70
def searchP35F72 : Formula := .imp searchP35F19 searchP35F4
def searchP35F73 : Formula := .imp searchP35F68 searchP35F72
def searchP35F74 : Formula := .imp searchP35F20 searchP35F73
def searchP35F75 : Formula := .imp searchP35F1 searchP35F74
def searchP35F76 : Formula := .imp searchP35F74 searchP35F75
def searchP35F77 : Formula := .imp searchP35F1 searchP35F73
def searchP35F78 : Formula := .imp searchP35F24 searchP35F77
def searchP35F79 : Formula := .imp searchP35F75 searchP35F78
def searchP35F80 : Formula := .imp searchP35F1 searchP35F72
def searchP35F81 : Formula := .imp searchP35F70 searchP35F80
def searchP35F82 : Formula := .imp searchP35F77 searchP35F81
def searchP35F83 : Formula := .atom 1 [6, 0]
def searchP35F84 : Formula := .imp searchP35F83 searchP35F17
def searchP35F85 : Formula := .neg searchP35F84
def searchP35F86 : Formula := .all searchP35F85
def searchP35F87 : Formula := .imp searchP35F86 searchP35F72
def searchP35F88 : Formula := .imp searchP35F72 searchP35F87
def searchP35F89 : Formula := .imp searchP35F1 searchP35F88
def searchP35F90 : Formula := .imp searchP35F88 searchP35F89
def searchP35F91 : Formula := .imp searchP35F1 searchP35F87
def searchP35F92 : Formula := .imp searchP35F80 searchP35F91
def searchP35F93 : Formula := .imp searchP35F89 searchP35F92
def searchP35F94 : Formula := .imp searchP35F86 searchP35F19
def searchP35F95 : Formula := .imp searchP35F86 searchP35F94
def searchP35F96 : Formula := .imp searchP35F94 searchP35F95
def searchP35F97 : Formula := .imp searchP35F1 searchP35F95
def searchP35F98 : Formula := .imp searchP35F95 searchP35F97
def searchP35F99 : Formula := .imp searchP35F86 searchP35F86
def searchP35F100 : Formula := .imp searchP35F86 searchP35F99
def searchP35F101 : Formula := .imp searchP35F99 searchP35F86
def searchP35F102 : Formula := .imp searchP35F86 searchP35F101
def searchP35F103 : Formula := .imp searchP35F100 searchP35F99
def searchP35F104 : Formula := .imp searchP35F102 searchP35F103
def searchP35F105 : Formula := .imp searchP35F1 searchP35F99
def searchP35F106 : Formula := .imp searchP35F99 searchP35F105
def searchP35F107 : Formula := .imp searchP35F99 searchP35F94
def searchP35F108 : Formula := .imp searchP35F95 searchP35F107
def searchP35F109 : Formula := .imp searchP35F1 searchP35F108
def searchP35F110 : Formula := .imp searchP35F108 searchP35F109
def searchP35F111 : Formula := .imp searchP35F1 searchP35F107
def searchP35F112 : Formula := .imp searchP35F97 searchP35F111
def searchP35F113 : Formula := .imp searchP35F109 searchP35F112
def searchP35F114 : Formula := .imp searchP35F1 searchP35F94
def searchP35F115 : Formula := .imp searchP35F105 searchP35F114
def searchP35F116 : Formula := .imp searchP35F111 searchP35F115
def searchP35F117 : Formula := .imp searchP35F86 searchP35F4
def searchP35F118 : Formula := .imp searchP35F94 searchP35F117
def searchP35F119 : Formula := .imp searchP35F87 searchP35F118
def searchP35F120 : Formula := .imp searchP35F1 searchP35F119
def searchP35F121 : Formula := .imp searchP35F119 searchP35F120
def searchP35F122 : Formula := .imp searchP35F1 searchP35F118
def searchP35F123 : Formula := .imp searchP35F91 searchP35F122
def searchP35F124 : Formula := .imp searchP35F120 searchP35F123
def searchP35F125 : Formula := .imp searchP35F1 searchP35F117
def searchP35F126 : Formula := .imp searchP35F114 searchP35F125
def searchP35F127 : Formula := .imp searchP35F122 searchP35F126
def searchP35F128 : Formula := .all searchP35F125
def searchP35F129 : Formula := .atom 1 [4, 3]
def searchP35F130 : Formula := .neg searchP35F129
def searchP35F131 : Formula := .all searchP35F117
def searchP35F132 : Formula := .imp searchP35F130 searchP35F131
def searchP35F133 : Formula := .imp searchP35F128 searchP35F132
def searchP35F134 : Formula := .atom 1 [5, 0]
def searchP35F135 : Formula := .imp searchP35F134 searchP35F17
def searchP35F136 : Formula := .neg searchP35F135
def searchP35F137 : Formula := .all searchP35F136
def searchP35F138 : Formula := .all searchP35F4
def searchP35F139 : Formula := .imp searchP35F137 searchP35F138
def searchP35F140 : Formula := .imp searchP35F131 searchP35F139
def searchP35F141 : Formula := .imp searchP35F130 searchP35F140
def searchP35F142 : Formula := .imp searchP35F140 searchP35F141
def searchP35F143 : Formula := .imp searchP35F130 searchP35F139
def searchP35F144 : Formula := .imp searchP35F132 searchP35F143
def searchP35F145 : Formula := .imp searchP35F141 searchP35F144
def searchP35F146 : Formula := .imp searchP35F128 searchP35F144
def searchP35F147 : Formula := .imp searchP35F144 searchP35F146
def searchP35F148 : Formula := .imp searchP35F128 searchP35F143
def searchP35F149 : Formula := .imp searchP35F133 searchP35F148
def searchP35F150 : Formula := .imp searchP35F146 searchP35F149
def searchP35F151 : Formula := .imp searchP35F138 searchP35F4
def searchP35F152 : Formula := .imp searchP35F137 searchP35F151
def searchP35F153 : Formula := .imp searchP35F151 searchP35F152
def searchP35F154 : Formula := .imp searchP35F130 searchP35F152
def searchP35F155 : Formula := .imp searchP35F152 searchP35F154
def searchP35F156 : Formula := .imp searchP35F137 searchP35F4
def searchP35F157 : Formula := .imp searchP35F139 searchP35F156
def searchP35F158 : Formula := .imp searchP35F152 searchP35F157
def searchP35F159 : Formula := .imp searchP35F130 searchP35F158
def searchP35F160 : Formula := .imp searchP35F158 searchP35F159
def searchP35F161 : Formula := .imp searchP35F130 searchP35F157
def searchP35F162 : Formula := .imp searchP35F154 searchP35F161
def searchP35F163 : Formula := .imp searchP35F159 searchP35F162
def searchP35F164 : Formula := .imp searchP35F130 searchP35F156
def searchP35F165 : Formula := .imp searchP35F143 searchP35F164
def searchP35F166 : Formula := .imp searchP35F161 searchP35F165
def searchP35F167 : Formula := .all searchP35F164
def searchP35F168 : Formula := .atom 1 [3, 2]
def searchP35F169 : Formula := .neg searchP35F168
def searchP35F170 : Formula := .all searchP35F156
def searchP35F171 : Formula := .imp searchP35F169 searchP35F170
def searchP35F172 : Formula := .imp searchP35F167 searchP35F171
def searchP35F173 : Formula := .atom 1 [4, 0]
def searchP35F174 : Formula := .imp searchP35F173 searchP35F17
def searchP35F175 : Formula := .neg searchP35F174
def searchP35F176 : Formula := .all searchP35F175
def searchP35F177 : Formula := .imp searchP35F176 searchP35F138
def searchP35F178 : Formula := .imp searchP35F170 searchP35F177
def searchP35F179 : Formula := .imp searchP35F169 searchP35F178
def searchP35F180 : Formula := .imp searchP35F178 searchP35F179
def searchP35F181 : Formula := .imp searchP35F169 searchP35F177
def searchP35F182 : Formula := .imp searchP35F171 searchP35F181
def searchP35F183 : Formula := .imp searchP35F179 searchP35F182
def searchP35F184 : Formula := .imp searchP35F167 searchP35F182
def searchP35F185 : Formula := .imp searchP35F182 searchP35F184
def searchP35F186 : Formula := .imp searchP35F167 searchP35F181
def searchP35F187 : Formula := .imp searchP35F172 searchP35F186
def searchP35F188 : Formula := .imp searchP35F184 searchP35F187
def searchP35F189 : Formula := .imp searchP35F176 searchP35F151
def searchP35F190 : Formula := .imp searchP35F151 searchP35F189
def searchP35F191 : Formula := .imp searchP35F169 searchP35F189
def searchP35F192 : Formula := .imp searchP35F189 searchP35F191
def searchP35F193 : Formula := .imp searchP35F176 searchP35F4
def searchP35F194 : Formula := .imp searchP35F177 searchP35F193
def searchP35F195 : Formula := .imp searchP35F189 searchP35F194
def searchP35F196 : Formula := .imp searchP35F169 searchP35F195
def searchP35F197 : Formula := .imp searchP35F195 searchP35F196
def searchP35F198 : Formula := .imp searchP35F169 searchP35F194
def searchP35F199 : Formula := .imp searchP35F191 searchP35F198
def searchP35F200 : Formula := .imp searchP35F196 searchP35F199
def searchP35F201 : Formula := .imp searchP35F169 searchP35F193
def searchP35F202 : Formula := .imp searchP35F181 searchP35F201
def searchP35F203 : Formula := .imp searchP35F198 searchP35F202
def searchP35F204 : Formula := .all searchP35F201
def searchP35F205 : Formula := .atom 1 [2, 1]
def searchP35F206 : Formula := .neg searchP35F205
def searchP35F207 : Formula := .all searchP35F193
def searchP35F208 : Formula := .imp searchP35F206 searchP35F207
def searchP35F209 : Formula := .imp searchP35F204 searchP35F208
def searchP35F210 : Formula := .atom 1 [3, 0]
def searchP35F211 : Formula := .imp searchP35F210 searchP35F17
def searchP35F212 : Formula := .neg searchP35F211
def searchP35F213 : Formula := .all searchP35F212
def searchP35F214 : Formula := .imp searchP35F213 searchP35F138
def searchP35F215 : Formula := .imp searchP35F207 searchP35F214
def searchP35F216 : Formula := .imp searchP35F206 searchP35F215
def searchP35F217 : Formula := .imp searchP35F215 searchP35F216
def searchP35F218 : Formula := .imp searchP35F206 searchP35F214
def searchP35F219 : Formula := .imp searchP35F208 searchP35F218
def searchP35F220 : Formula := .imp searchP35F216 searchP35F219
def searchP35F221 : Formula := .imp searchP35F204 searchP35F219
def searchP35F222 : Formula := .imp searchP35F219 searchP35F221
def searchP35F223 : Formula := .imp searchP35F204 searchP35F218
def searchP35F224 : Formula := .imp searchP35F209 searchP35F223
def searchP35F225 : Formula := .imp searchP35F221 searchP35F224
def searchP35F226 : Formula := .imp searchP35F213 searchP35F151
def searchP35F227 : Formula := .imp searchP35F151 searchP35F226
def searchP35F228 : Formula := .imp searchP35F206 searchP35F226
def searchP35F229 : Formula := .imp searchP35F226 searchP35F228
def searchP35F230 : Formula := .imp searchP35F213 searchP35F4
def searchP35F231 : Formula := .imp searchP35F214 searchP35F230
def searchP35F232 : Formula := .imp searchP35F226 searchP35F231
def searchP35F233 : Formula := .imp searchP35F206 searchP35F232
def searchP35F234 : Formula := .imp searchP35F232 searchP35F233
def searchP35F235 : Formula := .imp searchP35F206 searchP35F231
def searchP35F236 : Formula := .imp searchP35F228 searchP35F235
def searchP35F237 : Formula := .imp searchP35F233 searchP35F236
def searchP35F238 : Formula := .imp searchP35F206 searchP35F230
def searchP35F239 : Formula := .imp searchP35F218 searchP35F238
def searchP35F240 : Formula := .imp searchP35F235 searchP35F239
def searchP35F241 : Formula := .all searchP35F238
def searchP35F242 : Formula := .neg searchP35F15
def searchP35F243 : Formula := .all searchP35F230
def searchP35F244 : Formula := .imp searchP35F242 searchP35F243
def searchP35F245 : Formula := .imp searchP35F241 searchP35F244
def searchP35F246 : Formula := .atom 1 [2, 0]
def searchP35F247 : Formula := .imp searchP35F246 searchP35F17
def searchP35F248 : Formula := .neg searchP35F247
def searchP35F249 : Formula := .all searchP35F248
def searchP35F250 : Formula := .imp searchP35F249 searchP35F138
def searchP35F251 : Formula := .imp searchP35F243 searchP35F250
def searchP35F252 : Formula := .imp searchP35F242 searchP35F251
def searchP35F253 : Formula := .imp searchP35F251 searchP35F252
def searchP35F254 : Formula := .imp searchP35F242 searchP35F250
def searchP35F255 : Formula := .imp searchP35F244 searchP35F254
def searchP35F256 : Formula := .imp searchP35F252 searchP35F255
def searchP35F257 : Formula := .imp searchP35F241 searchP35F255
def searchP35F258 : Formula := .imp searchP35F255 searchP35F257
def searchP35F259 : Formula := .imp searchP35F241 searchP35F254
def searchP35F260 : Formula := .imp searchP35F245 searchP35F259
def searchP35F261 : Formula := .imp searchP35F257 searchP35F260
def searchP35F262 : Formula := .imp searchP35F249 searchP35F151
def searchP35F263 : Formula := .imp searchP35F151 searchP35F262
def searchP35F264 : Formula := .imp searchP35F242 searchP35F262
def searchP35F265 : Formula := .imp searchP35F262 searchP35F264
def searchP35F266 : Formula := .imp searchP35F249 searchP35F4
def searchP35F267 : Formula := .imp searchP35F250 searchP35F266
def searchP35F268 : Formula := .imp searchP35F262 searchP35F267
def searchP35F269 : Formula := .imp searchP35F242 searchP35F268
def searchP35F270 : Formula := .imp searchP35F268 searchP35F269
def searchP35F271 : Formula := .imp searchP35F242 searchP35F267
def searchP35F272 : Formula := .imp searchP35F264 searchP35F271
def searchP35F273 : Formula := .imp searchP35F269 searchP35F272
def searchP35F274 : Formula := .imp searchP35F242 searchP35F266
def searchP35F275 : Formula := .imp searchP35F254 searchP35F274
def searchP35F276 : Formula := .imp searchP35F271 searchP35F275
def searchP35F277 : Formula := .neg searchP35F249
def searchP35F278 : Formula := .neg searchP35F277
def searchP35F279 : Formula := .imp searchP35F278 searchP35F266
def searchP35F280 : Formula := .imp searchP35F266 searchP35F279
def searchP35F281 : Formula := .imp searchP35F242 searchP35F280
def searchP35F282 : Formula := .imp searchP35F280 searchP35F281
def searchP35F283 : Formula := .imp searchP35F242 searchP35F279
def searchP35F284 : Formula := .imp searchP35F274 searchP35F283
def searchP35F285 : Formula := .imp searchP35F281 searchP35F284
def searchP35F286 : Formula := .imp searchP35F249 searchP35F278
def searchP35F287 : Formula := .imp searchP35F278 searchP35F286
def searchP35F288 : Formula := .neg searchP35F286
def searchP35F289 : Formula := .neg searchP35F288
def searchP35F290 : Formula := .imp searchP35F289 searchP35F278
def searchP35F291 : Formula := .imp searchP35F278 searchP35F290
def searchP35F292 : Formula := .imp searchP35F277 searchP35F288
def searchP35F293 : Formula := .imp searchP35F290 searchP35F292
def searchP35F294 : Formula := .imp searchP35F278 searchP35F293
def searchP35F295 : Formula := .imp searchP35F293 searchP35F294
def searchP35F296 : Formula := .imp searchP35F278 searchP35F292
def searchP35F297 : Formula := .imp searchP35F291 searchP35F296
def searchP35F298 : Formula := .imp searchP35F294 searchP35F297
def searchP35F299 : Formula := .imp searchP35F286 searchP35F249
def searchP35F300 : Formula := .imp searchP35F292 searchP35F299
def searchP35F301 : Formula := .imp searchP35F278 searchP35F300
def searchP35F302 : Formula := .imp searchP35F300 searchP35F301
def searchP35F303 : Formula := .imp searchP35F278 searchP35F299
def searchP35F304 : Formula := .imp searchP35F296 searchP35F303
def searchP35F305 : Formula := .imp searchP35F301 searchP35F304
def searchP35F306 : Formula := .imp searchP35F278 searchP35F249
def searchP35F307 : Formula := .imp searchP35F287 searchP35F306
def searchP35F308 : Formula := .imp searchP35F303 searchP35F307
def searchP35F309 : Formula := .imp searchP35F242 searchP35F306
def searchP35F310 : Formula := .imp searchP35F306 searchP35F309
def searchP35F311 : Formula := .imp searchP35F278 searchP35F4
def searchP35F312 : Formula := .imp searchP35F306 searchP35F311
def searchP35F313 : Formula := .imp searchP35F279 searchP35F312
def searchP35F314 : Formula := .imp searchP35F242 searchP35F313
def searchP35F315 : Formula := .imp searchP35F313 searchP35F314
def searchP35F316 : Formula := .imp searchP35F242 searchP35F312
def searchP35F317 : Formula := .imp searchP35F283 searchP35F316
def searchP35F318 : Formula := .imp searchP35F314 searchP35F317
def searchP35F319 : Formula := .imp searchP35F242 searchP35F311
def searchP35F320 : Formula := .imp searchP35F309 searchP35F319
def searchP35F321 : Formula := .imp searchP35F316 searchP35F320
def searchP35F322 : Formula := .imp searchP35F15 searchP35F17
def searchP35F323 : Formula := .neg searchP35F322
def searchP35F324 : Formula := .all searchP35F323
def searchP35F325 : Formula := .neg searchP35F324
def searchP35F326 : Formula := .neg searchP35F325
def searchP35F327 : Formula := .all searchP35F326
def searchP35F328 : Formula := .imp searchP35F327 searchP35F319
def searchP35F329 : Formula := .imp searchP35F319 searchP35F328
def searchP35F330 : Formula := .imp searchP35F327 searchP35F278
def searchP35F331 : Formula := .imp searchP35F242 searchP35F330
def searchP35F332 : Formula := .imp searchP35F330 searchP35F331
def searchP35F333 : Formula := .imp searchP35F327 searchP35F331
def searchP35F334 : Formula := .imp searchP35F331 searchP35F333
def searchP35F335 : Formula := .imp searchP35F242 searchP35F327
def searchP35F336 : Formula := .imp searchP35F327 searchP35F335
def searchP35F337 : Formula := .imp searchP35F242 searchP35F278
def searchP35F338 : Formula := .imp searchP35F335 searchP35F337
def searchP35F339 : Formula := .imp searchP35F331 searchP35F338
def searchP35F340 : Formula := .imp searchP35F327 searchP35F339
def searchP35F341 : Formula := .imp searchP35F339 searchP35F340
def searchP35F342 : Formula := .imp searchP35F327 searchP35F338
def searchP35F343 : Formula := .imp searchP35F333 searchP35F342
def searchP35F344 : Formula := .imp searchP35F340 searchP35F343
def searchP35F345 : Formula := .imp searchP35F327 searchP35F337
def searchP35F346 : Formula := .imp searchP35F336 searchP35F345
def searchP35F347 : Formula := .imp searchP35F342 searchP35F346
def searchP35F348 : Formula := .imp searchP35F242 searchP35F4
def searchP35F349 : Formula := .imp searchP35F337 searchP35F348
def searchP35F350 : Formula := .imp searchP35F319 searchP35F349
def searchP35F351 : Formula := .imp searchP35F327 searchP35F350
def searchP35F352 : Formula := .imp searchP35F350 searchP35F351
def searchP35F353 : Formula := .imp searchP35F327 searchP35F349
def searchP35F354 : Formula := .imp searchP35F328 searchP35F353
def searchP35F355 : Formula := .imp searchP35F351 searchP35F354
def searchP35F356 : Formula := .imp searchP35F327 searchP35F348
def searchP35F357 : Formula := .imp searchP35F345 searchP35F356
def searchP35F358 : Formula := .imp searchP35F353 searchP35F357
def searchP35F359 : Formula := .all searchP35F246
def searchP35F360 : Formula := .neg searchP35F359
def searchP35F361 : Formula := .imp searchP35F360 searchP35F348
def searchP35F362 : Formula := .imp searchP35F348 searchP35F361
def searchP35F363 : Formula := .imp searchP35F327 searchP35F362
def searchP35F364 : Formula := .imp searchP35F362 searchP35F363
def searchP35F365 : Formula := .imp searchP35F327 searchP35F361
def searchP35F366 : Formula := .imp searchP35F356 searchP35F365
def searchP35F367 : Formula := .imp searchP35F363 searchP35F366
def searchP35F368 : Formula := .imp searchP35F15 searchP35F2
def searchP35F369 : Formula := .imp searchP35F2 searchP35F368
def searchP35F370 : Formula := .imp searchP35F368 searchP35F2
def searchP35F371 : Formula := .imp searchP35F2 searchP35F370
def searchP35F372 : Formula := .imp searchP35F369 searchP35F3
def searchP35F373 : Formula := .imp searchP35F371 searchP35F372
def searchP35F374 : Formula := .imp searchP35F348 searchP35F3
def searchP35F375 : Formula := .imp searchP35F3 searchP35F374
def searchP35F376 : Formula := .imp searchP35F3 searchP35F15
def searchP35F377 : Formula := .imp searchP35F348 searchP35F376
def searchP35F378 : Formula := .imp searchP35F348 searchP35F15
def searchP35F379 : Formula := .imp searchP35F374 searchP35F378
def searchP35F380 : Formula := .imp searchP35F377 searchP35F379
def searchP35F381 : Formula := .imp searchP35F360 searchP35F378
def searchP35F382 : Formula := .imp searchP35F378 searchP35F381
def searchP35F383 : Formula := .imp searchP35F327 searchP35F381
def searchP35F384 : Formula := .imp searchP35F381 searchP35F383
def searchP35F385 : Formula := .imp searchP35F360 searchP35F15
def searchP35F386 : Formula := .imp searchP35F361 searchP35F385
def searchP35F387 : Formula := .imp searchP35F381 searchP35F386
def searchP35F388 : Formula := .imp searchP35F327 searchP35F387
def searchP35F389 : Formula := .imp searchP35F387 searchP35F388
def searchP35F390 : Formula := .imp searchP35F327 searchP35F386
def searchP35F391 : Formula := .imp searchP35F383 searchP35F390
def searchP35F392 : Formula := .imp searchP35F388 searchP35F391
def searchP35F393 : Formula := .imp searchP35F327 searchP35F385
def searchP35F394 : Formula := .imp searchP35F365 searchP35F393
def searchP35F395 : Formula := .imp searchP35F390 searchP35F394
def searchP35F396 : Formula := .all searchP35F393
def searchP35F397 : Formula := .all searchP35F385
def searchP35F398 : Formula := .imp searchP35F327 searchP35F397
def searchP35F399 : Formula := .imp searchP35F396 searchP35F398
def searchP35F400 : Formula := .neg searchP35F16
def searchP35F401 : Formula := .imp searchP35F400 searchP35F16
def searchP35F402 : Formula := .imp searchP35F397 searchP35F401
def searchP35F403 : Formula := .imp searchP35F327 searchP35F402
def searchP35F404 : Formula := .imp searchP35F402 searchP35F403
def searchP35F405 : Formula := .imp searchP35F327 searchP35F401
def searchP35F406 : Formula := .imp searchP35F398 searchP35F405
def searchP35F407 : Formula := .imp searchP35F403 searchP35F406
def searchP35F408 : Formula := .imp searchP35F396 searchP35F406
def searchP35F409 : Formula := .imp searchP35F406 searchP35F408
def searchP35F410 : Formula := .imp searchP35F396 searchP35F405
def searchP35F411 : Formula := .imp searchP35F399 searchP35F410
def searchP35F412 : Formula := .imp searchP35F408 searchP35F411
def searchP35F413 : Formula := .imp searchP35F400 searchP35F400
def searchP35F414 : Formula := .imp searchP35F400 searchP35F413
def searchP35F415 : Formula := .imp searchP35F413 searchP35F400
def searchP35F416 : Formula := .imp searchP35F400 searchP35F415
def searchP35F417 : Formula := .imp searchP35F414 searchP35F413
def searchP35F418 : Formula := .imp searchP35F416 searchP35F417
def searchP35F419 : Formula := .imp searchP35F327 searchP35F413
def searchP35F420 : Formula := .imp searchP35F413 searchP35F419
def searchP35F421 : Formula := .imp searchP35F5 searchP35F400
def searchP35F422 : Formula := .imp searchP35F400 searchP35F421
def searchP35F423 : Formula := .imp searchP35F16 searchP35F4
def searchP35F424 : Formula := .imp searchP35F421 searchP35F423
def searchP35F425 : Formula := .imp searchP35F400 searchP35F424
def searchP35F426 : Formula := .imp searchP35F424 searchP35F425
def searchP35F427 : Formula := .imp searchP35F400 searchP35F423
def searchP35F428 : Formula := .imp searchP35F422 searchP35F427
def searchP35F429 : Formula := .imp searchP35F425 searchP35F428
def searchP35F430 : Formula := .imp searchP35F400 searchP35F427
def searchP35F431 : Formula := .imp searchP35F427 searchP35F430
def searchP35F432 : Formula := .imp searchP35F327 searchP35F430
def searchP35F433 : Formula := .imp searchP35F430 searchP35F432
def searchP35F434 : Formula := .imp searchP35F413 searchP35F427
def searchP35F435 : Formula := .imp searchP35F430 searchP35F434
def searchP35F436 : Formula := .imp searchP35F327 searchP35F435
def searchP35F437 : Formula := .imp searchP35F435 searchP35F436
def searchP35F438 : Formula := .imp searchP35F327 searchP35F434
def searchP35F439 : Formula := .imp searchP35F432 searchP35F438
def searchP35F440 : Formula := .imp searchP35F436 searchP35F439
def searchP35F441 : Formula := .imp searchP35F327 searchP35F427
def searchP35F442 : Formula := .imp searchP35F419 searchP35F441
def searchP35F443 : Formula := .imp searchP35F438 searchP35F442
def searchP35F444 : Formula := .imp searchP35F400 searchP35F4
def searchP35F445 : Formula := .imp searchP35F401 searchP35F444
def searchP35F446 : Formula := .imp searchP35F427 searchP35F445
def searchP35F447 : Formula := .imp searchP35F327 searchP35F446
def searchP35F448 : Formula := .imp searchP35F446 searchP35F447
def searchP35F449 : Formula := .imp searchP35F327 searchP35F445
def searchP35F450 : Formula := .imp searchP35F441 searchP35F449
def searchP35F451 : Formula := .imp searchP35F447 searchP35F450
def searchP35F452 : Formula := .imp searchP35F327 searchP35F444
def searchP35F453 : Formula := .imp searchP35F405 searchP35F452
def searchP35F454 : Formula := .imp searchP35F449 searchP35F453
def searchP35F455 : Formula := .imp searchP35F27 searchP35F444
def searchP35F456 : Formula := .imp searchP35F444 searchP35F455
def searchP35F457 : Formula := .imp searchP35F327 searchP35F456
def searchP35F458 : Formula := .imp searchP35F456 searchP35F457
def searchP35F459 : Formula := .imp searchP35F327 searchP35F455
def searchP35F460 : Formula := .imp searchP35F452 searchP35F459
def searchP35F461 : Formula := .imp searchP35F457 searchP35F460
def searchP35F462 : Formula := .imp searchP35F444 searchP35F3
def searchP35F463 : Formula := .imp searchP35F3 searchP35F462
def searchP35F464 : Formula := .imp searchP35F3 searchP35F16
def searchP35F465 : Formula := .imp searchP35F444 searchP35F464
def searchP35F466 : Formula := .imp searchP35F444 searchP35F16
def searchP35F467 : Formula := .imp searchP35F462 searchP35F466
def searchP35F468 : Formula := .imp searchP35F465 searchP35F467
def searchP35F469 : Formula := .imp searchP35F27 searchP35F466
def searchP35F470 : Formula := .imp searchP35F466 searchP35F469
def searchP35F471 : Formula := .imp searchP35F327 searchP35F469
def searchP35F472 : Formula := .imp searchP35F469 searchP35F471
def searchP35F473 : Formula := .imp searchP35F27 searchP35F16
def searchP35F474 : Formula := .imp searchP35F455 searchP35F473
def searchP35F475 : Formula := .imp searchP35F469 searchP35F474
def searchP35F476 : Formula := .imp searchP35F327 searchP35F475
def searchP35F477 : Formula := .imp searchP35F475 searchP35F476
def searchP35F478 : Formula := .imp searchP35F327 searchP35F474
def searchP35F479 : Formula := .imp searchP35F471 searchP35F478
def searchP35F480 : Formula := .imp searchP35F476 searchP35F479
def searchP35F481 : Formula := .imp searchP35F327 searchP35F473
def searchP35F482 : Formula := .imp searchP35F459 searchP35F481
def searchP35F483 : Formula := .imp searchP35F478 searchP35F482
def searchP35F484 : Formula := .all searchP35F481
def searchP35F485 : Formula := .all searchP35F473
def searchP35F486 : Formula := .imp searchP35F327 searchP35F485
def searchP35F487 : Formula := .imp searchP35F484 searchP35F486
def searchP35F488 : Formula := .imp searchP35F27 searchP35F17
def searchP35F489 : Formula := .imp searchP35F485 searchP35F488
def searchP35F490 : Formula := .imp searchP35F327 searchP35F489
def searchP35F491 : Formula := .imp searchP35F489 searchP35F490
def searchP35F492 : Formula := .imp searchP35F327 searchP35F488
def searchP35F493 : Formula := .imp searchP35F486 searchP35F492
def searchP35F494 : Formula := .imp searchP35F490 searchP35F493
def searchP35F495 : Formula := .imp searchP35F484 searchP35F493
def searchP35F496 : Formula := .imp searchP35F493 searchP35F495
def searchP35F497 : Formula := .imp searchP35F484 searchP35F492
def searchP35F498 : Formula := .imp searchP35F487 searchP35F497
def searchP35F499 : Formula := .imp searchP35F495 searchP35F498
def searchP35F500 : Formula := .imp searchP35F27 searchP35F27
def searchP35F501 : Formula := .imp searchP35F27 searchP35F500
def searchP35F502 : Formula := .imp searchP35F500 searchP35F27
def searchP35F503 : Formula := .imp searchP35F27 searchP35F502
def searchP35F504 : Formula := .imp searchP35F501 searchP35F500
def searchP35F505 : Formula := .imp searchP35F503 searchP35F504
def searchP35F506 : Formula := .imp searchP35F327 searchP35F500
def searchP35F507 : Formula := .imp searchP35F500 searchP35F506
def searchP35F508 : Formula := .imp searchP35F5 searchP35F27
def searchP35F509 : Formula := .imp searchP35F27 searchP35F508
def searchP35F510 : Formula := .imp searchP35F17 searchP35F4
def searchP35F511 : Formula := .imp searchP35F508 searchP35F510
def searchP35F512 : Formula := .imp searchP35F27 searchP35F511
def searchP35F513 : Formula := .imp searchP35F511 searchP35F512
def searchP35F514 : Formula := .imp searchP35F27 searchP35F510
def searchP35F515 : Formula := .imp searchP35F509 searchP35F514
def searchP35F516 : Formula := .imp searchP35F512 searchP35F515
def searchP35F517 : Formula := .imp searchP35F27 searchP35F514
def searchP35F518 : Formula := .imp searchP35F514 searchP35F517
def searchP35F519 : Formula := .imp searchP35F327 searchP35F517
def searchP35F520 : Formula := .imp searchP35F517 searchP35F519
def searchP35F521 : Formula := .imp searchP35F500 searchP35F514
def searchP35F522 : Formula := .imp searchP35F517 searchP35F521
def searchP35F523 : Formula := .imp searchP35F327 searchP35F522
def searchP35F524 : Formula := .imp searchP35F522 searchP35F523
def searchP35F525 : Formula := .imp searchP35F327 searchP35F521
def searchP35F526 : Formula := .imp searchP35F519 searchP35F525
def searchP35F527 : Formula := .imp searchP35F523 searchP35F526
def searchP35F528 : Formula := .imp searchP35F327 searchP35F514
def searchP35F529 : Formula := .imp searchP35F506 searchP35F528
def searchP35F530 : Formula := .imp searchP35F525 searchP35F529
def searchP35F531 : Formula := .imp searchP35F27 searchP35F4
def searchP35F532 : Formula := .imp searchP35F488 searchP35F531
def searchP35F533 : Formula := .imp searchP35F514 searchP35F532
def searchP35F534 : Formula := .imp searchP35F327 searchP35F533
def searchP35F535 : Formula := .imp searchP35F533 searchP35F534
def searchP35F536 : Formula := .imp searchP35F327 searchP35F532
def searchP35F537 : Formula := .imp searchP35F528 searchP35F536
def searchP35F538 : Formula := .imp searchP35F534 searchP35F537
def searchP35F539 : Formula := .imp searchP35F327 searchP35F531
def searchP35F540 : Formula := .imp searchP35F492 searchP35F539
def searchP35F541 : Formula := .imp searchP35F536 searchP35F540
def searchP35F542 : Formula := .atom 1 [0, 0]
def searchP35F543 : Formula := .imp searchP35F542 searchP35F17
def searchP35F544 : Formula := .neg searchP35F543
def searchP35F545 : Formula := .imp searchP35F544 searchP35F531
def searchP35F546 : Formula := .imp searchP35F531 searchP35F545
def searchP35F547 : Formula := .imp searchP35F327 searchP35F546
def searchP35F548 : Formula := .imp searchP35F546 searchP35F547
def searchP35F549 : Formula := .imp searchP35F327 searchP35F545
def searchP35F550 : Formula := .imp searchP35F539 searchP35F549
def searchP35F551 : Formula := .imp searchP35F547 searchP35F550
def searchP35F552 : Formula := .neg searchP35F27
def searchP35F553 : Formula := .imp searchP35F17 searchP35F552
def searchP35F554 : Formula := .imp searchP35F552 searchP35F553
def searchP35F555 : Formula := .neg searchP35F553
def searchP35F556 : Formula := .neg searchP35F555
def searchP35F557 : Formula := .imp searchP35F556 searchP35F552
def searchP35F558 : Formula := .imp searchP35F552 searchP35F557
def searchP35F559 : Formula := .imp searchP35F27 searchP35F555
def searchP35F560 : Formula := .imp searchP35F557 searchP35F559
def searchP35F561 : Formula := .imp searchP35F552 searchP35F560
def searchP35F562 : Formula := .imp searchP35F560 searchP35F561
def searchP35F563 : Formula := .imp searchP35F552 searchP35F559
def searchP35F564 : Formula := .imp searchP35F558 searchP35F563
def searchP35F565 : Formula := .imp searchP35F561 searchP35F564
def searchP35F566 : Formula := .imp searchP35F553 searchP35F17
def searchP35F567 : Formula := .imp searchP35F559 searchP35F566
def searchP35F568 : Formula := .imp searchP35F552 searchP35F567
def searchP35F569 : Formula := .imp searchP35F567 searchP35F568
def searchP35F570 : Formula := .imp searchP35F552 searchP35F566
def searchP35F571 : Formula := .imp searchP35F563 searchP35F570
def searchP35F572 : Formula := .imp searchP35F568 searchP35F571
def searchP35F573 : Formula := .imp searchP35F552 searchP35F17
def searchP35F574 : Formula := .imp searchP35F554 searchP35F573
def searchP35F575 : Formula := .imp searchP35F570 searchP35F574
def searchP35F576 : Formula := .imp searchP35F17 searchP35F543
def searchP35F577 : Formula := .neg searchP35F544
def searchP35F578 : Formula := .neg searchP35F577
def searchP35F579 : Formula := .imp searchP35F543 searchP35F578
def searchP35F580 : Formula := .imp searchP35F578 searchP35F579
def searchP35F581 : Formula := .neg searchP35F579
def searchP35F582 : Formula := .neg searchP35F581
def searchP35F583 : Formula := .imp searchP35F582 searchP35F578
def searchP35F584 : Formula := .imp searchP35F578 searchP35F583
def searchP35F585 : Formula := .imp searchP35F577 searchP35F581
def searchP35F586 : Formula := .imp searchP35F583 searchP35F585
def searchP35F587 : Formula := .imp searchP35F578 searchP35F586
def searchP35F588 : Formula := .imp searchP35F586 searchP35F587
def searchP35F589 : Formula := .imp searchP35F578 searchP35F585
def searchP35F590 : Formula := .imp searchP35F584 searchP35F589
def searchP35F591 : Formula := .imp searchP35F587 searchP35F590
def searchP35F592 : Formula := .imp searchP35F579 searchP35F544
def searchP35F593 : Formula := .imp searchP35F585 searchP35F592
def searchP35F594 : Formula := .imp searchP35F578 searchP35F593
def searchP35F595 : Formula := .imp searchP35F593 searchP35F594
def searchP35F596 : Formula := .imp searchP35F578 searchP35F592
def searchP35F597 : Formula := .imp searchP35F589 searchP35F596
def searchP35F598 : Formula := .imp searchP35F594 searchP35F597
def searchP35F599 : Formula := .imp searchP35F578 searchP35F544
def searchP35F600 : Formula := .imp searchP35F580 searchP35F599
def searchP35F601 : Formula := .imp searchP35F596 searchP35F600
def searchP35F602 : Formula := .imp searchP35F543 searchP35F577
def searchP35F603 : Formula := .imp searchP35F599 searchP35F602
def searchP35F604 : Formula := .imp searchP35F552 searchP35F576
def searchP35F605 : Formula := .imp searchP35F576 searchP35F604
def searchP35F606 : Formula := .imp searchP35F552 searchP35F543
def searchP35F607 : Formula := .imp searchP35F573 searchP35F606
def searchP35F608 : Formula := .imp searchP35F604 searchP35F607
def searchP35F609 : Formula := .imp searchP35F552 searchP35F602
def searchP35F610 : Formula := .imp searchP35F602 searchP35F609
def searchP35F611 : Formula := .imp searchP35F552 searchP35F577
def searchP35F612 : Formula := .imp searchP35F606 searchP35F611
def searchP35F613 : Formula := .imp searchP35F609 searchP35F612
def searchP35F614 : Formula := .imp searchP35F544 searchP35F27
def searchP35F615 : Formula := .imp searchP35F611 searchP35F614
def searchP35F616 : Formula := .imp searchP35F327 searchP35F614
def searchP35F617 : Formula := .imp searchP35F614 searchP35F616
def searchP35F618 : Formula := .imp searchP35F544 searchP35F4
def searchP35F619 : Formula := .imp searchP35F614 searchP35F618
def searchP35F620 : Formula := .imp searchP35F545 searchP35F619
def searchP35F621 : Formula := .imp searchP35F327 searchP35F620
def searchP35F622 : Formula := .imp searchP35F620 searchP35F621
def searchP35F623 : Formula := .imp searchP35F327 searchP35F619
def searchP35F624 : Formula := .imp searchP35F549 searchP35F623
def searchP35F625 : Formula := .imp searchP35F621 searchP35F624
def searchP35F626 : Formula := .imp searchP35F327 searchP35F618
def searchP35F627 : Formula := .imp searchP35F616 searchP35F626
def searchP35F628 : Formula := .imp searchP35F623 searchP35F627
def searchP35F629 : Formula := .imp searchP35F324 searchP35F618
def searchP35F630 : Formula := .imp searchP35F618 searchP35F629
def searchP35F631 : Formula := .imp searchP35F327 searchP35F630
def searchP35F632 : Formula := .imp searchP35F630 searchP35F631
def searchP35F633 : Formula := .imp searchP35F327 searchP35F629
def searchP35F634 : Formula := .imp searchP35F626 searchP35F633
def searchP35F635 : Formula := .imp searchP35F631 searchP35F634
def searchP35F636 : Formula := .imp searchP35F324 searchP35F544
def searchP35F637 : Formula := .imp searchP35F324 searchP35F636
def searchP35F638 : Formula := .imp searchP35F636 searchP35F637
def searchP35F639 : Formula := .imp searchP35F327 searchP35F637
def searchP35F640 : Formula := .imp searchP35F637 searchP35F639
def searchP35F641 : Formula := .imp searchP35F324 searchP35F324
def searchP35F642 : Formula := .imp searchP35F324 searchP35F641
def searchP35F643 : Formula := .imp searchP35F641 searchP35F324
def searchP35F644 : Formula := .imp searchP35F324 searchP35F643
def searchP35F645 : Formula := .imp searchP35F642 searchP35F641
def searchP35F646 : Formula := .imp searchP35F644 searchP35F645
def searchP35F647 : Formula := .imp searchP35F327 searchP35F641
def searchP35F648 : Formula := .imp searchP35F641 searchP35F647
def searchP35F649 : Formula := .imp searchP35F641 searchP35F636
def searchP35F650 : Formula := .imp searchP35F637 searchP35F649
def searchP35F651 : Formula := .imp searchP35F327 searchP35F650
def searchP35F652 : Formula := .imp searchP35F650 searchP35F651
def searchP35F653 : Formula := .imp searchP35F327 searchP35F649
def searchP35F654 : Formula := .imp searchP35F639 searchP35F653
def searchP35F655 : Formula := .imp searchP35F651 searchP35F654
def searchP35F656 : Formula := .imp searchP35F327 searchP35F636
def searchP35F657 : Formula := .imp searchP35F647 searchP35F656
def searchP35F658 : Formula := .imp searchP35F653 searchP35F657
def searchP35F659 : Formula := .imp searchP35F324 searchP35F4
def searchP35F660 : Formula := .imp searchP35F636 searchP35F659
def searchP35F661 : Formula := .imp searchP35F629 searchP35F660
def searchP35F662 : Formula := .imp searchP35F327 searchP35F661
def searchP35F663 : Formula := .imp searchP35F661 searchP35F662
def searchP35F664 : Formula := .imp searchP35F327 searchP35F660
def searchP35F665 : Formula := .imp searchP35F633 searchP35F664
def searchP35F666 : Formula := .imp searchP35F662 searchP35F665
def searchP35F667 : Formula := .imp searchP35F327 searchP35F659
def searchP35F668 : Formula := .imp searchP35F656 searchP35F667
def searchP35F669 : Formula := .imp searchP35F664 searchP35F668
def searchP35F670 : Formula := .imp searchP35F326 searchP35F659
def searchP35F671 : Formula := .imp searchP35F659 searchP35F670
def searchP35F672 : Formula := .imp searchP35F327 searchP35F671
def searchP35F673 : Formula := .imp searchP35F671 searchP35F672
def searchP35F674 : Formula := .imp searchP35F327 searchP35F670
def searchP35F675 : Formula := .imp searchP35F667 searchP35F674
def searchP35F676 : Formula := .imp searchP35F672 searchP35F675
def searchP35F677 : Formula := .imp searchP35F324 searchP35F326
def searchP35F678 : Formula := .imp searchP35F326 searchP35F677
def searchP35F679 : Formula := .neg searchP35F677
def searchP35F680 : Formula := .neg searchP35F679
def searchP35F681 : Formula := .imp searchP35F680 searchP35F326
def searchP35F682 : Formula := .imp searchP35F326 searchP35F681
def searchP35F683 : Formula := .imp searchP35F325 searchP35F679
def searchP35F684 : Formula := .imp searchP35F681 searchP35F683
def searchP35F685 : Formula := .imp searchP35F326 searchP35F684
def searchP35F686 : Formula := .imp searchP35F684 searchP35F685
def searchP35F687 : Formula := .imp searchP35F326 searchP35F683
def searchP35F688 : Formula := .imp searchP35F682 searchP35F687
def searchP35F689 : Formula := .imp searchP35F685 searchP35F688
def searchP35F690 : Formula := .imp searchP35F677 searchP35F324
def searchP35F691 : Formula := .imp searchP35F683 searchP35F690
def searchP35F692 : Formula := .imp searchP35F326 searchP35F691
def searchP35F693 : Formula := .imp searchP35F691 searchP35F692
def searchP35F694 : Formula := .imp searchP35F326 searchP35F690
def searchP35F695 : Formula := .imp searchP35F687 searchP35F694
def searchP35F696 : Formula := .imp searchP35F692 searchP35F695
def searchP35F697 : Formula := .imp searchP35F326 searchP35F324
def searchP35F698 : Formula := .imp searchP35F678 searchP35F697
def searchP35F699 : Formula := .imp searchP35F694 searchP35F698
def searchP35F700 : Formula := .imp searchP35F327 searchP35F697
def searchP35F701 : Formula := .imp searchP35F697 searchP35F700
def searchP35F702 : Formula := .imp searchP35F326 searchP35F4
def searchP35F703 : Formula := .imp searchP35F697 searchP35F702
def searchP35F704 : Formula := .imp searchP35F670 searchP35F703
def searchP35F705 : Formula := .imp searchP35F327 searchP35F704
def searchP35F706 : Formula := .imp searchP35F704 searchP35F705
def searchP35F707 : Formula := .imp searchP35F327 searchP35F703
def searchP35F708 : Formula := .imp searchP35F674 searchP35F707
def searchP35F709 : Formula := .imp searchP35F705 searchP35F708
def searchP35F710 : Formula := .imp searchP35F327 searchP35F702
def searchP35F711 : Formula := .imp searchP35F700 searchP35F710
def searchP35F712 : Formula := .imp searchP35F707 searchP35F711
def searchP35F713 : Formula := .imp searchP35F327 searchP35F326
def searchP35F714 : Formula := .imp searchP35F327 searchP35F4
def searchP35F715 : Formula := .imp searchP35F713 searchP35F714
def searchP35F716 : Formula := .imp searchP35F710 searchP35F715
def searchP35F717 : Formula := .neg searchP35F327
def searchP35F718 : Formula := .neg searchP35F717
def searchP35F719 : Formula := .imp searchP35F718 searchP35F714
def searchP35F720 : Formula := .imp searchP35F714 searchP35F719
def searchP35F721 : Formula := .imp searchP35F327 searchP35F718
def searchP35F722 : Formula := .imp searchP35F718 searchP35F721
def searchP35F723 : Formula := .neg searchP35F721
def searchP35F724 : Formula := .neg searchP35F723
def searchP35F725 : Formula := .imp searchP35F724 searchP35F718
def searchP35F726 : Formula := .imp searchP35F718 searchP35F725
def searchP35F727 : Formula := .imp searchP35F717 searchP35F723
def searchP35F728 : Formula := .imp searchP35F725 searchP35F727
def searchP35F729 : Formula := .imp searchP35F718 searchP35F728
def searchP35F730 : Formula := .imp searchP35F728 searchP35F729
def searchP35F731 : Formula := .imp searchP35F718 searchP35F727
def searchP35F732 : Formula := .imp searchP35F726 searchP35F731
def searchP35F733 : Formula := .imp searchP35F729 searchP35F732
def searchP35F734 : Formula := .imp searchP35F721 searchP35F327
def searchP35F735 : Formula := .imp searchP35F727 searchP35F734
def searchP35F736 : Formula := .imp searchP35F718 searchP35F735
def searchP35F737 : Formula := .imp searchP35F735 searchP35F736
def searchP35F738 : Formula := .imp searchP35F718 searchP35F734
def searchP35F739 : Formula := .imp searchP35F731 searchP35F738
def searchP35F740 : Formula := .imp searchP35F736 searchP35F739
def searchP35F741 : Formula := .imp searchP35F718 searchP35F327
def searchP35F742 : Formula := .imp searchP35F722 searchP35F741
def searchP35F743 : Formula := .imp searchP35F738 searchP35F742
def searchP35F744 : Formula := .imp searchP35F718 searchP35F4
def searchP35F745 : Formula := .imp searchP35F741 searchP35F744
def searchP35F746 : Formula := .imp searchP35F719 searchP35F745
def searchP35F747 : Formula := .imp searchP35F744 searchP35F3
def searchP35F748 : Formula := .imp searchP35F3 searchP35F747
def searchP35F749 : Formula := .imp searchP35F3 searchP35F717
def searchP35F750 : Formula := .imp searchP35F744 searchP35F749
def searchP35F751 : Formula := .imp searchP35F744 searchP35F717
def searchP35F752 : Formula := .imp searchP35F747 searchP35F751
def searchP35F753 : Formula := .imp searchP35F750 searchP35F752

set_option maxRecDepth 100000 in
def searchP35C0 : List (Formula × Just) := [
  (searchP35F7, .prop 0 searchP35F1 searchP35F5 searchP35F0),
  (searchP35F9, .prop 2 searchP35F0 searchP35F4 searchP35F0),
  (searchP35F11, .prop 0 searchP35F9 searchP35F1 searchP35F0),
  (searchP35F10, .mp 1 2),
  (searchP35F14, .prop 1 searchP35F1 searchP35F6 searchP35F8),
  (searchP35F13, .mp 3 4),
  (searchP35F12, .mp 0 5),
  (searchP35F21, .prop 0 searchP35F8 searchP35F19 searchP35F8),
  (searchP35F23, .prop 0 searchP35F21 searchP35F1 searchP35F21),
  (searchP35F22, .mp 7 8),
  (searchP35F26, .prop 1 searchP35F1 searchP35F8 searchP35F20),
  (searchP35F25, .mp 9 10),
  (searchP35F24, .mp 6 11),
  (searchP35F29, .prop 0 searchP35F1 searchP35F27 searchP35F0),
  (searchP35F30, .prop 2 searchP35F0 searchP35F17 searchP35F0),
  (searchP35F32, .prop 0 searchP35F30 searchP35F1 searchP35F0),
  (searchP35F31, .mp 14 15),
  (searchP35F35, .prop 1 searchP35F1 searchP35F28 searchP35F18),
  (searchP35F34, .mp 16 17),
  (searchP35F33, .mp 13 18),
  (searchP35F39, .prop 0 searchP35F37 searchP35F18 searchP35F18),
  (searchP35F43, .prop 0 searchP35F37 searchP35F41 searchP35F18),
  (searchP35F45, .prop 2 searchP35F36 searchP35F40 searchP35F18),
  (searchP35F47, .prop 0 searchP35F45 searchP35F37 searchP35F18),
  (searchP35F46, .mp 22 23),
  (searchP35F50, .prop 1 searchP35F37 searchP35F42 searchP35F44),
  (searchP35F49, .mp 24 25),
  (searchP35F48, .mp 21 26),
  (searchP35F52, .prop 2 searchP35F38 searchP35F19 searchP35F18),
  (searchP35F54, .prop 0 searchP35F52 searchP35F37 searchP35F18),
  (searchP35F53, .mp 28 29),
  (searchP35F57, .prop 1 searchP35F37 searchP35F44 searchP35F51),
  (searchP35F56, .mp 30 31),
  (searchP35F55, .mp 27 32),
  (searchP35F60, .prop 1 searchP35F37 searchP35F38 searchP35F19),
  (searchP35F59, .mp 33 34),
  (searchP35F58, .mp 20 35),
  (searchP35F62, .prop 2 searchP35F18 searchP35F36 searchP35F18),
  (searchP35F61, .mp 36 37),
  (searchP35F64, .prop 0 searchP35F61 searchP35F1 searchP35F61),
  (searchP35F63, .mp 38 39),
  (searchP35F67, .prop 1 searchP35F1 searchP35F18 searchP35F36),
  (searchP35F66, .mp 40 41),
  (searchP35F65, .mp 19 42),
  (searchP35F69, .prop 2 searchP35F19 searchP35F0 searchP35F19),
  (searchP35F68, .mp 43 44),
  (searchP35F71, .prop 0 searchP35F68 searchP35F1 searchP35F68),
  (searchP35F70, .mp 45 46),
  (searchP35F74, .prop 1 searchP35F19 searchP35F0 searchP35F4),
  (searchP35F76, .prop 0 searchP35F74 searchP35F1 searchP35F74),
  (searchP35F75, .mp 48 49),
  (searchP35F79, .prop 1 searchP35F1 searchP35F20 searchP35F73),
  (searchP35F78, .mp 50 51),
  (searchP35F77, .mp 12 52),
  (searchP35F82, .prop 1 searchP35F1 searchP35F68 searchP35F72),
  (searchP35F81, .mp 53 54),
  (searchP35F80, .mp 47 55),
  (searchP35F88, .prop 0 searchP35F72 searchP35F86 searchP35F72),
  (searchP35F90, .prop 0 searchP35F88 searchP35F1 searchP35F88),
  (searchP35F89, .mp 57 58),
  (searchP35F93, .prop 1 searchP35F1 searchP35F72 searchP35F87),
  (searchP35F92, .mp 59 60),
  (searchP35F91, .mp 56 61),
  (searchP35F94, .allE searchP35F85 4),
  (searchP35F96, .prop 0 searchP35F94 searchP35F86 searchP35F94),
  (searchP35F95, .mp 63 64),
  (searchP35F98, .prop 0 searchP35F95 searchP35F1 searchP35F95),
  (searchP35F97, .mp 65 66),
  (searchP35F100, .prop 0 searchP35F86 searchP35F86 searchP35F86),
  (searchP35F102, .prop 0 searchP35F86 searchP35F99 searchP35F86),
  (searchP35F104, .prop 1 searchP35F86 searchP35F99 searchP35F86),
  (searchP35F103, .mp 69 70),
  (searchP35F99, .mp 68 71),
  (searchP35F106, .prop 0 searchP35F99 searchP35F1 searchP35F99),
  (searchP35F105, .mp 72 73),
  (searchP35F108, .prop 1 searchP35F86 searchP35F86 searchP35F19),
  (searchP35F110, .prop 0 searchP35F108 searchP35F1 searchP35F108),
  (searchP35F109, .mp 75 76),
  (searchP35F113, .prop 1 searchP35F1 searchP35F95 searchP35F107),
  (searchP35F112, .mp 77 78),
  (searchP35F111, .mp 67 79),
  (searchP35F116, .prop 1 searchP35F1 searchP35F99 searchP35F94),
  (searchP35F115, .mp 80 81),
  (searchP35F114, .mp 74 82),
  (searchP35F119, .prop 1 searchP35F86 searchP35F19 searchP35F4),
  (searchP35F121, .prop 0 searchP35F119 searchP35F1 searchP35F119),
  (searchP35F120, .mp 84 85),
  (searchP35F124, .prop 1 searchP35F1 searchP35F87 searchP35F118),
  (searchP35F123, .mp 86 87),
  (searchP35F122, .mp 62 88),
  (searchP35F127, .prop 1 searchP35F1 searchP35F94 searchP35F117),
  (searchP35F126, .mp 89 90),
  (searchP35F125, .mp 83 91),
  (searchP35F128, .gen 92),
  (searchP35F133, .allD searchP35F130 searchP35F117),
  (searchP35F140, .allD searchP35F137 searchP35F4),
  (searchP35F142, .prop 0 searchP35F140 searchP35F130 searchP35F140),
  (searchP35F141, .mp 95 96),
  (searchP35F145, .prop 1 searchP35F130 searchP35F131 searchP35F139),
  (searchP35F144, .mp 97 98)]

set_option maxRecDepth 100000 in
def searchP35C1 : List (Formula × Just) := [
  (searchP35F147, .prop 0 searchP35F144 searchP35F128 searchP35F144),
  (searchP35F146, .mp 99 100),
  (searchP35F150, .prop 1 searchP35F128 searchP35F132 searchP35F143),
  (searchP35F149, .mp 101 102),
  (searchP35F148, .mp 94 103),
  (searchP35F143, .mp 93 104),
  (searchP35F151, .allE searchP35F4 0),
  (searchP35F153, .prop 0 searchP35F151 searchP35F137 searchP35F151),
  (searchP35F152, .mp 106 107),
  (searchP35F155, .prop 0 searchP35F152 searchP35F130 searchP35F152),
  (searchP35F154, .mp 108 109),
  (searchP35F158, .prop 1 searchP35F137 searchP35F138 searchP35F4),
  (searchP35F160, .prop 0 searchP35F158 searchP35F130 searchP35F158),
  (searchP35F159, .mp 111 112),
  (searchP35F163, .prop 1 searchP35F130 searchP35F152 searchP35F157),
  (searchP35F162, .mp 113 114),
  (searchP35F161, .mp 110 115),
  (searchP35F166, .prop 1 searchP35F130 searchP35F139 searchP35F156),
  (searchP35F165, .mp 116 117),
  (searchP35F164, .mp 105 118),
  (searchP35F167, .gen 119),
  (searchP35F172, .allD searchP35F169 searchP35F156),
  (searchP35F178, .allD searchP35F176 searchP35F4),
  (searchP35F180, .prop 0 searchP35F178 searchP35F169 searchP35F178),
  (searchP35F179, .mp 122 123),
  (searchP35F183, .prop 1 searchP35F169 searchP35F170 searchP35F177),
  (searchP35F182, .mp 124 125),
  (searchP35F185, .prop 0 searchP35F182 searchP35F167 searchP35F182),
  (searchP35F184, .mp 126 127),
  (searchP35F188, .prop 1 searchP35F167 searchP35F171 searchP35F181),
  (searchP35F187, .mp 128 129),
  (searchP35F186, .mp 121 130),
  (searchP35F181, .mp 120 131),
  (searchP35F190, .prop 0 searchP35F151 searchP35F176 searchP35F151),
  (searchP35F189, .mp 106 133),
  (searchP35F192, .prop 0 searchP35F189 searchP35F169 searchP35F189),
  (searchP35F191, .mp 134 135),
  (searchP35F195, .prop 1 searchP35F176 searchP35F138 searchP35F4),
  (searchP35F197, .prop 0 searchP35F195 searchP35F169 searchP35F195),
  (searchP35F196, .mp 137 138),
  (searchP35F200, .prop 1 searchP35F169 searchP35F189 searchP35F194),
  (searchP35F199, .mp 139 140),
  (searchP35F198, .mp 136 141),
  (searchP35F203, .prop 1 searchP35F169 searchP35F177 searchP35F193),
  (searchP35F202, .mp 142 143),
  (searchP35F201, .mp 132 144),
  (searchP35F204, .gen 145),
  (searchP35F209, .allD searchP35F206 searchP35F193),
  (searchP35F215, .allD searchP35F213 searchP35F4),
  (searchP35F217, .prop 0 searchP35F215 searchP35F206 searchP35F215),
  (searchP35F216, .mp 148 149),
  (searchP35F220, .prop 1 searchP35F206 searchP35F207 searchP35F214),
  (searchP35F219, .mp 150 151),
  (searchP35F222, .prop 0 searchP35F219 searchP35F204 searchP35F219),
  (searchP35F221, .mp 152 153),
  (searchP35F225, .prop 1 searchP35F204 searchP35F208 searchP35F218),
  (searchP35F224, .mp 154 155),
  (searchP35F223, .mp 147 156),
  (searchP35F218, .mp 146 157),
  (searchP35F227, .prop 0 searchP35F151 searchP35F213 searchP35F151),
  (searchP35F226, .mp 106 159),
  (searchP35F229, .prop 0 searchP35F226 searchP35F206 searchP35F226),
  (searchP35F228, .mp 160 161),
  (searchP35F232, .prop 1 searchP35F213 searchP35F138 searchP35F4),
  (searchP35F234, .prop 0 searchP35F232 searchP35F206 searchP35F232),
  (searchP35F233, .mp 163 164),
  (searchP35F237, .prop 1 searchP35F206 searchP35F226 searchP35F231),
  (searchP35F236, .mp 165 166),
  (searchP35F235, .mp 162 167),
  (searchP35F240, .prop 1 searchP35F206 searchP35F214 searchP35F230),
  (searchP35F239, .mp 168 169),
  (searchP35F238, .mp 158 170),
  (searchP35F241, .gen 171),
  (searchP35F245, .allD searchP35F242 searchP35F230),
  (searchP35F251, .allD searchP35F249 searchP35F4),
  (searchP35F253, .prop 0 searchP35F251 searchP35F242 searchP35F251),
  (searchP35F252, .mp 174 175),
  (searchP35F256, .prop 1 searchP35F242 searchP35F243 searchP35F250),
  (searchP35F255, .mp 176 177),
  (searchP35F258, .prop 0 searchP35F255 searchP35F241 searchP35F255),
  (searchP35F257, .mp 178 179),
  (searchP35F261, .prop 1 searchP35F241 searchP35F244 searchP35F254),
  (searchP35F260, .mp 180 181),
  (searchP35F259, .mp 173 182),
  (searchP35F254, .mp 172 183),
  (searchP35F263, .prop 0 searchP35F151 searchP35F249 searchP35F151),
  (searchP35F262, .mp 106 185),
  (searchP35F265, .prop 0 searchP35F262 searchP35F242 searchP35F262),
  (searchP35F264, .mp 186 187),
  (searchP35F268, .prop 1 searchP35F249 searchP35F138 searchP35F4),
  (searchP35F270, .prop 0 searchP35F268 searchP35F242 searchP35F268),
  (searchP35F269, .mp 189 190),
  (searchP35F273, .prop 1 searchP35F242 searchP35F262 searchP35F267),
  (searchP35F272, .mp 191 192),
  (searchP35F271, .mp 188 193),
  (searchP35F276, .prop 1 searchP35F242 searchP35F250 searchP35F266),
  (searchP35F275, .mp 194 195),
  (searchP35F274, .mp 184 196),
  (searchP35F280, .prop 0 searchP35F266 searchP35F278 searchP35F266),
  (searchP35F282, .prop 0 searchP35F280 searchP35F242 searchP35F280)]

set_option maxRecDepth 100000 in
def searchP35C2 : List (Formula × Just) := [
  (searchP35F281, .mp 198 199),
  (searchP35F285, .prop 1 searchP35F242 searchP35F266 searchP35F279),
  (searchP35F284, .mp 200 201),
  (searchP35F283, .mp 197 202),
  (searchP35F287, .prop 0 searchP35F278 searchP35F249 searchP35F249),
  (searchP35F291, .prop 0 searchP35F278 searchP35F289 searchP35F249),
  (searchP35F293, .prop 2 searchP35F277 searchP35F288 searchP35F249),
  (searchP35F295, .prop 0 searchP35F293 searchP35F278 searchP35F249),
  (searchP35F294, .mp 206 207),
  (searchP35F298, .prop 1 searchP35F278 searchP35F290 searchP35F292),
  (searchP35F297, .mp 208 209),
  (searchP35F296, .mp 205 210),
  (searchP35F300, .prop 2 searchP35F286 searchP35F249 searchP35F249),
  (searchP35F302, .prop 0 searchP35F300 searchP35F278 searchP35F249),
  (searchP35F301, .mp 212 213),
  (searchP35F305, .prop 1 searchP35F278 searchP35F292 searchP35F299),
  (searchP35F304, .mp 214 215),
  (searchP35F303, .mp 211 216),
  (searchP35F308, .prop 1 searchP35F278 searchP35F286 searchP35F249),
  (searchP35F307, .mp 217 218),
  (searchP35F306, .mp 204 219),
  (searchP35F310, .prop 0 searchP35F306 searchP35F242 searchP35F306),
  (searchP35F309, .mp 220 221),
  (searchP35F313, .prop 1 searchP35F278 searchP35F249 searchP35F4),
  (searchP35F315, .prop 0 searchP35F313 searchP35F242 searchP35F313),
  (searchP35F314, .mp 223 224),
  (searchP35F318, .prop 1 searchP35F242 searchP35F279 searchP35F312),
  (searchP35F317, .mp 225 226),
  (searchP35F316, .mp 203 227),
  (searchP35F321, .prop 1 searchP35F242 searchP35F306 searchP35F311),
  (searchP35F320, .mp 228 229),
  (searchP35F319, .mp 222 230),
  (searchP35F329, .prop 0 searchP35F319 searchP35F327 searchP35F319),
  (searchP35F328, .mp 231 232),
  (searchP35F330, .allE searchP35F326 1),
  (searchP35F332, .prop 0 searchP35F330 searchP35F242 searchP35F330),
  (searchP35F331, .mp 234 235),
  (searchP35F334, .prop 0 searchP35F331 searchP35F327 searchP35F331),
  (searchP35F333, .mp 236 237),
  (searchP35F336, .prop 0 searchP35F327 searchP35F242 searchP35F327),
  (searchP35F339, .prop 1 searchP35F242 searchP35F327 searchP35F278),
  (searchP35F341, .prop 0 searchP35F339 searchP35F327 searchP35F339),
  (searchP35F340, .mp 240 241),
  (searchP35F344, .prop 1 searchP35F327 searchP35F331 searchP35F338),
  (searchP35F343, .mp 242 243),
  (searchP35F342, .mp 238 244),
  (searchP35F347, .prop 1 searchP35F327 searchP35F335 searchP35F337),
  (searchP35F346, .mp 245 246),
  (searchP35F345, .mp 239 247),
  (searchP35F350, .prop 1 searchP35F242 searchP35F278 searchP35F4),
  (searchP35F352, .prop 0 searchP35F350 searchP35F327 searchP35F350),
  (searchP35F351, .mp 249 250),
  (searchP35F355, .prop 1 searchP35F327 searchP35F319 searchP35F349),
  (searchP35F354, .mp 251 252),
  (searchP35F353, .mp 233 253),
  (searchP35F358, .prop 1 searchP35F327 searchP35F337 searchP35F348),
  (searchP35F357, .mp 254 255),
  (searchP35F356, .mp 248 256),
  (searchP35F362, .prop 0 searchP35F348 searchP35F360 searchP35F348),
  (searchP35F364, .prop 0 searchP35F362 searchP35F327 searchP35F362),
  (searchP35F363, .mp 258 259),
  (searchP35F367, .prop 1 searchP35F327 searchP35F348 searchP35F361),
  (searchP35F366, .mp 260 261),
  (searchP35F365, .mp 257 262),
  (searchP35F369, .prop 0 searchP35F2 searchP35F15 searchP35F15),
  (searchP35F371, .prop 0 searchP35F2 searchP35F368 searchP35F15),
  (searchP35F373, .prop 1 searchP35F2 searchP35F368 searchP35F2),
  (searchP35F372, .mp 265 266),
  (searchP35F3, .mp 264 267),
  (searchP35F375, .prop 0 searchP35F3 searchP35F348 searchP35F15),
  (searchP35F374, .mp 268 269),
  (searchP35F377, .prop 2 searchP35F3 searchP35F15 searchP35F15),
  (searchP35F380, .prop 1 searchP35F348 searchP35F3 searchP35F15),
  (searchP35F379, .mp 271 272),
  (searchP35F378, .mp 270 273),
  (searchP35F382, .prop 0 searchP35F378 searchP35F360 searchP35F378),
  (searchP35F381, .mp 274 275),
  (searchP35F384, .prop 0 searchP35F381 searchP35F327 searchP35F381),
  (searchP35F383, .mp 276 277),
  (searchP35F387, .prop 1 searchP35F360 searchP35F348 searchP35F15),
  (searchP35F389, .prop 0 searchP35F387 searchP35F327 searchP35F387),
  (searchP35F388, .mp 279 280),
  (searchP35F392, .prop 1 searchP35F327 searchP35F381 searchP35F386),
  (searchP35F391, .mp 281 282),
  (searchP35F390, .mp 278 283),
  (searchP35F395, .prop 1 searchP35F327 searchP35F361 searchP35F385),
  (searchP35F394, .mp 284 285),
  (searchP35F393, .mp 263 286),
  (searchP35F396, .gen 287),
  (searchP35F399, .allD searchP35F327 searchP35F385),
  (searchP35F402, .allD searchP35F400 searchP35F15),
  (searchP35F404, .prop 0 searchP35F402 searchP35F327 searchP35F402),
  (searchP35F403, .mp 290 291),
  (searchP35F407, .prop 1 searchP35F327 searchP35F397 searchP35F401),
  (searchP35F406, .mp 292 293),
  (searchP35F409, .prop 0 searchP35F406 searchP35F396 searchP35F406),
  (searchP35F408, .mp 294 295),
  (searchP35F412, .prop 1 searchP35F396 searchP35F398 searchP35F405),
  (searchP35F411, .mp 296 297),
  (searchP35F410, .mp 289 298)]

set_option maxRecDepth 100000 in
def searchP35C3 : List (Formula × Just) := [
  (searchP35F405, .mp 288 299),
  (searchP35F414, .prop 0 searchP35F400 searchP35F400 searchP35F400),
  (searchP35F416, .prop 0 searchP35F400 searchP35F413 searchP35F400),
  (searchP35F418, .prop 1 searchP35F400 searchP35F413 searchP35F400),
  (searchP35F417, .mp 302 303),
  (searchP35F413, .mp 301 304),
  (searchP35F420, .prop 0 searchP35F413 searchP35F327 searchP35F413),
  (searchP35F419, .mp 305 306),
  (searchP35F422, .prop 0 searchP35F400 searchP35F5 searchP35F16),
  (searchP35F424, .prop 2 searchP35F16 searchP35F4 searchP35F16),
  (searchP35F426, .prop 0 searchP35F424 searchP35F400 searchP35F16),
  (searchP35F425, .mp 309 310),
  (searchP35F429, .prop 1 searchP35F400 searchP35F421 searchP35F423),
  (searchP35F428, .mp 311 312),
  (searchP35F427, .mp 308 313),
  (searchP35F431, .prop 0 searchP35F427 searchP35F400 searchP35F427),
  (searchP35F430, .mp 314 315),
  (searchP35F433, .prop 0 searchP35F430 searchP35F327 searchP35F430),
  (searchP35F432, .mp 316 317),
  (searchP35F435, .prop 1 searchP35F400 searchP35F400 searchP35F423),
  (searchP35F437, .prop 0 searchP35F435 searchP35F327 searchP35F435),
  (searchP35F436, .mp 319 320),
  (searchP35F440, .prop 1 searchP35F327 searchP35F430 searchP35F434),
  (searchP35F439, .mp 321 322),
  (searchP35F438, .mp 318 323),
  (searchP35F443, .prop 1 searchP35F327 searchP35F413 searchP35F427),
  (searchP35F442, .mp 324 325),
  (searchP35F441, .mp 307 326),
  (searchP35F446, .prop 1 searchP35F400 searchP35F16 searchP35F4),
  (searchP35F448, .prop 0 searchP35F446 searchP35F327 searchP35F446),
  (searchP35F447, .mp 328 329),
  (searchP35F451, .prop 1 searchP35F327 searchP35F427 searchP35F445),
  (searchP35F450, .mp 330 331),
  (searchP35F449, .mp 327 332),
  (searchP35F454, .prop 1 searchP35F327 searchP35F401 searchP35F444),
  (searchP35F453, .mp 333 334),
  (searchP35F452, .mp 300 335),
  (searchP35F456, .prop 0 searchP35F444 searchP35F27 searchP35F444),
  (searchP35F458, .prop 0 searchP35F456 searchP35F327 searchP35F456),
  (searchP35F457, .mp 337 338),
  (searchP35F461, .prop 1 searchP35F327 searchP35F444 searchP35F455),
  (searchP35F460, .mp 339 340),
  (searchP35F459, .mp 336 341),
  (searchP35F463, .prop 0 searchP35F3 searchP35F444 searchP35F16),
  (searchP35F462, .mp 268 343),
  (searchP35F465, .prop 2 searchP35F3 searchP35F16 searchP35F16),
  (searchP35F468, .prop 1 searchP35F444 searchP35F3 searchP35F16),
  (searchP35F467, .mp 345 346),
  (searchP35F466, .mp 344 347),
  (searchP35F470, .prop 0 searchP35F466 searchP35F27 searchP35F466),
  (searchP35F469, .mp 348 349),
  (searchP35F472, .prop 0 searchP35F469 searchP35F327 searchP35F469),
  (searchP35F471, .mp 350 351),
  (searchP35F475, .prop 1 searchP35F27 searchP35F444 searchP35F16),
  (searchP35F477, .prop 0 searchP35F475 searchP35F327 searchP35F475),
  (searchP35F476, .mp 353 354),
  (searchP35F480, .prop 1 searchP35F327 searchP35F469 searchP35F474),
  (searchP35F479, .mp 355 356),
  (searchP35F478, .mp 352 357),
  (searchP35F483, .prop 1 searchP35F327 searchP35F455 searchP35F473),
  (searchP35F482, .mp 358 359),
  (searchP35F481, .mp 342 360),
  (searchP35F484, .gen 361),
  (searchP35F487, .allD searchP35F327 searchP35F473),
  (searchP35F489, .allD searchP35F27 searchP35F16),
  (searchP35F491, .prop 0 searchP35F489 searchP35F327 searchP35F489),
  (searchP35F490, .mp 364 365),
  (searchP35F494, .prop 1 searchP35F327 searchP35F485 searchP35F488),
  (searchP35F493, .mp 366 367),
  (searchP35F496, .prop 0 searchP35F493 searchP35F484 searchP35F493),
  (searchP35F495, .mp 368 369),
  (searchP35F499, .prop 1 searchP35F484 searchP35F486 searchP35F492),
  (searchP35F498, .mp 370 371),
  (searchP35F497, .mp 363 372),
  (searchP35F492, .mp 362 373),
  (searchP35F501, .prop 0 searchP35F27 searchP35F27 searchP35F27),
  (searchP35F503, .prop 0 searchP35F27 searchP35F500 searchP35F27),
  (searchP35F505, .prop 1 searchP35F27 searchP35F500 searchP35F27),
  (searchP35F504, .mp 376 377),
  (searchP35F500, .mp 375 378),
  (searchP35F507, .prop 0 searchP35F500 searchP35F327 searchP35F500),
  (searchP35F506, .mp 379 380),
  (searchP35F509, .prop 0 searchP35F27 searchP35F5 searchP35F17),
  (searchP35F511, .prop 2 searchP35F17 searchP35F4 searchP35F17),
  (searchP35F513, .prop 0 searchP35F511 searchP35F27 searchP35F17),
  (searchP35F512, .mp 383 384),
  (searchP35F516, .prop 1 searchP35F27 searchP35F508 searchP35F510),
  (searchP35F515, .mp 385 386),
  (searchP35F514, .mp 382 387),
  (searchP35F518, .prop 0 searchP35F514 searchP35F27 searchP35F514),
  (searchP35F517, .mp 388 389),
  (searchP35F520, .prop 0 searchP35F517 searchP35F327 searchP35F517),
  (searchP35F519, .mp 390 391),
  (searchP35F522, .prop 1 searchP35F27 searchP35F27 searchP35F510),
  (searchP35F524, .prop 0 searchP35F522 searchP35F327 searchP35F522),
  (searchP35F523, .mp 393 394),
  (searchP35F527, .prop 1 searchP35F327 searchP35F517 searchP35F521),
  (searchP35F526, .mp 395 396),
  (searchP35F525, .mp 392 397),
  (searchP35F530, .prop 1 searchP35F327 searchP35F500 searchP35F514)]

set_option maxRecDepth 100000 in
def searchP35C4 : List (Formula × Just) := [
  (searchP35F529, .mp 398 399),
  (searchP35F528, .mp 381 400),
  (searchP35F533, .prop 1 searchP35F27 searchP35F17 searchP35F4),
  (searchP35F535, .prop 0 searchP35F533 searchP35F327 searchP35F533),
  (searchP35F534, .mp 402 403),
  (searchP35F538, .prop 1 searchP35F327 searchP35F514 searchP35F532),
  (searchP35F537, .mp 404 405),
  (searchP35F536, .mp 401 406),
  (searchP35F541, .prop 1 searchP35F327 searchP35F488 searchP35F531),
  (searchP35F540, .mp 407 408),
  (searchP35F539, .mp 374 409),
  (searchP35F546, .prop 0 searchP35F531 searchP35F544 searchP35F531),
  (searchP35F548, .prop 0 searchP35F546 searchP35F327 searchP35F546),
  (searchP35F547, .mp 411 412),
  (searchP35F551, .prop 1 searchP35F327 searchP35F531 searchP35F545),
  (searchP35F550, .mp 413 414),
  (searchP35F549, .mp 410 415),
  (searchP35F554, .prop 0 searchP35F552 searchP35F17 searchP35F17),
  (searchP35F558, .prop 0 searchP35F552 searchP35F556 searchP35F17),
  (searchP35F560, .prop 2 searchP35F27 searchP35F555 searchP35F17),
  (searchP35F562, .prop 0 searchP35F560 searchP35F552 searchP35F17),
  (searchP35F561, .mp 419 420),
  (searchP35F565, .prop 1 searchP35F552 searchP35F557 searchP35F559),
  (searchP35F564, .mp 421 422),
  (searchP35F563, .mp 418 423),
  (searchP35F567, .prop 2 searchP35F553 searchP35F17 searchP35F17),
  (searchP35F569, .prop 0 searchP35F567 searchP35F552 searchP35F17),
  (searchP35F568, .mp 425 426),
  (searchP35F572, .prop 1 searchP35F552 searchP35F559 searchP35F566),
  (searchP35F571, .mp 427 428),
  (searchP35F570, .mp 424 429),
  (searchP35F575, .prop 1 searchP35F552 searchP35F553 searchP35F17),
  (searchP35F574, .mp 430 431),
  (searchP35F573, .mp 417 432),
  (searchP35F576, .prop 0 searchP35F17 searchP35F542 searchP35F17),
  (searchP35F580, .prop 0 searchP35F578 searchP35F543 searchP35F543),
  (searchP35F584, .prop 0 searchP35F578 searchP35F582 searchP35F543),
  (searchP35F586, .prop 2 searchP35F577 searchP35F581 searchP35F543),
  (searchP35F588, .prop 0 searchP35F586 searchP35F578 searchP35F543),
  (searchP35F587, .mp 437 438),
  (searchP35F591, .prop 1 searchP35F578 searchP35F583 searchP35F585),
  (searchP35F590, .mp 439 440),
  (searchP35F589, .mp 436 441),
  (searchP35F593, .prop 2 searchP35F579 searchP35F544 searchP35F543),
  (searchP35F595, .prop 0 searchP35F593 searchP35F578 searchP35F543),
  (searchP35F594, .mp 443 444),
  (searchP35F598, .prop 1 searchP35F578 searchP35F585 searchP35F592),
  (searchP35F597, .mp 445 446),
  (searchP35F596, .mp 442 447),
  (searchP35F601, .prop 1 searchP35F578 searchP35F579 searchP35F544),
  (searchP35F600, .mp 448 449),
  (searchP35F599, .mp 435 450),
  (searchP35F603, .prop 2 searchP35F543 searchP35F577 searchP35F543),
  (searchP35F602, .mp 451 452),
  (searchP35F605, .prop 0 searchP35F576 searchP35F552 searchP35F576),
  (searchP35F604, .mp 434 454),
  (searchP35F608, .prop 1 searchP35F552 searchP35F17 searchP35F543),
  (searchP35F607, .mp 455 456),
  (searchP35F606, .mp 433 457),
  (searchP35F610, .prop 0 searchP35F602 searchP35F552 searchP35F602),
  (searchP35F609, .mp 453 459),
  (searchP35F613, .prop 1 searchP35F552 searchP35F543 searchP35F577),
  (searchP35F612, .mp 460 461),
  (searchP35F611, .mp 458 462),
  (searchP35F615, .prop 2 searchP35F544 searchP35F27 searchP35F544),
  (searchP35F614, .mp 463 464),
  (searchP35F617, .prop 0 searchP35F614 searchP35F327 searchP35F614),
  (searchP35F616, .mp 465 466),
  (searchP35F620, .prop 1 searchP35F544 searchP35F27 searchP35F4),
  (searchP35F622, .prop 0 searchP35F620 searchP35F327 searchP35F620),
  (searchP35F621, .mp 468 469),
  (searchP35F625, .prop 1 searchP35F327 searchP35F545 searchP35F619),
  (searchP35F624, .mp 470 471),
  (searchP35F623, .mp 416 472),
  (searchP35F628, .prop 1 searchP35F327 searchP35F614 searchP35F618),
  (searchP35F627, .mp 473 474),
  (searchP35F626, .mp 467 475),
  (searchP35F630, .prop 0 searchP35F618 searchP35F324 searchP35F618),
  (searchP35F632, .prop 0 searchP35F630 searchP35F327 searchP35F630),
  (searchP35F631, .mp 477 478),
  (searchP35F635, .prop 1 searchP35F327 searchP35F618 searchP35F629),
  (searchP35F634, .mp 479 480),
  (searchP35F633, .mp 476 481),
  (searchP35F636, .allE searchP35F323 0),
  (searchP35F638, .prop 0 searchP35F636 searchP35F324 searchP35F636),
  (searchP35F637, .mp 483 484),
  (searchP35F640, .prop 0 searchP35F637 searchP35F327 searchP35F637),
  (searchP35F639, .mp 485 486),
  (searchP35F642, .prop 0 searchP35F324 searchP35F324 searchP35F324),
  (searchP35F644, .prop 0 searchP35F324 searchP35F641 searchP35F324),
  (searchP35F646, .prop 1 searchP35F324 searchP35F641 searchP35F324),
  (searchP35F645, .mp 489 490),
  (searchP35F641, .mp 488 491),
  (searchP35F648, .prop 0 searchP35F641 searchP35F327 searchP35F641),
  (searchP35F647, .mp 492 493),
  (searchP35F650, .prop 1 searchP35F324 searchP35F324 searchP35F544),
  (searchP35F652, .prop 0 searchP35F650 searchP35F327 searchP35F650),
  (searchP35F651, .mp 495 496),
  (searchP35F655, .prop 1 searchP35F327 searchP35F637 searchP35F649),
  (searchP35F654, .mp 497 498)]

set_option maxRecDepth 100000 in
def searchP35C5 : List (Formula × Just) := [
  (searchP35F653, .mp 487 499),
  (searchP35F658, .prop 1 searchP35F327 searchP35F641 searchP35F636),
  (searchP35F657, .mp 500 501),
  (searchP35F656, .mp 494 502),
  (searchP35F661, .prop 1 searchP35F324 searchP35F544 searchP35F4),
  (searchP35F663, .prop 0 searchP35F661 searchP35F327 searchP35F661),
  (searchP35F662, .mp 504 505),
  (searchP35F666, .prop 1 searchP35F327 searchP35F629 searchP35F660),
  (searchP35F665, .mp 506 507),
  (searchP35F664, .mp 482 508),
  (searchP35F669, .prop 1 searchP35F327 searchP35F636 searchP35F659),
  (searchP35F668, .mp 509 510),
  (searchP35F667, .mp 503 511),
  (searchP35F671, .prop 0 searchP35F659 searchP35F326 searchP35F659),
  (searchP35F673, .prop 0 searchP35F671 searchP35F327 searchP35F671),
  (searchP35F672, .mp 513 514),
  (searchP35F676, .prop 1 searchP35F327 searchP35F659 searchP35F670),
  (searchP35F675, .mp 515 516),
  (searchP35F674, .mp 512 517),
  (searchP35F678, .prop 0 searchP35F326 searchP35F324 searchP35F324),
  (searchP35F682, .prop 0 searchP35F326 searchP35F680 searchP35F324),
  (searchP35F684, .prop 2 searchP35F325 searchP35F679 searchP35F324),
  (searchP35F686, .prop 0 searchP35F684 searchP35F326 searchP35F324),
  (searchP35F685, .mp 521 522),
  (searchP35F689, .prop 1 searchP35F326 searchP35F681 searchP35F683),
  (searchP35F688, .mp 523 524),
  (searchP35F687, .mp 520 525),
  (searchP35F691, .prop 2 searchP35F677 searchP35F324 searchP35F324),
  (searchP35F693, .prop 0 searchP35F691 searchP35F326 searchP35F324),
  (searchP35F692, .mp 527 528),
  (searchP35F696, .prop 1 searchP35F326 searchP35F683 searchP35F690),
  (searchP35F695, .mp 529 530),
  (searchP35F694, .mp 526 531),
  (searchP35F699, .prop 1 searchP35F326 searchP35F677 searchP35F324),
  (searchP35F698, .mp 532 533),
  (searchP35F697, .mp 519 534),
  (searchP35F701, .prop 0 searchP35F697 searchP35F327 searchP35F697),
  (searchP35F700, .mp 535 536),
  (searchP35F704, .prop 1 searchP35F326 searchP35F324 searchP35F4),
  (searchP35F706, .prop 0 searchP35F704 searchP35F327 searchP35F704),
  (searchP35F705, .mp 538 539),
  (searchP35F709, .prop 1 searchP35F327 searchP35F670 searchP35F703),
  (searchP35F708, .mp 540 541),
  (searchP35F707, .mp 518 542),
  (searchP35F712, .prop 1 searchP35F327 searchP35F697 searchP35F702),
  (searchP35F711, .mp 543 544),
  (searchP35F710, .mp 537 545),
  (searchP35F713, .allE searchP35F326 0),
  (searchP35F716, .prop 1 searchP35F327 searchP35F326 searchP35F4),
  (searchP35F715, .mp 546 548),
  (searchP35F714, .mp 547 549),
  (searchP35F720, .prop 0 searchP35F714 searchP35F718 searchP35F714),
  (searchP35F719, .mp 550 551),
  (searchP35F722, .prop 0 searchP35F718 searchP35F327 searchP35F327),
  (searchP35F726, .prop 0 searchP35F718 searchP35F724 searchP35F327),
  (searchP35F728, .prop 2 searchP35F717 searchP35F723 searchP35F327),
  (searchP35F730, .prop 0 searchP35F728 searchP35F718 searchP35F327),
  (searchP35F729, .mp 555 556),
  (searchP35F733, .prop 1 searchP35F718 searchP35F725 searchP35F727),
  (searchP35F732, .mp 557 558),
  (searchP35F731, .mp 554 559),
  (searchP35F735, .prop 2 searchP35F721 searchP35F327 searchP35F327),
  (searchP35F737, .prop 0 searchP35F735 searchP35F718 searchP35F327),
  (searchP35F736, .mp 561 562),
  (searchP35F740, .prop 1 searchP35F718 searchP35F727 searchP35F734),
  (searchP35F739, .mp 563 564),
  (searchP35F738, .mp 560 565),
  (searchP35F743, .prop 1 searchP35F718 searchP35F721 searchP35F327),
  (searchP35F742, .mp 566 567),
  (searchP35F741, .mp 553 568),
  (searchP35F746, .prop 1 searchP35F718 searchP35F327 searchP35F4),
  (searchP35F745, .mp 552 570),
  (searchP35F744, .mp 569 571),
  (searchP35F748, .prop 0 searchP35F3 searchP35F744 searchP35F717),
  (searchP35F747, .mp 268 573),
  (searchP35F750, .prop 2 searchP35F3 searchP35F717 searchP35F717),
  (searchP35F753, .prop 1 searchP35F744 searchP35F3 searchP35F717),
  (searchP35F752, .mp 575 576),
  (searchP35F751, .mp 574 577),
  (searchP35F717, .mp 572 578)]

def searchP35P0 : List Formula := []
def searchP35P1 : List Formula := searchP35P0 ++ searchP35C0.map Prod.fst
def searchP35P2 : List Formula := searchP35P1 ++ searchP35C1.map Prod.fst
def searchP35P3 : List Formula := searchP35P2 ++ searchP35C2.map Prod.fst
def searchP35P4 : List Formula := searchP35P3 ++ searchP35C3.map Prod.fst
def searchP35P5 : List Formula := searchP35P4 ++ searchP35C4.map Prod.fst

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP35_ok0 : checkDeriv searchP35P0 searchP35C0 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP35_ok1 : checkDeriv searchP35P1 searchP35C1 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP35_ok2 : checkDeriv searchP35P2 searchP35C2 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP35_ok3 : checkDeriv searchP35P3 searchP35C3 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP35_ok4 : checkDeriv searchP35P4 searchP35C4 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 80 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP35_ok5 : checkDeriv searchP35P5 searchP35C5 = true := by decide +kernel

def searchP35T5 : List (Formula × Just) := searchP35C5
def searchP35T4 : List (Formula × Just) := searchP35C4 ++ searchP35T5
def searchP35T3 : List (Formula × Just) := searchP35C3 ++ searchP35T4
def searchP35T2 : List (Formula × Just) := searchP35C2 ++ searchP35T3
def searchP35T1 : List (Formula × Just) := searchP35C1 ++ searchP35T2
def searchP35T0 : List (Formula × Just) := searchP35C0 ++ searchP35T1

theorem searchP35_tail5 : checkDeriv searchP35P5 searchP35T5 = true := searchP35_ok5
theorem searchP35_tail4 : checkDeriv searchP35P4 searchP35T4 = true := by
  rw [searchP35T4, checkDeriv_append, searchP35_ok4, Bool.true_and]
  exact searchP35_tail5
theorem searchP35_tail3 : checkDeriv searchP35P3 searchP35T3 = true := by
  rw [searchP35T3, checkDeriv_append, searchP35_ok3, Bool.true_and]
  exact searchP35_tail4
theorem searchP35_tail2 : checkDeriv searchP35P2 searchP35T2 = true := by
  rw [searchP35T2, checkDeriv_append, searchP35_ok2, Bool.true_and]
  exact searchP35_tail3
theorem searchP35_tail1 : checkDeriv searchP35P1 searchP35T1 = true := by
  rw [searchP35T1, checkDeriv_append, searchP35_ok1, Bool.true_and]
  exact searchP35_tail2
theorem searchP35_tail0 : checkDeriv searchP35P0 searchP35T0 = true := by
  rw [searchP35T0, checkDeriv_append, searchP35_ok0, Bool.true_and]
  exact searchP35_tail1

set_option maxRecDepth 100000 in
/-- The formula above, found by the search and checked by the kernel. -/
theorem searchP35_checks : Derives searchP35T0 searchP35F717 :=
  ⟨searchP35_tail0, by decide +kernel⟩

end Ant.FOL
