/-
A first-order proof found by `tools/fo_search.py`:

    (forall z. exists y. forall x. (F(x,y) <-> (F(x,z) & ~F(x,x)))) -> ~(exists z. forall x. F(x,z))

A proof for people, following the proof the search found (the derivation
below is a Hilbert proof of the same formula):

    Assume ∀x ∃y ∀z (F(z, y) ↔ (F(z, x) ∧ ¬F(z, z))).
    We show ¬(∃x ∀y F(y, x)). Suppose ∃x ∀y F(y, x).
    From ∃x ∀y F(y, x), take a with ∀x F(x, a).
    Taking a in ∀x ∃y ∀z (F(z, y) ↔ (F(z, x) ∧ ¬F(z, z))): ∃x ∀y (F(y, x) ↔ (F(y, a) ∧ ¬F(y, y))).
    From ∃x ∀y (F(y, x) ↔ (F(y, a) ∧ ¬F(y, y))), take b with ∀x (F(x, b) ↔ (F(x, a) ∧ ¬F(x, x))).
    Taking b in ∀x F(x, a): F(b, a).
    Taking b in ∀x (F(x, b) ↔ (F(x, a) ∧ ¬F(x, x))): F(b, b) ↔ (F(b, a) ∧ ¬F(b, b)).
    From F(b, b) ↔ (F(b, a) ∧ ¬F(b, b)): F(b, b) → F(b, a) ∧ ¬F(b, b) and (F(b, a) ∧ ¬F(b, b)) →
        F(b, b).
    By F(b, b) → F(b, a) ∧ ¬F(b, b), ¬F(b, b) or F(b, a) ∧ ¬F(b, b).
    Case ¬F(b, b):
      From ¬F(b, b) and (F(b, a) ∧ ¬F(b, b)) → F(b, b): not both F(b, a) and ¬F(b, b).
      From F(b, a) and F(b, a) → ¬¬F(b, b): ¬¬F(b, b).
      This contradicts ¬F(b, b).
    Case F(b, a) ∧ ¬F(b, b):
      From F(b, a) ∧ ¬F(b, b): ¬F(b, b).
      From F(b, a) ∧ ¬F(b, b) and (F(b, a) ∧ ¬F(b, b)) → F(b, b): F(b, b).
      This contradicts ¬F(b, b).
    This proves (∀x ∃y ∀z (F(z, y) ↔ (F(z, x) ∧ ¬F(z, z)))) → ¬(∃x ∀y F(y, x)).

The derivation is for the checker of `Lpl/FOL.lean`; the kernel checks it in chunks
(`checkDeriv_append`). By `provable_iff_ant` (`Lpl/FOLAnt.lean`) the ant accepts it.
Generated: do not edit.
-/
import Lpl.FOL

namespace Ant.FOL
-- (forall z. exists y. forall x. (F(x,y) <-> (F(x,z) & ~F(x,x)))) -> ~(exists z. forall x. F(x,z))
-- found by tools/fo_search.py: 1066 lines, 1347 formulas, checked in 11 chunks

def searchP41F0 : Formula := .atom 1 [1, 2]
def searchP41F1 : Formula := .atom 1 [1, 1]
def searchP41F2 : Formula := .neg searchP41F1
def searchP41F3 : Formula := .neg searchP41F2
def searchP41F4 : Formula := .imp searchP41F0 searchP41F3
def searchP41F5 : Formula := .imp searchP41F4 searchP41F0
def searchP41F6 : Formula := .imp searchP41F0 searchP41F5
def searchP41F7 : Formula := .imp searchP41F2 searchP41F5
def searchP41F8 : Formula := .imp searchP41F5 searchP41F7
def searchP41F9 : Formula := .imp searchP41F0 searchP41F8
def searchP41F10 : Formula := .imp searchP41F8 searchP41F9
def searchP41F11 : Formula := .imp searchP41F0 searchP41F7
def searchP41F12 : Formula := .imp searchP41F6 searchP41F11
def searchP41F13 : Formula := .imp searchP41F9 searchP41F12
def searchP41F14 : Formula := .imp searchP41F4 searchP41F4
def searchP41F15 : Formula := .imp searchP41F4 searchP41F14
def searchP41F16 : Formula := .imp searchP41F14 searchP41F4
def searchP41F17 : Formula := .imp searchP41F4 searchP41F16
def searchP41F18 : Formula := .imp searchP41F15 searchP41F14
def searchP41F19 : Formula := .imp searchP41F17 searchP41F18
def searchP41F20 : Formula := .imp searchP41F2 searchP41F14
def searchP41F21 : Formula := .imp searchP41F14 searchP41F20
def searchP41F22 : Formula := .imp searchP41F0 searchP41F20
def searchP41F23 : Formula := .imp searchP41F20 searchP41F22
def searchP41F24 : Formula := .imp searchP41F4 searchP41F3
def searchP41F25 : Formula := .imp searchP41F5 searchP41F24
def searchP41F26 : Formula := .imp searchP41F14 searchP41F25
def searchP41F27 : Formula := .imp searchP41F2 searchP41F26
def searchP41F28 : Formula := .imp searchP41F26 searchP41F27
def searchP41F29 : Formula := .imp searchP41F2 searchP41F25
def searchP41F30 : Formula := .imp searchP41F20 searchP41F29
def searchP41F31 : Formula := .imp searchP41F27 searchP41F30
def searchP41F32 : Formula := .imp searchP41F2 searchP41F24
def searchP41F33 : Formula := .imp searchP41F7 searchP41F32
def searchP41F34 : Formula := .imp searchP41F29 searchP41F33
def searchP41F35 : Formula := .imp searchP41F20 searchP41F34
def searchP41F36 : Formula := .imp searchP41F34 searchP41F35
def searchP41F37 : Formula := .imp searchP41F20 searchP41F33
def searchP41F38 : Formula := .imp searchP41F30 searchP41F37
def searchP41F39 : Formula := .imp searchP41F35 searchP41F38
def searchP41F40 : Formula := .imp searchP41F0 searchP41F37
def searchP41F41 : Formula := .imp searchP41F37 searchP41F40
def searchP41F42 : Formula := .imp searchP41F0 searchP41F33
def searchP41F43 : Formula := .imp searchP41F22 searchP41F42
def searchP41F44 : Formula := .imp searchP41F40 searchP41F43
def searchP41F45 : Formula := .imp searchP41F0 searchP41F32
def searchP41F46 : Formula := .imp searchP41F11 searchP41F45
def searchP41F47 : Formula := .imp searchP41F42 searchP41F46
def searchP41F48 : Formula := .imp searchP41F3 searchP41F2
def searchP41F49 : Formula := .imp searchP41F2 searchP41F48
def searchP41F50 : Formula := .atom 0 []
def searchP41F51 : Formula := .imp searchP41F50 searchP41F50
def searchP41F52 : Formula := .neg searchP41F51
def searchP41F53 : Formula := .neg searchP41F52
def searchP41F54 : Formula := .imp searchP41F53 searchP41F3
def searchP41F55 : Formula := .imp searchP41F3 searchP41F54
def searchP41F56 : Formula := .imp searchP41F2 searchP41F52
def searchP41F57 : Formula := .imp searchP41F54 searchP41F56
def searchP41F58 : Formula := .imp searchP41F3 searchP41F57
def searchP41F59 : Formula := .imp searchP41F57 searchP41F58
def searchP41F60 : Formula := .imp searchP41F3 searchP41F56
def searchP41F61 : Formula := .imp searchP41F55 searchP41F60
def searchP41F62 : Formula := .imp searchP41F58 searchP41F61
def searchP41F63 : Formula := .imp searchP41F3 searchP41F52
def searchP41F64 : Formula := .imp searchP41F48 searchP41F63
def searchP41F65 : Formula := .imp searchP41F60 searchP41F64
def searchP41F66 : Formula := .imp searchP41F2 searchP41F64
def searchP41F67 : Formula := .imp searchP41F64 searchP41F66
def searchP41F68 : Formula := .imp searchP41F2 searchP41F63
def searchP41F69 : Formula := .imp searchP41F49 searchP41F68
def searchP41F70 : Formula := .imp searchP41F66 searchP41F69
def searchP41F71 : Formula := .imp searchP41F4 searchP41F63
def searchP41F72 : Formula := .imp searchP41F63 searchP41F71
def searchP41F73 : Formula := .imp searchP41F2 searchP41F72
def searchP41F74 : Formula := .imp searchP41F72 searchP41F73
def searchP41F75 : Formula := .imp searchP41F2 searchP41F71
def searchP41F76 : Formula := .imp searchP41F68 searchP41F75
def searchP41F77 : Formula := .imp searchP41F73 searchP41F76
def searchP41F78 : Formula := .imp searchP41F0 searchP41F75
def searchP41F79 : Formula := .imp searchP41F75 searchP41F78
def searchP41F80 : Formula := .imp searchP41F4 searchP41F52
def searchP41F81 : Formula := .imp searchP41F24 searchP41F80
def searchP41F82 : Formula := .imp searchP41F71 searchP41F81
def searchP41F83 : Formula := .imp searchP41F2 searchP41F82
def searchP41F84 : Formula := .imp searchP41F82 searchP41F83
def searchP41F85 : Formula := .imp searchP41F2 searchP41F81
def searchP41F86 : Formula := .imp searchP41F75 searchP41F85
def searchP41F87 : Formula := .imp searchP41F83 searchP41F86
def searchP41F88 : Formula := .imp searchP41F2 searchP41F80
def searchP41F89 : Formula := .imp searchP41F32 searchP41F88
def searchP41F90 : Formula := .imp searchP41F85 searchP41F89
def searchP41F91 : Formula := .imp searchP41F75 searchP41F90
def searchP41F92 : Formula := .imp searchP41F90 searchP41F91
def searchP41F93 : Formula := .imp searchP41F75 searchP41F89
def searchP41F94 : Formula := .imp searchP41F86 searchP41F93
def searchP41F95 : Formula := .imp searchP41F91 searchP41F94
def searchP41F96 : Formula := .imp searchP41F0 searchP41F93
def searchP41F97 : Formula := .imp searchP41F93 searchP41F96
def searchP41F98 : Formula := .imp searchP41F0 searchP41F89
def searchP41F99 : Formula := .imp searchP41F78 searchP41F98
def searchP41F100 : Formula := .imp searchP41F96 searchP41F99
def searchP41F101 : Formula := .imp searchP41F0 searchP41F88
def searchP41F102 : Formula := .imp searchP41F45 searchP41F101
def searchP41F103 : Formula := .imp searchP41F98 searchP41F102
def searchP41F104 : Formula := .neg searchP41F4
def searchP41F105 : Formula := .neg searchP41F104
def searchP41F106 : Formula := .imp searchP41F105 searchP41F80
def searchP41F107 : Formula := .imp searchP41F80 searchP41F106
def searchP41F108 : Formula := .imp searchP41F2 searchP41F107
def searchP41F109 : Formula := .imp searchP41F107 searchP41F108
def searchP41F110 : Formula := .imp searchP41F2 searchP41F106
def searchP41F111 : Formula := .imp searchP41F88 searchP41F110
def searchP41F112 : Formula := .imp searchP41F108 searchP41F111
def searchP41F113 : Formula := .imp searchP41F0 searchP41F111
def searchP41F114 : Formula := .imp searchP41F111 searchP41F113
def searchP41F115 : Formula := .imp searchP41F0 searchP41F110
def searchP41F116 : Formula := .imp searchP41F101 searchP41F115
def searchP41F117 : Formula := .imp searchP41F113 searchP41F116
def searchP41F118 : Formula := .imp searchP41F4 searchP41F105
def searchP41F119 : Formula := .imp searchP41F105 searchP41F118
def searchP41F120 : Formula := .neg searchP41F118
def searchP41F121 : Formula := .neg searchP41F120
def searchP41F122 : Formula := .imp searchP41F121 searchP41F105
def searchP41F123 : Formula := .imp searchP41F105 searchP41F122
def searchP41F124 : Formula := .imp searchP41F104 searchP41F120
def searchP41F125 : Formula := .imp searchP41F122 searchP41F124
def searchP41F126 : Formula := .imp searchP41F105 searchP41F125
def searchP41F127 : Formula := .imp searchP41F125 searchP41F126
def searchP41F128 : Formula := .imp searchP41F105 searchP41F124
def searchP41F129 : Formula := .imp searchP41F123 searchP41F128
def searchP41F130 : Formula := .imp searchP41F126 searchP41F129
def searchP41F131 : Formula := .imp searchP41F118 searchP41F4
def searchP41F132 : Formula := .imp searchP41F124 searchP41F131
def searchP41F133 : Formula := .imp searchP41F105 searchP41F132
def searchP41F134 : Formula := .imp searchP41F132 searchP41F133
def searchP41F135 : Formula := .imp searchP41F105 searchP41F131
def searchP41F136 : Formula := .imp searchP41F128 searchP41F135
def searchP41F137 : Formula := .imp searchP41F133 searchP41F136
def searchP41F138 : Formula := .imp searchP41F105 searchP41F4
def searchP41F139 : Formula := .imp searchP41F119 searchP41F138
def searchP41F140 : Formula := .imp searchP41F135 searchP41F139
def searchP41F141 : Formula := .imp searchP41F2 searchP41F138
def searchP41F142 : Formula := .imp searchP41F138 searchP41F141
def searchP41F143 : Formula := .imp searchP41F0 searchP41F141
def searchP41F144 : Formula := .imp searchP41F141 searchP41F143
def searchP41F145 : Formula := .imp searchP41F105 searchP41F52
def searchP41F146 : Formula := .imp searchP41F138 searchP41F145
def searchP41F147 : Formula := .imp searchP41F106 searchP41F146
def searchP41F148 : Formula := .imp searchP41F2 searchP41F147
def searchP41F149 : Formula := .imp searchP41F147 searchP41F148
def searchP41F150 : Formula := .imp searchP41F2 searchP41F146
def searchP41F151 : Formula := .imp searchP41F110 searchP41F150
def searchP41F152 : Formula := .imp searchP41F148 searchP41F151
def searchP41F153 : Formula := .imp searchP41F2 searchP41F145
def searchP41F154 : Formula := .imp searchP41F141 searchP41F153
def searchP41F155 : Formula := .imp searchP41F150 searchP41F154
def searchP41F156 : Formula := .imp searchP41F110 searchP41F155
def searchP41F157 : Formula := .imp searchP41F155 searchP41F156
def searchP41F158 : Formula := .imp searchP41F110 searchP41F154
def searchP41F159 : Formula := .imp searchP41F151 searchP41F158
def searchP41F160 : Formula := .imp searchP41F156 searchP41F159
def searchP41F161 : Formula := .imp searchP41F0 searchP41F158
def searchP41F162 : Formula := .imp searchP41F158 searchP41F161
def searchP41F163 : Formula := .imp searchP41F0 searchP41F154
def searchP41F164 : Formula := .imp searchP41F115 searchP41F163
def searchP41F165 : Formula := .imp searchP41F161 searchP41F164
def searchP41F166 : Formula := .imp searchP41F0 searchP41F153
def searchP41F167 : Formula := .imp searchP41F143 searchP41F166
def searchP41F168 : Formula := .imp searchP41F163 searchP41F167
def searchP41F169 : Formula := .imp searchP41F104 searchP41F1
def searchP41F170 : Formula := .imp searchP41F169 searchP41F153
def searchP41F171 : Formula := .imp searchP41F153 searchP41F170
def searchP41F172 : Formula := .imp searchP41F0 searchP41F171
def searchP41F173 : Formula := .imp searchP41F171 searchP41F172
def searchP41F174 : Formula := .imp searchP41F0 searchP41F170
def searchP41F175 : Formula := .imp searchP41F166 searchP41F174
def searchP41F176 : Formula := .imp searchP41F172 searchP41F175
def searchP41F177 : Formula := .imp searchP41F104 searchP41F50
def searchP41F178 : Formula := .imp searchP41F50 searchP41F177
def searchP41F179 : Formula := .imp searchP41F177 searchP41F50
def searchP41F180 : Formula := .imp searchP41F50 searchP41F179
def searchP41F181 : Formula := .imp searchP41F178 searchP41F51
def searchP41F182 : Formula := .imp searchP41F180 searchP41F181
def searchP41F183 : Formula := .imp searchP41F145 searchP41F51
def searchP41F184 : Formula := .imp searchP41F51 searchP41F183
def searchP41F185 : Formula := .imp searchP41F51 searchP41F104
def searchP41F186 : Formula := .imp searchP41F145 searchP41F185
def searchP41F187 : Formula := .imp searchP41F145 searchP41F104
def searchP41F188 : Formula := .imp searchP41F183 searchP41F187
def searchP41F189 : Formula := .imp searchP41F186 searchP41F188
def searchP41F190 : Formula := .imp searchP41F2 searchP41F187
def searchP41F191 : Formula := .imp searchP41F187 searchP41F190
def searchP41F192 : Formula := .imp searchP41F169 searchP41F190
def searchP41F193 : Formula := .imp searchP41F190 searchP41F192
def searchP41F194 : Formula := .imp searchP41F0 searchP41F192
def searchP41F195 : Formula := .imp searchP41F192 searchP41F194
def searchP41F196 : Formula := .imp searchP41F2 searchP41F104
def searchP41F197 : Formula := .imp searchP41F153 searchP41F196
def searchP41F198 : Formula := .imp searchP41F190 searchP41F197
def searchP41F199 : Formula := .imp searchP41F169 searchP41F198
def searchP41F200 : Formula := .imp searchP41F198 searchP41F199
def searchP41F201 : Formula := .imp searchP41F169 searchP41F197
def searchP41F202 : Formula := .imp searchP41F192 searchP41F201
def searchP41F203 : Formula := .imp searchP41F199 searchP41F202
def searchP41F204 : Formula := .imp searchP41F169 searchP41F196
def searchP41F205 : Formula := .imp searchP41F170 searchP41F204
def searchP41F206 : Formula := .imp searchP41F201 searchP41F205
def searchP41F207 : Formula := .imp searchP41F192 searchP41F206
def searchP41F208 : Formula := .imp searchP41F206 searchP41F207
def searchP41F209 : Formula := .imp searchP41F192 searchP41F205
def searchP41F210 : Formula := .imp searchP41F202 searchP41F209
def searchP41F211 : Formula := .imp searchP41F207 searchP41F210
def searchP41F212 : Formula := .imp searchP41F0 searchP41F209
def searchP41F213 : Formula := .imp searchP41F209 searchP41F212
def searchP41F214 : Formula := .imp searchP41F0 searchP41F205
def searchP41F215 : Formula := .imp searchP41F194 searchP41F214
def searchP41F216 : Formula := .imp searchP41F212 searchP41F215
def searchP41F217 : Formula := .imp searchP41F0 searchP41F204
def searchP41F218 : Formula := .imp searchP41F174 searchP41F217
def searchP41F219 : Formula := .imp searchP41F214 searchP41F218
def searchP41F220 : Formula := .imp searchP41F2 searchP41F169
def searchP41F221 : Formula := .imp searchP41F169 searchP41F220
def searchP41F222 : Formula := .imp searchP41F0 searchP41F221
def searchP41F223 : Formula := .imp searchP41F221 searchP41F222
def searchP41F224 : Formula := .imp searchP41F2 searchP41F1
def searchP41F225 : Formula := .imp searchP41F196 searchP41F224
def searchP41F226 : Formula := .imp searchP41F220 searchP41F225
def searchP41F227 : Formula := .imp searchP41F169 searchP41F226
def searchP41F228 : Formula := .imp searchP41F226 searchP41F227
def searchP41F229 : Formula := .imp searchP41F169 searchP41F225
def searchP41F230 : Formula := .imp searchP41F221 searchP41F229
def searchP41F231 : Formula := .imp searchP41F227 searchP41F230
def searchP41F232 : Formula := .imp searchP41F169 searchP41F224
def searchP41F233 : Formula := .imp searchP41F204 searchP41F232
def searchP41F234 : Formula := .imp searchP41F229 searchP41F233
def searchP41F235 : Formula := .imp searchP41F221 searchP41F234
def searchP41F236 : Formula := .imp searchP41F234 searchP41F235
def searchP41F237 : Formula := .imp searchP41F221 searchP41F233
def searchP41F238 : Formula := .imp searchP41F230 searchP41F237
def searchP41F239 : Formula := .imp searchP41F235 searchP41F238
def searchP41F240 : Formula := .imp searchP41F0 searchP41F237
def searchP41F241 : Formula := .imp searchP41F237 searchP41F240
def searchP41F242 : Formula := .imp searchP41F0 searchP41F233
def searchP41F243 : Formula := .imp searchP41F222 searchP41F242
def searchP41F244 : Formula := .imp searchP41F240 searchP41F243
def searchP41F245 : Formula := .imp searchP41F0 searchP41F232
def searchP41F246 : Formula := .imp searchP41F217 searchP41F245
def searchP41F247 : Formula := .imp searchP41F242 searchP41F246
def searchP41F248 : Formula := .imp searchP41F2 searchP41F2
def searchP41F249 : Formula := .imp searchP41F2 searchP41F248
def searchP41F250 : Formula := .imp searchP41F248 searchP41F2
def searchP41F251 : Formula := .imp searchP41F2 searchP41F250
def searchP41F252 : Formula := .imp searchP41F249 searchP41F248
def searchP41F253 : Formula := .imp searchP41F251 searchP41F252
def searchP41F254 : Formula := .imp searchP41F169 searchP41F248
def searchP41F255 : Formula := .imp searchP41F248 searchP41F254
def searchP41F256 : Formula := .imp searchP41F0 searchP41F254
def searchP41F257 : Formula := .imp searchP41F254 searchP41F256
def searchP41F258 : Formula := .imp searchP41F53 searchP41F2
def searchP41F259 : Formula := .imp searchP41F2 searchP41F258
def searchP41F260 : Formula := .imp searchP41F1 searchP41F52
def searchP41F261 : Formula := .imp searchP41F258 searchP41F260
def searchP41F262 : Formula := .imp searchP41F2 searchP41F261
def searchP41F263 : Formula := .imp searchP41F261 searchP41F262
def searchP41F264 : Formula := .imp searchP41F2 searchP41F260
def searchP41F265 : Formula := .imp searchP41F259 searchP41F264
def searchP41F266 : Formula := .imp searchP41F262 searchP41F265
def searchP41F267 : Formula := .imp searchP41F2 searchP41F264
def searchP41F268 : Formula := .imp searchP41F264 searchP41F267
def searchP41F269 : Formula := .imp searchP41F169 searchP41F267
def searchP41F270 : Formula := .imp searchP41F267 searchP41F269
def searchP41F271 : Formula := .imp searchP41F0 searchP41F269
def searchP41F272 : Formula := .imp searchP41F269 searchP41F271
def searchP41F273 : Formula := .imp searchP41F248 searchP41F264
def searchP41F274 : Formula := .imp searchP41F267 searchP41F273
def searchP41F275 : Formula := .imp searchP41F169 searchP41F274
def searchP41F276 : Formula := .imp searchP41F274 searchP41F275
def searchP41F277 : Formula := .imp searchP41F169 searchP41F273
def searchP41F278 : Formula := .imp searchP41F269 searchP41F277
def searchP41F279 : Formula := .imp searchP41F275 searchP41F278
def searchP41F280 : Formula := .imp searchP41F169 searchP41F264
def searchP41F281 : Formula := .imp searchP41F254 searchP41F280
def searchP41F282 : Formula := .imp searchP41F277 searchP41F281
def searchP41F283 : Formula := .imp searchP41F269 searchP41F282
def searchP41F284 : Formula := .imp searchP41F282 searchP41F283
def searchP41F285 : Formula := .imp searchP41F269 searchP41F281
def searchP41F286 : Formula := .imp searchP41F278 searchP41F285
def searchP41F287 : Formula := .imp searchP41F283 searchP41F286
def searchP41F288 : Formula := .imp searchP41F0 searchP41F285
def searchP41F289 : Formula := .imp searchP41F285 searchP41F288
def searchP41F290 : Formula := .imp searchP41F0 searchP41F281
def searchP41F291 : Formula := .imp searchP41F271 searchP41F290
def searchP41F292 : Formula := .imp searchP41F288 searchP41F291
def searchP41F293 : Formula := .imp searchP41F0 searchP41F280
def searchP41F294 : Formula := .imp searchP41F256 searchP41F293
def searchP41F295 : Formula := .imp searchP41F290 searchP41F294
def searchP41F296 : Formula := .imp searchP41F224 searchP41F56
def searchP41F297 : Formula := .imp searchP41F264 searchP41F296
def searchP41F298 : Formula := .imp searchP41F169 searchP41F297
def searchP41F299 : Formula := .imp searchP41F297 searchP41F298
def searchP41F300 : Formula := .imp searchP41F169 searchP41F296
def searchP41F301 : Formula := .imp searchP41F280 searchP41F300
def searchP41F302 : Formula := .imp searchP41F298 searchP41F301
def searchP41F303 : Formula := .imp searchP41F169 searchP41F56
def searchP41F304 : Formula := .imp searchP41F232 searchP41F303
def searchP41F305 : Formula := .imp searchP41F300 searchP41F304
def searchP41F306 : Formula := .imp searchP41F280 searchP41F305
def searchP41F307 : Formula := .imp searchP41F305 searchP41F306
def searchP41F308 : Formula := .imp searchP41F280 searchP41F304
def searchP41F309 : Formula := .imp searchP41F301 searchP41F308
def searchP41F310 : Formula := .imp searchP41F306 searchP41F309
def searchP41F311 : Formula := .imp searchP41F0 searchP41F308
def searchP41F312 : Formula := .imp searchP41F308 searchP41F311
def searchP41F313 : Formula := .imp searchP41F0 searchP41F304
def searchP41F314 : Formula := .imp searchP41F293 searchP41F313
def searchP41F315 : Formula := .imp searchP41F311 searchP41F314
def searchP41F316 : Formula := .imp searchP41F0 searchP41F303
def searchP41F317 : Formula := .imp searchP41F245 searchP41F316
def searchP41F318 : Formula := .imp searchP41F313 searchP41F317
def searchP41F319 : Formula := .imp searchP41F1 searchP41F104
def searchP41F320 : Formula := .imp searchP41F319 searchP41F303
def searchP41F321 : Formula := .imp searchP41F303 searchP41F320
def searchP41F322 : Formula := .imp searchP41F0 searchP41F321
def searchP41F323 : Formula := .imp searchP41F321 searchP41F322
def searchP41F324 : Formula := .imp searchP41F0 searchP41F320
def searchP41F325 : Formula := .imp searchP41F316 searchP41F324
def searchP41F326 : Formula := .imp searchP41F322 searchP41F325
def searchP41F327 : Formula := .imp searchP41F56 searchP41F51
def searchP41F328 : Formula := .imp searchP41F51 searchP41F327
def searchP41F329 : Formula := .imp searchP41F51 searchP41F1
def searchP41F330 : Formula := .imp searchP41F56 searchP41F329
def searchP41F331 : Formula := .imp searchP41F56 searchP41F1
def searchP41F332 : Formula := .imp searchP41F327 searchP41F331
def searchP41F333 : Formula := .imp searchP41F330 searchP41F332
def searchP41F334 : Formula := .imp searchP41F169 searchP41F331
def searchP41F335 : Formula := .imp searchP41F331 searchP41F334
def searchP41F336 : Formula := .imp searchP41F319 searchP41F334
def searchP41F337 : Formula := .imp searchP41F334 searchP41F336
def searchP41F338 : Formula := .imp searchP41F0 searchP41F336
def searchP41F339 : Formula := .imp searchP41F336 searchP41F338
def searchP41F340 : Formula := .imp searchP41F169 searchP41F1
def searchP41F341 : Formula := .imp searchP41F303 searchP41F340
def searchP41F342 : Formula := .imp searchP41F334 searchP41F341
def searchP41F343 : Formula := .imp searchP41F319 searchP41F342
def searchP41F344 : Formula := .imp searchP41F342 searchP41F343
def searchP41F345 : Formula := .imp searchP41F319 searchP41F341
def searchP41F346 : Formula := .imp searchP41F336 searchP41F345
def searchP41F347 : Formula := .imp searchP41F343 searchP41F346
def searchP41F348 : Formula := .imp searchP41F319 searchP41F340
def searchP41F349 : Formula := .imp searchP41F320 searchP41F348
def searchP41F350 : Formula := .imp searchP41F345 searchP41F349
def searchP41F351 : Formula := .imp searchP41F336 searchP41F350
def searchP41F352 : Formula := .imp searchP41F350 searchP41F351
def searchP41F353 : Formula := .imp searchP41F336 searchP41F349
def searchP41F354 : Formula := .imp searchP41F346 searchP41F353
def searchP41F355 : Formula := .imp searchP41F351 searchP41F354
def searchP41F356 : Formula := .imp searchP41F0 searchP41F353
def searchP41F357 : Formula := .imp searchP41F353 searchP41F356
def searchP41F358 : Formula := .imp searchP41F0 searchP41F349
def searchP41F359 : Formula := .imp searchP41F338 searchP41F358
def searchP41F360 : Formula := .imp searchP41F356 searchP41F359
def searchP41F361 : Formula := .imp searchP41F0 searchP41F348
def searchP41F362 : Formula := .imp searchP41F324 searchP41F361
def searchP41F363 : Formula := .imp searchP41F358 searchP41F362
def searchP41F364 : Formula := .imp searchP41F169 searchP41F319
def searchP41F365 : Formula := .imp searchP41F319 searchP41F364
def searchP41F366 : Formula := .imp searchP41F0 searchP41F365
def searchP41F367 : Formula := .imp searchP41F365 searchP41F366
def searchP41F368 : Formula := .imp searchP41F169 searchP41F104
def searchP41F369 : Formula := .imp searchP41F340 searchP41F368
def searchP41F370 : Formula := .imp searchP41F364 searchP41F369
def searchP41F371 : Formula := .imp searchP41F319 searchP41F370
def searchP41F372 : Formula := .imp searchP41F370 searchP41F371
def searchP41F373 : Formula := .imp searchP41F319 searchP41F369
def searchP41F374 : Formula := .imp searchP41F365 searchP41F373
def searchP41F375 : Formula := .imp searchP41F371 searchP41F374
def searchP41F376 : Formula := .imp searchP41F319 searchP41F368
def searchP41F377 : Formula := .imp searchP41F348 searchP41F376
def searchP41F378 : Formula := .imp searchP41F373 searchP41F377
def searchP41F379 : Formula := .imp searchP41F365 searchP41F378
def searchP41F380 : Formula := .imp searchP41F378 searchP41F379
def searchP41F381 : Formula := .imp searchP41F365 searchP41F377
def searchP41F382 : Formula := .imp searchP41F374 searchP41F381
def searchP41F383 : Formula := .imp searchP41F379 searchP41F382
def searchP41F384 : Formula := .imp searchP41F0 searchP41F381
def searchP41F385 : Formula := .imp searchP41F381 searchP41F384
def searchP41F386 : Formula := .imp searchP41F0 searchP41F377
def searchP41F387 : Formula := .imp searchP41F366 searchP41F386
def searchP41F388 : Formula := .imp searchP41F384 searchP41F387
def searchP41F389 : Formula := .imp searchP41F0 searchP41F376
def searchP41F390 : Formula := .imp searchP41F361 searchP41F389
def searchP41F391 : Formula := .imp searchP41F386 searchP41F390
def searchP41F392 : Formula := .imp searchP41F104 searchP41F196
def searchP41F393 : Formula := .imp searchP41F169 searchP41F392
def searchP41F394 : Formula := .imp searchP41F392 searchP41F393
def searchP41F395 : Formula := .imp searchP41F104 searchP41F220
def searchP41F396 : Formula := .imp searchP41F220 searchP41F395
def searchP41F397 : Formula := .imp searchP41F169 searchP41F396
def searchP41F398 : Formula := .imp searchP41F396 searchP41F397
def searchP41F399 : Formula := .imp searchP41F169 searchP41F395
def searchP41F400 : Formula := .imp searchP41F221 searchP41F399
def searchP41F401 : Formula := .imp searchP41F397 searchP41F400
def searchP41F402 : Formula := .imp searchP41F104 searchP41F226
def searchP41F403 : Formula := .imp searchP41F226 searchP41F402
def searchP41F404 : Formula := .imp searchP41F104 searchP41F225
def searchP41F405 : Formula := .imp searchP41F395 searchP41F404
def searchP41F406 : Formula := .imp searchP41F402 searchP41F405
def searchP41F407 : Formula := .imp searchP41F104 searchP41F224
def searchP41F408 : Formula := .imp searchP41F392 searchP41F407
def searchP41F409 : Formula := .imp searchP41F404 searchP41F408
def searchP41F410 : Formula := .imp searchP41F395 searchP41F409
def searchP41F411 : Formula := .imp searchP41F409 searchP41F410
def searchP41F412 : Formula := .imp searchP41F395 searchP41F408
def searchP41F413 : Formula := .imp searchP41F405 searchP41F412
def searchP41F414 : Formula := .imp searchP41F410 searchP41F413
def searchP41F415 : Formula := .imp searchP41F169 searchP41F412
def searchP41F416 : Formula := .imp searchP41F412 searchP41F415
def searchP41F417 : Formula := .imp searchP41F169 searchP41F408
def searchP41F418 : Formula := .imp searchP41F399 searchP41F417
def searchP41F419 : Formula := .imp searchP41F415 searchP41F418
def searchP41F420 : Formula := .imp searchP41F169 searchP41F407
def searchP41F421 : Formula := .imp searchP41F393 searchP41F420
def searchP41F422 : Formula := .imp searchP41F417 searchP41F421
def searchP41F423 : Formula := .imp searchP41F104 searchP41F248
def searchP41F424 : Formula := .imp searchP41F248 searchP41F423
def searchP41F425 : Formula := .imp searchP41F169 searchP41F423
def searchP41F426 : Formula := .imp searchP41F423 searchP41F425
def searchP41F427 : Formula := .imp searchP41F104 searchP41F267
def searchP41F428 : Formula := .imp searchP41F267 searchP41F427
def searchP41F429 : Formula := .imp searchP41F169 searchP41F427
def searchP41F430 : Formula := .imp searchP41F427 searchP41F429
def searchP41F431 : Formula := .imp searchP41F104 searchP41F274
def searchP41F432 : Formula := .imp searchP41F274 searchP41F431
def searchP41F433 : Formula := .imp searchP41F104 searchP41F273
def searchP41F434 : Formula := .imp searchP41F427 searchP41F433
def searchP41F435 : Formula := .imp searchP41F431 searchP41F434
def searchP41F436 : Formula := .imp searchP41F104 searchP41F264
def searchP41F437 : Formula := .imp searchP41F423 searchP41F436
def searchP41F438 : Formula := .imp searchP41F433 searchP41F437
def searchP41F439 : Formula := .imp searchP41F427 searchP41F438
def searchP41F440 : Formula := .imp searchP41F438 searchP41F439
def searchP41F441 : Formula := .imp searchP41F427 searchP41F437
def searchP41F442 : Formula := .imp searchP41F434 searchP41F441
def searchP41F443 : Formula := .imp searchP41F439 searchP41F442
def searchP41F444 : Formula := .imp searchP41F169 searchP41F441
def searchP41F445 : Formula := .imp searchP41F441 searchP41F444
def searchP41F446 : Formula := .imp searchP41F169 searchP41F437
def searchP41F447 : Formula := .imp searchP41F429 searchP41F446
def searchP41F448 : Formula := .imp searchP41F444 searchP41F447
def searchP41F449 : Formula := .imp searchP41F169 searchP41F436
def searchP41F450 : Formula := .imp searchP41F425 searchP41F449
def searchP41F451 : Formula := .imp searchP41F446 searchP41F450
def searchP41F452 : Formula := .imp searchP41F104 searchP41F297
def searchP41F453 : Formula := .imp searchP41F297 searchP41F452
def searchP41F454 : Formula := .imp searchP41F104 searchP41F296
def searchP41F455 : Formula := .imp searchP41F436 searchP41F454
def searchP41F456 : Formula := .imp searchP41F452 searchP41F455
def searchP41F457 : Formula := .imp searchP41F104 searchP41F56
def searchP41F458 : Formula := .imp searchP41F407 searchP41F457
def searchP41F459 : Formula := .imp searchP41F454 searchP41F458
def searchP41F460 : Formula := .imp searchP41F436 searchP41F459
def searchP41F461 : Formula := .imp searchP41F459 searchP41F460
def searchP41F462 : Formula := .imp searchP41F436 searchP41F458
def searchP41F463 : Formula := .imp searchP41F455 searchP41F462
def searchP41F464 : Formula := .imp searchP41F460 searchP41F463
def searchP41F465 : Formula := .imp searchP41F169 searchP41F462
def searchP41F466 : Formula := .imp searchP41F462 searchP41F465
def searchP41F467 : Formula := .imp searchP41F169 searchP41F458
def searchP41F468 : Formula := .imp searchP41F449 searchP41F467
def searchP41F469 : Formula := .imp searchP41F465 searchP41F468
def searchP41F470 : Formula := .imp searchP41F169 searchP41F457
def searchP41F471 : Formula := .imp searchP41F420 searchP41F470
def searchP41F472 : Formula := .imp searchP41F467 searchP41F471
def searchP41F473 : Formula := .neg searchP41F3
def searchP41F474 : Formula := .imp searchP41F473 searchP41F56
def searchP41F475 : Formula := .imp searchP41F56 searchP41F474
def searchP41F476 : Formula := .imp searchP41F104 searchP41F475
def searchP41F477 : Formula := .imp searchP41F475 searchP41F476
def searchP41F478 : Formula := .imp searchP41F104 searchP41F474
def searchP41F479 : Formula := .imp searchP41F457 searchP41F478
def searchP41F480 : Formula := .imp searchP41F476 searchP41F479
def searchP41F481 : Formula := .imp searchP41F169 searchP41F479
def searchP41F482 : Formula := .imp searchP41F479 searchP41F481
def searchP41F483 : Formula := .imp searchP41F169 searchP41F478
def searchP41F484 : Formula := .imp searchP41F470 searchP41F483
def searchP41F485 : Formula := .imp searchP41F481 searchP41F484
def searchP41F486 : Formula := .imp searchP41F2 searchP41F473
def searchP41F487 : Formula := .imp searchP41F473 searchP41F486
def searchP41F488 : Formula := .neg searchP41F486
def searchP41F489 : Formula := .neg searchP41F488
def searchP41F490 : Formula := .imp searchP41F489 searchP41F473
def searchP41F491 : Formula := .imp searchP41F473 searchP41F490
def searchP41F492 : Formula := .imp searchP41F3 searchP41F488
def searchP41F493 : Formula := .imp searchP41F490 searchP41F492
def searchP41F494 : Formula := .imp searchP41F473 searchP41F493
def searchP41F495 : Formula := .imp searchP41F493 searchP41F494
def searchP41F496 : Formula := .imp searchP41F473 searchP41F492
def searchP41F497 : Formula := .imp searchP41F491 searchP41F496
def searchP41F498 : Formula := .imp searchP41F494 searchP41F497
def searchP41F499 : Formula := .imp searchP41F486 searchP41F2
def searchP41F500 : Formula := .imp searchP41F492 searchP41F499
def searchP41F501 : Formula := .imp searchP41F473 searchP41F500
def searchP41F502 : Formula := .imp searchP41F500 searchP41F501
def searchP41F503 : Formula := .imp searchP41F473 searchP41F499
def searchP41F504 : Formula := .imp searchP41F496 searchP41F503
def searchP41F505 : Formula := .imp searchP41F501 searchP41F504
def searchP41F506 : Formula := .imp searchP41F473 searchP41F2
def searchP41F507 : Formula := .imp searchP41F487 searchP41F506
def searchP41F508 : Formula := .imp searchP41F503 searchP41F507
def searchP41F509 : Formula := .imp searchP41F104 searchP41F506
def searchP41F510 : Formula := .imp searchP41F506 searchP41F509
def searchP41F511 : Formula := .imp searchP41F169 searchP41F509
def searchP41F512 : Formula := .imp searchP41F509 searchP41F511
def searchP41F513 : Formula := .imp searchP41F473 searchP41F52
def searchP41F514 : Formula := .imp searchP41F506 searchP41F513
def searchP41F515 : Formula := .imp searchP41F474 searchP41F514
def searchP41F516 : Formula := .imp searchP41F104 searchP41F515
def searchP41F517 : Formula := .imp searchP41F515 searchP41F516
def searchP41F518 : Formula := .imp searchP41F104 searchP41F514
def searchP41F519 : Formula := .imp searchP41F478 searchP41F518
def searchP41F520 : Formula := .imp searchP41F516 searchP41F519
def searchP41F521 : Formula := .imp searchP41F104 searchP41F513
def searchP41F522 : Formula := .imp searchP41F509 searchP41F521
def searchP41F523 : Formula := .imp searchP41F518 searchP41F522
def searchP41F524 : Formula := .imp searchP41F478 searchP41F523
def searchP41F525 : Formula := .imp searchP41F523 searchP41F524
def searchP41F526 : Formula := .imp searchP41F478 searchP41F522
def searchP41F527 : Formula := .imp searchP41F519 searchP41F526
def searchP41F528 : Formula := .imp searchP41F524 searchP41F527
def searchP41F529 : Formula := .imp searchP41F169 searchP41F526
def searchP41F530 : Formula := .imp searchP41F526 searchP41F529
def searchP41F531 : Formula := .imp searchP41F169 searchP41F522
def searchP41F532 : Formula := .imp searchP41F483 searchP41F531
def searchP41F533 : Formula := .imp searchP41F529 searchP41F532
def searchP41F534 : Formula := .imp searchP41F169 searchP41F521
def searchP41F535 : Formula := .imp searchP41F511 searchP41F534
def searchP41F536 : Formula := .imp searchP41F531 searchP41F535
def searchP41F537 : Formula := .imp searchP41F0 searchP41F513
def searchP41F538 : Formula := .imp searchP41F513 searchP41F537
def searchP41F539 : Formula := .imp searchP41F104 searchP41F538
def searchP41F540 : Formula := .imp searchP41F538 searchP41F539
def searchP41F541 : Formula := .imp searchP41F104 searchP41F537
def searchP41F542 : Formula := .imp searchP41F521 searchP41F541
def searchP41F543 : Formula := .imp searchP41F539 searchP41F542
def searchP41F544 : Formula := .imp searchP41F169 searchP41F542
def searchP41F545 : Formula := .imp searchP41F542 searchP41F544
def searchP41F546 : Formula := .imp searchP41F169 searchP41F541
def searchP41F547 : Formula := .imp searchP41F534 searchP41F546
def searchP41F548 : Formula := .imp searchP41F544 searchP41F547
def searchP41F549 : Formula := .imp searchP41F513 searchP41F51
def searchP41F550 : Formula := .imp searchP41F51 searchP41F549
def searchP41F551 : Formula := .imp searchP41F51 searchP41F3
def searchP41F552 : Formula := .imp searchP41F513 searchP41F551
def searchP41F553 : Formula := .imp searchP41F513 searchP41F3
def searchP41F554 : Formula := .imp searchP41F549 searchP41F553
def searchP41F555 : Formula := .imp searchP41F552 searchP41F554
def searchP41F556 : Formula := .imp searchP41F0 searchP41F553
def searchP41F557 : Formula := .imp searchP41F553 searchP41F556
def searchP41F558 : Formula := .imp searchP41F104 searchP41F556
def searchP41F559 : Formula := .imp searchP41F556 searchP41F558
def searchP41F560 : Formula := .imp searchP41F169 searchP41F558
def searchP41F561 : Formula := .imp searchP41F558 searchP41F560
def searchP41F562 : Formula := .imp searchP41F537 searchP41F4
def searchP41F563 : Formula := .imp searchP41F556 searchP41F562
def searchP41F564 : Formula := .imp searchP41F104 searchP41F563
def searchP41F565 : Formula := .imp searchP41F563 searchP41F564
def searchP41F566 : Formula := .imp searchP41F104 searchP41F562
def searchP41F567 : Formula := .imp searchP41F558 searchP41F566
def searchP41F568 : Formula := .imp searchP41F564 searchP41F567
def searchP41F569 : Formula := .imp searchP41F104 searchP41F4
def searchP41F570 : Formula := .imp searchP41F541 searchP41F569
def searchP41F571 : Formula := .imp searchP41F566 searchP41F570
def searchP41F572 : Formula := .imp searchP41F558 searchP41F571
def searchP41F573 : Formula := .imp searchP41F571 searchP41F572
def searchP41F574 : Formula := .imp searchP41F558 searchP41F570
def searchP41F575 : Formula := .imp searchP41F567 searchP41F574
def searchP41F576 : Formula := .imp searchP41F572 searchP41F575
def searchP41F577 : Formula := .imp searchP41F169 searchP41F574
def searchP41F578 : Formula := .imp searchP41F574 searchP41F577
def searchP41F579 : Formula := .imp searchP41F169 searchP41F570
def searchP41F580 : Formula := .imp searchP41F560 searchP41F579
def searchP41F581 : Formula := .imp searchP41F577 searchP41F580
def searchP41F582 : Formula := .imp searchP41F169 searchP41F569
def searchP41F583 : Formula := .imp searchP41F546 searchP41F582
def searchP41F584 : Formula := .imp searchP41F579 searchP41F583
def searchP41F585 : Formula := .imp searchP41F104 searchP41F104
def searchP41F586 : Formula := .imp searchP41F104 searchP41F585
def searchP41F587 : Formula := .imp searchP41F585 searchP41F104
def searchP41F588 : Formula := .imp searchP41F104 searchP41F587
def searchP41F589 : Formula := .imp searchP41F586 searchP41F585
def searchP41F590 : Formula := .imp searchP41F588 searchP41F589
def searchP41F591 : Formula := .imp searchP41F169 searchP41F585
def searchP41F592 : Formula := .imp searchP41F585 searchP41F591
def searchP41F593 : Formula := .imp searchP41F53 searchP41F104
def searchP41F594 : Formula := .imp searchP41F104 searchP41F593
def searchP41F595 : Formula := .imp searchP41F593 searchP41F80
def searchP41F596 : Formula := .imp searchP41F104 searchP41F595
def searchP41F597 : Formula := .imp searchP41F595 searchP41F596
def searchP41F598 : Formula := .imp searchP41F104 searchP41F80
def searchP41F599 : Formula := .imp searchP41F594 searchP41F598
def searchP41F600 : Formula := .imp searchP41F596 searchP41F599
def searchP41F601 : Formula := .imp searchP41F104 searchP41F598
def searchP41F602 : Formula := .imp searchP41F598 searchP41F601
def searchP41F603 : Formula := .imp searchP41F169 searchP41F601
def searchP41F604 : Formula := .imp searchP41F601 searchP41F603
def searchP41F605 : Formula := .imp searchP41F585 searchP41F598
def searchP41F606 : Formula := .imp searchP41F601 searchP41F605
def searchP41F607 : Formula := .imp searchP41F169 searchP41F606
def searchP41F608 : Formula := .imp searchP41F606 searchP41F607
def searchP41F609 : Formula := .imp searchP41F169 searchP41F605
def searchP41F610 : Formula := .imp searchP41F603 searchP41F609
def searchP41F611 : Formula := .imp searchP41F607 searchP41F610
def searchP41F612 : Formula := .imp searchP41F169 searchP41F598
def searchP41F613 : Formula := .imp searchP41F591 searchP41F612
def searchP41F614 : Formula := .imp searchP41F609 searchP41F613
def searchP41F615 : Formula := .imp searchP41F104 searchP41F52
def searchP41F616 : Formula := .imp searchP41F569 searchP41F615
def searchP41F617 : Formula := .imp searchP41F598 searchP41F616
def searchP41F618 : Formula := .imp searchP41F169 searchP41F617
def searchP41F619 : Formula := .imp searchP41F617 searchP41F618
def searchP41F620 : Formula := .imp searchP41F169 searchP41F616
def searchP41F621 : Formula := .imp searchP41F612 searchP41F620
def searchP41F622 : Formula := .imp searchP41F618 searchP41F621
def searchP41F623 : Formula := .imp searchP41F169 searchP41F615
def searchP41F624 : Formula := .imp searchP41F582 searchP41F623
def searchP41F625 : Formula := .imp searchP41F620 searchP41F624
def searchP41F626 : Formula := .imp searchP41F319 searchP41F623
def searchP41F627 : Formula := .imp searchP41F623 searchP41F626
def searchP41F628 : Formula := .imp searchP41F0 searchP41F626
def searchP41F629 : Formula := .imp searchP41F626 searchP41F628
def searchP41F630 : Formula := .imp searchP41F169 searchP41F52
def searchP41F631 : Formula := .imp searchP41F368 searchP41F630
def searchP41F632 : Formula := .imp searchP41F623 searchP41F631
def searchP41F633 : Formula := .imp searchP41F319 searchP41F632
def searchP41F634 : Formula := .imp searchP41F632 searchP41F633
def searchP41F635 : Formula := .imp searchP41F319 searchP41F631
def searchP41F636 : Formula := .imp searchP41F626 searchP41F635
def searchP41F637 : Formula := .imp searchP41F633 searchP41F636
def searchP41F638 : Formula := .imp searchP41F319 searchP41F630
def searchP41F639 : Formula := .imp searchP41F376 searchP41F638
def searchP41F640 : Formula := .imp searchP41F635 searchP41F639
def searchP41F641 : Formula := .imp searchP41F626 searchP41F640
def searchP41F642 : Formula := .imp searchP41F640 searchP41F641
def searchP41F643 : Formula := .imp searchP41F626 searchP41F639
def searchP41F644 : Formula := .imp searchP41F636 searchP41F643
def searchP41F645 : Formula := .imp searchP41F641 searchP41F644
def searchP41F646 : Formula := .imp searchP41F0 searchP41F643
def searchP41F647 : Formula := .imp searchP41F643 searchP41F646
def searchP41F648 : Formula := .imp searchP41F0 searchP41F639
def searchP41F649 : Formula := .imp searchP41F628 searchP41F648
def searchP41F650 : Formula := .imp searchP41F646 searchP41F649
def searchP41F651 : Formula := .imp searchP41F0 searchP41F638
def searchP41F652 : Formula := .imp searchP41F389 searchP41F651
def searchP41F653 : Formula := .imp searchP41F648 searchP41F652
def searchP41F654 : Formula := .all searchP41F651
def searchP41F655 : Formula := .atom 1 [0, 1]
def searchP41F656 : Formula := .all searchP41F638
def searchP41F657 : Formula := .imp searchP41F655 searchP41F656
def searchP41F658 : Formula := .imp searchP41F654 searchP41F657
def searchP41F659 : Formula := .atom 1 [0, 0]
def searchP41F660 : Formula := .neg searchP41F659
def searchP41F661 : Formula := .neg searchP41F660
def searchP41F662 : Formula := .imp searchP41F655 searchP41F661
def searchP41F663 : Formula := .neg searchP41F662
def searchP41F664 : Formula := .imp searchP41F659 searchP41F663
def searchP41F665 : Formula := .all searchP41F630
def searchP41F666 : Formula := .imp searchP41F664 searchP41F665
def searchP41F667 : Formula := .imp searchP41F656 searchP41F666
def searchP41F668 : Formula := .imp searchP41F663 searchP41F659
def searchP41F669 : Formula := .all searchP41F52
def searchP41F670 : Formula := .imp searchP41F668 searchP41F669
def searchP41F671 : Formula := .imp searchP41F665 searchP41F670
def searchP41F672 : Formula := .imp searchP41F664 searchP41F671
def searchP41F673 : Formula := .imp searchP41F671 searchP41F672
def searchP41F674 : Formula := .imp searchP41F664 searchP41F670
def searchP41F675 : Formula := .imp searchP41F666 searchP41F674
def searchP41F676 : Formula := .imp searchP41F672 searchP41F675
def searchP41F677 : Formula := .imp searchP41F656 searchP41F675
def searchP41F678 : Formula := .imp searchP41F675 searchP41F677
def searchP41F679 : Formula := .imp searchP41F656 searchP41F674
def searchP41F680 : Formula := .imp searchP41F667 searchP41F679
def searchP41F681 : Formula := .imp searchP41F677 searchP41F680
def searchP41F682 : Formula := .imp searchP41F655 searchP41F679
def searchP41F683 : Formula := .imp searchP41F679 searchP41F682
def searchP41F684 : Formula := .imp searchP41F655 searchP41F674
def searchP41F685 : Formula := .imp searchP41F657 searchP41F684
def searchP41F686 : Formula := .imp searchP41F682 searchP41F685
def searchP41F687 : Formula := .imp searchP41F654 searchP41F685
def searchP41F688 : Formula := .imp searchP41F685 searchP41F687
def searchP41F689 : Formula := .imp searchP41F654 searchP41F684
def searchP41F690 : Formula := .imp searchP41F658 searchP41F689
def searchP41F691 : Formula := .imp searchP41F687 searchP41F690
def searchP41F692 : Formula := .imp searchP41F669 searchP41F52
def searchP41F693 : Formula := .imp searchP41F668 searchP41F692
def searchP41F694 : Formula := .imp searchP41F692 searchP41F693
def searchP41F695 : Formula := .imp searchP41F664 searchP41F693
def searchP41F696 : Formula := .imp searchP41F693 searchP41F695
def searchP41F697 : Formula := .imp searchP41F655 searchP41F695
def searchP41F698 : Formula := .imp searchP41F695 searchP41F697
def searchP41F699 : Formula := .imp searchP41F668 searchP41F52
def searchP41F700 : Formula := .imp searchP41F670 searchP41F699
def searchP41F701 : Formula := .imp searchP41F693 searchP41F700
def searchP41F702 : Formula := .imp searchP41F664 searchP41F701
def searchP41F703 : Formula := .imp searchP41F701 searchP41F702
def searchP41F704 : Formula := .imp searchP41F664 searchP41F700
def searchP41F705 : Formula := .imp searchP41F695 searchP41F704
def searchP41F706 : Formula := .imp searchP41F702 searchP41F705
def searchP41F707 : Formula := .imp searchP41F664 searchP41F699
def searchP41F708 : Formula := .imp searchP41F674 searchP41F707
def searchP41F709 : Formula := .imp searchP41F704 searchP41F708
def searchP41F710 : Formula := .imp searchP41F695 searchP41F709
def searchP41F711 : Formula := .imp searchP41F709 searchP41F710
def searchP41F712 : Formula := .imp searchP41F695 searchP41F708
def searchP41F713 : Formula := .imp searchP41F705 searchP41F712
def searchP41F714 : Formula := .imp searchP41F710 searchP41F713
def searchP41F715 : Formula := .imp searchP41F655 searchP41F712
def searchP41F716 : Formula := .imp searchP41F712 searchP41F715
def searchP41F717 : Formula := .imp searchP41F655 searchP41F708
def searchP41F718 : Formula := .imp searchP41F697 searchP41F717
def searchP41F719 : Formula := .imp searchP41F715 searchP41F718
def searchP41F720 : Formula := .imp searchP41F655 searchP41F707
def searchP41F721 : Formula := .imp searchP41F684 searchP41F720
def searchP41F722 : Formula := .imp searchP41F717 searchP41F721
def searchP41F723 : Formula := .neg searchP41F668
def searchP41F724 : Formula := .neg searchP41F723
def searchP41F725 : Formula := .imp searchP41F724 searchP41F699
def searchP41F726 : Formula := .imp searchP41F699 searchP41F725
def searchP41F727 : Formula := .imp searchP41F664 searchP41F726
def searchP41F728 : Formula := .imp searchP41F726 searchP41F727
def searchP41F729 : Formula := .imp searchP41F664 searchP41F725
def searchP41F730 : Formula := .imp searchP41F707 searchP41F729
def searchP41F731 : Formula := .imp searchP41F727 searchP41F730
def searchP41F732 : Formula := .imp searchP41F655 searchP41F730
def searchP41F733 : Formula := .imp searchP41F730 searchP41F732
def searchP41F734 : Formula := .imp searchP41F655 searchP41F729
def searchP41F735 : Formula := .imp searchP41F720 searchP41F734
def searchP41F736 : Formula := .imp searchP41F732 searchP41F735
def searchP41F737 : Formula := .imp searchP41F668 searchP41F724
def searchP41F738 : Formula := .imp searchP41F724 searchP41F737
def searchP41F739 : Formula := .neg searchP41F737
def searchP41F740 : Formula := .neg searchP41F739
def searchP41F741 : Formula := .imp searchP41F740 searchP41F724
def searchP41F742 : Formula := .imp searchP41F724 searchP41F741
def searchP41F743 : Formula := .imp searchP41F723 searchP41F739
def searchP41F744 : Formula := .imp searchP41F741 searchP41F743
def searchP41F745 : Formula := .imp searchP41F724 searchP41F744
def searchP41F746 : Formula := .imp searchP41F744 searchP41F745
def searchP41F747 : Formula := .imp searchP41F724 searchP41F743
def searchP41F748 : Formula := .imp searchP41F742 searchP41F747
def searchP41F749 : Formula := .imp searchP41F745 searchP41F748
def searchP41F750 : Formula := .imp searchP41F737 searchP41F668
def searchP41F751 : Formula := .imp searchP41F743 searchP41F750
def searchP41F752 : Formula := .imp searchP41F724 searchP41F751
def searchP41F753 : Formula := .imp searchP41F751 searchP41F752
def searchP41F754 : Formula := .imp searchP41F724 searchP41F750
def searchP41F755 : Formula := .imp searchP41F747 searchP41F754
def searchP41F756 : Formula := .imp searchP41F752 searchP41F755
def searchP41F757 : Formula := .imp searchP41F724 searchP41F668
def searchP41F758 : Formula := .imp searchP41F738 searchP41F757
def searchP41F759 : Formula := .imp searchP41F754 searchP41F758
def searchP41F760 : Formula := .imp searchP41F664 searchP41F757
def searchP41F761 : Formula := .imp searchP41F757 searchP41F760
def searchP41F762 : Formula := .imp searchP41F655 searchP41F760
def searchP41F763 : Formula := .imp searchP41F760 searchP41F762
def searchP41F764 : Formula := .imp searchP41F724 searchP41F52
def searchP41F765 : Formula := .imp searchP41F757 searchP41F764
def searchP41F766 : Formula := .imp searchP41F725 searchP41F765
def searchP41F767 : Formula := .imp searchP41F664 searchP41F766
def searchP41F768 : Formula := .imp searchP41F766 searchP41F767
def searchP41F769 : Formula := .imp searchP41F664 searchP41F765
def searchP41F770 : Formula := .imp searchP41F729 searchP41F769
def searchP41F771 : Formula := .imp searchP41F767 searchP41F770
def searchP41F772 : Formula := .imp searchP41F664 searchP41F764
def searchP41F773 : Formula := .imp searchP41F760 searchP41F772
def searchP41F774 : Formula := .imp searchP41F769 searchP41F773
def searchP41F775 : Formula := .imp searchP41F729 searchP41F774
def searchP41F776 : Formula := .imp searchP41F774 searchP41F775
def searchP41F777 : Formula := .imp searchP41F729 searchP41F773
def searchP41F778 : Formula := .imp searchP41F770 searchP41F777
def searchP41F779 : Formula := .imp searchP41F775 searchP41F778
def searchP41F780 : Formula := .imp searchP41F655 searchP41F777
def searchP41F781 : Formula := .imp searchP41F777 searchP41F780
def searchP41F782 : Formula := .imp searchP41F655 searchP41F773
def searchP41F783 : Formula := .imp searchP41F734 searchP41F782
def searchP41F784 : Formula := .imp searchP41F780 searchP41F783
def searchP41F785 : Formula := .imp searchP41F655 searchP41F772
def searchP41F786 : Formula := .imp searchP41F762 searchP41F785
def searchP41F787 : Formula := .imp searchP41F782 searchP41F786
def searchP41F788 : Formula := .imp searchP41F664 searchP41F723
def searchP41F789 : Formula := .neg searchP41F788
def searchP41F790 : Formula := .imp searchP41F789 searchP41F772
def searchP41F791 : Formula := .imp searchP41F772 searchP41F790
def searchP41F792 : Formula := .imp searchP41F655 searchP41F791
def searchP41F793 : Formula := .imp searchP41F791 searchP41F792
def searchP41F794 : Formula := .imp searchP41F655 searchP41F790
def searchP41F795 : Formula := .imp searchP41F785 searchP41F794
def searchP41F796 : Formula := .imp searchP41F792 searchP41F795
def searchP41F797 : Formula := .imp searchP41F764 searchP41F51
def searchP41F798 : Formula := .imp searchP41F51 searchP41F797
def searchP41F799 : Formula := .imp searchP41F51 searchP41F723
def searchP41F800 : Formula := .imp searchP41F764 searchP41F799
def searchP41F801 : Formula := .imp searchP41F764 searchP41F723
def searchP41F802 : Formula := .imp searchP41F797 searchP41F801
def searchP41F803 : Formula := .imp searchP41F800 searchP41F802
def searchP41F804 : Formula := .imp searchP41F664 searchP41F801
def searchP41F805 : Formula := .imp searchP41F801 searchP41F804
def searchP41F806 : Formula := .imp searchP41F789 searchP41F804
def searchP41F807 : Formula := .imp searchP41F804 searchP41F806
def searchP41F808 : Formula := .imp searchP41F655 searchP41F806
def searchP41F809 : Formula := .imp searchP41F806 searchP41F808
def searchP41F810 : Formula := .imp searchP41F772 searchP41F788
def searchP41F811 : Formula := .imp searchP41F804 searchP41F810
def searchP41F812 : Formula := .imp searchP41F789 searchP41F811
def searchP41F813 : Formula := .imp searchP41F811 searchP41F812
def searchP41F814 : Formula := .imp searchP41F789 searchP41F810
def searchP41F815 : Formula := .imp searchP41F806 searchP41F814
def searchP41F816 : Formula := .imp searchP41F812 searchP41F815
def searchP41F817 : Formula := .imp searchP41F789 searchP41F788
def searchP41F818 : Formula := .imp searchP41F790 searchP41F817
def searchP41F819 : Formula := .imp searchP41F814 searchP41F818
def searchP41F820 : Formula := .imp searchP41F806 searchP41F819
def searchP41F821 : Formula := .imp searchP41F819 searchP41F820
def searchP41F822 : Formula := .imp searchP41F806 searchP41F818
def searchP41F823 : Formula := .imp searchP41F815 searchP41F822
def searchP41F824 : Formula := .imp searchP41F820 searchP41F823
def searchP41F825 : Formula := .imp searchP41F655 searchP41F822
def searchP41F826 : Formula := .imp searchP41F822 searchP41F825
def searchP41F827 : Formula := .imp searchP41F655 searchP41F818
def searchP41F828 : Formula := .imp searchP41F808 searchP41F827
def searchP41F829 : Formula := .imp searchP41F825 searchP41F828
def searchP41F830 : Formula := .imp searchP41F655 searchP41F817
def searchP41F831 : Formula := .imp searchP41F794 searchP41F830
def searchP41F832 : Formula := .imp searchP41F827 searchP41F831
def searchP41F833 : Formula := .imp searchP41F789 searchP41F789
def searchP41F834 : Formula := .imp searchP41F789 searchP41F833
def searchP41F835 : Formula := .imp searchP41F833 searchP41F789
def searchP41F836 : Formula := .imp searchP41F789 searchP41F835
def searchP41F837 : Formula := .imp searchP41F834 searchP41F833
def searchP41F838 : Formula := .imp searchP41F836 searchP41F837
def searchP41F839 : Formula := .imp searchP41F655 searchP41F833
def searchP41F840 : Formula := .imp searchP41F833 searchP41F839
def searchP41F841 : Formula := .imp searchP41F53 searchP41F789
def searchP41F842 : Formula := .imp searchP41F789 searchP41F841
def searchP41F843 : Formula := .imp searchP41F788 searchP41F52
def searchP41F844 : Formula := .imp searchP41F841 searchP41F843
def searchP41F845 : Formula := .imp searchP41F789 searchP41F844
def searchP41F846 : Formula := .imp searchP41F844 searchP41F845
def searchP41F847 : Formula := .imp searchP41F789 searchP41F843
def searchP41F848 : Formula := .imp searchP41F842 searchP41F847
def searchP41F849 : Formula := .imp searchP41F845 searchP41F848
def searchP41F850 : Formula := .imp searchP41F789 searchP41F847
def searchP41F851 : Formula := .imp searchP41F847 searchP41F850
def searchP41F852 : Formula := .imp searchP41F655 searchP41F850
def searchP41F853 : Formula := .imp searchP41F850 searchP41F852
def searchP41F854 : Formula := .imp searchP41F833 searchP41F847
def searchP41F855 : Formula := .imp searchP41F850 searchP41F854
def searchP41F856 : Formula := .imp searchP41F655 searchP41F855
def searchP41F857 : Formula := .imp searchP41F855 searchP41F856
def searchP41F858 : Formula := .imp searchP41F655 searchP41F854
def searchP41F859 : Formula := .imp searchP41F852 searchP41F858
def searchP41F860 : Formula := .imp searchP41F856 searchP41F859
def searchP41F861 : Formula := .imp searchP41F655 searchP41F847
def searchP41F862 : Formula := .imp searchP41F839 searchP41F861
def searchP41F863 : Formula := .imp searchP41F858 searchP41F862
def searchP41F864 : Formula := .imp searchP41F789 searchP41F52
def searchP41F865 : Formula := .imp searchP41F817 searchP41F864
def searchP41F866 : Formula := .imp searchP41F847 searchP41F865
def searchP41F867 : Formula := .imp searchP41F655 searchP41F866
def searchP41F868 : Formula := .imp searchP41F866 searchP41F867
def searchP41F869 : Formula := .imp searchP41F655 searchP41F865
def searchP41F870 : Formula := .imp searchP41F861 searchP41F869
def searchP41F871 : Formula := .imp searchP41F867 searchP41F870
def searchP41F872 : Formula := .imp searchP41F655 searchP41F864
def searchP41F873 : Formula := .imp searchP41F830 searchP41F872
def searchP41F874 : Formula := .imp searchP41F869 searchP41F873
def searchP41F875 : Formula := .atom 1 [0, 2]
def searchP41F876 : Formula := .imp searchP41F875 searchP41F661
def searchP41F877 : Formula := .neg searchP41F876
def searchP41F878 : Formula := .imp searchP41F655 searchP41F877
def searchP41F879 : Formula := .imp searchP41F877 searchP41F655
def searchP41F880 : Formula := .neg searchP41F879
def searchP41F881 : Formula := .imp searchP41F878 searchP41F880
def searchP41F882 : Formula := .neg searchP41F881
def searchP41F883 : Formula := .all searchP41F882
def searchP41F884 : Formula := .imp searchP41F883 searchP41F872
def searchP41F885 : Formula := .imp searchP41F872 searchP41F884
def searchP41F886 : Formula := .all searchP41F875
def searchP41F887 : Formula := .imp searchP41F886 searchP41F884
def searchP41F888 : Formula := .imp searchP41F884 searchP41F887
def searchP41F889 : Formula := .imp searchP41F883 searchP41F789
def searchP41F890 : Formula := .imp searchP41F655 searchP41F889
def searchP41F891 : Formula := .imp searchP41F889 searchP41F890
def searchP41F892 : Formula := .imp searchP41F883 searchP41F890
def searchP41F893 : Formula := .imp searchP41F890 searchP41F892
def searchP41F894 : Formula := .imp searchP41F886 searchP41F892
def searchP41F895 : Formula := .imp searchP41F892 searchP41F894
def searchP41F896 : Formula := .imp searchP41F655 searchP41F883
def searchP41F897 : Formula := .imp searchP41F883 searchP41F896
def searchP41F898 : Formula := .imp searchP41F886 searchP41F897
def searchP41F899 : Formula := .imp searchP41F897 searchP41F898
def searchP41F900 : Formula := .imp searchP41F655 searchP41F789
def searchP41F901 : Formula := .imp searchP41F896 searchP41F900
def searchP41F902 : Formula := .imp searchP41F890 searchP41F901
def searchP41F903 : Formula := .imp searchP41F883 searchP41F902
def searchP41F904 : Formula := .imp searchP41F902 searchP41F903
def searchP41F905 : Formula := .imp searchP41F883 searchP41F901
def searchP41F906 : Formula := .imp searchP41F892 searchP41F905
def searchP41F907 : Formula := .imp searchP41F903 searchP41F906
def searchP41F908 : Formula := .imp searchP41F883 searchP41F900
def searchP41F909 : Formula := .imp searchP41F897 searchP41F908
def searchP41F910 : Formula := .imp searchP41F905 searchP41F909
def searchP41F911 : Formula := .imp searchP41F892 searchP41F910
def searchP41F912 : Formula := .imp searchP41F910 searchP41F911
def searchP41F913 : Formula := .imp searchP41F892 searchP41F909
def searchP41F914 : Formula := .imp searchP41F906 searchP41F913
def searchP41F915 : Formula := .imp searchP41F911 searchP41F914
def searchP41F916 : Formula := .imp searchP41F886 searchP41F913
def searchP41F917 : Formula := .imp searchP41F913 searchP41F916
def searchP41F918 : Formula := .imp searchP41F886 searchP41F909
def searchP41F919 : Formula := .imp searchP41F894 searchP41F918
def searchP41F920 : Formula := .imp searchP41F916 searchP41F919
def searchP41F921 : Formula := .imp searchP41F886 searchP41F908
def searchP41F922 : Formula := .imp searchP41F898 searchP41F921
def searchP41F923 : Formula := .imp searchP41F918 searchP41F922
def searchP41F924 : Formula := .imp searchP41F655 searchP41F52
def searchP41F925 : Formula := .imp searchP41F900 searchP41F924
def searchP41F926 : Formula := .imp searchP41F872 searchP41F925
def searchP41F927 : Formula := .imp searchP41F883 searchP41F926
def searchP41F928 : Formula := .imp searchP41F926 searchP41F927
def searchP41F929 : Formula := .imp searchP41F883 searchP41F925
def searchP41F930 : Formula := .imp searchP41F884 searchP41F929
def searchP41F931 : Formula := .imp searchP41F927 searchP41F930
def searchP41F932 : Formula := .imp searchP41F883 searchP41F924
def searchP41F933 : Formula := .imp searchP41F908 searchP41F932
def searchP41F934 : Formula := .imp searchP41F929 searchP41F933
def searchP41F935 : Formula := .imp searchP41F884 searchP41F934
def searchP41F936 : Formula := .imp searchP41F934 searchP41F935
def searchP41F937 : Formula := .imp searchP41F884 searchP41F933
def searchP41F938 : Formula := .imp searchP41F930 searchP41F937
def searchP41F939 : Formula := .imp searchP41F935 searchP41F938
def searchP41F940 : Formula := .imp searchP41F886 searchP41F937
def searchP41F941 : Formula := .imp searchP41F937 searchP41F940
def searchP41F942 : Formula := .imp searchP41F886 searchP41F933
def searchP41F943 : Formula := .imp searchP41F887 searchP41F942
def searchP41F944 : Formula := .imp searchP41F940 searchP41F943
def searchP41F945 : Formula := .imp searchP41F886 searchP41F932
def searchP41F946 : Formula := .imp searchP41F921 searchP41F945
def searchP41F947 : Formula := .imp searchP41F942 searchP41F946
def searchP41F948 : Formula := .imp searchP41F886 searchP41F655
def searchP41F949 : Formula := .imp searchP41F883 searchP41F948
def searchP41F950 : Formula := .imp searchP41F948 searchP41F949
def searchP41F951 : Formula := .imp searchP41F886 searchP41F949
def searchP41F952 : Formula := .imp searchP41F949 searchP41F951
def searchP41F953 : Formula := .imp searchP41F883 searchP41F886
def searchP41F954 : Formula := .imp searchP41F886 searchP41F953
def searchP41F955 : Formula := .imp searchP41F883 searchP41F655
def searchP41F956 : Formula := .imp searchP41F953 searchP41F955
def searchP41F957 : Formula := .imp searchP41F949 searchP41F956
def searchP41F958 : Formula := .imp searchP41F886 searchP41F957
def searchP41F959 : Formula := .imp searchP41F957 searchP41F958
def searchP41F960 : Formula := .imp searchP41F886 searchP41F956
def searchP41F961 : Formula := .imp searchP41F951 searchP41F960
def searchP41F962 : Formula := .imp searchP41F958 searchP41F961
def searchP41F963 : Formula := .imp searchP41F886 searchP41F955
def searchP41F964 : Formula := .imp searchP41F954 searchP41F963
def searchP41F965 : Formula := .imp searchP41F960 searchP41F964
def searchP41F966 : Formula := .imp searchP41F883 searchP41F52
def searchP41F967 : Formula := .imp searchP41F955 searchP41F966
def searchP41F968 : Formula := .imp searchP41F932 searchP41F967
def searchP41F969 : Formula := .imp searchP41F886 searchP41F968
def searchP41F970 : Formula := .imp searchP41F968 searchP41F969
def searchP41F971 : Formula := .imp searchP41F886 searchP41F967
def searchP41F972 : Formula := .imp searchP41F945 searchP41F971
def searchP41F973 : Formula := .imp searchP41F969 searchP41F972
def searchP41F974 : Formula := .imp searchP41F886 searchP41F966
def searchP41F975 : Formula := .imp searchP41F963 searchP41F974
def searchP41F976 : Formula := .imp searchP41F971 searchP41F975
def searchP41F977 : Formula := .neg searchP41F883
def searchP41F978 : Formula := .neg searchP41F977
def searchP41F979 : Formula := .imp searchP41F978 searchP41F966
def searchP41F980 : Formula := .imp searchP41F966 searchP41F979
def searchP41F981 : Formula := .imp searchP41F886 searchP41F980
def searchP41F982 : Formula := .imp searchP41F980 searchP41F981
def searchP41F983 : Formula := .imp searchP41F886 searchP41F979
def searchP41F984 : Formula := .imp searchP41F974 searchP41F983
def searchP41F985 : Formula := .imp searchP41F981 searchP41F984
def searchP41F986 : Formula := .imp searchP41F883 searchP41F978
def searchP41F987 : Formula := .imp searchP41F978 searchP41F986
def searchP41F988 : Formula := .neg searchP41F986
def searchP41F989 : Formula := .neg searchP41F988
def searchP41F990 : Formula := .imp searchP41F989 searchP41F978
def searchP41F991 : Formula := .imp searchP41F978 searchP41F990
def searchP41F992 : Formula := .imp searchP41F977 searchP41F988
def searchP41F993 : Formula := .imp searchP41F990 searchP41F992
def searchP41F994 : Formula := .imp searchP41F978 searchP41F993
def searchP41F995 : Formula := .imp searchP41F993 searchP41F994
def searchP41F996 : Formula := .imp searchP41F978 searchP41F992
def searchP41F997 : Formula := .imp searchP41F991 searchP41F996
def searchP41F998 : Formula := .imp searchP41F994 searchP41F997
def searchP41F999 : Formula := .imp searchP41F986 searchP41F883
def searchP41F1000 : Formula := .imp searchP41F992 searchP41F999
def searchP41F1001 : Formula := .imp searchP41F978 searchP41F1000
def searchP41F1002 : Formula := .imp searchP41F1000 searchP41F1001
def searchP41F1003 : Formula := .imp searchP41F978 searchP41F999
def searchP41F1004 : Formula := .imp searchP41F996 searchP41F1003
def searchP41F1005 : Formula := .imp searchP41F1001 searchP41F1004
def searchP41F1006 : Formula := .imp searchP41F978 searchP41F883
def searchP41F1007 : Formula := .imp searchP41F987 searchP41F1006
def searchP41F1008 : Formula := .imp searchP41F1003 searchP41F1007
def searchP41F1009 : Formula := .imp searchP41F886 searchP41F1006
def searchP41F1010 : Formula := .imp searchP41F1006 searchP41F1009
def searchP41F1011 : Formula := .imp searchP41F978 searchP41F52
def searchP41F1012 : Formula := .imp searchP41F1006 searchP41F1011
def searchP41F1013 : Formula := .imp searchP41F979 searchP41F1012
def searchP41F1014 : Formula := .imp searchP41F886 searchP41F1013
def searchP41F1015 : Formula := .imp searchP41F1013 searchP41F1014
def searchP41F1016 : Formula := .imp searchP41F886 searchP41F1012
def searchP41F1017 : Formula := .imp searchP41F983 searchP41F1016
def searchP41F1018 : Formula := .imp searchP41F1014 searchP41F1017
def searchP41F1019 : Formula := .imp searchP41F886 searchP41F1011
def searchP41F1020 : Formula := .imp searchP41F1009 searchP41F1019
def searchP41F1021 : Formula := .imp searchP41F1016 searchP41F1020
def searchP41F1022 : Formula := .atom 1 [0, 3]
def searchP41F1023 : Formula := .imp searchP41F1022 searchP41F661
def searchP41F1024 : Formula := .neg searchP41F1023
def searchP41F1025 : Formula := .imp searchP41F655 searchP41F1024
def searchP41F1026 : Formula := .imp searchP41F1024 searchP41F655
def searchP41F1027 : Formula := .neg searchP41F1026
def searchP41F1028 : Formula := .imp searchP41F1025 searchP41F1027
def searchP41F1029 : Formula := .neg searchP41F1028
def searchP41F1030 : Formula := .all searchP41F1029
def searchP41F1031 : Formula := .neg searchP41F1030
def searchP41F1032 : Formula := .all searchP41F1031
def searchP41F1033 : Formula := .neg searchP41F1032
def searchP41F1034 : Formula := .imp searchP41F1033 searchP41F1011
def searchP41F1035 : Formula := .imp searchP41F1011 searchP41F1034
def searchP41F1036 : Formula := .imp searchP41F886 searchP41F1035
def searchP41F1037 : Formula := .imp searchP41F1035 searchP41F1036
def searchP41F1038 : Formula := .imp searchP41F886 searchP41F1034
def searchP41F1039 : Formula := .imp searchP41F1019 searchP41F1038
def searchP41F1040 : Formula := .imp searchP41F1036 searchP41F1039
def searchP41F1041 : Formula := .imp searchP41F1011 searchP41F51
def searchP41F1042 : Formula := .imp searchP41F51 searchP41F1041
def searchP41F1043 : Formula := .imp searchP41F51 searchP41F977
def searchP41F1044 : Formula := .imp searchP41F1011 searchP41F1043
def searchP41F1045 : Formula := .imp searchP41F1011 searchP41F977
def searchP41F1046 : Formula := .imp searchP41F1041 searchP41F1045
def searchP41F1047 : Formula := .imp searchP41F1044 searchP41F1046
def searchP41F1048 : Formula := .imp searchP41F1033 searchP41F1045
def searchP41F1049 : Formula := .imp searchP41F1045 searchP41F1048
def searchP41F1050 : Formula := .imp searchP41F886 searchP41F1048
def searchP41F1051 : Formula := .imp searchP41F1048 searchP41F1050
def searchP41F1052 : Formula := .imp searchP41F1033 searchP41F977
def searchP41F1053 : Formula := .imp searchP41F1034 searchP41F1052
def searchP41F1054 : Formula := .imp searchP41F1048 searchP41F1053
def searchP41F1055 : Formula := .imp searchP41F886 searchP41F1054
def searchP41F1056 : Formula := .imp searchP41F1054 searchP41F1055
def searchP41F1057 : Formula := .imp searchP41F886 searchP41F1053
def searchP41F1058 : Formula := .imp searchP41F1050 searchP41F1057
def searchP41F1059 : Formula := .imp searchP41F1055 searchP41F1058
def searchP41F1060 : Formula := .imp searchP41F886 searchP41F1052
def searchP41F1061 : Formula := .imp searchP41F1038 searchP41F1060
def searchP41F1062 : Formula := .imp searchP41F1057 searchP41F1061
def searchP41F1063 : Formula := .all searchP41F1060
def searchP41F1064 : Formula := .all searchP41F655
def searchP41F1065 : Formula := .all searchP41F1052
def searchP41F1066 : Formula := .imp searchP41F1064 searchP41F1065
def searchP41F1067 : Formula := .imp searchP41F1063 searchP41F1066
def searchP41F1068 : Formula := .all searchP41F977
def searchP41F1069 : Formula := .neg searchP41F1068
def searchP41F1070 : Formula := .imp searchP41F1069 searchP41F1068
def searchP41F1071 : Formula := .imp searchP41F1065 searchP41F1070
def searchP41F1072 : Formula := .imp searchP41F1064 searchP41F1071
def searchP41F1073 : Formula := .imp searchP41F1071 searchP41F1072
def searchP41F1074 : Formula := .imp searchP41F1064 searchP41F1070
def searchP41F1075 : Formula := .imp searchP41F1066 searchP41F1074
def searchP41F1076 : Formula := .imp searchP41F1072 searchP41F1075
def searchP41F1077 : Formula := .imp searchP41F1063 searchP41F1075
def searchP41F1078 : Formula := .imp searchP41F1075 searchP41F1077
def searchP41F1079 : Formula := .imp searchP41F1063 searchP41F1074
def searchP41F1080 : Formula := .imp searchP41F1067 searchP41F1079
def searchP41F1081 : Formula := .imp searchP41F1077 searchP41F1080
def searchP41F1082 : Formula := .imp searchP41F1069 searchP41F1069
def searchP41F1083 : Formula := .imp searchP41F1069 searchP41F1082
def searchP41F1084 : Formula := .imp searchP41F1082 searchP41F1069
def searchP41F1085 : Formula := .imp searchP41F1069 searchP41F1084
def searchP41F1086 : Formula := .imp searchP41F1083 searchP41F1082
def searchP41F1087 : Formula := .imp searchP41F1085 searchP41F1086
def searchP41F1088 : Formula := .imp searchP41F1064 searchP41F1082
def searchP41F1089 : Formula := .imp searchP41F1082 searchP41F1088
def searchP41F1090 : Formula := .imp searchP41F53 searchP41F1069
def searchP41F1091 : Formula := .imp searchP41F1069 searchP41F1090
def searchP41F1092 : Formula := .imp searchP41F1068 searchP41F52
def searchP41F1093 : Formula := .imp searchP41F1090 searchP41F1092
def searchP41F1094 : Formula := .imp searchP41F1069 searchP41F1093
def searchP41F1095 : Formula := .imp searchP41F1093 searchP41F1094
def searchP41F1096 : Formula := .imp searchP41F1069 searchP41F1092
def searchP41F1097 : Formula := .imp searchP41F1091 searchP41F1096
def searchP41F1098 : Formula := .imp searchP41F1094 searchP41F1097
def searchP41F1099 : Formula := .imp searchP41F1069 searchP41F1096
def searchP41F1100 : Formula := .imp searchP41F1096 searchP41F1099
def searchP41F1101 : Formula := .imp searchP41F1064 searchP41F1099
def searchP41F1102 : Formula := .imp searchP41F1099 searchP41F1101
def searchP41F1103 : Formula := .imp searchP41F1082 searchP41F1096
def searchP41F1104 : Formula := .imp searchP41F1099 searchP41F1103
def searchP41F1105 : Formula := .imp searchP41F1064 searchP41F1104
def searchP41F1106 : Formula := .imp searchP41F1104 searchP41F1105
def searchP41F1107 : Formula := .imp searchP41F1064 searchP41F1103
def searchP41F1108 : Formula := .imp searchP41F1101 searchP41F1107
def searchP41F1109 : Formula := .imp searchP41F1105 searchP41F1108
def searchP41F1110 : Formula := .imp searchP41F1064 searchP41F1096
def searchP41F1111 : Formula := .imp searchP41F1088 searchP41F1110
def searchP41F1112 : Formula := .imp searchP41F1107 searchP41F1111
def searchP41F1113 : Formula := .imp searchP41F1069 searchP41F52
def searchP41F1114 : Formula := .imp searchP41F1070 searchP41F1113
def searchP41F1115 : Formula := .imp searchP41F1096 searchP41F1114
def searchP41F1116 : Formula := .imp searchP41F1064 searchP41F1115
def searchP41F1117 : Formula := .imp searchP41F1115 searchP41F1116
def searchP41F1118 : Formula := .imp searchP41F1064 searchP41F1114
def searchP41F1119 : Formula := .imp searchP41F1110 searchP41F1118
def searchP41F1120 : Formula := .imp searchP41F1116 searchP41F1119
def searchP41F1121 : Formula := .imp searchP41F1064 searchP41F1113
def searchP41F1122 : Formula := .imp searchP41F1074 searchP41F1121
def searchP41F1123 : Formula := .imp searchP41F1118 searchP41F1122
def searchP41F1124 : Formula := .all searchP41F1069
def searchP41F1125 : Formula := .imp searchP41F1124 searchP41F1121
def searchP41F1126 : Formula := .imp searchP41F1121 searchP41F1125
def searchP41F1127 : Formula := .imp searchP41F1124 searchP41F1069
def searchP41F1128 : Formula := .imp searchP41F1064 searchP41F1127
def searchP41F1129 : Formula := .imp searchP41F1127 searchP41F1128
def searchP41F1130 : Formula := .imp searchP41F1124 searchP41F1128
def searchP41F1131 : Formula := .imp searchP41F1128 searchP41F1130
def searchP41F1132 : Formula := .imp searchP41F1064 searchP41F1124
def searchP41F1133 : Formula := .imp searchP41F1124 searchP41F1132
def searchP41F1134 : Formula := .imp searchP41F1064 searchP41F1069
def searchP41F1135 : Formula := .imp searchP41F1132 searchP41F1134
def searchP41F1136 : Formula := .imp searchP41F1128 searchP41F1135
def searchP41F1137 : Formula := .imp searchP41F1124 searchP41F1136
def searchP41F1138 : Formula := .imp searchP41F1136 searchP41F1137
def searchP41F1139 : Formula := .imp searchP41F1124 searchP41F1135
def searchP41F1140 : Formula := .imp searchP41F1130 searchP41F1139
def searchP41F1141 : Formula := .imp searchP41F1137 searchP41F1140
def searchP41F1142 : Formula := .imp searchP41F1124 searchP41F1134
def searchP41F1143 : Formula := .imp searchP41F1133 searchP41F1142
def searchP41F1144 : Formula := .imp searchP41F1139 searchP41F1143
def searchP41F1145 : Formula := .imp searchP41F1064 searchP41F52
def searchP41F1146 : Formula := .imp searchP41F1134 searchP41F1145
def searchP41F1147 : Formula := .imp searchP41F1121 searchP41F1146
def searchP41F1148 : Formula := .imp searchP41F1124 searchP41F1147
def searchP41F1149 : Formula := .imp searchP41F1147 searchP41F1148
def searchP41F1150 : Formula := .imp searchP41F1124 searchP41F1146
def searchP41F1151 : Formula := .imp searchP41F1125 searchP41F1150
def searchP41F1152 : Formula := .imp searchP41F1148 searchP41F1151
def searchP41F1153 : Formula := .imp searchP41F1124 searchP41F1145
def searchP41F1154 : Formula := .imp searchP41F1142 searchP41F1153
def searchP41F1155 : Formula := .imp searchP41F1150 searchP41F1154
def searchP41F1156 : Formula := .neg searchP41F1064
def searchP41F1157 : Formula := .neg searchP41F1156
def searchP41F1158 : Formula := .imp searchP41F1157 searchP41F1145
def searchP41F1159 : Formula := .imp searchP41F1145 searchP41F1158
def searchP41F1160 : Formula := .imp searchP41F1124 searchP41F1159
def searchP41F1161 : Formula := .imp searchP41F1159 searchP41F1160
def searchP41F1162 : Formula := .imp searchP41F1124 searchP41F1158
def searchP41F1163 : Formula := .imp searchP41F1153 searchP41F1162
def searchP41F1164 : Formula := .imp searchP41F1160 searchP41F1163
def searchP41F1165 : Formula := .imp searchP41F1064 searchP41F1157
def searchP41F1166 : Formula := .imp searchP41F1157 searchP41F1165
def searchP41F1167 : Formula := .neg searchP41F1165
def searchP41F1168 : Formula := .neg searchP41F1167
def searchP41F1169 : Formula := .imp searchP41F1168 searchP41F1157
def searchP41F1170 : Formula := .imp searchP41F1157 searchP41F1169
def searchP41F1171 : Formula := .imp searchP41F1156 searchP41F1167
def searchP41F1172 : Formula := .imp searchP41F1169 searchP41F1171
def searchP41F1173 : Formula := .imp searchP41F1157 searchP41F1172
def searchP41F1174 : Formula := .imp searchP41F1172 searchP41F1173
def searchP41F1175 : Formula := .imp searchP41F1157 searchP41F1171
def searchP41F1176 : Formula := .imp searchP41F1170 searchP41F1175
def searchP41F1177 : Formula := .imp searchP41F1173 searchP41F1176
def searchP41F1178 : Formula := .imp searchP41F1165 searchP41F1064
def searchP41F1179 : Formula := .imp searchP41F1171 searchP41F1178
def searchP41F1180 : Formula := .imp searchP41F1157 searchP41F1179
def searchP41F1181 : Formula := .imp searchP41F1179 searchP41F1180
def searchP41F1182 : Formula := .imp searchP41F1157 searchP41F1178
def searchP41F1183 : Formula := .imp searchP41F1175 searchP41F1182
def searchP41F1184 : Formula := .imp searchP41F1180 searchP41F1183
def searchP41F1185 : Formula := .imp searchP41F1157 searchP41F1064
def searchP41F1186 : Formula := .imp searchP41F1166 searchP41F1185
def searchP41F1187 : Formula := .imp searchP41F1182 searchP41F1186
def searchP41F1188 : Formula := .imp searchP41F1124 searchP41F1185
def searchP41F1189 : Formula := .imp searchP41F1185 searchP41F1188
def searchP41F1190 : Formula := .imp searchP41F1157 searchP41F52
def searchP41F1191 : Formula := .imp searchP41F1185 searchP41F1190
def searchP41F1192 : Formula := .imp searchP41F1158 searchP41F1191
def searchP41F1193 : Formula := .imp searchP41F1124 searchP41F1192
def searchP41F1194 : Formula := .imp searchP41F1192 searchP41F1193
def searchP41F1195 : Formula := .imp searchP41F1124 searchP41F1191
def searchP41F1196 : Formula := .imp searchP41F1162 searchP41F1195
def searchP41F1197 : Formula := .imp searchP41F1193 searchP41F1196
def searchP41F1198 : Formula := .imp searchP41F1124 searchP41F1190
def searchP41F1199 : Formula := .imp searchP41F1188 searchP41F1198
def searchP41F1200 : Formula := .imp searchP41F1195 searchP41F1199
def searchP41F1201 : Formula := .all searchP41F1156
def searchP41F1202 : Formula := .neg searchP41F1201
def searchP41F1203 : Formula := .imp searchP41F1202 searchP41F1190
def searchP41F1204 : Formula := .imp searchP41F1190 searchP41F1203
def searchP41F1205 : Formula := .imp searchP41F1124 searchP41F1204
def searchP41F1206 : Formula := .imp searchP41F1204 searchP41F1205
def searchP41F1207 : Formula := .imp searchP41F1124 searchP41F1203
def searchP41F1208 : Formula := .imp searchP41F1198 searchP41F1207
def searchP41F1209 : Formula := .imp searchP41F1205 searchP41F1208
def searchP41F1210 : Formula := .imp searchP41F1190 searchP41F51
def searchP41F1211 : Formula := .imp searchP41F51 searchP41F1210
def searchP41F1212 : Formula := .imp searchP41F51 searchP41F1156
def searchP41F1213 : Formula := .imp searchP41F1190 searchP41F1212
def searchP41F1214 : Formula := .imp searchP41F1190 searchP41F1156
def searchP41F1215 : Formula := .imp searchP41F1210 searchP41F1214
def searchP41F1216 : Formula := .imp searchP41F1213 searchP41F1215
def searchP41F1217 : Formula := .imp searchP41F1202 searchP41F1214
def searchP41F1218 : Formula := .imp searchP41F1214 searchP41F1217
def searchP41F1219 : Formula := .imp searchP41F1124 searchP41F1217
def searchP41F1220 : Formula := .imp searchP41F1217 searchP41F1219
def searchP41F1221 : Formula := .imp searchP41F1202 searchP41F1156
def searchP41F1222 : Formula := .imp searchP41F1203 searchP41F1221
def searchP41F1223 : Formula := .imp searchP41F1217 searchP41F1222
def searchP41F1224 : Formula := .imp searchP41F1124 searchP41F1223
def searchP41F1225 : Formula := .imp searchP41F1223 searchP41F1224
def searchP41F1226 : Formula := .imp searchP41F1124 searchP41F1222
def searchP41F1227 : Formula := .imp searchP41F1219 searchP41F1226
def searchP41F1228 : Formula := .imp searchP41F1224 searchP41F1227
def searchP41F1229 : Formula := .imp searchP41F1124 searchP41F1221
def searchP41F1230 : Formula := .imp searchP41F1207 searchP41F1229
def searchP41F1231 : Formula := .imp searchP41F1226 searchP41F1230
def searchP41F1232 : Formula := .all searchP41F1229
def searchP41F1233 : Formula := .all searchP41F1221
def searchP41F1234 : Formula := .imp searchP41F1124 searchP41F1233
def searchP41F1235 : Formula := .imp searchP41F1232 searchP41F1234
def searchP41F1236 : Formula := .imp searchP41F1202 searchP41F1201
def searchP41F1237 : Formula := .imp searchP41F1233 searchP41F1236
def searchP41F1238 : Formula := .imp searchP41F1124 searchP41F1237
def searchP41F1239 : Formula := .imp searchP41F1237 searchP41F1238
def searchP41F1240 : Formula := .imp searchP41F1124 searchP41F1236
def searchP41F1241 : Formula := .imp searchP41F1234 searchP41F1240
def searchP41F1242 : Formula := .imp searchP41F1238 searchP41F1241
def searchP41F1243 : Formula := .imp searchP41F1232 searchP41F1241
def searchP41F1244 : Formula := .imp searchP41F1241 searchP41F1243
def searchP41F1245 : Formula := .imp searchP41F1232 searchP41F1240
def searchP41F1246 : Formula := .imp searchP41F1235 searchP41F1245
def searchP41F1247 : Formula := .imp searchP41F1243 searchP41F1246
def searchP41F1248 : Formula := .imp searchP41F1202 searchP41F1202
def searchP41F1249 : Formula := .imp searchP41F1202 searchP41F1248
def searchP41F1250 : Formula := .imp searchP41F1248 searchP41F1202
def searchP41F1251 : Formula := .imp searchP41F1202 searchP41F1250
def searchP41F1252 : Formula := .imp searchP41F1249 searchP41F1248
def searchP41F1253 : Formula := .imp searchP41F1251 searchP41F1252
def searchP41F1254 : Formula := .imp searchP41F1124 searchP41F1248
def searchP41F1255 : Formula := .imp searchP41F1248 searchP41F1254
def searchP41F1256 : Formula := .imp searchP41F53 searchP41F1202
def searchP41F1257 : Formula := .imp searchP41F1202 searchP41F1256
def searchP41F1258 : Formula := .imp searchP41F1201 searchP41F52
def searchP41F1259 : Formula := .imp searchP41F1256 searchP41F1258
def searchP41F1260 : Formula := .imp searchP41F1202 searchP41F1259
def searchP41F1261 : Formula := .imp searchP41F1259 searchP41F1260
def searchP41F1262 : Formula := .imp searchP41F1202 searchP41F1258
def searchP41F1263 : Formula := .imp searchP41F1257 searchP41F1262
def searchP41F1264 : Formula := .imp searchP41F1260 searchP41F1263
def searchP41F1265 : Formula := .imp searchP41F1202 searchP41F1262
def searchP41F1266 : Formula := .imp searchP41F1262 searchP41F1265
def searchP41F1267 : Formula := .imp searchP41F1124 searchP41F1265
def searchP41F1268 : Formula := .imp searchP41F1265 searchP41F1267
def searchP41F1269 : Formula := .imp searchP41F1248 searchP41F1262
def searchP41F1270 : Formula := .imp searchP41F1265 searchP41F1269
def searchP41F1271 : Formula := .imp searchP41F1124 searchP41F1270
def searchP41F1272 : Formula := .imp searchP41F1270 searchP41F1271
def searchP41F1273 : Formula := .imp searchP41F1124 searchP41F1269
def searchP41F1274 : Formula := .imp searchP41F1267 searchP41F1273
def searchP41F1275 : Formula := .imp searchP41F1271 searchP41F1274
def searchP41F1276 : Formula := .imp searchP41F1124 searchP41F1262
def searchP41F1277 : Formula := .imp searchP41F1254 searchP41F1276
def searchP41F1278 : Formula := .imp searchP41F1273 searchP41F1277
def searchP41F1279 : Formula := .imp searchP41F1202 searchP41F52
def searchP41F1280 : Formula := .imp searchP41F1236 searchP41F1279
def searchP41F1281 : Formula := .imp searchP41F1262 searchP41F1280
def searchP41F1282 : Formula := .imp searchP41F1124 searchP41F1281
def searchP41F1283 : Formula := .imp searchP41F1281 searchP41F1282
def searchP41F1284 : Formula := .imp searchP41F1124 searchP41F1280
def searchP41F1285 : Formula := .imp searchP41F1276 searchP41F1284
def searchP41F1286 : Formula := .imp searchP41F1282 searchP41F1285
def searchP41F1287 : Formula := .imp searchP41F1124 searchP41F1279
def searchP41F1288 : Formula := .imp searchP41F1240 searchP41F1287
def searchP41F1289 : Formula := .imp searchP41F1284 searchP41F1288
def searchP41F1290 : Formula := .neg searchP41F1202
def searchP41F1291 : Formula := .neg searchP41F1290
def searchP41F1292 : Formula := .imp searchP41F1291 searchP41F1279
def searchP41F1293 : Formula := .imp searchP41F1279 searchP41F1292
def searchP41F1294 : Formula := .imp searchP41F1124 searchP41F1293
def searchP41F1295 : Formula := .imp searchP41F1293 searchP41F1294
def searchP41F1296 : Formula := .imp searchP41F1124 searchP41F1292
def searchP41F1297 : Formula := .imp searchP41F1287 searchP41F1296
def searchP41F1298 : Formula := .imp searchP41F1294 searchP41F1297
def searchP41F1299 : Formula := .imp searchP41F1202 searchP41F1291
def searchP41F1300 : Formula := .imp searchP41F1291 searchP41F1299
def searchP41F1301 : Formula := .neg searchP41F1299
def searchP41F1302 : Formula := .neg searchP41F1301
def searchP41F1303 : Formula := .imp searchP41F1302 searchP41F1291
def searchP41F1304 : Formula := .imp searchP41F1291 searchP41F1303
def searchP41F1305 : Formula := .imp searchP41F1290 searchP41F1301
def searchP41F1306 : Formula := .imp searchP41F1303 searchP41F1305
def searchP41F1307 : Formula := .imp searchP41F1291 searchP41F1306
def searchP41F1308 : Formula := .imp searchP41F1306 searchP41F1307
def searchP41F1309 : Formula := .imp searchP41F1291 searchP41F1305
def searchP41F1310 : Formula := .imp searchP41F1304 searchP41F1309
def searchP41F1311 : Formula := .imp searchP41F1307 searchP41F1310
def searchP41F1312 : Formula := .imp searchP41F1299 searchP41F1202
def searchP41F1313 : Formula := .imp searchP41F1305 searchP41F1312
def searchP41F1314 : Formula := .imp searchP41F1291 searchP41F1313
def searchP41F1315 : Formula := .imp searchP41F1313 searchP41F1314
def searchP41F1316 : Formula := .imp searchP41F1291 searchP41F1312
def searchP41F1317 : Formula := .imp searchP41F1309 searchP41F1316
def searchP41F1318 : Formula := .imp searchP41F1314 searchP41F1317
def searchP41F1319 : Formula := .imp searchP41F1291 searchP41F1202
def searchP41F1320 : Formula := .imp searchP41F1300 searchP41F1319
def searchP41F1321 : Formula := .imp searchP41F1316 searchP41F1320
def searchP41F1322 : Formula := .imp searchP41F1124 searchP41F1319
def searchP41F1323 : Formula := .imp searchP41F1319 searchP41F1322
def searchP41F1324 : Formula := .imp searchP41F1291 searchP41F52
def searchP41F1325 : Formula := .imp searchP41F1319 searchP41F1324
def searchP41F1326 : Formula := .imp searchP41F1292 searchP41F1325
def searchP41F1327 : Formula := .imp searchP41F1124 searchP41F1326
def searchP41F1328 : Formula := .imp searchP41F1326 searchP41F1327
def searchP41F1329 : Formula := .imp searchP41F1124 searchP41F1325
def searchP41F1330 : Formula := .imp searchP41F1296 searchP41F1329
def searchP41F1331 : Formula := .imp searchP41F1327 searchP41F1330
def searchP41F1332 : Formula := .imp searchP41F1124 searchP41F1324
def searchP41F1333 : Formula := .imp searchP41F1322 searchP41F1332
def searchP41F1334 : Formula := .imp searchP41F1329 searchP41F1333
def searchP41F1335 : Formula := .imp searchP41F1324 searchP41F51
def searchP41F1336 : Formula := .imp searchP41F51 searchP41F1335
def searchP41F1337 : Formula := .imp searchP41F51 searchP41F1290
def searchP41F1338 : Formula := .imp searchP41F1324 searchP41F1337
def searchP41F1339 : Formula := .imp searchP41F1324 searchP41F1290
def searchP41F1340 : Formula := .imp searchP41F1335 searchP41F1339
def searchP41F1341 : Formula := .imp searchP41F1338 searchP41F1340
def searchP41F1342 : Formula := .imp searchP41F1124 searchP41F1339
def searchP41F1343 : Formula := .imp searchP41F1339 searchP41F1342
def searchP41F1344 : Formula := .imp searchP41F1124 searchP41F1290
def searchP41F1345 : Formula := .imp searchP41F1332 searchP41F1344
def searchP41F1346 : Formula := .imp searchP41F1342 searchP41F1345

set_option maxRecDepth 100000 in
def searchP41C0 : List (Formula × Just) := [
  (searchP41F6, .prop 0 searchP41F0 searchP41F4 searchP41F0),
  (searchP41F8, .prop 0 searchP41F5 searchP41F2 searchP41F5),
  (searchP41F10, .prop 0 searchP41F8 searchP41F0 searchP41F8),
  (searchP41F9, .mp 1 2),
  (searchP41F13, .prop 1 searchP41F0 searchP41F5 searchP41F7),
  (searchP41F12, .mp 3 4),
  (searchP41F11, .mp 0 5),
  (searchP41F15, .prop 0 searchP41F4 searchP41F4 searchP41F4),
  (searchP41F17, .prop 0 searchP41F4 searchP41F14 searchP41F4),
  (searchP41F19, .prop 1 searchP41F4 searchP41F14 searchP41F4),
  (searchP41F18, .mp 8 9),
  (searchP41F14, .mp 7 10),
  (searchP41F21, .prop 0 searchP41F14 searchP41F2 searchP41F14),
  (searchP41F20, .mp 11 12),
  (searchP41F23, .prop 0 searchP41F20 searchP41F0 searchP41F20),
  (searchP41F22, .mp 13 14),
  (searchP41F26, .prop 1 searchP41F4 searchP41F0 searchP41F3),
  (searchP41F28, .prop 0 searchP41F26 searchP41F2 searchP41F26),
  (searchP41F27, .mp 16 17),
  (searchP41F31, .prop 1 searchP41F2 searchP41F14 searchP41F25),
  (searchP41F30, .mp 18 19),
  (searchP41F34, .prop 1 searchP41F2 searchP41F5 searchP41F24),
  (searchP41F36, .prop 0 searchP41F34 searchP41F20 searchP41F34),
  (searchP41F35, .mp 21 22),
  (searchP41F39, .prop 1 searchP41F20 searchP41F29 searchP41F33),
  (searchP41F38, .mp 23 24),
  (searchP41F37, .mp 20 25),
  (searchP41F41, .prop 0 searchP41F37 searchP41F0 searchP41F37),
  (searchP41F40, .mp 26 27),
  (searchP41F44, .prop 1 searchP41F0 searchP41F20 searchP41F33),
  (searchP41F43, .mp 28 29),
  (searchP41F42, .mp 15 30),
  (searchP41F47, .prop 1 searchP41F0 searchP41F7 searchP41F32),
  (searchP41F46, .mp 31 32),
  (searchP41F45, .mp 6 33),
  (searchP41F49, .prop 0 searchP41F2 searchP41F3 searchP41F2),
  (searchP41F55, .prop 0 searchP41F3 searchP41F53 searchP41F2),
  (searchP41F57, .prop 2 searchP41F2 searchP41F52 searchP41F2),
  (searchP41F59, .prop 0 searchP41F57 searchP41F3 searchP41F2),
  (searchP41F58, .mp 37 38),
  (searchP41F62, .prop 1 searchP41F3 searchP41F54 searchP41F56),
  (searchP41F61, .mp 39 40),
  (searchP41F60, .mp 36 41),
  (searchP41F65, .prop 1 searchP41F3 searchP41F2 searchP41F52),
  (searchP41F64, .mp 42 43),
  (searchP41F67, .prop 0 searchP41F64 searchP41F2 searchP41F2),
  (searchP41F66, .mp 44 45),
  (searchP41F70, .prop 1 searchP41F2 searchP41F48 searchP41F63),
  (searchP41F69, .mp 46 47),
  (searchP41F68, .mp 35 48),
  (searchP41F72, .prop 0 searchP41F63 searchP41F4 searchP41F63),
  (searchP41F74, .prop 0 searchP41F72 searchP41F2 searchP41F72),
  (searchP41F73, .mp 50 51),
  (searchP41F77, .prop 1 searchP41F2 searchP41F63 searchP41F71),
  (searchP41F76, .mp 52 53),
  (searchP41F75, .mp 49 54),
  (searchP41F79, .prop 0 searchP41F75 searchP41F0 searchP41F75),
  (searchP41F78, .mp 55 56),
  (searchP41F82, .prop 1 searchP41F4 searchP41F3 searchP41F52),
  (searchP41F84, .prop 0 searchP41F82 searchP41F2 searchP41F82),
  (searchP41F83, .mp 58 59),
  (searchP41F87, .prop 1 searchP41F2 searchP41F71 searchP41F81),
  (searchP41F86, .mp 60 61),
  (searchP41F90, .prop 1 searchP41F2 searchP41F24 searchP41F80),
  (searchP41F92, .prop 0 searchP41F90 searchP41F75 searchP41F90),
  (searchP41F91, .mp 63 64),
  (searchP41F95, .prop 1 searchP41F75 searchP41F85 searchP41F89),
  (searchP41F94, .mp 65 66),
  (searchP41F93, .mp 62 67),
  (searchP41F97, .prop 0 searchP41F93 searchP41F0 searchP41F93),
  (searchP41F96, .mp 68 69),
  (searchP41F100, .prop 1 searchP41F0 searchP41F75 searchP41F89),
  (searchP41F99, .mp 70 71),
  (searchP41F98, .mp 57 72),
  (searchP41F103, .prop 1 searchP41F0 searchP41F32 searchP41F88),
  (searchP41F102, .mp 73 74),
  (searchP41F101, .mp 34 75),
  (searchP41F107, .prop 0 searchP41F80 searchP41F105 searchP41F80),
  (searchP41F109, .prop 0 searchP41F107 searchP41F2 searchP41F107),
  (searchP41F108, .mp 77 78),
  (searchP41F112, .prop 1 searchP41F2 searchP41F80 searchP41F106),
  (searchP41F111, .mp 79 80),
  (searchP41F114, .prop 0 searchP41F111 searchP41F0 searchP41F111),
  (searchP41F113, .mp 81 82),
  (searchP41F117, .prop 1 searchP41F0 searchP41F88 searchP41F110),
  (searchP41F116, .mp 83 84),
  (searchP41F115, .mp 76 85),
  (searchP41F119, .prop 0 searchP41F105 searchP41F4 searchP41F4),
  (searchP41F123, .prop 0 searchP41F105 searchP41F121 searchP41F4),
  (searchP41F125, .prop 2 searchP41F104 searchP41F120 searchP41F4),
  (searchP41F127, .prop 0 searchP41F125 searchP41F105 searchP41F4),
  (searchP41F126, .mp 89 90),
  (searchP41F130, .prop 1 searchP41F105 searchP41F122 searchP41F124),
  (searchP41F129, .mp 91 92),
  (searchP41F128, .mp 88 93),
  (searchP41F132, .prop 2 searchP41F118 searchP41F4 searchP41F4),
  (searchP41F134, .prop 0 searchP41F132 searchP41F105 searchP41F4),
  (searchP41F133, .mp 95 96),
  (searchP41F137, .prop 1 searchP41F105 searchP41F124 searchP41F131),
  (searchP41F136, .mp 97 98)]

set_option maxRecDepth 100000 in
def searchP41C1 : List (Formula × Just) := [
  (searchP41F135, .mp 94 99),
  (searchP41F140, .prop 1 searchP41F105 searchP41F118 searchP41F4),
  (searchP41F139, .mp 100 101),
  (searchP41F138, .mp 87 102),
  (searchP41F142, .prop 0 searchP41F138 searchP41F2 searchP41F138),
  (searchP41F141, .mp 103 104),
  (searchP41F144, .prop 0 searchP41F141 searchP41F0 searchP41F141),
  (searchP41F143, .mp 105 106),
  (searchP41F147, .prop 1 searchP41F105 searchP41F4 searchP41F52),
  (searchP41F149, .prop 0 searchP41F147 searchP41F2 searchP41F147),
  (searchP41F148, .mp 108 109),
  (searchP41F152, .prop 1 searchP41F2 searchP41F106 searchP41F146),
  (searchP41F151, .mp 110 111),
  (searchP41F155, .prop 1 searchP41F2 searchP41F138 searchP41F145),
  (searchP41F157, .prop 0 searchP41F155 searchP41F110 searchP41F155),
  (searchP41F156, .mp 113 114),
  (searchP41F160, .prop 1 searchP41F110 searchP41F150 searchP41F154),
  (searchP41F159, .mp 115 116),
  (searchP41F158, .mp 112 117),
  (searchP41F162, .prop 0 searchP41F158 searchP41F0 searchP41F158),
  (searchP41F161, .mp 118 119),
  (searchP41F165, .prop 1 searchP41F0 searchP41F110 searchP41F154),
  (searchP41F164, .mp 120 121),
  (searchP41F163, .mp 86 122),
  (searchP41F168, .prop 1 searchP41F0 searchP41F141 searchP41F153),
  (searchP41F167, .mp 123 124),
  (searchP41F166, .mp 107 125),
  (searchP41F171, .prop 0 searchP41F153 searchP41F169 searchP41F153),
  (searchP41F173, .prop 0 searchP41F171 searchP41F0 searchP41F171),
  (searchP41F172, .mp 127 128),
  (searchP41F176, .prop 1 searchP41F0 searchP41F153 searchP41F170),
  (searchP41F175, .mp 129 130),
  (searchP41F174, .mp 126 131),
  (searchP41F178, .prop 0 searchP41F50 searchP41F104 searchP41F104),
  (searchP41F180, .prop 0 searchP41F50 searchP41F177 searchP41F104),
  (searchP41F182, .prop 1 searchP41F50 searchP41F177 searchP41F50),
  (searchP41F181, .mp 134 135),
  (searchP41F51, .mp 133 136),
  (searchP41F184, .prop 0 searchP41F51 searchP41F145 searchP41F104),
  (searchP41F183, .mp 137 138),
  (searchP41F186, .prop 2 searchP41F51 searchP41F104 searchP41F104),
  (searchP41F189, .prop 1 searchP41F145 searchP41F51 searchP41F104),
  (searchP41F188, .mp 140 141),
  (searchP41F187, .mp 139 142),
  (searchP41F191, .prop 0 searchP41F187 searchP41F2 searchP41F187),
  (searchP41F190, .mp 143 144),
  (searchP41F193, .prop 0 searchP41F190 searchP41F169 searchP41F190),
  (searchP41F192, .mp 145 146),
  (searchP41F195, .prop 0 searchP41F192 searchP41F0 searchP41F192),
  (searchP41F194, .mp 147 148),
  (searchP41F198, .prop 1 searchP41F2 searchP41F145 searchP41F104),
  (searchP41F200, .prop 0 searchP41F198 searchP41F169 searchP41F198),
  (searchP41F199, .mp 150 151),
  (searchP41F203, .prop 1 searchP41F169 searchP41F190 searchP41F197),
  (searchP41F202, .mp 152 153),
  (searchP41F206, .prop 1 searchP41F169 searchP41F153 searchP41F196),
  (searchP41F208, .prop 0 searchP41F206 searchP41F192 searchP41F206),
  (searchP41F207, .mp 155 156),
  (searchP41F211, .prop 1 searchP41F192 searchP41F201 searchP41F205),
  (searchP41F210, .mp 157 158),
  (searchP41F209, .mp 154 159),
  (searchP41F213, .prop 0 searchP41F209 searchP41F0 searchP41F209),
  (searchP41F212, .mp 160 161),
  (searchP41F216, .prop 1 searchP41F0 searchP41F192 searchP41F205),
  (searchP41F215, .mp 162 163),
  (searchP41F214, .mp 149 164),
  (searchP41F219, .prop 1 searchP41F0 searchP41F170 searchP41F204),
  (searchP41F218, .mp 165 166),
  (searchP41F217, .mp 132 167),
  (searchP41F221, .prop 0 searchP41F169 searchP41F2 searchP41F169),
  (searchP41F223, .prop 0 searchP41F221 searchP41F0 searchP41F221),
  (searchP41F222, .mp 169 170),
  (searchP41F226, .prop 1 searchP41F2 searchP41F104 searchP41F1),
  (searchP41F228, .prop 0 searchP41F226 searchP41F169 searchP41F226),
  (searchP41F227, .mp 172 173),
  (searchP41F231, .prop 1 searchP41F169 searchP41F220 searchP41F225),
  (searchP41F230, .mp 174 175),
  (searchP41F234, .prop 1 searchP41F169 searchP41F196 searchP41F224),
  (searchP41F236, .prop 0 searchP41F234 searchP41F221 searchP41F234),
  (searchP41F235, .mp 177 178),
  (searchP41F239, .prop 1 searchP41F221 searchP41F229 searchP41F233),
  (searchP41F238, .mp 179 180),
  (searchP41F237, .mp 176 181),
  (searchP41F241, .prop 0 searchP41F237 searchP41F0 searchP41F237),
  (searchP41F240, .mp 182 183),
  (searchP41F244, .prop 1 searchP41F0 searchP41F221 searchP41F233),
  (searchP41F243, .mp 184 185),
  (searchP41F242, .mp 171 186),
  (searchP41F247, .prop 1 searchP41F0 searchP41F204 searchP41F232),
  (searchP41F246, .mp 187 188),
  (searchP41F245, .mp 168 189),
  (searchP41F249, .prop 0 searchP41F2 searchP41F2 searchP41F2),
  (searchP41F251, .prop 0 searchP41F2 searchP41F248 searchP41F2),
  (searchP41F253, .prop 1 searchP41F2 searchP41F248 searchP41F2),
  (searchP41F252, .mp 192 193),
  (searchP41F248, .mp 191 194),
  (searchP41F255, .prop 0 searchP41F248 searchP41F169 searchP41F248),
  (searchP41F254, .mp 195 196),
  (searchP41F257, .prop 0 searchP41F254 searchP41F0 searchP41F254),
  (searchP41F256, .mp 197 198)]

set_option maxRecDepth 100000 in
def searchP41C2 : List (Formula × Just) := [
  (searchP41F259, .prop 0 searchP41F2 searchP41F53 searchP41F1),
  (searchP41F261, .prop 2 searchP41F1 searchP41F52 searchP41F1),
  (searchP41F263, .prop 0 searchP41F261 searchP41F2 searchP41F1),
  (searchP41F262, .mp 201 202),
  (searchP41F266, .prop 1 searchP41F2 searchP41F258 searchP41F260),
  (searchP41F265, .mp 203 204),
  (searchP41F264, .mp 200 205),
  (searchP41F268, .prop 0 searchP41F264 searchP41F2 searchP41F264),
  (searchP41F267, .mp 206 207),
  (searchP41F270, .prop 0 searchP41F267 searchP41F169 searchP41F267),
  (searchP41F269, .mp 208 209),
  (searchP41F272, .prop 0 searchP41F269 searchP41F0 searchP41F269),
  (searchP41F271, .mp 210 211),
  (searchP41F274, .prop 1 searchP41F2 searchP41F2 searchP41F260),
  (searchP41F276, .prop 0 searchP41F274 searchP41F169 searchP41F274),
  (searchP41F275, .mp 213 214),
  (searchP41F279, .prop 1 searchP41F169 searchP41F267 searchP41F273),
  (searchP41F278, .mp 215 216),
  (searchP41F282, .prop 1 searchP41F169 searchP41F248 searchP41F264),
  (searchP41F284, .prop 0 searchP41F282 searchP41F269 searchP41F282),
  (searchP41F283, .mp 218 219),
  (searchP41F287, .prop 1 searchP41F269 searchP41F277 searchP41F281),
  (searchP41F286, .mp 220 221),
  (searchP41F285, .mp 217 222),
  (searchP41F289, .prop 0 searchP41F285 searchP41F0 searchP41F285),
  (searchP41F288, .mp 223 224),
  (searchP41F292, .prop 1 searchP41F0 searchP41F269 searchP41F281),
  (searchP41F291, .mp 225 226),
  (searchP41F290, .mp 212 227),
  (searchP41F295, .prop 1 searchP41F0 searchP41F254 searchP41F280),
  (searchP41F294, .mp 228 229),
  (searchP41F293, .mp 199 230),
  (searchP41F297, .prop 1 searchP41F2 searchP41F1 searchP41F52),
  (searchP41F299, .prop 0 searchP41F297 searchP41F169 searchP41F297),
  (searchP41F298, .mp 232 233),
  (searchP41F302, .prop 1 searchP41F169 searchP41F264 searchP41F296),
  (searchP41F301, .mp 234 235),
  (searchP41F305, .prop 1 searchP41F169 searchP41F224 searchP41F56),
  (searchP41F307, .prop 0 searchP41F305 searchP41F280 searchP41F305),
  (searchP41F306, .mp 237 238),
  (searchP41F310, .prop 1 searchP41F280 searchP41F300 searchP41F304),
  (searchP41F309, .mp 239 240),
  (searchP41F308, .mp 236 241),
  (searchP41F312, .prop 0 searchP41F308 searchP41F0 searchP41F308),
  (searchP41F311, .mp 242 243),
  (searchP41F315, .prop 1 searchP41F0 searchP41F280 searchP41F304),
  (searchP41F314, .mp 244 245),
  (searchP41F313, .mp 231 246),
  (searchP41F318, .prop 1 searchP41F0 searchP41F232 searchP41F303),
  (searchP41F317, .mp 247 248),
  (searchP41F316, .mp 190 249),
  (searchP41F321, .prop 0 searchP41F303 searchP41F319 searchP41F303),
  (searchP41F323, .prop 0 searchP41F321 searchP41F0 searchP41F321),
  (searchP41F322, .mp 251 252),
  (searchP41F326, .prop 1 searchP41F0 searchP41F303 searchP41F320),
  (searchP41F325, .mp 253 254),
  (searchP41F324, .mp 250 255),
  (searchP41F328, .prop 0 searchP41F51 searchP41F56 searchP41F1),
  (searchP41F327, .mp 137 257),
  (searchP41F330, .prop 2 searchP41F51 searchP41F1 searchP41F1),
  (searchP41F333, .prop 1 searchP41F56 searchP41F51 searchP41F1),
  (searchP41F332, .mp 259 260),
  (searchP41F331, .mp 258 261),
  (searchP41F335, .prop 0 searchP41F331 searchP41F169 searchP41F331),
  (searchP41F334, .mp 262 263),
  (searchP41F337, .prop 0 searchP41F334 searchP41F319 searchP41F334),
  (searchP41F336, .mp 264 265),
  (searchP41F339, .prop 0 searchP41F336 searchP41F0 searchP41F336),
  (searchP41F338, .mp 266 267),
  (searchP41F342, .prop 1 searchP41F169 searchP41F56 searchP41F1),
  (searchP41F344, .prop 0 searchP41F342 searchP41F319 searchP41F342),
  (searchP41F343, .mp 269 270),
  (searchP41F347, .prop 1 searchP41F319 searchP41F334 searchP41F341),
  (searchP41F346, .mp 271 272),
  (searchP41F350, .prop 1 searchP41F319 searchP41F303 searchP41F340),
  (searchP41F352, .prop 0 searchP41F350 searchP41F336 searchP41F350),
  (searchP41F351, .mp 274 275),
  (searchP41F355, .prop 1 searchP41F336 searchP41F345 searchP41F349),
  (searchP41F354, .mp 276 277),
  (searchP41F353, .mp 273 278),
  (searchP41F357, .prop 0 searchP41F353 searchP41F0 searchP41F353),
  (searchP41F356, .mp 279 280),
  (searchP41F360, .prop 1 searchP41F0 searchP41F336 searchP41F349),
  (searchP41F359, .mp 281 282),
  (searchP41F358, .mp 268 283),
  (searchP41F363, .prop 1 searchP41F0 searchP41F320 searchP41F348),
  (searchP41F362, .mp 284 285),
  (searchP41F361, .mp 256 286),
  (searchP41F365, .prop 0 searchP41F319 searchP41F169 searchP41F319),
  (searchP41F367, .prop 0 searchP41F365 searchP41F0 searchP41F365),
  (searchP41F366, .mp 288 289),
  (searchP41F370, .prop 1 searchP41F169 searchP41F1 searchP41F104),
  (searchP41F372, .prop 0 searchP41F370 searchP41F319 searchP41F370),
  (searchP41F371, .mp 291 292),
  (searchP41F375, .prop 1 searchP41F319 searchP41F364 searchP41F369),
  (searchP41F374, .mp 293 294),
  (searchP41F378, .prop 1 searchP41F319 searchP41F340 searchP41F368),
  (searchP41F380, .prop 0 searchP41F378 searchP41F365 searchP41F378),
  (searchP41F379, .mp 296 297),
  (searchP41F383, .prop 1 searchP41F365 searchP41F373 searchP41F377)]

set_option maxRecDepth 100000 in
def searchP41C3 : List (Formula × Just) := [
  (searchP41F382, .mp 298 299),
  (searchP41F381, .mp 295 300),
  (searchP41F385, .prop 0 searchP41F381 searchP41F0 searchP41F381),
  (searchP41F384, .mp 301 302),
  (searchP41F388, .prop 1 searchP41F0 searchP41F365 searchP41F377),
  (searchP41F387, .mp 303 304),
  (searchP41F386, .mp 290 305),
  (searchP41F391, .prop 1 searchP41F0 searchP41F348 searchP41F376),
  (searchP41F390, .mp 306 307),
  (searchP41F389, .mp 287 308),
  (searchP41F392, .prop 0 searchP41F104 searchP41F2 searchP41F104),
  (searchP41F394, .prop 0 searchP41F392 searchP41F169 searchP41F392),
  (searchP41F393, .mp 310 311),
  (searchP41F396, .prop 0 searchP41F220 searchP41F104 searchP41F220),
  (searchP41F398, .prop 0 searchP41F396 searchP41F169 searchP41F396),
  (searchP41F397, .mp 313 314),
  (searchP41F401, .prop 1 searchP41F169 searchP41F220 searchP41F395),
  (searchP41F400, .mp 315 316),
  (searchP41F399, .mp 169 317),
  (searchP41F403, .prop 0 searchP41F226 searchP41F104 searchP41F226),
  (searchP41F402, .mp 172 319),
  (searchP41F406, .prop 1 searchP41F104 searchP41F220 searchP41F225),
  (searchP41F405, .mp 320 321),
  (searchP41F409, .prop 1 searchP41F104 searchP41F196 searchP41F224),
  (searchP41F411, .prop 0 searchP41F409 searchP41F395 searchP41F409),
  (searchP41F410, .mp 323 324),
  (searchP41F414, .prop 1 searchP41F395 searchP41F404 searchP41F408),
  (searchP41F413, .mp 325 326),
  (searchP41F412, .mp 322 327),
  (searchP41F416, .prop 0 searchP41F412 searchP41F169 searchP41F412),
  (searchP41F415, .mp 328 329),
  (searchP41F419, .prop 1 searchP41F169 searchP41F395 searchP41F408),
  (searchP41F418, .mp 330 331),
  (searchP41F417, .mp 318 332),
  (searchP41F422, .prop 1 searchP41F169 searchP41F392 searchP41F407),
  (searchP41F421, .mp 333 334),
  (searchP41F420, .mp 312 335),
  (searchP41F424, .prop 0 searchP41F248 searchP41F104 searchP41F248),
  (searchP41F423, .mp 195 337),
  (searchP41F426, .prop 0 searchP41F423 searchP41F169 searchP41F423),
  (searchP41F425, .mp 338 339),
  (searchP41F428, .prop 0 searchP41F267 searchP41F104 searchP41F267),
  (searchP41F427, .mp 208 341),
  (searchP41F430, .prop 0 searchP41F427 searchP41F169 searchP41F427),
  (searchP41F429, .mp 342 343),
  (searchP41F432, .prop 0 searchP41F274 searchP41F104 searchP41F274),
  (searchP41F431, .mp 213 345),
  (searchP41F435, .prop 1 searchP41F104 searchP41F267 searchP41F273),
  (searchP41F434, .mp 346 347),
  (searchP41F438, .prop 1 searchP41F104 searchP41F248 searchP41F264),
  (searchP41F440, .prop 0 searchP41F438 searchP41F427 searchP41F438),
  (searchP41F439, .mp 349 350),
  (searchP41F443, .prop 1 searchP41F427 searchP41F433 searchP41F437),
  (searchP41F442, .mp 351 352),
  (searchP41F441, .mp 348 353),
  (searchP41F445, .prop 0 searchP41F441 searchP41F169 searchP41F441),
  (searchP41F444, .mp 354 355),
  (searchP41F448, .prop 1 searchP41F169 searchP41F427 searchP41F437),
  (searchP41F447, .mp 356 357),
  (searchP41F446, .mp 344 358),
  (searchP41F451, .prop 1 searchP41F169 searchP41F423 searchP41F436),
  (searchP41F450, .mp 359 360),
  (searchP41F449, .mp 340 361),
  (searchP41F453, .prop 0 searchP41F297 searchP41F104 searchP41F297),
  (searchP41F452, .mp 232 363),
  (searchP41F456, .prop 1 searchP41F104 searchP41F264 searchP41F296),
  (searchP41F455, .mp 364 365),
  (searchP41F459, .prop 1 searchP41F104 searchP41F224 searchP41F56),
  (searchP41F461, .prop 0 searchP41F459 searchP41F436 searchP41F459),
  (searchP41F460, .mp 367 368),
  (searchP41F464, .prop 1 searchP41F436 searchP41F454 searchP41F458),
  (searchP41F463, .mp 369 370),
  (searchP41F462, .mp 366 371),
  (searchP41F466, .prop 0 searchP41F462 searchP41F169 searchP41F462),
  (searchP41F465, .mp 372 373),
  (searchP41F469, .prop 1 searchP41F169 searchP41F436 searchP41F458),
  (searchP41F468, .mp 374 375),
  (searchP41F467, .mp 362 376),
  (searchP41F472, .prop 1 searchP41F169 searchP41F407 searchP41F457),
  (searchP41F471, .mp 377 378),
  (searchP41F470, .mp 336 379),
  (searchP41F475, .prop 0 searchP41F56 searchP41F473 searchP41F56),
  (searchP41F477, .prop 0 searchP41F475 searchP41F104 searchP41F475),
  (searchP41F476, .mp 381 382),
  (searchP41F480, .prop 1 searchP41F104 searchP41F56 searchP41F474),
  (searchP41F479, .mp 383 384),
  (searchP41F482, .prop 0 searchP41F479 searchP41F169 searchP41F479),
  (searchP41F481, .mp 385 386),
  (searchP41F485, .prop 1 searchP41F169 searchP41F457 searchP41F478),
  (searchP41F484, .mp 387 388),
  (searchP41F483, .mp 380 389),
  (searchP41F487, .prop 0 searchP41F473 searchP41F2 searchP41F2),
  (searchP41F491, .prop 0 searchP41F473 searchP41F489 searchP41F2),
  (searchP41F493, .prop 2 searchP41F3 searchP41F488 searchP41F2),
  (searchP41F495, .prop 0 searchP41F493 searchP41F473 searchP41F2),
  (searchP41F494, .mp 393 394),
  (searchP41F498, .prop 1 searchP41F473 searchP41F490 searchP41F492),
  (searchP41F497, .mp 395 396),
  (searchP41F496, .mp 392 397),
  (searchP41F500, .prop 2 searchP41F486 searchP41F2 searchP41F2)]

set_option maxRecDepth 100000 in
def searchP41C4 : List (Formula × Just) := [
  (searchP41F502, .prop 0 searchP41F500 searchP41F473 searchP41F2),
  (searchP41F501, .mp 399 400),
  (searchP41F505, .prop 1 searchP41F473 searchP41F492 searchP41F499),
  (searchP41F504, .mp 401 402),
  (searchP41F503, .mp 398 403),
  (searchP41F508, .prop 1 searchP41F473 searchP41F486 searchP41F2),
  (searchP41F507, .mp 404 405),
  (searchP41F506, .mp 391 406),
  (searchP41F510, .prop 0 searchP41F506 searchP41F104 searchP41F506),
  (searchP41F509, .mp 407 408),
  (searchP41F512, .prop 0 searchP41F509 searchP41F169 searchP41F509),
  (searchP41F511, .mp 409 410),
  (searchP41F515, .prop 1 searchP41F473 searchP41F2 searchP41F52),
  (searchP41F517, .prop 0 searchP41F515 searchP41F104 searchP41F515),
  (searchP41F516, .mp 412 413),
  (searchP41F520, .prop 1 searchP41F104 searchP41F474 searchP41F514),
  (searchP41F519, .mp 414 415),
  (searchP41F523, .prop 1 searchP41F104 searchP41F506 searchP41F513),
  (searchP41F525, .prop 0 searchP41F523 searchP41F478 searchP41F523),
  (searchP41F524, .mp 417 418),
  (searchP41F528, .prop 1 searchP41F478 searchP41F518 searchP41F522),
  (searchP41F527, .mp 419 420),
  (searchP41F526, .mp 416 421),
  (searchP41F530, .prop 0 searchP41F526 searchP41F169 searchP41F526),
  (searchP41F529, .mp 422 423),
  (searchP41F533, .prop 1 searchP41F169 searchP41F478 searchP41F522),
  (searchP41F532, .mp 424 425),
  (searchP41F531, .mp 390 426),
  (searchP41F536, .prop 1 searchP41F169 searchP41F509 searchP41F521),
  (searchP41F535, .mp 427 428),
  (searchP41F534, .mp 411 429),
  (searchP41F538, .prop 0 searchP41F513 searchP41F0 searchP41F513),
  (searchP41F540, .prop 0 searchP41F538 searchP41F104 searchP41F538),
  (searchP41F539, .mp 431 432),
  (searchP41F543, .prop 1 searchP41F104 searchP41F513 searchP41F537),
  (searchP41F542, .mp 433 434),
  (searchP41F545, .prop 0 searchP41F542 searchP41F169 searchP41F542),
  (searchP41F544, .mp 435 436),
  (searchP41F548, .prop 1 searchP41F169 searchP41F521 searchP41F541),
  (searchP41F547, .mp 437 438),
  (searchP41F546, .mp 430 439),
  (searchP41F550, .prop 0 searchP41F51 searchP41F513 searchP41F3),
  (searchP41F549, .mp 137 441),
  (searchP41F552, .prop 2 searchP41F51 searchP41F3 searchP41F3),
  (searchP41F555, .prop 1 searchP41F513 searchP41F51 searchP41F3),
  (searchP41F554, .mp 443 444),
  (searchP41F553, .mp 442 445),
  (searchP41F557, .prop 0 searchP41F553 searchP41F0 searchP41F553),
  (searchP41F556, .mp 446 447),
  (searchP41F559, .prop 0 searchP41F556 searchP41F104 searchP41F556),
  (searchP41F558, .mp 448 449),
  (searchP41F561, .prop 0 searchP41F558 searchP41F169 searchP41F558),
  (searchP41F560, .mp 450 451),
  (searchP41F563, .prop 1 searchP41F0 searchP41F513 searchP41F3),
  (searchP41F565, .prop 0 searchP41F563 searchP41F104 searchP41F563),
  (searchP41F564, .mp 453 454),
  (searchP41F568, .prop 1 searchP41F104 searchP41F556 searchP41F562),
  (searchP41F567, .mp 455 456),
  (searchP41F571, .prop 1 searchP41F104 searchP41F537 searchP41F4),
  (searchP41F573, .prop 0 searchP41F571 searchP41F558 searchP41F571),
  (searchP41F572, .mp 458 459),
  (searchP41F576, .prop 1 searchP41F558 searchP41F566 searchP41F570),
  (searchP41F575, .mp 460 461),
  (searchP41F574, .mp 457 462),
  (searchP41F578, .prop 0 searchP41F574 searchP41F169 searchP41F574),
  (searchP41F577, .mp 463 464),
  (searchP41F581, .prop 1 searchP41F169 searchP41F558 searchP41F570),
  (searchP41F580, .mp 465 466),
  (searchP41F579, .mp 452 467),
  (searchP41F584, .prop 1 searchP41F169 searchP41F541 searchP41F569),
  (searchP41F583, .mp 468 469),
  (searchP41F582, .mp 440 470),
  (searchP41F586, .prop 0 searchP41F104 searchP41F104 searchP41F104),
  (searchP41F588, .prop 0 searchP41F104 searchP41F585 searchP41F104),
  (searchP41F590, .prop 1 searchP41F104 searchP41F585 searchP41F104),
  (searchP41F589, .mp 473 474),
  (searchP41F585, .mp 472 475),
  (searchP41F592, .prop 0 searchP41F585 searchP41F169 searchP41F585),
  (searchP41F591, .mp 476 477),
  (searchP41F594, .prop 0 searchP41F104 searchP41F53 searchP41F4),
  (searchP41F595, .prop 2 searchP41F4 searchP41F52 searchP41F4),
  (searchP41F597, .prop 0 searchP41F595 searchP41F104 searchP41F4),
  (searchP41F596, .mp 480 481),
  (searchP41F600, .prop 1 searchP41F104 searchP41F593 searchP41F80),
  (searchP41F599, .mp 482 483),
  (searchP41F598, .mp 479 484),
  (searchP41F602, .prop 0 searchP41F598 searchP41F104 searchP41F598),
  (searchP41F601, .mp 485 486),
  (searchP41F604, .prop 0 searchP41F601 searchP41F169 searchP41F601),
  (searchP41F603, .mp 487 488),
  (searchP41F606, .prop 1 searchP41F104 searchP41F104 searchP41F80),
  (searchP41F608, .prop 0 searchP41F606 searchP41F169 searchP41F606),
  (searchP41F607, .mp 490 491),
  (searchP41F611, .prop 1 searchP41F169 searchP41F601 searchP41F605),
  (searchP41F610, .mp 492 493),
  (searchP41F609, .mp 489 494),
  (searchP41F614, .prop 1 searchP41F169 searchP41F585 searchP41F598),
  (searchP41F613, .mp 495 496),
  (searchP41F612, .mp 478 497),
  (searchP41F617, .prop 1 searchP41F104 searchP41F4 searchP41F52)]

set_option maxRecDepth 100000 in
def searchP41C5 : List (Formula × Just) := [
  (searchP41F619, .prop 0 searchP41F617 searchP41F169 searchP41F617),
  (searchP41F618, .mp 499 500),
  (searchP41F622, .prop 1 searchP41F169 searchP41F598 searchP41F616),
  (searchP41F621, .mp 501 502),
  (searchP41F620, .mp 498 503),
  (searchP41F625, .prop 1 searchP41F169 searchP41F569 searchP41F615),
  (searchP41F624, .mp 504 505),
  (searchP41F623, .mp 471 506),
  (searchP41F627, .prop 0 searchP41F623 searchP41F319 searchP41F623),
  (searchP41F626, .mp 507 508),
  (searchP41F629, .prop 0 searchP41F626 searchP41F0 searchP41F626),
  (searchP41F628, .mp 509 510),
  (searchP41F632, .prop 1 searchP41F169 searchP41F104 searchP41F52),
  (searchP41F634, .prop 0 searchP41F632 searchP41F319 searchP41F632),
  (searchP41F633, .mp 512 513),
  (searchP41F637, .prop 1 searchP41F319 searchP41F623 searchP41F631),
  (searchP41F636, .mp 514 515),
  (searchP41F640, .prop 1 searchP41F319 searchP41F368 searchP41F630),
  (searchP41F642, .prop 0 searchP41F640 searchP41F626 searchP41F640),
  (searchP41F641, .mp 517 518),
  (searchP41F645, .prop 1 searchP41F626 searchP41F635 searchP41F639),
  (searchP41F644, .mp 519 520),
  (searchP41F643, .mp 516 521),
  (searchP41F647, .prop 0 searchP41F643 searchP41F0 searchP41F643),
  (searchP41F646, .mp 522 523),
  (searchP41F650, .prop 1 searchP41F0 searchP41F626 searchP41F639),
  (searchP41F649, .mp 524 525),
  (searchP41F648, .mp 511 526),
  (searchP41F653, .prop 1 searchP41F0 searchP41F376 searchP41F638),
  (searchP41F652, .mp 527 528),
  (searchP41F651, .mp 309 529),
  (searchP41F654, .gen 530),
  (searchP41F658, .allD searchP41F655 searchP41F638),
  (searchP41F667, .allD searchP41F664 searchP41F630),
  (searchP41F671, .allD searchP41F668 searchP41F52),
  (searchP41F673, .prop 0 searchP41F671 searchP41F664 searchP41F671),
  (searchP41F672, .mp 534 535),
  (searchP41F676, .prop 1 searchP41F664 searchP41F665 searchP41F670),
  (searchP41F675, .mp 536 537),
  (searchP41F678, .prop 0 searchP41F675 searchP41F656 searchP41F675),
  (searchP41F677, .mp 538 539),
  (searchP41F681, .prop 1 searchP41F656 searchP41F666 searchP41F674),
  (searchP41F680, .mp 540 541),
  (searchP41F679, .mp 533 542),
  (searchP41F683, .prop 0 searchP41F679 searchP41F655 searchP41F679),
  (searchP41F682, .mp 543 544),
  (searchP41F686, .prop 1 searchP41F655 searchP41F656 searchP41F674),
  (searchP41F685, .mp 545 546),
  (searchP41F688, .prop 0 searchP41F685 searchP41F654 searchP41F685),
  (searchP41F687, .mp 547 548),
  (searchP41F691, .prop 1 searchP41F654 searchP41F657 searchP41F684),
  (searchP41F690, .mp 549 550),
  (searchP41F689, .mp 532 551),
  (searchP41F684, .mp 531 552),
  (searchP41F692, .allE searchP41F52 0),
  (searchP41F694, .prop 0 searchP41F692 searchP41F668 searchP41F692),
  (searchP41F693, .mp 554 555),
  (searchP41F696, .prop 0 searchP41F693 searchP41F664 searchP41F693),
  (searchP41F695, .mp 556 557),
  (searchP41F698, .prop 0 searchP41F695 searchP41F655 searchP41F695),
  (searchP41F697, .mp 558 559),
  (searchP41F701, .prop 1 searchP41F668 searchP41F669 searchP41F52),
  (searchP41F703, .prop 0 searchP41F701 searchP41F664 searchP41F701),
  (searchP41F702, .mp 561 562),
  (searchP41F706, .prop 1 searchP41F664 searchP41F693 searchP41F700),
  (searchP41F705, .mp 563 564),
  (searchP41F709, .prop 1 searchP41F664 searchP41F670 searchP41F699),
  (searchP41F711, .prop 0 searchP41F709 searchP41F695 searchP41F709),
  (searchP41F710, .mp 566 567),
  (searchP41F714, .prop 1 searchP41F695 searchP41F704 searchP41F708),
  (searchP41F713, .mp 568 569),
  (searchP41F712, .mp 565 570),
  (searchP41F716, .prop 0 searchP41F712 searchP41F655 searchP41F712),
  (searchP41F715, .mp 571 572),
  (searchP41F719, .prop 1 searchP41F655 searchP41F695 searchP41F708),
  (searchP41F718, .mp 573 574),
  (searchP41F717, .mp 560 575),
  (searchP41F722, .prop 1 searchP41F655 searchP41F674 searchP41F707),
  (searchP41F721, .mp 576 577),
  (searchP41F720, .mp 553 578),
  (searchP41F726, .prop 0 searchP41F699 searchP41F724 searchP41F699),
  (searchP41F728, .prop 0 searchP41F726 searchP41F664 searchP41F726),
  (searchP41F727, .mp 580 581),
  (searchP41F731, .prop 1 searchP41F664 searchP41F699 searchP41F725),
  (searchP41F730, .mp 582 583),
  (searchP41F733, .prop 0 searchP41F730 searchP41F655 searchP41F730),
  (searchP41F732, .mp 584 585),
  (searchP41F736, .prop 1 searchP41F655 searchP41F707 searchP41F729),
  (searchP41F735, .mp 586 587),
  (searchP41F734, .mp 579 588),
  (searchP41F738, .prop 0 searchP41F724 searchP41F668 searchP41F668),
  (searchP41F742, .prop 0 searchP41F724 searchP41F740 searchP41F668),
  (searchP41F744, .prop 2 searchP41F723 searchP41F739 searchP41F668),
  (searchP41F746, .prop 0 searchP41F744 searchP41F724 searchP41F668),
  (searchP41F745, .mp 592 593),
  (searchP41F749, .prop 1 searchP41F724 searchP41F741 searchP41F743),
  (searchP41F748, .mp 594 595),
  (searchP41F747, .mp 591 596),
  (searchP41F751, .prop 2 searchP41F737 searchP41F668 searchP41F668),
  (searchP41F753, .prop 0 searchP41F751 searchP41F724 searchP41F668)]

set_option maxRecDepth 100000 in
def searchP41C6 : List (Formula × Just) := [
  (searchP41F752, .mp 598 599),
  (searchP41F756, .prop 1 searchP41F724 searchP41F743 searchP41F750),
  (searchP41F755, .mp 600 601),
  (searchP41F754, .mp 597 602),
  (searchP41F759, .prop 1 searchP41F724 searchP41F737 searchP41F668),
  (searchP41F758, .mp 603 604),
  (searchP41F757, .mp 590 605),
  (searchP41F761, .prop 0 searchP41F757 searchP41F664 searchP41F757),
  (searchP41F760, .mp 606 607),
  (searchP41F763, .prop 0 searchP41F760 searchP41F655 searchP41F760),
  (searchP41F762, .mp 608 609),
  (searchP41F766, .prop 1 searchP41F724 searchP41F668 searchP41F52),
  (searchP41F768, .prop 0 searchP41F766 searchP41F664 searchP41F766),
  (searchP41F767, .mp 611 612),
  (searchP41F771, .prop 1 searchP41F664 searchP41F725 searchP41F765),
  (searchP41F770, .mp 613 614),
  (searchP41F774, .prop 1 searchP41F664 searchP41F757 searchP41F764),
  (searchP41F776, .prop 0 searchP41F774 searchP41F729 searchP41F774),
  (searchP41F775, .mp 616 617),
  (searchP41F779, .prop 1 searchP41F729 searchP41F769 searchP41F773),
  (searchP41F778, .mp 618 619),
  (searchP41F777, .mp 615 620),
  (searchP41F781, .prop 0 searchP41F777 searchP41F655 searchP41F777),
  (searchP41F780, .mp 621 622),
  (searchP41F784, .prop 1 searchP41F655 searchP41F729 searchP41F773),
  (searchP41F783, .mp 623 624),
  (searchP41F782, .mp 589 625),
  (searchP41F787, .prop 1 searchP41F655 searchP41F760 searchP41F772),
  (searchP41F786, .mp 626 627),
  (searchP41F785, .mp 610 628),
  (searchP41F791, .prop 0 searchP41F772 searchP41F789 searchP41F772),
  (searchP41F793, .prop 0 searchP41F791 searchP41F655 searchP41F791),
  (searchP41F792, .mp 630 631),
  (searchP41F796, .prop 1 searchP41F655 searchP41F772 searchP41F790),
  (searchP41F795, .mp 632 633),
  (searchP41F794, .mp 629 634),
  (searchP41F798, .prop 0 searchP41F51 searchP41F764 searchP41F723),
  (searchP41F797, .mp 137 636),
  (searchP41F800, .prop 2 searchP41F51 searchP41F723 searchP41F723),
  (searchP41F803, .prop 1 searchP41F764 searchP41F51 searchP41F723),
  (searchP41F802, .mp 638 639),
  (searchP41F801, .mp 637 640),
  (searchP41F805, .prop 0 searchP41F801 searchP41F664 searchP41F801),
  (searchP41F804, .mp 641 642),
  (searchP41F807, .prop 0 searchP41F804 searchP41F789 searchP41F804),
  (searchP41F806, .mp 643 644),
  (searchP41F809, .prop 0 searchP41F806 searchP41F655 searchP41F806),
  (searchP41F808, .mp 645 646),
  (searchP41F811, .prop 1 searchP41F664 searchP41F764 searchP41F723),
  (searchP41F813, .prop 0 searchP41F811 searchP41F789 searchP41F811),
  (searchP41F812, .mp 648 649),
  (searchP41F816, .prop 1 searchP41F789 searchP41F804 searchP41F810),
  (searchP41F815, .mp 650 651),
  (searchP41F819, .prop 1 searchP41F789 searchP41F772 searchP41F788),
  (searchP41F821, .prop 0 searchP41F819 searchP41F806 searchP41F819),
  (searchP41F820, .mp 653 654),
  (searchP41F824, .prop 1 searchP41F806 searchP41F814 searchP41F818),
  (searchP41F823, .mp 655 656),
  (searchP41F822, .mp 652 657),
  (searchP41F826, .prop 0 searchP41F822 searchP41F655 searchP41F822),
  (searchP41F825, .mp 658 659),
  (searchP41F829, .prop 1 searchP41F655 searchP41F806 searchP41F818),
  (searchP41F828, .mp 660 661),
  (searchP41F827, .mp 647 662),
  (searchP41F832, .prop 1 searchP41F655 searchP41F790 searchP41F817),
  (searchP41F831, .mp 663 664),
  (searchP41F830, .mp 635 665),
  (searchP41F834, .prop 0 searchP41F789 searchP41F789 searchP41F789),
  (searchP41F836, .prop 0 searchP41F789 searchP41F833 searchP41F789),
  (searchP41F838, .prop 1 searchP41F789 searchP41F833 searchP41F789),
  (searchP41F837, .mp 668 669),
  (searchP41F833, .mp 667 670),
  (searchP41F840, .prop 0 searchP41F833 searchP41F655 searchP41F833),
  (searchP41F839, .mp 671 672),
  (searchP41F842, .prop 0 searchP41F789 searchP41F53 searchP41F788),
  (searchP41F844, .prop 2 searchP41F788 searchP41F52 searchP41F788),
  (searchP41F846, .prop 0 searchP41F844 searchP41F789 searchP41F788),
  (searchP41F845, .mp 675 676),
  (searchP41F849, .prop 1 searchP41F789 searchP41F841 searchP41F843),
  (searchP41F848, .mp 677 678),
  (searchP41F847, .mp 674 679),
  (searchP41F851, .prop 0 searchP41F847 searchP41F789 searchP41F847),
  (searchP41F850, .mp 680 681),
  (searchP41F853, .prop 0 searchP41F850 searchP41F655 searchP41F850),
  (searchP41F852, .mp 682 683),
  (searchP41F855, .prop 1 searchP41F789 searchP41F789 searchP41F843),
  (searchP41F857, .prop 0 searchP41F855 searchP41F655 searchP41F855),
  (searchP41F856, .mp 685 686),
  (searchP41F860, .prop 1 searchP41F655 searchP41F850 searchP41F854),
  (searchP41F859, .mp 687 688),
  (searchP41F858, .mp 684 689),
  (searchP41F863, .prop 1 searchP41F655 searchP41F833 searchP41F847),
  (searchP41F862, .mp 690 691),
  (searchP41F861, .mp 673 692),
  (searchP41F866, .prop 1 searchP41F789 searchP41F788 searchP41F52),
  (searchP41F868, .prop 0 searchP41F866 searchP41F655 searchP41F866),
  (searchP41F867, .mp 694 695),
  (searchP41F871, .prop 1 searchP41F655 searchP41F847 searchP41F865),
  (searchP41F870, .mp 696 697),
  (searchP41F869, .mp 693 698)]

set_option maxRecDepth 100000 in
def searchP41C7 : List (Formula × Just) := [
  (searchP41F874, .prop 1 searchP41F655 searchP41F817 searchP41F864),
  (searchP41F873, .mp 699 700),
  (searchP41F872, .mp 666 701),
  (searchP41F885, .prop 0 searchP41F872 searchP41F883 searchP41F872),
  (searchP41F884, .mp 702 703),
  (searchP41F888, .prop 0 searchP41F884 searchP41F886 searchP41F884),
  (searchP41F887, .mp 704 705),
  (searchP41F889, .allE searchP41F882 0),
  (searchP41F891, .prop 0 searchP41F889 searchP41F655 searchP41F889),
  (searchP41F890, .mp 707 708),
  (searchP41F893, .prop 0 searchP41F890 searchP41F883 searchP41F890),
  (searchP41F892, .mp 709 710),
  (searchP41F895, .prop 0 searchP41F892 searchP41F886 searchP41F892),
  (searchP41F894, .mp 711 712),
  (searchP41F897, .prop 0 searchP41F883 searchP41F655 searchP41F883),
  (searchP41F899, .prop 0 searchP41F897 searchP41F886 searchP41F897),
  (searchP41F898, .mp 714 715),
  (searchP41F902, .prop 1 searchP41F655 searchP41F883 searchP41F789),
  (searchP41F904, .prop 0 searchP41F902 searchP41F883 searchP41F902),
  (searchP41F903, .mp 717 718),
  (searchP41F907, .prop 1 searchP41F883 searchP41F890 searchP41F901),
  (searchP41F906, .mp 719 720),
  (searchP41F910, .prop 1 searchP41F883 searchP41F896 searchP41F900),
  (searchP41F912, .prop 0 searchP41F910 searchP41F892 searchP41F910),
  (searchP41F911, .mp 722 723),
  (searchP41F915, .prop 1 searchP41F892 searchP41F905 searchP41F909),
  (searchP41F914, .mp 724 725),
  (searchP41F913, .mp 721 726),
  (searchP41F917, .prop 0 searchP41F913 searchP41F886 searchP41F913),
  (searchP41F916, .mp 727 728),
  (searchP41F920, .prop 1 searchP41F886 searchP41F892 searchP41F909),
  (searchP41F919, .mp 729 730),
  (searchP41F918, .mp 713 731),
  (searchP41F923, .prop 1 searchP41F886 searchP41F897 searchP41F908),
  (searchP41F922, .mp 732 733),
  (searchP41F921, .mp 716 734),
  (searchP41F926, .prop 1 searchP41F655 searchP41F789 searchP41F52),
  (searchP41F928, .prop 0 searchP41F926 searchP41F883 searchP41F926),
  (searchP41F927, .mp 736 737),
  (searchP41F931, .prop 1 searchP41F883 searchP41F872 searchP41F925),
  (searchP41F930, .mp 738 739),
  (searchP41F934, .prop 1 searchP41F883 searchP41F900 searchP41F924),
  (searchP41F936, .prop 0 searchP41F934 searchP41F884 searchP41F934),
  (searchP41F935, .mp 741 742),
  (searchP41F939, .prop 1 searchP41F884 searchP41F929 searchP41F933),
  (searchP41F938, .mp 743 744),
  (searchP41F937, .mp 740 745),
  (searchP41F941, .prop 0 searchP41F937 searchP41F886 searchP41F937),
  (searchP41F940, .mp 746 747),
  (searchP41F944, .prop 1 searchP41F886 searchP41F884 searchP41F933),
  (searchP41F943, .mp 748 749),
  (searchP41F942, .mp 706 750),
  (searchP41F947, .prop 1 searchP41F886 searchP41F908 searchP41F932),
  (searchP41F946, .mp 751 752),
  (searchP41F945, .mp 735 753),
  (searchP41F948, .allE searchP41F875 0),
  (searchP41F950, .prop 0 searchP41F948 searchP41F883 searchP41F948),
  (searchP41F949, .mp 755 756),
  (searchP41F952, .prop 0 searchP41F949 searchP41F886 searchP41F949),
  (searchP41F951, .mp 757 758),
  (searchP41F954, .prop 0 searchP41F886 searchP41F883 searchP41F886),
  (searchP41F957, .prop 1 searchP41F883 searchP41F886 searchP41F655),
  (searchP41F959, .prop 0 searchP41F957 searchP41F886 searchP41F957),
  (searchP41F958, .mp 761 762),
  (searchP41F962, .prop 1 searchP41F886 searchP41F949 searchP41F956),
  (searchP41F961, .mp 763 764),
  (searchP41F960, .mp 759 765),
  (searchP41F965, .prop 1 searchP41F886 searchP41F953 searchP41F955),
  (searchP41F964, .mp 766 767),
  (searchP41F963, .mp 760 768),
  (searchP41F968, .prop 1 searchP41F883 searchP41F655 searchP41F52),
  (searchP41F970, .prop 0 searchP41F968 searchP41F886 searchP41F968),
  (searchP41F969, .mp 770 771),
  (searchP41F973, .prop 1 searchP41F886 searchP41F932 searchP41F967),
  (searchP41F972, .mp 772 773),
  (searchP41F971, .mp 754 774),
  (searchP41F976, .prop 1 searchP41F886 searchP41F955 searchP41F966),
  (searchP41F975, .mp 775 776),
  (searchP41F974, .mp 769 777),
  (searchP41F980, .prop 0 searchP41F966 searchP41F978 searchP41F966),
  (searchP41F982, .prop 0 searchP41F980 searchP41F886 searchP41F980),
  (searchP41F981, .mp 779 780),
  (searchP41F985, .prop 1 searchP41F886 searchP41F966 searchP41F979),
  (searchP41F984, .mp 781 782),
  (searchP41F983, .mp 778 783),
  (searchP41F987, .prop 0 searchP41F978 searchP41F883 searchP41F883),
  (searchP41F991, .prop 0 searchP41F978 searchP41F989 searchP41F883),
  (searchP41F993, .prop 2 searchP41F977 searchP41F988 searchP41F883),
  (searchP41F995, .prop 0 searchP41F993 searchP41F978 searchP41F883),
  (searchP41F994, .mp 787 788),
  (searchP41F998, .prop 1 searchP41F978 searchP41F990 searchP41F992),
  (searchP41F997, .mp 789 790),
  (searchP41F996, .mp 786 791),
  (searchP41F1000, .prop 2 searchP41F986 searchP41F883 searchP41F883),
  (searchP41F1002, .prop 0 searchP41F1000 searchP41F978 searchP41F883),
  (searchP41F1001, .mp 793 794),
  (searchP41F1005, .prop 1 searchP41F978 searchP41F992 searchP41F999),
  (searchP41F1004, .mp 795 796),
  (searchP41F1003, .mp 792 797),
  (searchP41F1008, .prop 1 searchP41F978 searchP41F986 searchP41F883)]

set_option maxRecDepth 100000 in
def searchP41C8 : List (Formula × Just) := [
  (searchP41F1007, .mp 798 799),
  (searchP41F1006, .mp 785 800),
  (searchP41F1010, .prop 0 searchP41F1006 searchP41F886 searchP41F1006),
  (searchP41F1009, .mp 801 802),
  (searchP41F1013, .prop 1 searchP41F978 searchP41F883 searchP41F52),
  (searchP41F1015, .prop 0 searchP41F1013 searchP41F886 searchP41F1013),
  (searchP41F1014, .mp 804 805),
  (searchP41F1018, .prop 1 searchP41F886 searchP41F979 searchP41F1012),
  (searchP41F1017, .mp 806 807),
  (searchP41F1016, .mp 784 808),
  (searchP41F1021, .prop 1 searchP41F886 searchP41F1006 searchP41F1011),
  (searchP41F1020, .mp 809 810),
  (searchP41F1019, .mp 803 811),
  (searchP41F1035, .prop 0 searchP41F1011 searchP41F1033 searchP41F1011),
  (searchP41F1037, .prop 0 searchP41F1035 searchP41F886 searchP41F1035),
  (searchP41F1036, .mp 813 814),
  (searchP41F1040, .prop 1 searchP41F886 searchP41F1011 searchP41F1034),
  (searchP41F1039, .mp 815 816),
  (searchP41F1038, .mp 812 817),
  (searchP41F1042, .prop 0 searchP41F51 searchP41F1011 searchP41F977),
  (searchP41F1041, .mp 137 819),
  (searchP41F1044, .prop 2 searchP41F51 searchP41F977 searchP41F977),
  (searchP41F1047, .prop 1 searchP41F1011 searchP41F51 searchP41F977),
  (searchP41F1046, .mp 821 822),
  (searchP41F1045, .mp 820 823),
  (searchP41F1049, .prop 0 searchP41F1045 searchP41F1033 searchP41F1045),
  (searchP41F1048, .mp 824 825),
  (searchP41F1051, .prop 0 searchP41F1048 searchP41F886 searchP41F1048),
  (searchP41F1050, .mp 826 827),
  (searchP41F1054, .prop 1 searchP41F1033 searchP41F1011 searchP41F977),
  (searchP41F1056, .prop 0 searchP41F1054 searchP41F886 searchP41F1054),
  (searchP41F1055, .mp 829 830),
  (searchP41F1059, .prop 1 searchP41F886 searchP41F1048 searchP41F1053),
  (searchP41F1058, .mp 831 832),
  (searchP41F1057, .mp 828 833),
  (searchP41F1062, .prop 1 searchP41F886 searchP41F1034 searchP41F1052),
  (searchP41F1061, .mp 834 835),
  (searchP41F1060, .mp 818 836),
  (searchP41F1063, .gen 837),
  (searchP41F1067, .allD searchP41F1064 searchP41F1052),
  (searchP41F1071, .allD searchP41F1069 searchP41F977),
  (searchP41F1073, .prop 0 searchP41F1071 searchP41F1064 searchP41F1071),
  (searchP41F1072, .mp 840 841),
  (searchP41F1076, .prop 1 searchP41F1064 searchP41F1065 searchP41F1070),
  (searchP41F1075, .mp 842 843),
  (searchP41F1078, .prop 0 searchP41F1075 searchP41F1063 searchP41F1075),
  (searchP41F1077, .mp 844 845),
  (searchP41F1081, .prop 1 searchP41F1063 searchP41F1066 searchP41F1074),
  (searchP41F1080, .mp 846 847),
  (searchP41F1079, .mp 839 848),
  (searchP41F1074, .mp 838 849),
  (searchP41F1083, .prop 0 searchP41F1069 searchP41F1069 searchP41F1069),
  (searchP41F1085, .prop 0 searchP41F1069 searchP41F1082 searchP41F1069),
  (searchP41F1087, .prop 1 searchP41F1069 searchP41F1082 searchP41F1069),
  (searchP41F1086, .mp 852 853),
  (searchP41F1082, .mp 851 854),
  (searchP41F1089, .prop 0 searchP41F1082 searchP41F1064 searchP41F1082),
  (searchP41F1088, .mp 855 856),
  (searchP41F1091, .prop 0 searchP41F1069 searchP41F53 searchP41F1068),
  (searchP41F1093, .prop 2 searchP41F1068 searchP41F52 searchP41F1068),
  (searchP41F1095, .prop 0 searchP41F1093 searchP41F1069 searchP41F1068),
  (searchP41F1094, .mp 859 860),
  (searchP41F1098, .prop 1 searchP41F1069 searchP41F1090 searchP41F1092),
  (searchP41F1097, .mp 861 862),
  (searchP41F1096, .mp 858 863),
  (searchP41F1100, .prop 0 searchP41F1096 searchP41F1069 searchP41F1096),
  (searchP41F1099, .mp 864 865),
  (searchP41F1102, .prop 0 searchP41F1099 searchP41F1064 searchP41F1099),
  (searchP41F1101, .mp 866 867),
  (searchP41F1104, .prop 1 searchP41F1069 searchP41F1069 searchP41F1092),
  (searchP41F1106, .prop 0 searchP41F1104 searchP41F1064 searchP41F1104),
  (searchP41F1105, .mp 869 870),
  (searchP41F1109, .prop 1 searchP41F1064 searchP41F1099 searchP41F1103),
  (searchP41F1108, .mp 871 872),
  (searchP41F1107, .mp 868 873),
  (searchP41F1112, .prop 1 searchP41F1064 searchP41F1082 searchP41F1096),
  (searchP41F1111, .mp 874 875),
  (searchP41F1110, .mp 857 876),
  (searchP41F1115, .prop 1 searchP41F1069 searchP41F1068 searchP41F52),
  (searchP41F1117, .prop 0 searchP41F1115 searchP41F1064 searchP41F1115),
  (searchP41F1116, .mp 878 879),
  (searchP41F1120, .prop 1 searchP41F1064 searchP41F1096 searchP41F1114),
  (searchP41F1119, .mp 880 881),
  (searchP41F1118, .mp 877 882),
  (searchP41F1123, .prop 1 searchP41F1064 searchP41F1070 searchP41F1113),
  (searchP41F1122, .mp 883 884),
  (searchP41F1121, .mp 850 885),
  (searchP41F1126, .prop 0 searchP41F1121 searchP41F1124 searchP41F1121),
  (searchP41F1125, .mp 886 887),
  (searchP41F1127, .allE searchP41F1069 0),
  (searchP41F1129, .prop 0 searchP41F1127 searchP41F1064 searchP41F1127),
  (searchP41F1128, .mp 889 890),
  (searchP41F1131, .prop 0 searchP41F1128 searchP41F1124 searchP41F1128),
  (searchP41F1130, .mp 891 892),
  (searchP41F1133, .prop 0 searchP41F1124 searchP41F1064 searchP41F1124),
  (searchP41F1136, .prop 1 searchP41F1064 searchP41F1124 searchP41F1069),
  (searchP41F1138, .prop 0 searchP41F1136 searchP41F1124 searchP41F1136),
  (searchP41F1137, .mp 895 896),
  (searchP41F1141, .prop 1 searchP41F1124 searchP41F1128 searchP41F1135),
  (searchP41F1140, .mp 897 898)]

set_option maxRecDepth 100000 in
def searchP41C9 : List (Formula × Just) := [
  (searchP41F1139, .mp 893 899),
  (searchP41F1144, .prop 1 searchP41F1124 searchP41F1132 searchP41F1134),
  (searchP41F1143, .mp 900 901),
  (searchP41F1142, .mp 894 902),
  (searchP41F1147, .prop 1 searchP41F1064 searchP41F1069 searchP41F52),
  (searchP41F1149, .prop 0 searchP41F1147 searchP41F1124 searchP41F1147),
  (searchP41F1148, .mp 904 905),
  (searchP41F1152, .prop 1 searchP41F1124 searchP41F1121 searchP41F1146),
  (searchP41F1151, .mp 906 907),
  (searchP41F1150, .mp 888 908),
  (searchP41F1155, .prop 1 searchP41F1124 searchP41F1134 searchP41F1145),
  (searchP41F1154, .mp 909 910),
  (searchP41F1153, .mp 903 911),
  (searchP41F1159, .prop 0 searchP41F1145 searchP41F1157 searchP41F1145),
  (searchP41F1161, .prop 0 searchP41F1159 searchP41F1124 searchP41F1159),
  (searchP41F1160, .mp 913 914),
  (searchP41F1164, .prop 1 searchP41F1124 searchP41F1145 searchP41F1158),
  (searchP41F1163, .mp 915 916),
  (searchP41F1162, .mp 912 917),
  (searchP41F1166, .prop 0 searchP41F1157 searchP41F1064 searchP41F1064),
  (searchP41F1170, .prop 0 searchP41F1157 searchP41F1168 searchP41F1064),
  (searchP41F1172, .prop 2 searchP41F1156 searchP41F1167 searchP41F1064),
  (searchP41F1174, .prop 0 searchP41F1172 searchP41F1157 searchP41F1064),
  (searchP41F1173, .mp 921 922),
  (searchP41F1177, .prop 1 searchP41F1157 searchP41F1169 searchP41F1171),
  (searchP41F1176, .mp 923 924),
  (searchP41F1175, .mp 920 925),
  (searchP41F1179, .prop 2 searchP41F1165 searchP41F1064 searchP41F1064),
  (searchP41F1181, .prop 0 searchP41F1179 searchP41F1157 searchP41F1064),
  (searchP41F1180, .mp 927 928),
  (searchP41F1184, .prop 1 searchP41F1157 searchP41F1171 searchP41F1178),
  (searchP41F1183, .mp 929 930),
  (searchP41F1182, .mp 926 931),
  (searchP41F1187, .prop 1 searchP41F1157 searchP41F1165 searchP41F1064),
  (searchP41F1186, .mp 932 933),
  (searchP41F1185, .mp 919 934),
  (searchP41F1189, .prop 0 searchP41F1185 searchP41F1124 searchP41F1185),
  (searchP41F1188, .mp 935 936),
  (searchP41F1192, .prop 1 searchP41F1157 searchP41F1064 searchP41F52),
  (searchP41F1194, .prop 0 searchP41F1192 searchP41F1124 searchP41F1192),
  (searchP41F1193, .mp 938 939),
  (searchP41F1197, .prop 1 searchP41F1124 searchP41F1158 searchP41F1191),
  (searchP41F1196, .mp 940 941),
  (searchP41F1195, .mp 918 942),
  (searchP41F1200, .prop 1 searchP41F1124 searchP41F1185 searchP41F1190),
  (searchP41F1199, .mp 943 944),
  (searchP41F1198, .mp 937 945),
  (searchP41F1204, .prop 0 searchP41F1190 searchP41F1202 searchP41F1190),
  (searchP41F1206, .prop 0 searchP41F1204 searchP41F1124 searchP41F1204),
  (searchP41F1205, .mp 947 948),
  (searchP41F1209, .prop 1 searchP41F1124 searchP41F1190 searchP41F1203),
  (searchP41F1208, .mp 949 950),
  (searchP41F1207, .mp 946 951),
  (searchP41F1211, .prop 0 searchP41F51 searchP41F1190 searchP41F1156),
  (searchP41F1210, .mp 137 953),
  (searchP41F1213, .prop 2 searchP41F51 searchP41F1156 searchP41F1156),
  (searchP41F1216, .prop 1 searchP41F1190 searchP41F51 searchP41F1156),
  (searchP41F1215, .mp 955 956),
  (searchP41F1214, .mp 954 957),
  (searchP41F1218, .prop 0 searchP41F1214 searchP41F1202 searchP41F1214),
  (searchP41F1217, .mp 958 959),
  (searchP41F1220, .prop 0 searchP41F1217 searchP41F1124 searchP41F1217),
  (searchP41F1219, .mp 960 961),
  (searchP41F1223, .prop 1 searchP41F1202 searchP41F1190 searchP41F1156),
  (searchP41F1225, .prop 0 searchP41F1223 searchP41F1124 searchP41F1223),
  (searchP41F1224, .mp 963 964),
  (searchP41F1228, .prop 1 searchP41F1124 searchP41F1217 searchP41F1222),
  (searchP41F1227, .mp 965 966),
  (searchP41F1226, .mp 962 967),
  (searchP41F1231, .prop 1 searchP41F1124 searchP41F1203 searchP41F1221),
  (searchP41F1230, .mp 968 969),
  (searchP41F1229, .mp 952 970),
  (searchP41F1232, .gen 971),
  (searchP41F1235, .allD searchP41F1124 searchP41F1221),
  (searchP41F1237, .allD searchP41F1202 searchP41F1156),
  (searchP41F1239, .prop 0 searchP41F1237 searchP41F1124 searchP41F1237),
  (searchP41F1238, .mp 974 975),
  (searchP41F1242, .prop 1 searchP41F1124 searchP41F1233 searchP41F1236),
  (searchP41F1241, .mp 976 977),
  (searchP41F1244, .prop 0 searchP41F1241 searchP41F1232 searchP41F1241),
  (searchP41F1243, .mp 978 979),
  (searchP41F1247, .prop 1 searchP41F1232 searchP41F1234 searchP41F1240),
  (searchP41F1246, .mp 980 981),
  (searchP41F1245, .mp 973 982),
  (searchP41F1240, .mp 972 983),
  (searchP41F1249, .prop 0 searchP41F1202 searchP41F1202 searchP41F1202),
  (searchP41F1251, .prop 0 searchP41F1202 searchP41F1248 searchP41F1202),
  (searchP41F1253, .prop 1 searchP41F1202 searchP41F1248 searchP41F1202),
  (searchP41F1252, .mp 986 987),
  (searchP41F1248, .mp 985 988),
  (searchP41F1255, .prop 0 searchP41F1248 searchP41F1124 searchP41F1248),
  (searchP41F1254, .mp 989 990),
  (searchP41F1257, .prop 0 searchP41F1202 searchP41F53 searchP41F1201),
  (searchP41F1259, .prop 2 searchP41F1201 searchP41F52 searchP41F1201),
  (searchP41F1261, .prop 0 searchP41F1259 searchP41F1202 searchP41F1201),
  (searchP41F1260, .mp 993 994),
  (searchP41F1264, .prop 1 searchP41F1202 searchP41F1256 searchP41F1258),
  (searchP41F1263, .mp 995 996),
  (searchP41F1262, .mp 992 997),
  (searchP41F1266, .prop 0 searchP41F1262 searchP41F1202 searchP41F1262)]

set_option maxRecDepth 100000 in
def searchP41C10 : List (Formula × Just) := [
  (searchP41F1265, .mp 998 999),
  (searchP41F1268, .prop 0 searchP41F1265 searchP41F1124 searchP41F1265),
  (searchP41F1267, .mp 1000 1001),
  (searchP41F1270, .prop 1 searchP41F1202 searchP41F1202 searchP41F1258),
  (searchP41F1272, .prop 0 searchP41F1270 searchP41F1124 searchP41F1270),
  (searchP41F1271, .mp 1003 1004),
  (searchP41F1275, .prop 1 searchP41F1124 searchP41F1265 searchP41F1269),
  (searchP41F1274, .mp 1005 1006),
  (searchP41F1273, .mp 1002 1007),
  (searchP41F1278, .prop 1 searchP41F1124 searchP41F1248 searchP41F1262),
  (searchP41F1277, .mp 1008 1009),
  (searchP41F1276, .mp 991 1010),
  (searchP41F1281, .prop 1 searchP41F1202 searchP41F1201 searchP41F52),
  (searchP41F1283, .prop 0 searchP41F1281 searchP41F1124 searchP41F1281),
  (searchP41F1282, .mp 1012 1013),
  (searchP41F1286, .prop 1 searchP41F1124 searchP41F1262 searchP41F1280),
  (searchP41F1285, .mp 1014 1015),
  (searchP41F1284, .mp 1011 1016),
  (searchP41F1289, .prop 1 searchP41F1124 searchP41F1236 searchP41F1279),
  (searchP41F1288, .mp 1017 1018),
  (searchP41F1287, .mp 984 1019),
  (searchP41F1293, .prop 0 searchP41F1279 searchP41F1291 searchP41F1279),
  (searchP41F1295, .prop 0 searchP41F1293 searchP41F1124 searchP41F1293),
  (searchP41F1294, .mp 1021 1022),
  (searchP41F1298, .prop 1 searchP41F1124 searchP41F1279 searchP41F1292),
  (searchP41F1297, .mp 1023 1024),
  (searchP41F1296, .mp 1020 1025),
  (searchP41F1300, .prop 0 searchP41F1291 searchP41F1202 searchP41F1202),
  (searchP41F1304, .prop 0 searchP41F1291 searchP41F1302 searchP41F1202),
  (searchP41F1306, .prop 2 searchP41F1290 searchP41F1301 searchP41F1202),
  (searchP41F1308, .prop 0 searchP41F1306 searchP41F1291 searchP41F1202),
  (searchP41F1307, .mp 1029 1030),
  (searchP41F1311, .prop 1 searchP41F1291 searchP41F1303 searchP41F1305),
  (searchP41F1310, .mp 1031 1032),
  (searchP41F1309, .mp 1028 1033),
  (searchP41F1313, .prop 2 searchP41F1299 searchP41F1202 searchP41F1202),
  (searchP41F1315, .prop 0 searchP41F1313 searchP41F1291 searchP41F1202),
  (searchP41F1314, .mp 1035 1036),
  (searchP41F1318, .prop 1 searchP41F1291 searchP41F1305 searchP41F1312),
  (searchP41F1317, .mp 1037 1038),
  (searchP41F1316, .mp 1034 1039),
  (searchP41F1321, .prop 1 searchP41F1291 searchP41F1299 searchP41F1202),
  (searchP41F1320, .mp 1040 1041),
  (searchP41F1319, .mp 1027 1042),
  (searchP41F1323, .prop 0 searchP41F1319 searchP41F1124 searchP41F1319),
  (searchP41F1322, .mp 1043 1044),
  (searchP41F1326, .prop 1 searchP41F1291 searchP41F1202 searchP41F52),
  (searchP41F1328, .prop 0 searchP41F1326 searchP41F1124 searchP41F1326),
  (searchP41F1327, .mp 1046 1047),
  (searchP41F1331, .prop 1 searchP41F1124 searchP41F1292 searchP41F1325),
  (searchP41F1330, .mp 1048 1049),
  (searchP41F1329, .mp 1026 1050),
  (searchP41F1334, .prop 1 searchP41F1124 searchP41F1319 searchP41F1324),
  (searchP41F1333, .mp 1051 1052),
  (searchP41F1332, .mp 1045 1053),
  (searchP41F1336, .prop 0 searchP41F51 searchP41F1324 searchP41F1290),
  (searchP41F1335, .mp 137 1055),
  (searchP41F1338, .prop 2 searchP41F51 searchP41F1290 searchP41F1290),
  (searchP41F1341, .prop 1 searchP41F1324 searchP41F51 searchP41F1290),
  (searchP41F1340, .mp 1057 1058),
  (searchP41F1339, .mp 1056 1059),
  (searchP41F1343, .prop 0 searchP41F1339 searchP41F1124 searchP41F1339),
  (searchP41F1342, .mp 1060 1061),
  (searchP41F1346, .prop 1 searchP41F1124 searchP41F1324 searchP41F1290),
  (searchP41F1345, .mp 1062 1063),
  (searchP41F1344, .mp 1054 1064)]

def searchP41P0 : List Formula := []
def searchP41P1 : List Formula := searchP41P0 ++ searchP41C0.map Prod.fst
def searchP41P2 : List Formula := searchP41P1 ++ searchP41C1.map Prod.fst
def searchP41P3 : List Formula := searchP41P2 ++ searchP41C2.map Prod.fst
def searchP41P4 : List Formula := searchP41P3 ++ searchP41C3.map Prod.fst
def searchP41P5 : List Formula := searchP41P4 ++ searchP41C4.map Prod.fst
def searchP41P6 : List Formula := searchP41P5 ++ searchP41C5.map Prod.fst
def searchP41P7 : List Formula := searchP41P6 ++ searchP41C6.map Prod.fst
def searchP41P8 : List Formula := searchP41P7 ++ searchP41C7.map Prod.fst
def searchP41P9 : List Formula := searchP41P8 ++ searchP41C8.map Prod.fst
def searchP41P10 : List Formula := searchP41P9 ++ searchP41C9.map Prod.fst

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP41_ok0 : checkDeriv searchP41P0 searchP41C0 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP41_ok1 : checkDeriv searchP41P1 searchP41C1 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP41_ok2 : checkDeriv searchP41P2 searchP41C2 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP41_ok3 : checkDeriv searchP41P3 searchP41C3 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP41_ok4 : checkDeriv searchP41P4 searchP41C4 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP41_ok5 : checkDeriv searchP41P5 searchP41C5 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP41_ok6 : checkDeriv searchP41P6 searchP41C6 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP41_ok7 : checkDeriv searchP41P7 searchP41C7 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP41_ok8 : checkDeriv searchP41P8 searchP41C8 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP41_ok9 : checkDeriv searchP41P9 searchP41C9 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 66 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP41_ok10 : checkDeriv searchP41P10 searchP41C10 = true := by decide +kernel

def searchP41T10 : List (Formula × Just) := searchP41C10
def searchP41T9 : List (Formula × Just) := searchP41C9 ++ searchP41T10
def searchP41T8 : List (Formula × Just) := searchP41C8 ++ searchP41T9
def searchP41T7 : List (Formula × Just) := searchP41C7 ++ searchP41T8
def searchP41T6 : List (Formula × Just) := searchP41C6 ++ searchP41T7
def searchP41T5 : List (Formula × Just) := searchP41C5 ++ searchP41T6
def searchP41T4 : List (Formula × Just) := searchP41C4 ++ searchP41T5
def searchP41T3 : List (Formula × Just) := searchP41C3 ++ searchP41T4
def searchP41T2 : List (Formula × Just) := searchP41C2 ++ searchP41T3
def searchP41T1 : List (Formula × Just) := searchP41C1 ++ searchP41T2
def searchP41T0 : List (Formula × Just) := searchP41C0 ++ searchP41T1

theorem searchP41_tail10 : checkDeriv searchP41P10 searchP41T10 = true := searchP41_ok10
theorem searchP41_tail9 : checkDeriv searchP41P9 searchP41T9 = true := by
  rw [searchP41T9, checkDeriv_append, searchP41_ok9, Bool.true_and]
  exact searchP41_tail10
theorem searchP41_tail8 : checkDeriv searchP41P8 searchP41T8 = true := by
  rw [searchP41T8, checkDeriv_append, searchP41_ok8, Bool.true_and]
  exact searchP41_tail9
theorem searchP41_tail7 : checkDeriv searchP41P7 searchP41T7 = true := by
  rw [searchP41T7, checkDeriv_append, searchP41_ok7, Bool.true_and]
  exact searchP41_tail8
theorem searchP41_tail6 : checkDeriv searchP41P6 searchP41T6 = true := by
  rw [searchP41T6, checkDeriv_append, searchP41_ok6, Bool.true_and]
  exact searchP41_tail7
theorem searchP41_tail5 : checkDeriv searchP41P5 searchP41T5 = true := by
  rw [searchP41T5, checkDeriv_append, searchP41_ok5, Bool.true_and]
  exact searchP41_tail6
theorem searchP41_tail4 : checkDeriv searchP41P4 searchP41T4 = true := by
  rw [searchP41T4, checkDeriv_append, searchP41_ok4, Bool.true_and]
  exact searchP41_tail5
theorem searchP41_tail3 : checkDeriv searchP41P3 searchP41T3 = true := by
  rw [searchP41T3, checkDeriv_append, searchP41_ok3, Bool.true_and]
  exact searchP41_tail4
theorem searchP41_tail2 : checkDeriv searchP41P2 searchP41T2 = true := by
  rw [searchP41T2, checkDeriv_append, searchP41_ok2, Bool.true_and]
  exact searchP41_tail3
theorem searchP41_tail1 : checkDeriv searchP41P1 searchP41T1 = true := by
  rw [searchP41T1, checkDeriv_append, searchP41_ok1, Bool.true_and]
  exact searchP41_tail2
theorem searchP41_tail0 : checkDeriv searchP41P0 searchP41T0 = true := by
  rw [searchP41T0, checkDeriv_append, searchP41_ok0, Bool.true_and]
  exact searchP41_tail1

set_option maxRecDepth 100000 in
/-- The formula above, found by the search and checked by the kernel. -/
theorem searchP41_checks : Derives searchP41T0 searchP41F1344 :=
  ⟨searchP41_tail0, by decide +kernel⟩

end Ant.FOL
