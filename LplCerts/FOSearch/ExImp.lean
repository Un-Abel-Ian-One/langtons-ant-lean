/-
A first-order proof found by `tools/fo_search.py`:

    (forall x. (P(x) -> Q(x))) -> (exists x. P(x)) -> exists x. Q(x)

A proof for people, following the proof the search found (the derivation
below is a Hilbert proof of the same formula):

    Assume ∀x (P(x) → Q(x)).
    Assume ∃x P(x).
    ∃x Q(x): suppose ∀x ¬Q(x).
      ∃x P(x) contradicts ∀x ¬P(x), which holds:
        Let a be arbitrary.
        ¬P(a): suppose P(a).
          By ∀x ¬Q(x) at a: ¬Q(a); but Q(a), a contradiction.
            Q(a): by ∀x (P(x) → Q(x)) at a, from P(a).
    This proves (∀x (P(x) → Q(x))) → (∃x P(x)) → ∃x Q(x).

The derivation is for the checker of `Lpl/FOL.lean`; the kernel checks it in chunks
(`checkDeriv_append`). By `provable_iff_ant` (`Lpl/FOLAnt.lean`) the ant accepts it.
Generated: do not edit.
-/
import Lpl.FOL

namespace Ant.FOL
-- (forall x. (P(x) -> Q(x))) -> (exists x. P(x)) -> exists x. Q(x)
-- found by tools/fo_search.py: 407 lines, 516 formulas, checked in 5 chunks

def searchExImpF0 : Formula := .atom 1 [0]
def searchExImpF1 : Formula := .neg searchExImpF0
def searchExImpF2 : Formula := .all searchExImpF1
def searchExImpF3 : Formula := .neg searchExImpF2
def searchExImpF4 : Formula := .atom 2 [0]
def searchExImpF5 : Formula := .neg searchExImpF4
def searchExImpF6 : Formula := .all searchExImpF5
def searchExImpF7 : Formula := .imp searchExImpF6 searchExImpF3
def searchExImpF8 : Formula := .imp searchExImpF3 searchExImpF7
def searchExImpF9 : Formula := .imp searchExImpF0 searchExImpF4
def searchExImpF10 : Formula := .all searchExImpF9
def searchExImpF11 : Formula := .imp searchExImpF10 searchExImpF8
def searchExImpF12 : Formula := .imp searchExImpF8 searchExImpF11
def searchExImpF13 : Formula := .imp searchExImpF0 searchExImpF6
def searchExImpF14 : Formula := .imp searchExImpF6 searchExImpF13
def searchExImpF15 : Formula := .imp searchExImpF6 searchExImpF5
def searchExImpF16 : Formula := .imp searchExImpF0 searchExImpF15
def searchExImpF17 : Formula := .imp searchExImpF15 searchExImpF16
def searchExImpF18 : Formula := .imp searchExImpF0 searchExImpF5
def searchExImpF19 : Formula := .imp searchExImpF13 searchExImpF18
def searchExImpF20 : Formula := .imp searchExImpF16 searchExImpF19
def searchExImpF21 : Formula := .imp searchExImpF3 searchExImpF14
def searchExImpF22 : Formula := .imp searchExImpF14 searchExImpF21
def searchExImpF23 : Formula := .imp searchExImpF10 searchExImpF21
def searchExImpF24 : Formula := .imp searchExImpF21 searchExImpF23
def searchExImpF25 : Formula := .imp searchExImpF6 searchExImpF16
def searchExImpF26 : Formula := .imp searchExImpF16 searchExImpF25
def searchExImpF27 : Formula := .imp searchExImpF3 searchExImpF25
def searchExImpF28 : Formula := .imp searchExImpF25 searchExImpF27
def searchExImpF29 : Formula := .imp searchExImpF10 searchExImpF27
def searchExImpF30 : Formula := .imp searchExImpF27 searchExImpF29
def searchExImpF31 : Formula := .imp searchExImpF6 searchExImpF20
def searchExImpF32 : Formula := .imp searchExImpF20 searchExImpF31
def searchExImpF33 : Formula := .imp searchExImpF6 searchExImpF19
def searchExImpF34 : Formula := .imp searchExImpF25 searchExImpF33
def searchExImpF35 : Formula := .imp searchExImpF31 searchExImpF34
def searchExImpF36 : Formula := .imp searchExImpF6 searchExImpF18
def searchExImpF37 : Formula := .imp searchExImpF14 searchExImpF36
def searchExImpF38 : Formula := .imp searchExImpF33 searchExImpF37
def searchExImpF39 : Formula := .imp searchExImpF25 searchExImpF38
def searchExImpF40 : Formula := .imp searchExImpF38 searchExImpF39
def searchExImpF41 : Formula := .imp searchExImpF25 searchExImpF37
def searchExImpF42 : Formula := .imp searchExImpF34 searchExImpF41
def searchExImpF43 : Formula := .imp searchExImpF39 searchExImpF42
def searchExImpF44 : Formula := .imp searchExImpF3 searchExImpF41
def searchExImpF45 : Formula := .imp searchExImpF41 searchExImpF44
def searchExImpF46 : Formula := .imp searchExImpF3 searchExImpF37
def searchExImpF47 : Formula := .imp searchExImpF27 searchExImpF46
def searchExImpF48 : Formula := .imp searchExImpF44 searchExImpF47
def searchExImpF49 : Formula := .imp searchExImpF3 searchExImpF36
def searchExImpF50 : Formula := .imp searchExImpF21 searchExImpF49
def searchExImpF51 : Formula := .imp searchExImpF46 searchExImpF50
def searchExImpF52 : Formula := .imp searchExImpF27 searchExImpF51
def searchExImpF53 : Formula := .imp searchExImpF51 searchExImpF52
def searchExImpF54 : Formula := .imp searchExImpF27 searchExImpF50
def searchExImpF55 : Formula := .imp searchExImpF47 searchExImpF54
def searchExImpF56 : Formula := .imp searchExImpF52 searchExImpF55
def searchExImpF57 : Formula := .imp searchExImpF10 searchExImpF54
def searchExImpF58 : Formula := .imp searchExImpF54 searchExImpF57
def searchExImpF59 : Formula := .imp searchExImpF10 searchExImpF50
def searchExImpF60 : Formula := .imp searchExImpF29 searchExImpF59
def searchExImpF61 : Formula := .imp searchExImpF57 searchExImpF60
def searchExImpF62 : Formula := .imp searchExImpF10 searchExImpF49
def searchExImpF63 : Formula := .imp searchExImpF23 searchExImpF62
def searchExImpF64 : Formula := .imp searchExImpF59 searchExImpF63
def searchExImpF65 : Formula := .imp searchExImpF0 searchExImpF10
def searchExImpF66 : Formula := .imp searchExImpF10 searchExImpF65
def searchExImpF67 : Formula := .imp searchExImpF6 searchExImpF65
def searchExImpF68 : Formula := .imp searchExImpF65 searchExImpF67
def searchExImpF69 : Formula := .imp searchExImpF10 searchExImpF68
def searchExImpF70 : Formula := .imp searchExImpF68 searchExImpF69
def searchExImpF71 : Formula := .imp searchExImpF10 searchExImpF67
def searchExImpF72 : Formula := .imp searchExImpF66 searchExImpF71
def searchExImpF73 : Formula := .imp searchExImpF69 searchExImpF72
def searchExImpF74 : Formula := .imp searchExImpF3 searchExImpF67
def searchExImpF75 : Formula := .imp searchExImpF67 searchExImpF74
def searchExImpF76 : Formula := .imp searchExImpF10 searchExImpF75
def searchExImpF77 : Formula := .imp searchExImpF75 searchExImpF76
def searchExImpF78 : Formula := .imp searchExImpF10 searchExImpF74
def searchExImpF79 : Formula := .imp searchExImpF71 searchExImpF78
def searchExImpF80 : Formula := .imp searchExImpF76 searchExImpF79
def searchExImpF81 : Formula := .imp searchExImpF10 searchExImpF9
def searchExImpF82 : Formula := .imp searchExImpF0 searchExImpF81
def searchExImpF83 : Formula := .imp searchExImpF81 searchExImpF82
def searchExImpF84 : Formula := .imp searchExImpF6 searchExImpF82
def searchExImpF85 : Formula := .imp searchExImpF82 searchExImpF84
def searchExImpF86 : Formula := .imp searchExImpF3 searchExImpF84
def searchExImpF87 : Formula := .imp searchExImpF84 searchExImpF86
def searchExImpF88 : Formula := .imp searchExImpF10 searchExImpF86
def searchExImpF89 : Formula := .imp searchExImpF86 searchExImpF88
def searchExImpF90 : Formula := .imp searchExImpF0 searchExImpF9
def searchExImpF91 : Formula := .imp searchExImpF65 searchExImpF90
def searchExImpF92 : Formula := .imp searchExImpF82 searchExImpF91
def searchExImpF93 : Formula := .imp searchExImpF6 searchExImpF92
def searchExImpF94 : Formula := .imp searchExImpF92 searchExImpF93
def searchExImpF95 : Formula := .imp searchExImpF6 searchExImpF91
def searchExImpF96 : Formula := .imp searchExImpF84 searchExImpF95
def searchExImpF97 : Formula := .imp searchExImpF93 searchExImpF96
def searchExImpF98 : Formula := .imp searchExImpF6 searchExImpF90
def searchExImpF99 : Formula := .imp searchExImpF67 searchExImpF98
def searchExImpF100 : Formula := .imp searchExImpF95 searchExImpF99
def searchExImpF101 : Formula := .imp searchExImpF84 searchExImpF100
def searchExImpF102 : Formula := .imp searchExImpF100 searchExImpF101
def searchExImpF103 : Formula := .imp searchExImpF84 searchExImpF99
def searchExImpF104 : Formula := .imp searchExImpF96 searchExImpF103
def searchExImpF105 : Formula := .imp searchExImpF101 searchExImpF104
def searchExImpF106 : Formula := .imp searchExImpF3 searchExImpF103
def searchExImpF107 : Formula := .imp searchExImpF103 searchExImpF106
def searchExImpF108 : Formula := .imp searchExImpF3 searchExImpF99
def searchExImpF109 : Formula := .imp searchExImpF86 searchExImpF108
def searchExImpF110 : Formula := .imp searchExImpF106 searchExImpF109
def searchExImpF111 : Formula := .imp searchExImpF3 searchExImpF98
def searchExImpF112 : Formula := .imp searchExImpF74 searchExImpF111
def searchExImpF113 : Formula := .imp searchExImpF108 searchExImpF112
def searchExImpF114 : Formula := .imp searchExImpF86 searchExImpF113
def searchExImpF115 : Formula := .imp searchExImpF113 searchExImpF114
def searchExImpF116 : Formula := .imp searchExImpF86 searchExImpF112
def searchExImpF117 : Formula := .imp searchExImpF109 searchExImpF116
def searchExImpF118 : Formula := .imp searchExImpF114 searchExImpF117
def searchExImpF119 : Formula := .imp searchExImpF10 searchExImpF116
def searchExImpF120 : Formula := .imp searchExImpF116 searchExImpF119
def searchExImpF121 : Formula := .imp searchExImpF10 searchExImpF112
def searchExImpF122 : Formula := .imp searchExImpF88 searchExImpF121
def searchExImpF123 : Formula := .imp searchExImpF119 searchExImpF122
def searchExImpF124 : Formula := .imp searchExImpF10 searchExImpF111
def searchExImpF125 : Formula := .imp searchExImpF78 searchExImpF124
def searchExImpF126 : Formula := .imp searchExImpF121 searchExImpF125
def searchExImpF127 : Formula := .imp searchExImpF0 searchExImpF0
def searchExImpF128 : Formula := .imp searchExImpF0 searchExImpF127
def searchExImpF129 : Formula := .imp searchExImpF127 searchExImpF0
def searchExImpF130 : Formula := .imp searchExImpF0 searchExImpF129
def searchExImpF131 : Formula := .imp searchExImpF128 searchExImpF127
def searchExImpF132 : Formula := .imp searchExImpF130 searchExImpF131
def searchExImpF133 : Formula := .imp searchExImpF6 searchExImpF127
def searchExImpF134 : Formula := .imp searchExImpF127 searchExImpF133
def searchExImpF135 : Formula := .imp searchExImpF3 searchExImpF133
def searchExImpF136 : Formula := .imp searchExImpF133 searchExImpF135
def searchExImpF137 : Formula := .imp searchExImpF10 searchExImpF135
def searchExImpF138 : Formula := .imp searchExImpF135 searchExImpF137
def searchExImpF139 : Formula := .imp searchExImpF127 searchExImpF9
def searchExImpF140 : Formula := .imp searchExImpF90 searchExImpF139
def searchExImpF141 : Formula := .imp searchExImpF6 searchExImpF140
def searchExImpF142 : Formula := .imp searchExImpF140 searchExImpF141
def searchExImpF143 : Formula := .imp searchExImpF6 searchExImpF139
def searchExImpF144 : Formula := .imp searchExImpF98 searchExImpF143
def searchExImpF145 : Formula := .imp searchExImpF141 searchExImpF144
def searchExImpF146 : Formula := .imp searchExImpF6 searchExImpF9
def searchExImpF147 : Formula := .imp searchExImpF133 searchExImpF146
def searchExImpF148 : Formula := .imp searchExImpF143 searchExImpF147
def searchExImpF149 : Formula := .imp searchExImpF98 searchExImpF148
def searchExImpF150 : Formula := .imp searchExImpF148 searchExImpF149
def searchExImpF151 : Formula := .imp searchExImpF98 searchExImpF147
def searchExImpF152 : Formula := .imp searchExImpF144 searchExImpF151
def searchExImpF153 : Formula := .imp searchExImpF149 searchExImpF152
def searchExImpF154 : Formula := .imp searchExImpF3 searchExImpF151
def searchExImpF155 : Formula := .imp searchExImpF151 searchExImpF154
def searchExImpF156 : Formula := .imp searchExImpF3 searchExImpF147
def searchExImpF157 : Formula := .imp searchExImpF111 searchExImpF156
def searchExImpF158 : Formula := .imp searchExImpF154 searchExImpF157
def searchExImpF159 : Formula := .imp searchExImpF3 searchExImpF146
def searchExImpF160 : Formula := .imp searchExImpF135 searchExImpF159
def searchExImpF161 : Formula := .imp searchExImpF156 searchExImpF160
def searchExImpF162 : Formula := .imp searchExImpF111 searchExImpF161
def searchExImpF163 : Formula := .imp searchExImpF161 searchExImpF162
def searchExImpF164 : Formula := .imp searchExImpF111 searchExImpF160
def searchExImpF165 : Formula := .imp searchExImpF157 searchExImpF164
def searchExImpF166 : Formula := .imp searchExImpF162 searchExImpF165
def searchExImpF167 : Formula := .imp searchExImpF10 searchExImpF164
def searchExImpF168 : Formula := .imp searchExImpF164 searchExImpF167
def searchExImpF169 : Formula := .imp searchExImpF10 searchExImpF160
def searchExImpF170 : Formula := .imp searchExImpF124 searchExImpF169
def searchExImpF171 : Formula := .imp searchExImpF167 searchExImpF170
def searchExImpF172 : Formula := .imp searchExImpF10 searchExImpF159
def searchExImpF173 : Formula := .imp searchExImpF137 searchExImpF172
def searchExImpF174 : Formula := .imp searchExImpF169 searchExImpF173
def searchExImpF175 : Formula := .atom 0 []
def searchExImpF176 : Formula := .imp searchExImpF175 searchExImpF175
def searchExImpF177 : Formula := .neg searchExImpF176
def searchExImpF178 : Formula := .neg searchExImpF177
def searchExImpF179 : Formula := .imp searchExImpF178 searchExImpF5
def searchExImpF180 : Formula := .imp searchExImpF5 searchExImpF179
def searchExImpF181 : Formula := .imp searchExImpF4 searchExImpF177
def searchExImpF182 : Formula := .imp searchExImpF179 searchExImpF181
def searchExImpF183 : Formula := .imp searchExImpF5 searchExImpF182
def searchExImpF184 : Formula := .imp searchExImpF182 searchExImpF183
def searchExImpF185 : Formula := .imp searchExImpF5 searchExImpF181
def searchExImpF186 : Formula := .imp searchExImpF180 searchExImpF185
def searchExImpF187 : Formula := .imp searchExImpF183 searchExImpF186
def searchExImpF188 : Formula := .imp searchExImpF0 searchExImpF185
def searchExImpF189 : Formula := .imp searchExImpF185 searchExImpF188
def searchExImpF190 : Formula := .imp searchExImpF6 searchExImpF188
def searchExImpF191 : Formula := .imp searchExImpF188 searchExImpF190
def searchExImpF192 : Formula := .imp searchExImpF3 searchExImpF190
def searchExImpF193 : Formula := .imp searchExImpF190 searchExImpF192
def searchExImpF194 : Formula := .imp searchExImpF10 searchExImpF192
def searchExImpF195 : Formula := .imp searchExImpF192 searchExImpF194
def searchExImpF196 : Formula := .imp searchExImpF0 searchExImpF181
def searchExImpF197 : Formula := .imp searchExImpF18 searchExImpF196
def searchExImpF198 : Formula := .imp searchExImpF188 searchExImpF197
def searchExImpF199 : Formula := .imp searchExImpF6 searchExImpF198
def searchExImpF200 : Formula := .imp searchExImpF198 searchExImpF199
def searchExImpF201 : Formula := .imp searchExImpF6 searchExImpF197
def searchExImpF202 : Formula := .imp searchExImpF190 searchExImpF201
def searchExImpF203 : Formula := .imp searchExImpF199 searchExImpF202
def searchExImpF204 : Formula := .imp searchExImpF6 searchExImpF196
def searchExImpF205 : Formula := .imp searchExImpF36 searchExImpF204
def searchExImpF206 : Formula := .imp searchExImpF201 searchExImpF205
def searchExImpF207 : Formula := .imp searchExImpF190 searchExImpF206
def searchExImpF208 : Formula := .imp searchExImpF206 searchExImpF207
def searchExImpF209 : Formula := .imp searchExImpF190 searchExImpF205
def searchExImpF210 : Formula := .imp searchExImpF202 searchExImpF209
def searchExImpF211 : Formula := .imp searchExImpF207 searchExImpF210
def searchExImpF212 : Formula := .imp searchExImpF3 searchExImpF209
def searchExImpF213 : Formula := .imp searchExImpF209 searchExImpF212
def searchExImpF214 : Formula := .imp searchExImpF3 searchExImpF205
def searchExImpF215 : Formula := .imp searchExImpF192 searchExImpF214
def searchExImpF216 : Formula := .imp searchExImpF212 searchExImpF215
def searchExImpF217 : Formula := .imp searchExImpF3 searchExImpF204
def searchExImpF218 : Formula := .imp searchExImpF49 searchExImpF217
def searchExImpF219 : Formula := .imp searchExImpF214 searchExImpF218
def searchExImpF220 : Formula := .imp searchExImpF192 searchExImpF219
def searchExImpF221 : Formula := .imp searchExImpF219 searchExImpF220
def searchExImpF222 : Formula := .imp searchExImpF192 searchExImpF218
def searchExImpF223 : Formula := .imp searchExImpF215 searchExImpF222
def searchExImpF224 : Formula := .imp searchExImpF220 searchExImpF223
def searchExImpF225 : Formula := .imp searchExImpF10 searchExImpF222
def searchExImpF226 : Formula := .imp searchExImpF222 searchExImpF225
def searchExImpF227 : Formula := .imp searchExImpF10 searchExImpF218
def searchExImpF228 : Formula := .imp searchExImpF194 searchExImpF227
def searchExImpF229 : Formula := .imp searchExImpF225 searchExImpF228
def searchExImpF230 : Formula := .imp searchExImpF10 searchExImpF217
def searchExImpF231 : Formula := .imp searchExImpF62 searchExImpF230
def searchExImpF232 : Formula := .imp searchExImpF227 searchExImpF231
def searchExImpF233 : Formula := .imp searchExImpF0 searchExImpF177
def searchExImpF234 : Formula := .imp searchExImpF9 searchExImpF233
def searchExImpF235 : Formula := .imp searchExImpF196 searchExImpF234
def searchExImpF236 : Formula := .imp searchExImpF6 searchExImpF235
def searchExImpF237 : Formula := .imp searchExImpF235 searchExImpF236
def searchExImpF238 : Formula := .imp searchExImpF6 searchExImpF234
def searchExImpF239 : Formula := .imp searchExImpF204 searchExImpF238
def searchExImpF240 : Formula := .imp searchExImpF236 searchExImpF239
def searchExImpF241 : Formula := .imp searchExImpF6 searchExImpF233
def searchExImpF242 : Formula := .imp searchExImpF146 searchExImpF241
def searchExImpF243 : Formula := .imp searchExImpF238 searchExImpF242
def searchExImpF244 : Formula := .imp searchExImpF204 searchExImpF243
def searchExImpF245 : Formula := .imp searchExImpF243 searchExImpF244
def searchExImpF246 : Formula := .imp searchExImpF204 searchExImpF242
def searchExImpF247 : Formula := .imp searchExImpF239 searchExImpF246
def searchExImpF248 : Formula := .imp searchExImpF244 searchExImpF247
def searchExImpF249 : Formula := .imp searchExImpF3 searchExImpF246
def searchExImpF250 : Formula := .imp searchExImpF246 searchExImpF249
def searchExImpF251 : Formula := .imp searchExImpF3 searchExImpF242
def searchExImpF252 : Formula := .imp searchExImpF217 searchExImpF251
def searchExImpF253 : Formula := .imp searchExImpF249 searchExImpF252
def searchExImpF254 : Formula := .imp searchExImpF3 searchExImpF241
def searchExImpF255 : Formula := .imp searchExImpF159 searchExImpF254
def searchExImpF256 : Formula := .imp searchExImpF251 searchExImpF255
def searchExImpF257 : Formula := .imp searchExImpF217 searchExImpF256
def searchExImpF258 : Formula := .imp searchExImpF256 searchExImpF257
def searchExImpF259 : Formula := .imp searchExImpF217 searchExImpF255
def searchExImpF260 : Formula := .imp searchExImpF252 searchExImpF259
def searchExImpF261 : Formula := .imp searchExImpF257 searchExImpF260
def searchExImpF262 : Formula := .imp searchExImpF10 searchExImpF259
def searchExImpF263 : Formula := .imp searchExImpF259 searchExImpF262
def searchExImpF264 : Formula := .imp searchExImpF10 searchExImpF255
def searchExImpF265 : Formula := .imp searchExImpF230 searchExImpF264
def searchExImpF266 : Formula := .imp searchExImpF262 searchExImpF265
def searchExImpF267 : Formula := .imp searchExImpF10 searchExImpF254
def searchExImpF268 : Formula := .imp searchExImpF172 searchExImpF267
def searchExImpF269 : Formula := .imp searchExImpF264 searchExImpF268
def searchExImpF270 : Formula := .neg searchExImpF1
def searchExImpF271 : Formula := .imp searchExImpF270 searchExImpF233
def searchExImpF272 : Formula := .imp searchExImpF233 searchExImpF271
def searchExImpF273 : Formula := .imp searchExImpF0 searchExImpF270
def searchExImpF274 : Formula := .imp searchExImpF270 searchExImpF273
def searchExImpF275 : Formula := .neg searchExImpF273
def searchExImpF276 : Formula := .neg searchExImpF275
def searchExImpF277 : Formula := .imp searchExImpF276 searchExImpF270
def searchExImpF278 : Formula := .imp searchExImpF270 searchExImpF277
def searchExImpF279 : Formula := .imp searchExImpF1 searchExImpF275
def searchExImpF280 : Formula := .imp searchExImpF277 searchExImpF279
def searchExImpF281 : Formula := .imp searchExImpF270 searchExImpF280
def searchExImpF282 : Formula := .imp searchExImpF280 searchExImpF281
def searchExImpF283 : Formula := .imp searchExImpF270 searchExImpF279
def searchExImpF284 : Formula := .imp searchExImpF278 searchExImpF283
def searchExImpF285 : Formula := .imp searchExImpF281 searchExImpF284
def searchExImpF286 : Formula := .imp searchExImpF273 searchExImpF0
def searchExImpF287 : Formula := .imp searchExImpF279 searchExImpF286
def searchExImpF288 : Formula := .imp searchExImpF270 searchExImpF287
def searchExImpF289 : Formula := .imp searchExImpF287 searchExImpF288
def searchExImpF290 : Formula := .imp searchExImpF270 searchExImpF286
def searchExImpF291 : Formula := .imp searchExImpF283 searchExImpF290
def searchExImpF292 : Formula := .imp searchExImpF288 searchExImpF291
def searchExImpF293 : Formula := .imp searchExImpF270 searchExImpF0
def searchExImpF294 : Formula := .imp searchExImpF274 searchExImpF293
def searchExImpF295 : Formula := .imp searchExImpF290 searchExImpF294
def searchExImpF296 : Formula := .imp searchExImpF233 searchExImpF293
def searchExImpF297 : Formula := .imp searchExImpF293 searchExImpF296
def searchExImpF298 : Formula := .imp searchExImpF270 searchExImpF177
def searchExImpF299 : Formula := .imp searchExImpF293 searchExImpF298
def searchExImpF300 : Formula := .imp searchExImpF271 searchExImpF299
def searchExImpF301 : Formula := .imp searchExImpF233 searchExImpF300
def searchExImpF302 : Formula := .imp searchExImpF300 searchExImpF301
def searchExImpF303 : Formula := .imp searchExImpF233 searchExImpF299
def searchExImpF304 : Formula := .imp searchExImpF272 searchExImpF303
def searchExImpF305 : Formula := .imp searchExImpF301 searchExImpF304
def searchExImpF306 : Formula := .imp searchExImpF233 searchExImpF298
def searchExImpF307 : Formula := .imp searchExImpF296 searchExImpF306
def searchExImpF308 : Formula := .imp searchExImpF303 searchExImpF307
def searchExImpF309 : Formula := .imp searchExImpF1 searchExImpF175
def searchExImpF310 : Formula := .imp searchExImpF175 searchExImpF309
def searchExImpF311 : Formula := .imp searchExImpF309 searchExImpF175
def searchExImpF312 : Formula := .imp searchExImpF175 searchExImpF311
def searchExImpF313 : Formula := .imp searchExImpF310 searchExImpF176
def searchExImpF314 : Formula := .imp searchExImpF312 searchExImpF313
def searchExImpF315 : Formula := .imp searchExImpF298 searchExImpF176
def searchExImpF316 : Formula := .imp searchExImpF176 searchExImpF315
def searchExImpF317 : Formula := .imp searchExImpF176 searchExImpF1
def searchExImpF318 : Formula := .imp searchExImpF298 searchExImpF317
def searchExImpF319 : Formula := .imp searchExImpF298 searchExImpF1
def searchExImpF320 : Formula := .imp searchExImpF315 searchExImpF319
def searchExImpF321 : Formula := .imp searchExImpF318 searchExImpF320
def searchExImpF322 : Formula := .imp searchExImpF233 searchExImpF319
def searchExImpF323 : Formula := .imp searchExImpF319 searchExImpF322
def searchExImpF324 : Formula := .imp searchExImpF233 searchExImpF1
def searchExImpF325 : Formula := .imp searchExImpF306 searchExImpF324
def searchExImpF326 : Formula := .imp searchExImpF322 searchExImpF325
def searchExImpF327 : Formula := .imp searchExImpF6 searchExImpF324
def searchExImpF328 : Formula := .imp searchExImpF324 searchExImpF327
def searchExImpF329 : Formula := .imp searchExImpF3 searchExImpF327
def searchExImpF330 : Formula := .imp searchExImpF327 searchExImpF329
def searchExImpF331 : Formula := .imp searchExImpF10 searchExImpF329
def searchExImpF332 : Formula := .imp searchExImpF329 searchExImpF331
def searchExImpF333 : Formula := .imp searchExImpF6 searchExImpF1
def searchExImpF334 : Formula := .imp searchExImpF241 searchExImpF333
def searchExImpF335 : Formula := .imp searchExImpF327 searchExImpF334
def searchExImpF336 : Formula := .imp searchExImpF3 searchExImpF335
def searchExImpF337 : Formula := .imp searchExImpF335 searchExImpF336
def searchExImpF338 : Formula := .imp searchExImpF3 searchExImpF334
def searchExImpF339 : Formula := .imp searchExImpF329 searchExImpF338
def searchExImpF340 : Formula := .imp searchExImpF336 searchExImpF339
def searchExImpF341 : Formula := .imp searchExImpF3 searchExImpF333
def searchExImpF342 : Formula := .imp searchExImpF254 searchExImpF341
def searchExImpF343 : Formula := .imp searchExImpF338 searchExImpF342
def searchExImpF344 : Formula := .imp searchExImpF329 searchExImpF343
def searchExImpF345 : Formula := .imp searchExImpF343 searchExImpF344
def searchExImpF346 : Formula := .imp searchExImpF329 searchExImpF342
def searchExImpF347 : Formula := .imp searchExImpF339 searchExImpF346
def searchExImpF348 : Formula := .imp searchExImpF344 searchExImpF347
def searchExImpF349 : Formula := .imp searchExImpF10 searchExImpF346
def searchExImpF350 : Formula := .imp searchExImpF346 searchExImpF349
def searchExImpF351 : Formula := .imp searchExImpF10 searchExImpF342
def searchExImpF352 : Formula := .imp searchExImpF331 searchExImpF351
def searchExImpF353 : Formula := .imp searchExImpF349 searchExImpF352
def searchExImpF354 : Formula := .imp searchExImpF10 searchExImpF341
def searchExImpF355 : Formula := .imp searchExImpF267 searchExImpF354
def searchExImpF356 : Formula := .imp searchExImpF351 searchExImpF355
def searchExImpF357 : Formula := .all searchExImpF354
def searchExImpF358 : Formula := .all searchExImpF341
def searchExImpF359 : Formula := .imp searchExImpF10 searchExImpF358
def searchExImpF360 : Formula := .imp searchExImpF357 searchExImpF359
def searchExImpF361 : Formula := .all searchExImpF333
def searchExImpF362 : Formula := .imp searchExImpF3 searchExImpF361
def searchExImpF363 : Formula := .imp searchExImpF358 searchExImpF362
def searchExImpF364 : Formula := .imp searchExImpF6 searchExImpF2
def searchExImpF365 : Formula := .imp searchExImpF361 searchExImpF364
def searchExImpF366 : Formula := .imp searchExImpF3 searchExImpF365
def searchExImpF367 : Formula := .imp searchExImpF365 searchExImpF366
def searchExImpF368 : Formula := .imp searchExImpF3 searchExImpF364
def searchExImpF369 : Formula := .imp searchExImpF362 searchExImpF368
def searchExImpF370 : Formula := .imp searchExImpF366 searchExImpF369
def searchExImpF371 : Formula := .imp searchExImpF358 searchExImpF369
def searchExImpF372 : Formula := .imp searchExImpF369 searchExImpF371
def searchExImpF373 : Formula := .imp searchExImpF358 searchExImpF368
def searchExImpF374 : Formula := .imp searchExImpF363 searchExImpF373
def searchExImpF375 : Formula := .imp searchExImpF371 searchExImpF374
def searchExImpF376 : Formula := .imp searchExImpF10 searchExImpF373
def searchExImpF377 : Formula := .imp searchExImpF373 searchExImpF376
def searchExImpF378 : Formula := .imp searchExImpF10 searchExImpF368
def searchExImpF379 : Formula := .imp searchExImpF359 searchExImpF378
def searchExImpF380 : Formula := .imp searchExImpF376 searchExImpF379
def searchExImpF381 : Formula := .imp searchExImpF357 searchExImpF379
def searchExImpF382 : Formula := .imp searchExImpF379 searchExImpF381
def searchExImpF383 : Formula := .imp searchExImpF357 searchExImpF378
def searchExImpF384 : Formula := .imp searchExImpF360 searchExImpF383
def searchExImpF385 : Formula := .imp searchExImpF381 searchExImpF384
def searchExImpF386 : Formula := .imp searchExImpF178 searchExImpF3
def searchExImpF387 : Formula := .imp searchExImpF3 searchExImpF386
def searchExImpF388 : Formula := .imp searchExImpF2 searchExImpF177
def searchExImpF389 : Formula := .imp searchExImpF386 searchExImpF388
def searchExImpF390 : Formula := .imp searchExImpF3 searchExImpF389
def searchExImpF391 : Formula := .imp searchExImpF389 searchExImpF390
def searchExImpF392 : Formula := .imp searchExImpF3 searchExImpF388
def searchExImpF393 : Formula := .imp searchExImpF387 searchExImpF392
def searchExImpF394 : Formula := .imp searchExImpF390 searchExImpF393
def searchExImpF395 : Formula := .imp searchExImpF6 searchExImpF392
def searchExImpF396 : Formula := .imp searchExImpF392 searchExImpF395
def searchExImpF397 : Formula := .imp searchExImpF3 searchExImpF395
def searchExImpF398 : Formula := .imp searchExImpF395 searchExImpF397
def searchExImpF399 : Formula := .imp searchExImpF10 searchExImpF397
def searchExImpF400 : Formula := .imp searchExImpF397 searchExImpF399
def searchExImpF401 : Formula := .imp searchExImpF6 searchExImpF388
def searchExImpF402 : Formula := .imp searchExImpF7 searchExImpF401
def searchExImpF403 : Formula := .imp searchExImpF395 searchExImpF402
def searchExImpF404 : Formula := .imp searchExImpF3 searchExImpF403
def searchExImpF405 : Formula := .imp searchExImpF403 searchExImpF404
def searchExImpF406 : Formula := .imp searchExImpF3 searchExImpF402
def searchExImpF407 : Formula := .imp searchExImpF397 searchExImpF406
def searchExImpF408 : Formula := .imp searchExImpF404 searchExImpF407
def searchExImpF409 : Formula := .imp searchExImpF3 searchExImpF401
def searchExImpF410 : Formula := .imp searchExImpF8 searchExImpF409
def searchExImpF411 : Formula := .imp searchExImpF406 searchExImpF410
def searchExImpF412 : Formula := .imp searchExImpF397 searchExImpF411
def searchExImpF413 : Formula := .imp searchExImpF411 searchExImpF412
def searchExImpF414 : Formula := .imp searchExImpF397 searchExImpF410
def searchExImpF415 : Formula := .imp searchExImpF407 searchExImpF414
def searchExImpF416 : Formula := .imp searchExImpF412 searchExImpF415
def searchExImpF417 : Formula := .imp searchExImpF10 searchExImpF414
def searchExImpF418 : Formula := .imp searchExImpF414 searchExImpF417
def searchExImpF419 : Formula := .imp searchExImpF10 searchExImpF410
def searchExImpF420 : Formula := .imp searchExImpF399 searchExImpF419
def searchExImpF421 : Formula := .imp searchExImpF417 searchExImpF420
def searchExImpF422 : Formula := .imp searchExImpF10 searchExImpF409
def searchExImpF423 : Formula := .imp searchExImpF11 searchExImpF422
def searchExImpF424 : Formula := .imp searchExImpF419 searchExImpF423
def searchExImpF425 : Formula := .imp searchExImpF6 searchExImpF177
def searchExImpF426 : Formula := .imp searchExImpF364 searchExImpF425
def searchExImpF427 : Formula := .imp searchExImpF401 searchExImpF426
def searchExImpF428 : Formula := .imp searchExImpF3 searchExImpF427
def searchExImpF429 : Formula := .imp searchExImpF427 searchExImpF428
def searchExImpF430 : Formula := .imp searchExImpF3 searchExImpF426
def searchExImpF431 : Formula := .imp searchExImpF409 searchExImpF430
def searchExImpF432 : Formula := .imp searchExImpF428 searchExImpF431
def searchExImpF433 : Formula := .imp searchExImpF3 searchExImpF425
def searchExImpF434 : Formula := .imp searchExImpF368 searchExImpF433
def searchExImpF435 : Formula := .imp searchExImpF430 searchExImpF434
def searchExImpF436 : Formula := .imp searchExImpF409 searchExImpF435
def searchExImpF437 : Formula := .imp searchExImpF435 searchExImpF436
def searchExImpF438 : Formula := .imp searchExImpF409 searchExImpF434
def searchExImpF439 : Formula := .imp searchExImpF431 searchExImpF438
def searchExImpF440 : Formula := .imp searchExImpF436 searchExImpF439
def searchExImpF441 : Formula := .imp searchExImpF10 searchExImpF438
def searchExImpF442 : Formula := .imp searchExImpF438 searchExImpF441
def searchExImpF443 : Formula := .imp searchExImpF10 searchExImpF434
def searchExImpF444 : Formula := .imp searchExImpF422 searchExImpF443
def searchExImpF445 : Formula := .imp searchExImpF441 searchExImpF444
def searchExImpF446 : Formula := .imp searchExImpF10 searchExImpF433
def searchExImpF447 : Formula := .imp searchExImpF378 searchExImpF446
def searchExImpF448 : Formula := .imp searchExImpF443 searchExImpF447
def searchExImpF449 : Formula := .neg searchExImpF6
def searchExImpF450 : Formula := .neg searchExImpF449
def searchExImpF451 : Formula := .imp searchExImpF450 searchExImpF425
def searchExImpF452 : Formula := .imp searchExImpF425 searchExImpF451
def searchExImpF453 : Formula := .imp searchExImpF6 searchExImpF450
def searchExImpF454 : Formula := .imp searchExImpF450 searchExImpF453
def searchExImpF455 : Formula := .neg searchExImpF453
def searchExImpF456 : Formula := .neg searchExImpF455
def searchExImpF457 : Formula := .imp searchExImpF456 searchExImpF450
def searchExImpF458 : Formula := .imp searchExImpF450 searchExImpF457
def searchExImpF459 : Formula := .imp searchExImpF449 searchExImpF455
def searchExImpF460 : Formula := .imp searchExImpF457 searchExImpF459
def searchExImpF461 : Formula := .imp searchExImpF450 searchExImpF460
def searchExImpF462 : Formula := .imp searchExImpF460 searchExImpF461
def searchExImpF463 : Formula := .imp searchExImpF450 searchExImpF459
def searchExImpF464 : Formula := .imp searchExImpF458 searchExImpF463
def searchExImpF465 : Formula := .imp searchExImpF461 searchExImpF464
def searchExImpF466 : Formula := .imp searchExImpF453 searchExImpF6
def searchExImpF467 : Formula := .imp searchExImpF459 searchExImpF466
def searchExImpF468 : Formula := .imp searchExImpF450 searchExImpF467
def searchExImpF469 : Formula := .imp searchExImpF467 searchExImpF468
def searchExImpF470 : Formula := .imp searchExImpF450 searchExImpF466
def searchExImpF471 : Formula := .imp searchExImpF463 searchExImpF470
def searchExImpF472 : Formula := .imp searchExImpF468 searchExImpF471
def searchExImpF473 : Formula := .imp searchExImpF450 searchExImpF6
def searchExImpF474 : Formula := .imp searchExImpF454 searchExImpF473
def searchExImpF475 : Formula := .imp searchExImpF470 searchExImpF474
def searchExImpF476 : Formula := .imp searchExImpF425 searchExImpF473
def searchExImpF477 : Formula := .imp searchExImpF473 searchExImpF476
def searchExImpF478 : Formula := .imp searchExImpF450 searchExImpF177
def searchExImpF479 : Formula := .imp searchExImpF473 searchExImpF478
def searchExImpF480 : Formula := .imp searchExImpF451 searchExImpF479
def searchExImpF481 : Formula := .imp searchExImpF425 searchExImpF480
def searchExImpF482 : Formula := .imp searchExImpF480 searchExImpF481
def searchExImpF483 : Formula := .imp searchExImpF425 searchExImpF479
def searchExImpF484 : Formula := .imp searchExImpF452 searchExImpF483
def searchExImpF485 : Formula := .imp searchExImpF481 searchExImpF484
def searchExImpF486 : Formula := .imp searchExImpF425 searchExImpF478
def searchExImpF487 : Formula := .imp searchExImpF476 searchExImpF486
def searchExImpF488 : Formula := .imp searchExImpF483 searchExImpF487
def searchExImpF489 : Formula := .imp searchExImpF478 searchExImpF176
def searchExImpF490 : Formula := .imp searchExImpF176 searchExImpF489
def searchExImpF491 : Formula := .imp searchExImpF176 searchExImpF449
def searchExImpF492 : Formula := .imp searchExImpF478 searchExImpF491
def searchExImpF493 : Formula := .imp searchExImpF478 searchExImpF449
def searchExImpF494 : Formula := .imp searchExImpF489 searchExImpF493
def searchExImpF495 : Formula := .imp searchExImpF492 searchExImpF494
def searchExImpF496 : Formula := .imp searchExImpF425 searchExImpF493
def searchExImpF497 : Formula := .imp searchExImpF493 searchExImpF496
def searchExImpF498 : Formula := .imp searchExImpF425 searchExImpF449
def searchExImpF499 : Formula := .imp searchExImpF486 searchExImpF498
def searchExImpF500 : Formula := .imp searchExImpF496 searchExImpF499
def searchExImpF501 : Formula := .imp searchExImpF3 searchExImpF498
def searchExImpF502 : Formula := .imp searchExImpF498 searchExImpF501
def searchExImpF503 : Formula := .imp searchExImpF10 searchExImpF501
def searchExImpF504 : Formula := .imp searchExImpF501 searchExImpF503
def searchExImpF505 : Formula := .imp searchExImpF3 searchExImpF449
def searchExImpF506 : Formula := .imp searchExImpF433 searchExImpF505
def searchExImpF507 : Formula := .imp searchExImpF501 searchExImpF506
def searchExImpF508 : Formula := .imp searchExImpF10 searchExImpF507
def searchExImpF509 : Formula := .imp searchExImpF507 searchExImpF508
def searchExImpF510 : Formula := .imp searchExImpF10 searchExImpF506
def searchExImpF511 : Formula := .imp searchExImpF503 searchExImpF510
def searchExImpF512 : Formula := .imp searchExImpF508 searchExImpF511
def searchExImpF513 : Formula := .imp searchExImpF10 searchExImpF505
def searchExImpF514 : Formula := .imp searchExImpF446 searchExImpF513
def searchExImpF515 : Formula := .imp searchExImpF510 searchExImpF514

set_option maxRecDepth 100000 in
def searchExImpC0 : List (Formula × Just) := [
  (searchExImpF8, .prop 0 searchExImpF3 searchExImpF6 searchExImpF3),
  (searchExImpF12, .prop 0 searchExImpF8 searchExImpF10 searchExImpF8),
  (searchExImpF11, .mp 0 1),
  (searchExImpF14, .prop 0 searchExImpF6 searchExImpF0 searchExImpF6),
  (searchExImpF15, .allE searchExImpF5 0),
  (searchExImpF17, .prop 0 searchExImpF15 searchExImpF0 searchExImpF15),
  (searchExImpF16, .mp 4 5),
  (searchExImpF20, .prop 1 searchExImpF0 searchExImpF6 searchExImpF5),
  (searchExImpF22, .prop 0 searchExImpF14 searchExImpF3 searchExImpF14),
  (searchExImpF21, .mp 3 8),
  (searchExImpF24, .prop 0 searchExImpF21 searchExImpF10 searchExImpF21),
  (searchExImpF23, .mp 9 10),
  (searchExImpF26, .prop 0 searchExImpF16 searchExImpF6 searchExImpF16),
  (searchExImpF25, .mp 6 12),
  (searchExImpF28, .prop 0 searchExImpF25 searchExImpF3 searchExImpF25),
  (searchExImpF27, .mp 13 14),
  (searchExImpF30, .prop 0 searchExImpF27 searchExImpF10 searchExImpF27),
  (searchExImpF29, .mp 15 16),
  (searchExImpF32, .prop 0 searchExImpF20 searchExImpF6 searchExImpF20),
  (searchExImpF31, .mp 7 18),
  (searchExImpF35, .prop 1 searchExImpF6 searchExImpF16 searchExImpF19),
  (searchExImpF34, .mp 19 20),
  (searchExImpF38, .prop 1 searchExImpF6 searchExImpF13 searchExImpF18),
  (searchExImpF40, .prop 0 searchExImpF38 searchExImpF25 searchExImpF38),
  (searchExImpF39, .mp 22 23),
  (searchExImpF43, .prop 1 searchExImpF25 searchExImpF33 searchExImpF37),
  (searchExImpF42, .mp 24 25),
  (searchExImpF41, .mp 21 26),
  (searchExImpF45, .prop 0 searchExImpF41 searchExImpF3 searchExImpF41),
  (searchExImpF44, .mp 27 28),
  (searchExImpF48, .prop 1 searchExImpF3 searchExImpF25 searchExImpF37),
  (searchExImpF47, .mp 29 30),
  (searchExImpF51, .prop 1 searchExImpF3 searchExImpF14 searchExImpF36),
  (searchExImpF53, .prop 0 searchExImpF51 searchExImpF27 searchExImpF51),
  (searchExImpF52, .mp 32 33),
  (searchExImpF56, .prop 1 searchExImpF27 searchExImpF46 searchExImpF50),
  (searchExImpF55, .mp 34 35),
  (searchExImpF54, .mp 31 36),
  (searchExImpF58, .prop 0 searchExImpF54 searchExImpF10 searchExImpF54),
  (searchExImpF57, .mp 37 38),
  (searchExImpF61, .prop 1 searchExImpF10 searchExImpF27 searchExImpF50),
  (searchExImpF60, .mp 39 40),
  (searchExImpF59, .mp 17 41),
  (searchExImpF64, .prop 1 searchExImpF10 searchExImpF21 searchExImpF49),
  (searchExImpF63, .mp 42 43),
  (searchExImpF62, .mp 11 44),
  (searchExImpF66, .prop 0 searchExImpF10 searchExImpF0 searchExImpF10),
  (searchExImpF68, .prop 0 searchExImpF65 searchExImpF6 searchExImpF65),
  (searchExImpF70, .prop 0 searchExImpF68 searchExImpF10 searchExImpF68),
  (searchExImpF69, .mp 47 48),
  (searchExImpF73, .prop 1 searchExImpF10 searchExImpF65 searchExImpF67),
  (searchExImpF72, .mp 49 50),
  (searchExImpF71, .mp 46 51),
  (searchExImpF75, .prop 0 searchExImpF67 searchExImpF3 searchExImpF67),
  (searchExImpF77, .prop 0 searchExImpF75 searchExImpF10 searchExImpF75),
  (searchExImpF76, .mp 53 54),
  (searchExImpF80, .prop 1 searchExImpF10 searchExImpF67 searchExImpF74),
  (searchExImpF79, .mp 55 56),
  (searchExImpF78, .mp 52 57),
  (searchExImpF81, .allE searchExImpF9 0),
  (searchExImpF83, .prop 0 searchExImpF81 searchExImpF0 searchExImpF81),
  (searchExImpF82, .mp 59 60),
  (searchExImpF85, .prop 0 searchExImpF82 searchExImpF6 searchExImpF82),
  (searchExImpF84, .mp 61 62),
  (searchExImpF87, .prop 0 searchExImpF84 searchExImpF3 searchExImpF84),
  (searchExImpF86, .mp 63 64),
  (searchExImpF89, .prop 0 searchExImpF86 searchExImpF10 searchExImpF86),
  (searchExImpF88, .mp 65 66),
  (searchExImpF92, .prop 1 searchExImpF0 searchExImpF10 searchExImpF9),
  (searchExImpF94, .prop 0 searchExImpF92 searchExImpF6 searchExImpF92),
  (searchExImpF93, .mp 68 69),
  (searchExImpF97, .prop 1 searchExImpF6 searchExImpF82 searchExImpF91),
  (searchExImpF96, .mp 70 71),
  (searchExImpF100, .prop 1 searchExImpF6 searchExImpF65 searchExImpF90),
  (searchExImpF102, .prop 0 searchExImpF100 searchExImpF84 searchExImpF100),
  (searchExImpF101, .mp 73 74),
  (searchExImpF105, .prop 1 searchExImpF84 searchExImpF95 searchExImpF99),
  (searchExImpF104, .mp 75 76),
  (searchExImpF103, .mp 72 77),
  (searchExImpF107, .prop 0 searchExImpF103 searchExImpF3 searchExImpF103),
  (searchExImpF106, .mp 78 79),
  (searchExImpF110, .prop 1 searchExImpF3 searchExImpF84 searchExImpF99),
  (searchExImpF109, .mp 80 81),
  (searchExImpF113, .prop 1 searchExImpF3 searchExImpF67 searchExImpF98),
  (searchExImpF115, .prop 0 searchExImpF113 searchExImpF86 searchExImpF113),
  (searchExImpF114, .mp 83 84),
  (searchExImpF118, .prop 1 searchExImpF86 searchExImpF108 searchExImpF112),
  (searchExImpF117, .mp 85 86),
  (searchExImpF116, .mp 82 87),
  (searchExImpF120, .prop 0 searchExImpF116 searchExImpF10 searchExImpF116),
  (searchExImpF119, .mp 88 89),
  (searchExImpF123, .prop 1 searchExImpF10 searchExImpF86 searchExImpF112),
  (searchExImpF122, .mp 90 91),
  (searchExImpF121, .mp 67 92),
  (searchExImpF126, .prop 1 searchExImpF10 searchExImpF74 searchExImpF111),
  (searchExImpF125, .mp 93 94),
  (searchExImpF124, .mp 58 95),
  (searchExImpF128, .prop 0 searchExImpF0 searchExImpF0 searchExImpF0),
  (searchExImpF130, .prop 0 searchExImpF0 searchExImpF127 searchExImpF0),
  (searchExImpF132, .prop 1 searchExImpF0 searchExImpF127 searchExImpF0)]

set_option maxRecDepth 100000 in
def searchExImpC1 : List (Formula × Just) := [
  (searchExImpF131, .mp 98 99),
  (searchExImpF127, .mp 97 100),
  (searchExImpF134, .prop 0 searchExImpF127 searchExImpF6 searchExImpF127),
  (searchExImpF133, .mp 101 102),
  (searchExImpF136, .prop 0 searchExImpF133 searchExImpF3 searchExImpF133),
  (searchExImpF135, .mp 103 104),
  (searchExImpF138, .prop 0 searchExImpF135 searchExImpF10 searchExImpF135),
  (searchExImpF137, .mp 105 106),
  (searchExImpF140, .prop 1 searchExImpF0 searchExImpF0 searchExImpF4),
  (searchExImpF142, .prop 0 searchExImpF140 searchExImpF6 searchExImpF140),
  (searchExImpF141, .mp 108 109),
  (searchExImpF145, .prop 1 searchExImpF6 searchExImpF90 searchExImpF139),
  (searchExImpF144, .mp 110 111),
  (searchExImpF148, .prop 1 searchExImpF6 searchExImpF127 searchExImpF9),
  (searchExImpF150, .prop 0 searchExImpF148 searchExImpF98 searchExImpF148),
  (searchExImpF149, .mp 113 114),
  (searchExImpF153, .prop 1 searchExImpF98 searchExImpF143 searchExImpF147),
  (searchExImpF152, .mp 115 116),
  (searchExImpF151, .mp 112 117),
  (searchExImpF155, .prop 0 searchExImpF151 searchExImpF3 searchExImpF151),
  (searchExImpF154, .mp 118 119),
  (searchExImpF158, .prop 1 searchExImpF3 searchExImpF98 searchExImpF147),
  (searchExImpF157, .mp 120 121),
  (searchExImpF161, .prop 1 searchExImpF3 searchExImpF133 searchExImpF146),
  (searchExImpF163, .prop 0 searchExImpF161 searchExImpF111 searchExImpF161),
  (searchExImpF162, .mp 123 124),
  (searchExImpF166, .prop 1 searchExImpF111 searchExImpF156 searchExImpF160),
  (searchExImpF165, .mp 125 126),
  (searchExImpF164, .mp 122 127),
  (searchExImpF168, .prop 0 searchExImpF164 searchExImpF10 searchExImpF164),
  (searchExImpF167, .mp 128 129),
  (searchExImpF171, .prop 1 searchExImpF10 searchExImpF111 searchExImpF160),
  (searchExImpF170, .mp 130 131),
  (searchExImpF169, .mp 96 132),
  (searchExImpF174, .prop 1 searchExImpF10 searchExImpF135 searchExImpF159),
  (searchExImpF173, .mp 133 134),
  (searchExImpF172, .mp 107 135),
  (searchExImpF180, .prop 0 searchExImpF5 searchExImpF178 searchExImpF4),
  (searchExImpF182, .prop 2 searchExImpF4 searchExImpF177 searchExImpF4),
  (searchExImpF184, .prop 0 searchExImpF182 searchExImpF5 searchExImpF4),
  (searchExImpF183, .mp 138 139),
  (searchExImpF187, .prop 1 searchExImpF5 searchExImpF179 searchExImpF181),
  (searchExImpF186, .mp 140 141),
  (searchExImpF185, .mp 137 142),
  (searchExImpF189, .prop 0 searchExImpF185 searchExImpF0 searchExImpF185),
  (searchExImpF188, .mp 143 144),
  (searchExImpF191, .prop 0 searchExImpF188 searchExImpF6 searchExImpF188),
  (searchExImpF190, .mp 145 146),
  (searchExImpF193, .prop 0 searchExImpF190 searchExImpF3 searchExImpF190),
  (searchExImpF192, .mp 147 148),
  (searchExImpF195, .prop 0 searchExImpF192 searchExImpF10 searchExImpF192),
  (searchExImpF194, .mp 149 150),
  (searchExImpF198, .prop 1 searchExImpF0 searchExImpF5 searchExImpF181),
  (searchExImpF200, .prop 0 searchExImpF198 searchExImpF6 searchExImpF198),
  (searchExImpF199, .mp 152 153),
  (searchExImpF203, .prop 1 searchExImpF6 searchExImpF188 searchExImpF197),
  (searchExImpF202, .mp 154 155),
  (searchExImpF206, .prop 1 searchExImpF6 searchExImpF18 searchExImpF196),
  (searchExImpF208, .prop 0 searchExImpF206 searchExImpF190 searchExImpF206),
  (searchExImpF207, .mp 157 158),
  (searchExImpF211, .prop 1 searchExImpF190 searchExImpF201 searchExImpF205),
  (searchExImpF210, .mp 159 160),
  (searchExImpF209, .mp 156 161),
  (searchExImpF213, .prop 0 searchExImpF209 searchExImpF3 searchExImpF209),
  (searchExImpF212, .mp 162 163),
  (searchExImpF216, .prop 1 searchExImpF3 searchExImpF190 searchExImpF205),
  (searchExImpF215, .mp 164 165),
  (searchExImpF219, .prop 1 searchExImpF3 searchExImpF36 searchExImpF204),
  (searchExImpF221, .prop 0 searchExImpF219 searchExImpF192 searchExImpF219),
  (searchExImpF220, .mp 167 168),
  (searchExImpF224, .prop 1 searchExImpF192 searchExImpF214 searchExImpF218),
  (searchExImpF223, .mp 169 170),
  (searchExImpF222, .mp 166 171),
  (searchExImpF226, .prop 0 searchExImpF222 searchExImpF10 searchExImpF222),
  (searchExImpF225, .mp 172 173),
  (searchExImpF229, .prop 1 searchExImpF10 searchExImpF192 searchExImpF218),
  (searchExImpF228, .mp 174 175),
  (searchExImpF227, .mp 151 176),
  (searchExImpF232, .prop 1 searchExImpF10 searchExImpF49 searchExImpF217),
  (searchExImpF231, .mp 177 178),
  (searchExImpF230, .mp 45 179),
  (searchExImpF235, .prop 1 searchExImpF0 searchExImpF4 searchExImpF177),
  (searchExImpF237, .prop 0 searchExImpF235 searchExImpF6 searchExImpF235),
  (searchExImpF236, .mp 181 182),
  (searchExImpF240, .prop 1 searchExImpF6 searchExImpF196 searchExImpF234),
  (searchExImpF239, .mp 183 184),
  (searchExImpF243, .prop 1 searchExImpF6 searchExImpF9 searchExImpF233),
  (searchExImpF245, .prop 0 searchExImpF243 searchExImpF204 searchExImpF243),
  (searchExImpF244, .mp 186 187),
  (searchExImpF248, .prop 1 searchExImpF204 searchExImpF238 searchExImpF242),
  (searchExImpF247, .mp 188 189),
  (searchExImpF246, .mp 185 190),
  (searchExImpF250, .prop 0 searchExImpF246 searchExImpF3 searchExImpF246),
  (searchExImpF249, .mp 191 192),
  (searchExImpF253, .prop 1 searchExImpF3 searchExImpF204 searchExImpF242),
  (searchExImpF252, .mp 193 194),
  (searchExImpF256, .prop 1 searchExImpF3 searchExImpF146 searchExImpF241),
  (searchExImpF258, .prop 0 searchExImpF256 searchExImpF217 searchExImpF256),
  (searchExImpF257, .mp 196 197),
  (searchExImpF261, .prop 1 searchExImpF217 searchExImpF251 searchExImpF255)]

set_option maxRecDepth 100000 in
def searchExImpC2 : List (Formula × Just) := [
  (searchExImpF260, .mp 198 199),
  (searchExImpF259, .mp 195 200),
  (searchExImpF263, .prop 0 searchExImpF259 searchExImpF10 searchExImpF259),
  (searchExImpF262, .mp 201 202),
  (searchExImpF266, .prop 1 searchExImpF10 searchExImpF217 searchExImpF255),
  (searchExImpF265, .mp 203 204),
  (searchExImpF264, .mp 180 205),
  (searchExImpF269, .prop 1 searchExImpF10 searchExImpF159 searchExImpF254),
  (searchExImpF268, .mp 206 207),
  (searchExImpF267, .mp 136 208),
  (searchExImpF272, .prop 0 searchExImpF233 searchExImpF270 searchExImpF233),
  (searchExImpF274, .prop 0 searchExImpF270 searchExImpF0 searchExImpF0),
  (searchExImpF278, .prop 0 searchExImpF270 searchExImpF276 searchExImpF0),
  (searchExImpF280, .prop 2 searchExImpF1 searchExImpF275 searchExImpF0),
  (searchExImpF282, .prop 0 searchExImpF280 searchExImpF270 searchExImpF0),
  (searchExImpF281, .mp 213 214),
  (searchExImpF285, .prop 1 searchExImpF270 searchExImpF277 searchExImpF279),
  (searchExImpF284, .mp 215 216),
  (searchExImpF283, .mp 212 217),
  (searchExImpF287, .prop 2 searchExImpF273 searchExImpF0 searchExImpF0),
  (searchExImpF289, .prop 0 searchExImpF287 searchExImpF270 searchExImpF0),
  (searchExImpF288, .mp 219 220),
  (searchExImpF292, .prop 1 searchExImpF270 searchExImpF279 searchExImpF286),
  (searchExImpF291, .mp 221 222),
  (searchExImpF290, .mp 218 223),
  (searchExImpF295, .prop 1 searchExImpF270 searchExImpF273 searchExImpF0),
  (searchExImpF294, .mp 224 225),
  (searchExImpF293, .mp 211 226),
  (searchExImpF297, .prop 0 searchExImpF293 searchExImpF233 searchExImpF293),
  (searchExImpF296, .mp 227 228),
  (searchExImpF300, .prop 1 searchExImpF270 searchExImpF0 searchExImpF177),
  (searchExImpF302, .prop 0 searchExImpF300 searchExImpF233 searchExImpF300),
  (searchExImpF301, .mp 230 231),
  (searchExImpF305, .prop 1 searchExImpF233 searchExImpF271 searchExImpF299),
  (searchExImpF304, .mp 232 233),
  (searchExImpF303, .mp 210 234),
  (searchExImpF308, .prop 1 searchExImpF233 searchExImpF293 searchExImpF298),
  (searchExImpF307, .mp 235 236),
  (searchExImpF306, .mp 229 237),
  (searchExImpF310, .prop 0 searchExImpF175 searchExImpF1 searchExImpF1),
  (searchExImpF312, .prop 0 searchExImpF175 searchExImpF309 searchExImpF1),
  (searchExImpF314, .prop 1 searchExImpF175 searchExImpF309 searchExImpF175),
  (searchExImpF313, .mp 240 241),
  (searchExImpF176, .mp 239 242),
  (searchExImpF316, .prop 0 searchExImpF176 searchExImpF298 searchExImpF1),
  (searchExImpF315, .mp 243 244),
  (searchExImpF318, .prop 2 searchExImpF176 searchExImpF1 searchExImpF1),
  (searchExImpF321, .prop 1 searchExImpF298 searchExImpF176 searchExImpF1),
  (searchExImpF320, .mp 246 247),
  (searchExImpF319, .mp 245 248),
  (searchExImpF323, .prop 0 searchExImpF319 searchExImpF233 searchExImpF319),
  (searchExImpF322, .mp 249 250),
  (searchExImpF326, .prop 1 searchExImpF233 searchExImpF298 searchExImpF1),
  (searchExImpF325, .mp 251 252),
  (searchExImpF324, .mp 238 253),
  (searchExImpF328, .prop 0 searchExImpF324 searchExImpF6 searchExImpF324),
  (searchExImpF327, .mp 254 255),
  (searchExImpF330, .prop 0 searchExImpF327 searchExImpF3 searchExImpF327),
  (searchExImpF329, .mp 256 257),
  (searchExImpF332, .prop 0 searchExImpF329 searchExImpF10 searchExImpF329),
  (searchExImpF331, .mp 258 259),
  (searchExImpF335, .prop 1 searchExImpF6 searchExImpF233 searchExImpF1),
  (searchExImpF337, .prop 0 searchExImpF335 searchExImpF3 searchExImpF335),
  (searchExImpF336, .mp 261 262),
  (searchExImpF340, .prop 1 searchExImpF3 searchExImpF327 searchExImpF334),
  (searchExImpF339, .mp 263 264),
  (searchExImpF343, .prop 1 searchExImpF3 searchExImpF241 searchExImpF333),
  (searchExImpF345, .prop 0 searchExImpF343 searchExImpF329 searchExImpF343),
  (searchExImpF344, .mp 266 267),
  (searchExImpF348, .prop 1 searchExImpF329 searchExImpF338 searchExImpF342),
  (searchExImpF347, .mp 268 269),
  (searchExImpF346, .mp 265 270),
  (searchExImpF350, .prop 0 searchExImpF346 searchExImpF10 searchExImpF346),
  (searchExImpF349, .mp 271 272),
  (searchExImpF353, .prop 1 searchExImpF10 searchExImpF329 searchExImpF342),
  (searchExImpF352, .mp 273 274),
  (searchExImpF351, .mp 260 275),
  (searchExImpF356, .prop 1 searchExImpF10 searchExImpF254 searchExImpF341),
  (searchExImpF355, .mp 276 277),
  (searchExImpF354, .mp 209 278),
  (searchExImpF357, .gen 279),
  (searchExImpF360, .allD searchExImpF10 searchExImpF341),
  (searchExImpF363, .allD searchExImpF3 searchExImpF333),
  (searchExImpF365, .allD searchExImpF6 searchExImpF1),
  (searchExImpF367, .prop 0 searchExImpF365 searchExImpF3 searchExImpF365),
  (searchExImpF366, .mp 283 284),
  (searchExImpF370, .prop 1 searchExImpF3 searchExImpF361 searchExImpF364),
  (searchExImpF369, .mp 285 286),
  (searchExImpF372, .prop 0 searchExImpF369 searchExImpF358 searchExImpF369),
  (searchExImpF371, .mp 287 288),
  (searchExImpF375, .prop 1 searchExImpF358 searchExImpF362 searchExImpF368),
  (searchExImpF374, .mp 289 290),
  (searchExImpF373, .mp 282 291),
  (searchExImpF377, .prop 0 searchExImpF373 searchExImpF10 searchExImpF373),
  (searchExImpF376, .mp 292 293),
  (searchExImpF380, .prop 1 searchExImpF10 searchExImpF358 searchExImpF368),
  (searchExImpF379, .mp 294 295),
  (searchExImpF382, .prop 0 searchExImpF379 searchExImpF357 searchExImpF379),
  (searchExImpF381, .mp 296 297),
  (searchExImpF385, .prop 1 searchExImpF357 searchExImpF359 searchExImpF378)]

set_option maxRecDepth 100000 in
def searchExImpC3 : List (Formula × Just) := [
  (searchExImpF384, .mp 298 299),
  (searchExImpF383, .mp 281 300),
  (searchExImpF378, .mp 280 301),
  (searchExImpF387, .prop 0 searchExImpF3 searchExImpF178 searchExImpF2),
  (searchExImpF389, .prop 2 searchExImpF2 searchExImpF177 searchExImpF2),
  (searchExImpF391, .prop 0 searchExImpF389 searchExImpF3 searchExImpF2),
  (searchExImpF390, .mp 304 305),
  (searchExImpF394, .prop 1 searchExImpF3 searchExImpF386 searchExImpF388),
  (searchExImpF393, .mp 306 307),
  (searchExImpF392, .mp 303 308),
  (searchExImpF396, .prop 0 searchExImpF392 searchExImpF6 searchExImpF392),
  (searchExImpF395, .mp 309 310),
  (searchExImpF398, .prop 0 searchExImpF395 searchExImpF3 searchExImpF395),
  (searchExImpF397, .mp 311 312),
  (searchExImpF400, .prop 0 searchExImpF397 searchExImpF10 searchExImpF397),
  (searchExImpF399, .mp 313 314),
  (searchExImpF403, .prop 1 searchExImpF6 searchExImpF3 searchExImpF388),
  (searchExImpF405, .prop 0 searchExImpF403 searchExImpF3 searchExImpF403),
  (searchExImpF404, .mp 316 317),
  (searchExImpF408, .prop 1 searchExImpF3 searchExImpF395 searchExImpF402),
  (searchExImpF407, .mp 318 319),
  (searchExImpF411, .prop 1 searchExImpF3 searchExImpF7 searchExImpF401),
  (searchExImpF413, .prop 0 searchExImpF411 searchExImpF397 searchExImpF411),
  (searchExImpF412, .mp 321 322),
  (searchExImpF416, .prop 1 searchExImpF397 searchExImpF406 searchExImpF410),
  (searchExImpF415, .mp 323 324),
  (searchExImpF414, .mp 320 325),
  (searchExImpF418, .prop 0 searchExImpF414 searchExImpF10 searchExImpF414),
  (searchExImpF417, .mp 326 327),
  (searchExImpF421, .prop 1 searchExImpF10 searchExImpF397 searchExImpF410),
  (searchExImpF420, .mp 328 329),
  (searchExImpF419, .mp 315 330),
  (searchExImpF424, .prop 1 searchExImpF10 searchExImpF8 searchExImpF409),
  (searchExImpF423, .mp 331 332),
  (searchExImpF422, .mp 2 333),
  (searchExImpF427, .prop 1 searchExImpF6 searchExImpF2 searchExImpF177),
  (searchExImpF429, .prop 0 searchExImpF427 searchExImpF3 searchExImpF427),
  (searchExImpF428, .mp 335 336),
  (searchExImpF432, .prop 1 searchExImpF3 searchExImpF401 searchExImpF426),
  (searchExImpF431, .mp 337 338),
  (searchExImpF435, .prop 1 searchExImpF3 searchExImpF364 searchExImpF425),
  (searchExImpF437, .prop 0 searchExImpF435 searchExImpF409 searchExImpF435),
  (searchExImpF436, .mp 340 341),
  (searchExImpF440, .prop 1 searchExImpF409 searchExImpF430 searchExImpF434),
  (searchExImpF439, .mp 342 343),
  (searchExImpF438, .mp 339 344),
  (searchExImpF442, .prop 0 searchExImpF438 searchExImpF10 searchExImpF438),
  (searchExImpF441, .mp 345 346),
  (searchExImpF445, .prop 1 searchExImpF10 searchExImpF409 searchExImpF434),
  (searchExImpF444, .mp 347 348),
  (searchExImpF443, .mp 334 349),
  (searchExImpF448, .prop 1 searchExImpF10 searchExImpF368 searchExImpF433),
  (searchExImpF447, .mp 350 351),
  (searchExImpF446, .mp 302 352),
  (searchExImpF452, .prop 0 searchExImpF425 searchExImpF450 searchExImpF425),
  (searchExImpF454, .prop 0 searchExImpF450 searchExImpF6 searchExImpF6),
  (searchExImpF458, .prop 0 searchExImpF450 searchExImpF456 searchExImpF6),
  (searchExImpF460, .prop 2 searchExImpF449 searchExImpF455 searchExImpF6),
  (searchExImpF462, .prop 0 searchExImpF460 searchExImpF450 searchExImpF6),
  (searchExImpF461, .mp 357 358),
  (searchExImpF465, .prop 1 searchExImpF450 searchExImpF457 searchExImpF459),
  (searchExImpF464, .mp 359 360),
  (searchExImpF463, .mp 356 361),
  (searchExImpF467, .prop 2 searchExImpF453 searchExImpF6 searchExImpF6),
  (searchExImpF469, .prop 0 searchExImpF467 searchExImpF450 searchExImpF6),
  (searchExImpF468, .mp 363 364),
  (searchExImpF472, .prop 1 searchExImpF450 searchExImpF459 searchExImpF466),
  (searchExImpF471, .mp 365 366),
  (searchExImpF470, .mp 362 367),
  (searchExImpF475, .prop 1 searchExImpF450 searchExImpF453 searchExImpF6),
  (searchExImpF474, .mp 368 369),
  (searchExImpF473, .mp 355 370),
  (searchExImpF477, .prop 0 searchExImpF473 searchExImpF425 searchExImpF473),
  (searchExImpF476, .mp 371 372),
  (searchExImpF480, .prop 1 searchExImpF450 searchExImpF6 searchExImpF177),
  (searchExImpF482, .prop 0 searchExImpF480 searchExImpF425 searchExImpF480),
  (searchExImpF481, .mp 374 375),
  (searchExImpF485, .prop 1 searchExImpF425 searchExImpF451 searchExImpF479),
  (searchExImpF484, .mp 376 377),
  (searchExImpF483, .mp 354 378),
  (searchExImpF488, .prop 1 searchExImpF425 searchExImpF473 searchExImpF478),
  (searchExImpF487, .mp 379 380),
  (searchExImpF486, .mp 373 381),
  (searchExImpF490, .prop 0 searchExImpF176 searchExImpF478 searchExImpF449),
  (searchExImpF489, .mp 243 383),
  (searchExImpF492, .prop 2 searchExImpF176 searchExImpF449 searchExImpF449),
  (searchExImpF495, .prop 1 searchExImpF478 searchExImpF176 searchExImpF449),
  (searchExImpF494, .mp 385 386),
  (searchExImpF493, .mp 384 387),
  (searchExImpF497, .prop 0 searchExImpF493 searchExImpF425 searchExImpF493),
  (searchExImpF496, .mp 388 389),
  (searchExImpF500, .prop 1 searchExImpF425 searchExImpF478 searchExImpF449),
  (searchExImpF499, .mp 390 391),
  (searchExImpF498, .mp 382 392),
  (searchExImpF502, .prop 0 searchExImpF498 searchExImpF3 searchExImpF498),
  (searchExImpF501, .mp 393 394),
  (searchExImpF504, .prop 0 searchExImpF501 searchExImpF10 searchExImpF501),
  (searchExImpF503, .mp 395 396),
  (searchExImpF507, .prop 1 searchExImpF3 searchExImpF425 searchExImpF449),
  (searchExImpF509, .prop 0 searchExImpF507 searchExImpF10 searchExImpF507)]

set_option maxRecDepth 100000 in
def searchExImpC4 : List (Formula × Just) := [
  (searchExImpF508, .mp 398 399),
  (searchExImpF512, .prop 1 searchExImpF10 searchExImpF501 searchExImpF506),
  (searchExImpF511, .mp 400 401),
  (searchExImpF510, .mp 397 402),
  (searchExImpF515, .prop 1 searchExImpF10 searchExImpF433 searchExImpF505),
  (searchExImpF514, .mp 403 404),
  (searchExImpF513, .mp 353 405)]

def searchExImpP0 : List Formula := []
def searchExImpP1 : List Formula := searchExImpP0 ++ searchExImpC0.map Prod.fst
def searchExImpP2 : List Formula := searchExImpP1 ++ searchExImpC1.map Prod.fst
def searchExImpP3 : List Formula := searchExImpP2 ++ searchExImpC2.map Prod.fst
def searchExImpP4 : List Formula := searchExImpP3 ++ searchExImpC3.map Prod.fst

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchExImp_ok0 : checkDeriv searchExImpP0 searchExImpC0 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchExImp_ok1 : checkDeriv searchExImpP1 searchExImpC1 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchExImp_ok2 : checkDeriv searchExImpP2 searchExImpC2 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchExImp_ok3 : checkDeriv searchExImpP3 searchExImpC3 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 7 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchExImp_ok4 : checkDeriv searchExImpP4 searchExImpC4 = true := by decide +kernel

def searchExImpT4 : List (Formula × Just) := searchExImpC4
def searchExImpT3 : List (Formula × Just) := searchExImpC3 ++ searchExImpT4
def searchExImpT2 : List (Formula × Just) := searchExImpC2 ++ searchExImpT3
def searchExImpT1 : List (Formula × Just) := searchExImpC1 ++ searchExImpT2
def searchExImpT0 : List (Formula × Just) := searchExImpC0 ++ searchExImpT1

theorem searchExImp_tail4 : checkDeriv searchExImpP4 searchExImpT4 = true := searchExImp_ok4
theorem searchExImp_tail3 : checkDeriv searchExImpP3 searchExImpT3 = true := by
  rw [searchExImpT3, checkDeriv_append, searchExImp_ok3, Bool.true_and]
  exact searchExImp_tail4
theorem searchExImp_tail2 : checkDeriv searchExImpP2 searchExImpT2 = true := by
  rw [searchExImpT2, checkDeriv_append, searchExImp_ok2, Bool.true_and]
  exact searchExImp_tail3
theorem searchExImp_tail1 : checkDeriv searchExImpP1 searchExImpT1 = true := by
  rw [searchExImpT1, checkDeriv_append, searchExImp_ok1, Bool.true_and]
  exact searchExImp_tail2
theorem searchExImp_tail0 : checkDeriv searchExImpP0 searchExImpT0 = true := by
  rw [searchExImpT0, checkDeriv_append, searchExImp_ok0, Bool.true_and]
  exact searchExImp_tail1

set_option maxRecDepth 100000 in
/-- The formula above, found by the search and checked by the kernel. -/
theorem searchExImp_checks : Derives searchExImpT0 searchExImpF513 :=
  ⟨searchExImp_tail0, by decide +kernel⟩

end Ant.FOL
