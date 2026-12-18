/-
A first-order proof found by `tools/fo_search.py`:

    ~(exists x. forall y. (R(y,x) <-> ~R(y,y)))

A proof for people, following the proof the search found (the derivation
below is a Hilbert proof of the same formula):

    We show ¬(∃x ∀y (R(y, x) ↔ ¬R(y, y))). Suppose ∃x ∀y (R(y, x) ↔ ¬R(y, y)).
    From ∃x ∀y (R(y, x) ↔ ¬R(y, y)), take a with ∀x (R(x, a) ↔ ¬R(x, x)).
    Taking a in ∀x (R(x, a) ↔ ¬R(x, x)): R(a, a) ↔ ¬R(a, a).
    From R(a, a) ↔ ¬R(a, a): R(a, a) → ¬R(a, a) and ¬R(a, a) → R(a, a).
    By R(a, a) → ¬R(a, a), ¬R(a, a) either way.
    By ¬R(a, a) → R(a, a), R(a, a) either way.
    This contradicts ¬R(a, a).
    This proves ¬(∃x ∀y (R(y, x) ↔ ¬R(y, y))).

The derivation is for the checker of `Lpl/FOL.lean`; the kernel checks it in chunks
(`checkDeriv_append`). By `provable_iff_ant` (`Lpl/FOLAnt.lean`) the ant accepts it.
Generated: do not edit.
-/
import Lpl.FOL

namespace Ant.FOL
-- ~(exists x. forall y. (R(y,x) <-> ~R(y,y)))
-- found by tools/fo_search.py: 173 lines, 232 formulas, checked in 2 chunks

def searchBarberF0 : Formula := .atom 1 [0, 1]
def searchBarberF1 : Formula := .atom 1 [0, 0]
def searchBarberF2 : Formula := .neg searchBarberF1
def searchBarberF3 : Formula := .imp searchBarberF0 searchBarberF2
def searchBarberF4 : Formula := .imp searchBarberF2 searchBarberF0
def searchBarberF5 : Formula := .neg searchBarberF4
def searchBarberF6 : Formula := .imp searchBarberF3 searchBarberF5
def searchBarberF7 : Formula := .neg searchBarberF6
def searchBarberF8 : Formula := .all searchBarberF7
def searchBarberF9 : Formula := .imp searchBarberF1 searchBarberF2
def searchBarberF10 : Formula := .imp searchBarberF2 searchBarberF1
def searchBarberF11 : Formula := .neg searchBarberF10
def searchBarberF12 : Formula := .imp searchBarberF9 searchBarberF11
def searchBarberF13 : Formula := .neg searchBarberF12
def searchBarberF14 : Formula := .imp searchBarberF8 searchBarberF13
def searchBarberF15 : Formula := .neg searchBarberF8
def searchBarberF16 : Formula := .neg searchBarberF15
def searchBarberF17 : Formula := .imp searchBarberF8 searchBarberF16
def searchBarberF18 : Formula := .imp searchBarberF16 searchBarberF17
def searchBarberF19 : Formula := .neg searchBarberF17
def searchBarberF20 : Formula := .neg searchBarberF19
def searchBarberF21 : Formula := .imp searchBarberF20 searchBarberF16
def searchBarberF22 : Formula := .imp searchBarberF16 searchBarberF21
def searchBarberF23 : Formula := .imp searchBarberF15 searchBarberF19
def searchBarberF24 : Formula := .imp searchBarberF21 searchBarberF23
def searchBarberF25 : Formula := .imp searchBarberF16 searchBarberF24
def searchBarberF26 : Formula := .imp searchBarberF24 searchBarberF25
def searchBarberF27 : Formula := .imp searchBarberF16 searchBarberF23
def searchBarberF28 : Formula := .imp searchBarberF22 searchBarberF27
def searchBarberF29 : Formula := .imp searchBarberF25 searchBarberF28
def searchBarberF30 : Formula := .imp searchBarberF17 searchBarberF8
def searchBarberF31 : Formula := .imp searchBarberF23 searchBarberF30
def searchBarberF32 : Formula := .imp searchBarberF16 searchBarberF31
def searchBarberF33 : Formula := .imp searchBarberF31 searchBarberF32
def searchBarberF34 : Formula := .imp searchBarberF16 searchBarberF30
def searchBarberF35 : Formula := .imp searchBarberF27 searchBarberF34
def searchBarberF36 : Formula := .imp searchBarberF32 searchBarberF35
def searchBarberF37 : Formula := .imp searchBarberF16 searchBarberF8
def searchBarberF38 : Formula := .imp searchBarberF18 searchBarberF37
def searchBarberF39 : Formula := .imp searchBarberF34 searchBarberF38
def searchBarberF40 : Formula := .imp searchBarberF14 searchBarberF37
def searchBarberF41 : Formula := .imp searchBarberF37 searchBarberF40
def searchBarberF42 : Formula := .neg searchBarberF11
def searchBarberF43 : Formula := .imp searchBarberF10 searchBarberF42
def searchBarberF44 : Formula := .imp searchBarberF42 searchBarberF43
def searchBarberF45 : Formula := .neg searchBarberF43
def searchBarberF46 : Formula := .neg searchBarberF45
def searchBarberF47 : Formula := .imp searchBarberF46 searchBarberF42
def searchBarberF48 : Formula := .imp searchBarberF42 searchBarberF47
def searchBarberF49 : Formula := .imp searchBarberF11 searchBarberF45
def searchBarberF50 : Formula := .imp searchBarberF47 searchBarberF49
def searchBarberF51 : Formula := .imp searchBarberF42 searchBarberF50
def searchBarberF52 : Formula := .imp searchBarberF50 searchBarberF51
def searchBarberF53 : Formula := .imp searchBarberF42 searchBarberF49
def searchBarberF54 : Formula := .imp searchBarberF48 searchBarberF53
def searchBarberF55 : Formula := .imp searchBarberF51 searchBarberF54
def searchBarberF56 : Formula := .imp searchBarberF43 searchBarberF10
def searchBarberF57 : Formula := .imp searchBarberF49 searchBarberF56
def searchBarberF58 : Formula := .imp searchBarberF42 searchBarberF57
def searchBarberF59 : Formula := .imp searchBarberF57 searchBarberF58
def searchBarberF60 : Formula := .imp searchBarberF42 searchBarberF56
def searchBarberF61 : Formula := .imp searchBarberF53 searchBarberF60
def searchBarberF62 : Formula := .imp searchBarberF58 searchBarberF61
def searchBarberF63 : Formula := .imp searchBarberF42 searchBarberF10
def searchBarberF64 : Formula := .imp searchBarberF44 searchBarberF63
def searchBarberF65 : Formula := .imp searchBarberF60 searchBarberF64
def searchBarberF66 : Formula := .imp searchBarberF9 searchBarberF63
def searchBarberF67 : Formula := .imp searchBarberF63 searchBarberF66
def searchBarberF68 : Formula := .atom 0 []
def searchBarberF69 : Formula := .imp searchBarberF68 searchBarberF68
def searchBarberF70 : Formula := .neg searchBarberF69
def searchBarberF71 : Formula := .neg searchBarberF70
def searchBarberF72 : Formula := .imp searchBarberF71 searchBarberF2
def searchBarberF73 : Formula := .imp searchBarberF2 searchBarberF72
def searchBarberF74 : Formula := .imp searchBarberF1 searchBarberF70
def searchBarberF75 : Formula := .imp searchBarberF72 searchBarberF74
def searchBarberF76 : Formula := .imp searchBarberF2 searchBarberF75
def searchBarberF77 : Formula := .imp searchBarberF75 searchBarberF76
def searchBarberF78 : Formula := .imp searchBarberF2 searchBarberF74
def searchBarberF79 : Formula := .imp searchBarberF73 searchBarberF78
def searchBarberF80 : Formula := .imp searchBarberF76 searchBarberF79
def searchBarberF81 : Formula := .imp searchBarberF2 searchBarberF70
def searchBarberF82 : Formula := .imp searchBarberF10 searchBarberF81
def searchBarberF83 : Formula := .imp searchBarberF78 searchBarberF82
def searchBarberF84 : Formula := .imp searchBarberF1 searchBarberF68
def searchBarberF85 : Formula := .imp searchBarberF68 searchBarberF84
def searchBarberF86 : Formula := .imp searchBarberF84 searchBarberF68
def searchBarberF87 : Formula := .imp searchBarberF68 searchBarberF86
def searchBarberF88 : Formula := .imp searchBarberF85 searchBarberF69
def searchBarberF89 : Formula := .imp searchBarberF87 searchBarberF88
def searchBarberF90 : Formula := .imp searchBarberF81 searchBarberF69
def searchBarberF91 : Formula := .imp searchBarberF69 searchBarberF90
def searchBarberF92 : Formula := .imp searchBarberF69 searchBarberF1
def searchBarberF93 : Formula := .imp searchBarberF81 searchBarberF92
def searchBarberF94 : Formula := .imp searchBarberF81 searchBarberF1
def searchBarberF95 : Formula := .imp searchBarberF90 searchBarberF94
def searchBarberF96 : Formula := .imp searchBarberF93 searchBarberF95
def searchBarberF97 : Formula := .imp searchBarberF10 searchBarberF94
def searchBarberF98 : Formula := .imp searchBarberF94 searchBarberF97
def searchBarberF99 : Formula := .imp searchBarberF10 searchBarberF1
def searchBarberF100 : Formula := .imp searchBarberF82 searchBarberF99
def searchBarberF101 : Formula := .imp searchBarberF97 searchBarberF100
def searchBarberF102 : Formula := .imp searchBarberF9 searchBarberF99
def searchBarberF103 : Formula := .imp searchBarberF99 searchBarberF102
def searchBarberF104 : Formula := .imp searchBarberF10 searchBarberF9
def searchBarberF105 : Formula := .imp searchBarberF9 searchBarberF104
def searchBarberF106 : Formula := .imp searchBarberF10 searchBarberF2
def searchBarberF107 : Formula := .imp searchBarberF99 searchBarberF106
def searchBarberF108 : Formula := .imp searchBarberF104 searchBarberF107
def searchBarberF109 : Formula := .imp searchBarberF9 searchBarberF108
def searchBarberF110 : Formula := .imp searchBarberF108 searchBarberF109
def searchBarberF111 : Formula := .imp searchBarberF9 searchBarberF107
def searchBarberF112 : Formula := .imp searchBarberF105 searchBarberF111
def searchBarberF113 : Formula := .imp searchBarberF109 searchBarberF112
def searchBarberF114 : Formula := .imp searchBarberF9 searchBarberF106
def searchBarberF115 : Formula := .imp searchBarberF102 searchBarberF114
def searchBarberF116 : Formula := .imp searchBarberF111 searchBarberF115
def searchBarberF117 : Formula := .imp searchBarberF10 searchBarberF70
def searchBarberF118 : Formula := .imp searchBarberF106 searchBarberF117
def searchBarberF119 : Formula := .imp searchBarberF82 searchBarberF118
def searchBarberF120 : Formula := .imp searchBarberF9 searchBarberF118
def searchBarberF121 : Formula := .imp searchBarberF118 searchBarberF120
def searchBarberF122 : Formula := .imp searchBarberF9 searchBarberF117
def searchBarberF123 : Formula := .imp searchBarberF114 searchBarberF122
def searchBarberF124 : Formula := .imp searchBarberF120 searchBarberF123
def searchBarberF125 : Formula := .imp searchBarberF42 searchBarberF117
def searchBarberF126 : Formula := .imp searchBarberF117 searchBarberF125
def searchBarberF127 : Formula := .imp searchBarberF9 searchBarberF126
def searchBarberF128 : Formula := .imp searchBarberF126 searchBarberF127
def searchBarberF129 : Formula := .imp searchBarberF9 searchBarberF125
def searchBarberF130 : Formula := .imp searchBarberF122 searchBarberF129
def searchBarberF131 : Formula := .imp searchBarberF127 searchBarberF130
def searchBarberF132 : Formula := .imp searchBarberF42 searchBarberF70
def searchBarberF133 : Formula := .imp searchBarberF63 searchBarberF132
def searchBarberF134 : Formula := .imp searchBarberF125 searchBarberF133
def searchBarberF135 : Formula := .imp searchBarberF9 searchBarberF134
def searchBarberF136 : Formula := .imp searchBarberF134 searchBarberF135
def searchBarberF137 : Formula := .imp searchBarberF9 searchBarberF133
def searchBarberF138 : Formula := .imp searchBarberF129 searchBarberF137
def searchBarberF139 : Formula := .imp searchBarberF135 searchBarberF138
def searchBarberF140 : Formula := .imp searchBarberF9 searchBarberF132
def searchBarberF141 : Formula := .imp searchBarberF66 searchBarberF140
def searchBarberF142 : Formula := .imp searchBarberF137 searchBarberF141
def searchBarberF143 : Formula := .imp searchBarberF132 searchBarberF69
def searchBarberF144 : Formula := .imp searchBarberF69 searchBarberF143
def searchBarberF145 : Formula := .imp searchBarberF69 searchBarberF11
def searchBarberF146 : Formula := .imp searchBarberF132 searchBarberF145
def searchBarberF147 : Formula := .imp searchBarberF132 searchBarberF11
def searchBarberF148 : Formula := .imp searchBarberF143 searchBarberF147
def searchBarberF149 : Formula := .imp searchBarberF146 searchBarberF148
def searchBarberF150 : Formula := .imp searchBarberF9 searchBarberF147
def searchBarberF151 : Formula := .imp searchBarberF147 searchBarberF150
def searchBarberF152 : Formula := .imp searchBarberF140 searchBarberF12
def searchBarberF153 : Formula := .imp searchBarberF150 searchBarberF152
def searchBarberF154 : Formula := .imp searchBarberF13 searchBarberF12
def searchBarberF155 : Formula := .imp searchBarberF12 searchBarberF154
def searchBarberF156 : Formula := .imp searchBarberF71 searchBarberF13
def searchBarberF157 : Formula := .imp searchBarberF13 searchBarberF156
def searchBarberF158 : Formula := .imp searchBarberF12 searchBarberF70
def searchBarberF159 : Formula := .imp searchBarberF156 searchBarberF158
def searchBarberF160 : Formula := .imp searchBarberF13 searchBarberF159
def searchBarberF161 : Formula := .imp searchBarberF159 searchBarberF160
def searchBarberF162 : Formula := .imp searchBarberF13 searchBarberF158
def searchBarberF163 : Formula := .imp searchBarberF157 searchBarberF162
def searchBarberF164 : Formula := .imp searchBarberF160 searchBarberF163
def searchBarberF165 : Formula := .imp searchBarberF13 searchBarberF70
def searchBarberF166 : Formula := .imp searchBarberF154 searchBarberF165
def searchBarberF167 : Formula := .imp searchBarberF162 searchBarberF166
def searchBarberF168 : Formula := .imp searchBarberF8 searchBarberF165
def searchBarberF169 : Formula := .imp searchBarberF165 searchBarberF168
def searchBarberF170 : Formula := .imp searchBarberF8 searchBarberF70
def searchBarberF171 : Formula := .imp searchBarberF14 searchBarberF170
def searchBarberF172 : Formula := .imp searchBarberF168 searchBarberF171
def searchBarberF173 : Formula := .imp searchBarberF16 searchBarberF170
def searchBarberF174 : Formula := .imp searchBarberF170 searchBarberF173
def searchBarberF175 : Formula := .imp searchBarberF14 searchBarberF174
def searchBarberF176 : Formula := .imp searchBarberF174 searchBarberF175
def searchBarberF177 : Formula := .imp searchBarberF14 searchBarberF173
def searchBarberF178 : Formula := .imp searchBarberF171 searchBarberF177
def searchBarberF179 : Formula := .imp searchBarberF175 searchBarberF178
def searchBarberF180 : Formula := .imp searchBarberF16 searchBarberF70
def searchBarberF181 : Formula := .imp searchBarberF37 searchBarberF180
def searchBarberF182 : Formula := .imp searchBarberF173 searchBarberF181
def searchBarberF183 : Formula := .imp searchBarberF14 searchBarberF182
def searchBarberF184 : Formula := .imp searchBarberF182 searchBarberF183
def searchBarberF185 : Formula := .imp searchBarberF14 searchBarberF181
def searchBarberF186 : Formula := .imp searchBarberF177 searchBarberF185
def searchBarberF187 : Formula := .imp searchBarberF183 searchBarberF186
def searchBarberF188 : Formula := .imp searchBarberF14 searchBarberF180
def searchBarberF189 : Formula := .imp searchBarberF40 searchBarberF188
def searchBarberF190 : Formula := .imp searchBarberF185 searchBarberF189
def searchBarberF191 : Formula := .imp searchBarberF180 searchBarberF69
def searchBarberF192 : Formula := .imp searchBarberF69 searchBarberF191
def searchBarberF193 : Formula := .imp searchBarberF69 searchBarberF15
def searchBarberF194 : Formula := .imp searchBarberF180 searchBarberF193
def searchBarberF195 : Formula := .imp searchBarberF180 searchBarberF15
def searchBarberF196 : Formula := .imp searchBarberF191 searchBarberF195
def searchBarberF197 : Formula := .imp searchBarberF194 searchBarberF196
def searchBarberF198 : Formula := .imp searchBarberF14 searchBarberF195
def searchBarberF199 : Formula := .imp searchBarberF195 searchBarberF198
def searchBarberF200 : Formula := .imp searchBarberF14 searchBarberF15
def searchBarberF201 : Formula := .imp searchBarberF188 searchBarberF200
def searchBarberF202 : Formula := .imp searchBarberF198 searchBarberF201
def searchBarberF203 : Formula := .all searchBarberF15
def searchBarberF204 : Formula := .neg searchBarberF203
def searchBarberF205 : Formula := .neg searchBarberF204
def searchBarberF206 : Formula := .neg searchBarberF205
def searchBarberF207 : Formula := .imp searchBarberF204 searchBarberF206
def searchBarberF208 : Formula := .imp searchBarberF206 searchBarberF207
def searchBarberF209 : Formula := .neg searchBarberF207
def searchBarberF210 : Formula := .neg searchBarberF209
def searchBarberF211 : Formula := .imp searchBarberF210 searchBarberF206
def searchBarberF212 : Formula := .imp searchBarberF206 searchBarberF211
def searchBarberF213 : Formula := .imp searchBarberF205 searchBarberF209
def searchBarberF214 : Formula := .imp searchBarberF211 searchBarberF213
def searchBarberF215 : Formula := .imp searchBarberF206 searchBarberF214
def searchBarberF216 : Formula := .imp searchBarberF214 searchBarberF215
def searchBarberF217 : Formula := .imp searchBarberF206 searchBarberF213
def searchBarberF218 : Formula := .imp searchBarberF212 searchBarberF217
def searchBarberF219 : Formula := .imp searchBarberF215 searchBarberF218
def searchBarberF220 : Formula := .imp searchBarberF207 searchBarberF204
def searchBarberF221 : Formula := .imp searchBarberF213 searchBarberF220
def searchBarberF222 : Formula := .imp searchBarberF206 searchBarberF221
def searchBarberF223 : Formula := .imp searchBarberF221 searchBarberF222
def searchBarberF224 : Formula := .imp searchBarberF206 searchBarberF220
def searchBarberF225 : Formula := .imp searchBarberF217 searchBarberF224
def searchBarberF226 : Formula := .imp searchBarberF222 searchBarberF225
def searchBarberF227 : Formula := .imp searchBarberF206 searchBarberF204
def searchBarberF228 : Formula := .imp searchBarberF208 searchBarberF227
def searchBarberF229 : Formula := .imp searchBarberF224 searchBarberF228
def searchBarberF230 : Formula := .imp searchBarberF203 searchBarberF205
def searchBarberF231 : Formula := .imp searchBarberF227 searchBarberF230

set_option maxRecDepth 100000 in
def searchBarberC0 : List (Formula × Just) := [
  (searchBarberF14, .allE searchBarberF7 0),
  (searchBarberF18, .prop 0 searchBarberF16 searchBarberF8 searchBarberF8),
  (searchBarberF22, .prop 0 searchBarberF16 searchBarberF20 searchBarberF8),
  (searchBarberF24, .prop 2 searchBarberF15 searchBarberF19 searchBarberF8),
  (searchBarberF26, .prop 0 searchBarberF24 searchBarberF16 searchBarberF8),
  (searchBarberF25, .mp 3 4),
  (searchBarberF29, .prop 1 searchBarberF16 searchBarberF21 searchBarberF23),
  (searchBarberF28, .mp 5 6),
  (searchBarberF27, .mp 2 7),
  (searchBarberF31, .prop 2 searchBarberF17 searchBarberF8 searchBarberF8),
  (searchBarberF33, .prop 0 searchBarberF31 searchBarberF16 searchBarberF8),
  (searchBarberF32, .mp 9 10),
  (searchBarberF36, .prop 1 searchBarberF16 searchBarberF23 searchBarberF30),
  (searchBarberF35, .mp 11 12),
  (searchBarberF34, .mp 8 13),
  (searchBarberF39, .prop 1 searchBarberF16 searchBarberF17 searchBarberF8),
  (searchBarberF38, .mp 14 15),
  (searchBarberF37, .mp 1 16),
  (searchBarberF41, .prop 0 searchBarberF37 searchBarberF14 searchBarberF8),
  (searchBarberF40, .mp 17 18),
  (searchBarberF44, .prop 0 searchBarberF42 searchBarberF10 searchBarberF8),
  (searchBarberF48, .prop 0 searchBarberF42 searchBarberF46 searchBarberF8),
  (searchBarberF50, .prop 2 searchBarberF11 searchBarberF45 searchBarberF8),
  (searchBarberF52, .prop 0 searchBarberF50 searchBarberF42 searchBarberF8),
  (searchBarberF51, .mp 22 23),
  (searchBarberF55, .prop 1 searchBarberF42 searchBarberF47 searchBarberF49),
  (searchBarberF54, .mp 24 25),
  (searchBarberF53, .mp 21 26),
  (searchBarberF57, .prop 2 searchBarberF43 searchBarberF10 searchBarberF8),
  (searchBarberF59, .prop 0 searchBarberF57 searchBarberF42 searchBarberF8),
  (searchBarberF58, .mp 28 29),
  (searchBarberF62, .prop 1 searchBarberF42 searchBarberF49 searchBarberF56),
  (searchBarberF61, .mp 30 31),
  (searchBarberF60, .mp 27 32),
  (searchBarberF65, .prop 1 searchBarberF42 searchBarberF43 searchBarberF10),
  (searchBarberF64, .mp 33 34),
  (searchBarberF63, .mp 20 35),
  (searchBarberF67, .prop 0 searchBarberF63 searchBarberF9 searchBarberF8),
  (searchBarberF66, .mp 36 37),
  (searchBarberF73, .prop 0 searchBarberF2 searchBarberF71 searchBarberF8),
  (searchBarberF75, .prop 2 searchBarberF1 searchBarberF70 searchBarberF8),
  (searchBarberF77, .prop 0 searchBarberF75 searchBarberF2 searchBarberF8),
  (searchBarberF76, .mp 40 41),
  (searchBarberF80, .prop 1 searchBarberF2 searchBarberF72 searchBarberF74),
  (searchBarberF79, .mp 42 43),
  (searchBarberF78, .mp 39 44),
  (searchBarberF83, .prop 1 searchBarberF2 searchBarberF1 searchBarberF70),
  (searchBarberF82, .mp 45 46),
  (searchBarberF85, .prop 0 searchBarberF68 searchBarberF1 searchBarberF8),
  (searchBarberF87, .prop 0 searchBarberF68 searchBarberF84 searchBarberF8),
  (searchBarberF89, .prop 1 searchBarberF68 searchBarberF84 searchBarberF68),
  (searchBarberF88, .mp 49 50),
  (searchBarberF69, .mp 48 51),
  (searchBarberF91, .prop 0 searchBarberF69 searchBarberF81 searchBarberF8),
  (searchBarberF90, .mp 52 53),
  (searchBarberF93, .prop 2 searchBarberF69 searchBarberF1 searchBarberF8),
  (searchBarberF96, .prop 1 searchBarberF81 searchBarberF69 searchBarberF1),
  (searchBarberF95, .mp 55 56),
  (searchBarberF94, .mp 54 57),
  (searchBarberF98, .prop 0 searchBarberF94 searchBarberF10 searchBarberF8),
  (searchBarberF97, .mp 58 59),
  (searchBarberF101, .prop 1 searchBarberF10 searchBarberF81 searchBarberF1),
  (searchBarberF100, .mp 60 61),
  (searchBarberF99, .mp 47 62),
  (searchBarberF103, .prop 0 searchBarberF99 searchBarberF9 searchBarberF8),
  (searchBarberF102, .mp 63 64),
  (searchBarberF105, .prop 0 searchBarberF9 searchBarberF10 searchBarberF8),
  (searchBarberF108, .prop 1 searchBarberF10 searchBarberF1 searchBarberF2),
  (searchBarberF110, .prop 0 searchBarberF108 searchBarberF9 searchBarberF8),
  (searchBarberF109, .mp 67 68),
  (searchBarberF113, .prop 1 searchBarberF9 searchBarberF104 searchBarberF107),
  (searchBarberF112, .mp 69 70),
  (searchBarberF111, .mp 66 71),
  (searchBarberF116, .prop 1 searchBarberF9 searchBarberF99 searchBarberF106),
  (searchBarberF115, .mp 72 73),
  (searchBarberF114, .mp 65 74),
  (searchBarberF119, .prop 1 searchBarberF10 searchBarberF2 searchBarberF70),
  (searchBarberF118, .mp 47 76),
  (searchBarberF121, .prop 0 searchBarberF118 searchBarberF9 searchBarberF8),
  (searchBarberF120, .mp 77 78),
  (searchBarberF124, .prop 1 searchBarberF9 searchBarberF106 searchBarberF117),
  (searchBarberF123, .mp 79 80),
  (searchBarberF122, .mp 75 81),
  (searchBarberF126, .prop 0 searchBarberF117 searchBarberF42 searchBarberF8),
  (searchBarberF128, .prop 0 searchBarberF126 searchBarberF9 searchBarberF8),
  (searchBarberF127, .mp 83 84),
  (searchBarberF131, .prop 1 searchBarberF9 searchBarberF117 searchBarberF125),
  (searchBarberF130, .mp 85 86),
  (searchBarberF129, .mp 82 87),
  (searchBarberF134, .prop 1 searchBarberF42 searchBarberF10 searchBarberF70),
  (searchBarberF136, .prop 0 searchBarberF134 searchBarberF9 searchBarberF8),
  (searchBarberF135, .mp 89 90),
  (searchBarberF139, .prop 1 searchBarberF9 searchBarberF125 searchBarberF133),
  (searchBarberF138, .mp 91 92),
  (searchBarberF137, .mp 88 93),
  (searchBarberF142, .prop 1 searchBarberF9 searchBarberF63 searchBarberF132),
  (searchBarberF141, .mp 94 95),
  (searchBarberF140, .mp 38 96),
  (searchBarberF144, .prop 0 searchBarberF69 searchBarberF132 searchBarberF8),
  (searchBarberF143, .mp 52 98)]

set_option maxRecDepth 100000 in
def searchBarberC1 : List (Formula × Just) := [
  (searchBarberF146, .prop 2 searchBarberF69 searchBarberF11 searchBarberF8),
  (searchBarberF149, .prop 1 searchBarberF132 searchBarberF69 searchBarberF11),
  (searchBarberF148, .mp 100 101),
  (searchBarberF147, .mp 99 102),
  (searchBarberF151, .prop 0 searchBarberF147 searchBarberF9 searchBarberF8),
  (searchBarberF150, .mp 103 104),
  (searchBarberF153, .prop 1 searchBarberF9 searchBarberF132 searchBarberF11),
  (searchBarberF152, .mp 105 106),
  (searchBarberF12, .mp 97 107),
  (searchBarberF155, .prop 0 searchBarberF12 searchBarberF13 searchBarberF8),
  (searchBarberF154, .mp 108 109),
  (searchBarberF157, .prop 0 searchBarberF13 searchBarberF71 searchBarberF8),
  (searchBarberF159, .prop 2 searchBarberF12 searchBarberF70 searchBarberF8),
  (searchBarberF161, .prop 0 searchBarberF159 searchBarberF13 searchBarberF8),
  (searchBarberF160, .mp 112 113),
  (searchBarberF164, .prop 1 searchBarberF13 searchBarberF156 searchBarberF158),
  (searchBarberF163, .mp 114 115),
  (searchBarberF162, .mp 111 116),
  (searchBarberF167, .prop 1 searchBarberF13 searchBarberF12 searchBarberF70),
  (searchBarberF166, .mp 117 118),
  (searchBarberF165, .mp 110 119),
  (searchBarberF169, .prop 0 searchBarberF165 searchBarberF8 searchBarberF8),
  (searchBarberF168, .mp 120 121),
  (searchBarberF172, .prop 1 searchBarberF8 searchBarberF13 searchBarberF70),
  (searchBarberF171, .mp 122 123),
  (searchBarberF174, .prop 0 searchBarberF170 searchBarberF16 searchBarberF8),
  (searchBarberF176, .prop 0 searchBarberF174 searchBarberF14 searchBarberF8),
  (searchBarberF175, .mp 125 126),
  (searchBarberF179, .prop 1 searchBarberF14 searchBarberF170 searchBarberF173),
  (searchBarberF178, .mp 127 128),
  (searchBarberF177, .mp 124 129),
  (searchBarberF182, .prop 1 searchBarberF16 searchBarberF8 searchBarberF70),
  (searchBarberF184, .prop 0 searchBarberF182 searchBarberF14 searchBarberF8),
  (searchBarberF183, .mp 131 132),
  (searchBarberF187, .prop 1 searchBarberF14 searchBarberF173 searchBarberF181),
  (searchBarberF186, .mp 133 134),
  (searchBarberF185, .mp 130 135),
  (searchBarberF190, .prop 1 searchBarberF14 searchBarberF37 searchBarberF180),
  (searchBarberF189, .mp 136 137),
  (searchBarberF188, .mp 19 138),
  (searchBarberF192, .prop 0 searchBarberF69 searchBarberF180 searchBarberF8),
  (searchBarberF191, .mp 52 140),
  (searchBarberF194, .prop 2 searchBarberF69 searchBarberF15 searchBarberF8),
  (searchBarberF197, .prop 1 searchBarberF180 searchBarberF69 searchBarberF15),
  (searchBarberF196, .mp 142 143),
  (searchBarberF195, .mp 141 144),
  (searchBarberF199, .prop 0 searchBarberF195 searchBarberF14 searchBarberF8),
  (searchBarberF198, .mp 145 146),
  (searchBarberF202, .prop 1 searchBarberF14 searchBarberF180 searchBarberF15),
  (searchBarberF201, .mp 147 148),
  (searchBarberF200, .mp 139 149),
  (searchBarberF15, .mp 0 150),
  (searchBarberF203, .gen 151),
  (searchBarberF208, .prop 0 searchBarberF206 searchBarberF204 searchBarberF203),
  (searchBarberF212, .prop 0 searchBarberF206 searchBarberF210 searchBarberF203),
  (searchBarberF214, .prop 2 searchBarberF205 searchBarberF209 searchBarberF203),
  (searchBarberF216, .prop 0 searchBarberF214 searchBarberF206 searchBarberF203),
  (searchBarberF215, .mp 155 156),
  (searchBarberF219, .prop 1 searchBarberF206 searchBarberF211 searchBarberF213),
  (searchBarberF218, .mp 157 158),
  (searchBarberF217, .mp 154 159),
  (searchBarberF221, .prop 2 searchBarberF207 searchBarberF204 searchBarberF203),
  (searchBarberF223, .prop 0 searchBarberF221 searchBarberF206 searchBarberF203),
  (searchBarberF222, .mp 161 162),
  (searchBarberF226, .prop 1 searchBarberF206 searchBarberF213 searchBarberF220),
  (searchBarberF225, .mp 163 164),
  (searchBarberF224, .mp 160 165),
  (searchBarberF229, .prop 1 searchBarberF206 searchBarberF207 searchBarberF204),
  (searchBarberF228, .mp 166 167),
  (searchBarberF227, .mp 153 168),
  (searchBarberF231, .prop 2 searchBarberF203 searchBarberF205 searchBarberF203),
  (searchBarberF230, .mp 169 170),
  (searchBarberF205, .mp 152 171)]

def searchBarberP0 : List Formula := []
def searchBarberP1 : List Formula := searchBarberP0 ++ searchBarberC0.map Prod.fst

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchBarber_ok0 : checkDeriv searchBarberP0 searchBarberC0 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 73 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchBarber_ok1 : checkDeriv searchBarberP1 searchBarberC1 = true := by decide +kernel

def searchBarberT1 : List (Formula × Just) := searchBarberC1
def searchBarberT0 : List (Formula × Just) := searchBarberC0 ++ searchBarberT1

theorem searchBarber_tail1 : checkDeriv searchBarberP1 searchBarberT1 = true := searchBarber_ok1
theorem searchBarber_tail0 : checkDeriv searchBarberP0 searchBarberT0 = true := by
  rw [searchBarberT0, checkDeriv_append, searchBarber_ok0, Bool.true_and]
  exact searchBarber_tail1

set_option maxRecDepth 100000 in
/-- The formula above, found by the search and checked by the kernel. -/
theorem searchBarber_checks : Derives searchBarberT0 searchBarberF205 :=
  ⟨searchBarber_tail0, by decide +kernel⟩

end Ant.FOL
