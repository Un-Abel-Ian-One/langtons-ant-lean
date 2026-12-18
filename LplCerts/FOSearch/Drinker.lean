/-
A first-order proof found by `tools/fo_search.py`:

    exists x. (P(x) -> forall y. P(y))

A proof for people, following the proof the search found (the derivation
below is a Hilbert proof of the same formula):

    ∃x (P(x) → ∀y P(y)): suppose ∀x ¬(P(x) → ∀y P(y)).
      By ∀x ¬(P(x) → ∀y P(y)) at an arbitrary a: ¬(P(a) → ∀x P(x)); but P(a) → ∀x P(x), a
          contradiction.
        Assume P(a).
        Let b be arbitrary.
        P(b): by ∀x ¬(P(x) → ∀y P(y)) at b.
    This proves ∃x (P(x) → ∀y P(y)).

The derivation is for the checker of `Lpl/FOL.lean`; the kernel checks it in chunks
(`checkDeriv_append`). By `provable_iff_ant` (`Lpl/FOLAnt.lean`) the ant accepts it.
Generated: do not edit.
-/
import Lpl.FOL

namespace Ant.FOL
-- exists x. (P(x) -> forall y. P(y))
-- found by tools/fo_search.py: 135 lines, 177 formulas, checked in 2 chunks

def searchDrinkerF0 : Formula := .atom 1 [0]
def searchDrinkerF1 : Formula := .all searchDrinkerF0
def searchDrinkerF2 : Formula := .imp searchDrinkerF0 searchDrinkerF1
def searchDrinkerF3 : Formula := .neg searchDrinkerF2
def searchDrinkerF4 : Formula := .all searchDrinkerF3
def searchDrinkerF5 : Formula := .imp searchDrinkerF4 searchDrinkerF3
def searchDrinkerF6 : Formula := .atom 1 [1]
def searchDrinkerF7 : Formula := .imp searchDrinkerF6 searchDrinkerF4
def searchDrinkerF8 : Formula := .imp searchDrinkerF4 searchDrinkerF7
def searchDrinkerF9 : Formula := .imp searchDrinkerF6 searchDrinkerF5
def searchDrinkerF10 : Formula := .imp searchDrinkerF5 searchDrinkerF9
def searchDrinkerF11 : Formula := .imp searchDrinkerF4 searchDrinkerF9
def searchDrinkerF12 : Formula := .imp searchDrinkerF9 searchDrinkerF11
def searchDrinkerF13 : Formula := .imp searchDrinkerF6 searchDrinkerF3
def searchDrinkerF14 : Formula := .imp searchDrinkerF7 searchDrinkerF13
def searchDrinkerF15 : Formula := .imp searchDrinkerF9 searchDrinkerF14
def searchDrinkerF16 : Formula := .imp searchDrinkerF4 searchDrinkerF15
def searchDrinkerF17 : Formula := .imp searchDrinkerF15 searchDrinkerF16
def searchDrinkerF18 : Formula := .imp searchDrinkerF4 searchDrinkerF14
def searchDrinkerF19 : Formula := .imp searchDrinkerF11 searchDrinkerF18
def searchDrinkerF20 : Formula := .imp searchDrinkerF16 searchDrinkerF19
def searchDrinkerF21 : Formula := .imp searchDrinkerF4 searchDrinkerF13
def searchDrinkerF22 : Formula := .imp searchDrinkerF8 searchDrinkerF21
def searchDrinkerF23 : Formula := .imp searchDrinkerF18 searchDrinkerF22
def searchDrinkerF24 : Formula := .neg searchDrinkerF0
def searchDrinkerF25 : Formula := .neg searchDrinkerF1
def searchDrinkerF26 : Formula := .imp searchDrinkerF25 searchDrinkerF24
def searchDrinkerF27 : Formula := .imp searchDrinkerF24 searchDrinkerF26
def searchDrinkerF28 : Formula := .imp searchDrinkerF26 searchDrinkerF2
def searchDrinkerF29 : Formula := .imp searchDrinkerF24 searchDrinkerF28
def searchDrinkerF30 : Formula := .imp searchDrinkerF28 searchDrinkerF29
def searchDrinkerF31 : Formula := .imp searchDrinkerF24 searchDrinkerF2
def searchDrinkerF32 : Formula := .imp searchDrinkerF27 searchDrinkerF31
def searchDrinkerF33 : Formula := .imp searchDrinkerF29 searchDrinkerF32
def searchDrinkerF34 : Formula := .neg searchDrinkerF3
def searchDrinkerF35 : Formula := .neg searchDrinkerF34
def searchDrinkerF36 : Formula := .imp searchDrinkerF2 searchDrinkerF35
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
def searchDrinkerF49 : Formula := .imp searchDrinkerF36 searchDrinkerF3
def searchDrinkerF50 : Formula := .imp searchDrinkerF42 searchDrinkerF49
def searchDrinkerF51 : Formula := .imp searchDrinkerF35 searchDrinkerF50
def searchDrinkerF52 : Formula := .imp searchDrinkerF50 searchDrinkerF51
def searchDrinkerF53 : Formula := .imp searchDrinkerF35 searchDrinkerF49
def searchDrinkerF54 : Formula := .imp searchDrinkerF46 searchDrinkerF53
def searchDrinkerF55 : Formula := .imp searchDrinkerF51 searchDrinkerF54
def searchDrinkerF56 : Formula := .imp searchDrinkerF35 searchDrinkerF3
def searchDrinkerF57 : Formula := .imp searchDrinkerF37 searchDrinkerF56
def searchDrinkerF58 : Formula := .imp searchDrinkerF53 searchDrinkerF57
def searchDrinkerF59 : Formula := .imp searchDrinkerF2 searchDrinkerF34
def searchDrinkerF60 : Formula := .imp searchDrinkerF56 searchDrinkerF59
def searchDrinkerF61 : Formula := .imp searchDrinkerF24 searchDrinkerF59
def searchDrinkerF62 : Formula := .imp searchDrinkerF59 searchDrinkerF61
def searchDrinkerF63 : Formula := .imp searchDrinkerF24 searchDrinkerF34
def searchDrinkerF64 : Formula := .imp searchDrinkerF31 searchDrinkerF63
def searchDrinkerF65 : Formula := .imp searchDrinkerF61 searchDrinkerF64
def searchDrinkerF66 : Formula := .imp searchDrinkerF3 searchDrinkerF0
def searchDrinkerF67 : Formula := .imp searchDrinkerF63 searchDrinkerF66
def searchDrinkerF68 : Formula := .imp searchDrinkerF6 searchDrinkerF66
def searchDrinkerF69 : Formula := .imp searchDrinkerF66 searchDrinkerF68
def searchDrinkerF70 : Formula := .imp searchDrinkerF4 searchDrinkerF68
def searchDrinkerF71 : Formula := .imp searchDrinkerF68 searchDrinkerF70
def searchDrinkerF72 : Formula := .imp searchDrinkerF6 searchDrinkerF0
def searchDrinkerF73 : Formula := .imp searchDrinkerF13 searchDrinkerF72
def searchDrinkerF74 : Formula := .imp searchDrinkerF68 searchDrinkerF73
def searchDrinkerF75 : Formula := .imp searchDrinkerF4 searchDrinkerF74
def searchDrinkerF76 : Formula := .imp searchDrinkerF74 searchDrinkerF75
def searchDrinkerF77 : Formula := .imp searchDrinkerF4 searchDrinkerF73
def searchDrinkerF78 : Formula := .imp searchDrinkerF70 searchDrinkerF77
def searchDrinkerF79 : Formula := .imp searchDrinkerF75 searchDrinkerF78
def searchDrinkerF80 : Formula := .imp searchDrinkerF4 searchDrinkerF72
def searchDrinkerF81 : Formula := .imp searchDrinkerF21 searchDrinkerF80
def searchDrinkerF82 : Formula := .imp searchDrinkerF77 searchDrinkerF81
def searchDrinkerF83 : Formula := .all searchDrinkerF80
def searchDrinkerF84 : Formula := .all searchDrinkerF72
def searchDrinkerF85 : Formula := .imp searchDrinkerF4 searchDrinkerF84
def searchDrinkerF86 : Formula := .imp searchDrinkerF83 searchDrinkerF85
def searchDrinkerF87 : Formula := .imp searchDrinkerF84 searchDrinkerF2
def searchDrinkerF88 : Formula := .imp searchDrinkerF4 searchDrinkerF87
def searchDrinkerF89 : Formula := .imp searchDrinkerF87 searchDrinkerF88
def searchDrinkerF90 : Formula := .imp searchDrinkerF4 searchDrinkerF2
def searchDrinkerF91 : Formula := .imp searchDrinkerF85 searchDrinkerF90
def searchDrinkerF92 : Formula := .imp searchDrinkerF88 searchDrinkerF91
def searchDrinkerF93 : Formula := .imp searchDrinkerF83 searchDrinkerF91
def searchDrinkerF94 : Formula := .imp searchDrinkerF91 searchDrinkerF93
def searchDrinkerF95 : Formula := .imp searchDrinkerF83 searchDrinkerF90
def searchDrinkerF96 : Formula := .imp searchDrinkerF86 searchDrinkerF95
def searchDrinkerF97 : Formula := .imp searchDrinkerF93 searchDrinkerF96
def searchDrinkerF98 : Formula := .atom 0 []
def searchDrinkerF99 : Formula := .imp searchDrinkerF98 searchDrinkerF98
def searchDrinkerF100 : Formula := .neg searchDrinkerF99
def searchDrinkerF101 : Formula := .neg searchDrinkerF100
def searchDrinkerF102 : Formula := .imp searchDrinkerF101 searchDrinkerF3
def searchDrinkerF103 : Formula := .imp searchDrinkerF3 searchDrinkerF102
def searchDrinkerF104 : Formula := .imp searchDrinkerF2 searchDrinkerF100
def searchDrinkerF105 : Formula := .imp searchDrinkerF102 searchDrinkerF104
def searchDrinkerF106 : Formula := .imp searchDrinkerF3 searchDrinkerF105
def searchDrinkerF107 : Formula := .imp searchDrinkerF105 searchDrinkerF106
def searchDrinkerF108 : Formula := .imp searchDrinkerF3 searchDrinkerF104
def searchDrinkerF109 : Formula := .imp searchDrinkerF103 searchDrinkerF108
def searchDrinkerF110 : Formula := .imp searchDrinkerF106 searchDrinkerF109
def searchDrinkerF111 : Formula := .imp searchDrinkerF4 searchDrinkerF108
def searchDrinkerF112 : Formula := .imp searchDrinkerF108 searchDrinkerF111
def searchDrinkerF113 : Formula := .imp searchDrinkerF4 searchDrinkerF104
def searchDrinkerF114 : Formula := .imp searchDrinkerF5 searchDrinkerF113
def searchDrinkerF115 : Formula := .imp searchDrinkerF111 searchDrinkerF114
def searchDrinkerF116 : Formula := .imp searchDrinkerF4 searchDrinkerF100
def searchDrinkerF117 : Formula := .imp searchDrinkerF90 searchDrinkerF116
def searchDrinkerF118 : Formula := .imp searchDrinkerF113 searchDrinkerF117
def searchDrinkerF119 : Formula := .neg searchDrinkerF4
def searchDrinkerF120 : Formula := .neg searchDrinkerF119
def searchDrinkerF121 : Formula := .imp searchDrinkerF120 searchDrinkerF116
def searchDrinkerF122 : Formula := .imp searchDrinkerF116 searchDrinkerF121
def searchDrinkerF123 : Formula := .imp searchDrinkerF4 searchDrinkerF120
def searchDrinkerF124 : Formula := .imp searchDrinkerF120 searchDrinkerF123
def searchDrinkerF125 : Formula := .neg searchDrinkerF123
def searchDrinkerF126 : Formula := .neg searchDrinkerF125
def searchDrinkerF127 : Formula := .imp searchDrinkerF126 searchDrinkerF120
def searchDrinkerF128 : Formula := .imp searchDrinkerF120 searchDrinkerF127
def searchDrinkerF129 : Formula := .imp searchDrinkerF119 searchDrinkerF125
def searchDrinkerF130 : Formula := .imp searchDrinkerF127 searchDrinkerF129
def searchDrinkerF131 : Formula := .imp searchDrinkerF120 searchDrinkerF130
def searchDrinkerF132 : Formula := .imp searchDrinkerF130 searchDrinkerF131
def searchDrinkerF133 : Formula := .imp searchDrinkerF120 searchDrinkerF129
def searchDrinkerF134 : Formula := .imp searchDrinkerF128 searchDrinkerF133
def searchDrinkerF135 : Formula := .imp searchDrinkerF131 searchDrinkerF134
def searchDrinkerF136 : Formula := .imp searchDrinkerF123 searchDrinkerF4
def searchDrinkerF137 : Formula := .imp searchDrinkerF129 searchDrinkerF136
def searchDrinkerF138 : Formula := .imp searchDrinkerF120 searchDrinkerF137
def searchDrinkerF139 : Formula := .imp searchDrinkerF137 searchDrinkerF138
def searchDrinkerF140 : Formula := .imp searchDrinkerF120 searchDrinkerF136
def searchDrinkerF141 : Formula := .imp searchDrinkerF133 searchDrinkerF140
def searchDrinkerF142 : Formula := .imp searchDrinkerF138 searchDrinkerF141
def searchDrinkerF143 : Formula := .imp searchDrinkerF120 searchDrinkerF4
def searchDrinkerF144 : Formula := .imp searchDrinkerF124 searchDrinkerF143
def searchDrinkerF145 : Formula := .imp searchDrinkerF140 searchDrinkerF144
def searchDrinkerF146 : Formula := .imp searchDrinkerF116 searchDrinkerF143
def searchDrinkerF147 : Formula := .imp searchDrinkerF143 searchDrinkerF146
def searchDrinkerF148 : Formula := .imp searchDrinkerF120 searchDrinkerF100
def searchDrinkerF149 : Formula := .imp searchDrinkerF143 searchDrinkerF148
def searchDrinkerF150 : Formula := .imp searchDrinkerF121 searchDrinkerF149
def searchDrinkerF151 : Formula := .imp searchDrinkerF116 searchDrinkerF150
def searchDrinkerF152 : Formula := .imp searchDrinkerF150 searchDrinkerF151
def searchDrinkerF153 : Formula := .imp searchDrinkerF116 searchDrinkerF149
def searchDrinkerF154 : Formula := .imp searchDrinkerF122 searchDrinkerF153
def searchDrinkerF155 : Formula := .imp searchDrinkerF151 searchDrinkerF154
def searchDrinkerF156 : Formula := .imp searchDrinkerF116 searchDrinkerF148
def searchDrinkerF157 : Formula := .imp searchDrinkerF146 searchDrinkerF156
def searchDrinkerF158 : Formula := .imp searchDrinkerF153 searchDrinkerF157
def searchDrinkerF159 : Formula := .imp searchDrinkerF119 searchDrinkerF98
def searchDrinkerF160 : Formula := .imp searchDrinkerF98 searchDrinkerF159
def searchDrinkerF161 : Formula := .imp searchDrinkerF159 searchDrinkerF98
def searchDrinkerF162 : Formula := .imp searchDrinkerF98 searchDrinkerF161
def searchDrinkerF163 : Formula := .imp searchDrinkerF160 searchDrinkerF99
def searchDrinkerF164 : Formula := .imp searchDrinkerF162 searchDrinkerF163
def searchDrinkerF165 : Formula := .imp searchDrinkerF148 searchDrinkerF99
def searchDrinkerF166 : Formula := .imp searchDrinkerF99 searchDrinkerF165
def searchDrinkerF167 : Formula := .imp searchDrinkerF99 searchDrinkerF119
def searchDrinkerF168 : Formula := .imp searchDrinkerF148 searchDrinkerF167
def searchDrinkerF169 : Formula := .imp searchDrinkerF148 searchDrinkerF119
def searchDrinkerF170 : Formula := .imp searchDrinkerF165 searchDrinkerF169
def searchDrinkerF171 : Formula := .imp searchDrinkerF168 searchDrinkerF170
def searchDrinkerF172 : Formula := .imp searchDrinkerF116 searchDrinkerF169
def searchDrinkerF173 : Formula := .imp searchDrinkerF169 searchDrinkerF172
def searchDrinkerF174 : Formula := .imp searchDrinkerF116 searchDrinkerF119
def searchDrinkerF175 : Formula := .imp searchDrinkerF156 searchDrinkerF174
def searchDrinkerF176 : Formula := .imp searchDrinkerF172 searchDrinkerF175

set_option maxRecDepth 100000 in
def searchDrinkerC0 : List (Formula × Just) := [
  (searchDrinkerF5, .allE searchDrinkerF3 0),
  (searchDrinkerF8, .prop 0 searchDrinkerF4 searchDrinkerF6 searchDrinkerF4),
  (searchDrinkerF10, .prop 0 searchDrinkerF5 searchDrinkerF6 searchDrinkerF5),
  (searchDrinkerF9, .mp 0 2),
  (searchDrinkerF12, .prop 0 searchDrinkerF9 searchDrinkerF4 searchDrinkerF9),
  (searchDrinkerF11, .mp 3 4),
  (searchDrinkerF15, .prop 1 searchDrinkerF6 searchDrinkerF4 searchDrinkerF3),
  (searchDrinkerF17, .prop 0 searchDrinkerF15 searchDrinkerF4 searchDrinkerF15),
  (searchDrinkerF16, .mp 6 7),
  (searchDrinkerF20, .prop 1 searchDrinkerF4 searchDrinkerF9 searchDrinkerF14),
  (searchDrinkerF19, .mp 8 9),
  (searchDrinkerF18, .mp 5 10),
  (searchDrinkerF23, .prop 1 searchDrinkerF4 searchDrinkerF7 searchDrinkerF13),
  (searchDrinkerF22, .mp 11 12),
  (searchDrinkerF21, .mp 1 13),
  (searchDrinkerF27, .prop 0 searchDrinkerF24 searchDrinkerF25 searchDrinkerF0),
  (searchDrinkerF28, .prop 2 searchDrinkerF0 searchDrinkerF1 searchDrinkerF0),
  (searchDrinkerF30, .prop 0 searchDrinkerF28 searchDrinkerF24 searchDrinkerF0),
  (searchDrinkerF29, .mp 16 17),
  (searchDrinkerF33, .prop 1 searchDrinkerF24 searchDrinkerF26 searchDrinkerF2),
  (searchDrinkerF32, .mp 18 19),
  (searchDrinkerF31, .mp 15 20),
  (searchDrinkerF37, .prop 0 searchDrinkerF35 searchDrinkerF2 searchDrinkerF2),
  (searchDrinkerF41, .prop 0 searchDrinkerF35 searchDrinkerF39 searchDrinkerF2),
  (searchDrinkerF43, .prop 2 searchDrinkerF34 searchDrinkerF38 searchDrinkerF2),
  (searchDrinkerF45, .prop 0 searchDrinkerF43 searchDrinkerF35 searchDrinkerF2),
  (searchDrinkerF44, .mp 24 25),
  (searchDrinkerF48, .prop 1 searchDrinkerF35 searchDrinkerF40 searchDrinkerF42),
  (searchDrinkerF47, .mp 26 27),
  (searchDrinkerF46, .mp 23 28),
  (searchDrinkerF50, .prop 2 searchDrinkerF36 searchDrinkerF3 searchDrinkerF2),
  (searchDrinkerF52, .prop 0 searchDrinkerF50 searchDrinkerF35 searchDrinkerF2),
  (searchDrinkerF51, .mp 30 31),
  (searchDrinkerF55, .prop 1 searchDrinkerF35 searchDrinkerF42 searchDrinkerF49),
  (searchDrinkerF54, .mp 32 33),
  (searchDrinkerF53, .mp 29 34),
  (searchDrinkerF58, .prop 1 searchDrinkerF35 searchDrinkerF36 searchDrinkerF3),
  (searchDrinkerF57, .mp 35 36),
  (searchDrinkerF56, .mp 22 37),
  (searchDrinkerF60, .prop 2 searchDrinkerF2 searchDrinkerF34 searchDrinkerF2),
  (searchDrinkerF59, .mp 38 39),
  (searchDrinkerF62, .prop 0 searchDrinkerF59 searchDrinkerF24 searchDrinkerF59),
  (searchDrinkerF61, .mp 40 41),
  (searchDrinkerF65, .prop 1 searchDrinkerF24 searchDrinkerF2 searchDrinkerF34),
  (searchDrinkerF64, .mp 42 43),
  (searchDrinkerF63, .mp 21 44),
  (searchDrinkerF67, .prop 2 searchDrinkerF3 searchDrinkerF0 searchDrinkerF3),
  (searchDrinkerF66, .mp 45 46),
  (searchDrinkerF69, .prop 0 searchDrinkerF66 searchDrinkerF6 searchDrinkerF66),
  (searchDrinkerF68, .mp 47 48),
  (searchDrinkerF71, .prop 0 searchDrinkerF68 searchDrinkerF4 searchDrinkerF68),
  (searchDrinkerF70, .mp 49 50),
  (searchDrinkerF74, .prop 1 searchDrinkerF6 searchDrinkerF3 searchDrinkerF0),
  (searchDrinkerF76, .prop 0 searchDrinkerF74 searchDrinkerF4 searchDrinkerF74),
  (searchDrinkerF75, .mp 52 53),
  (searchDrinkerF79, .prop 1 searchDrinkerF4 searchDrinkerF68 searchDrinkerF73),
  (searchDrinkerF78, .mp 54 55),
  (searchDrinkerF77, .mp 51 56),
  (searchDrinkerF82, .prop 1 searchDrinkerF4 searchDrinkerF13 searchDrinkerF72),
  (searchDrinkerF81, .mp 57 58),
  (searchDrinkerF80, .mp 14 59),
  (searchDrinkerF83, .gen 60),
  (searchDrinkerF86, .allD searchDrinkerF4 searchDrinkerF72),
  (searchDrinkerF87, .allD searchDrinkerF0 searchDrinkerF0),
  (searchDrinkerF89, .prop 0 searchDrinkerF87 searchDrinkerF4 searchDrinkerF87),
  (searchDrinkerF88, .mp 63 64),
  (searchDrinkerF92, .prop 1 searchDrinkerF4 searchDrinkerF84 searchDrinkerF2),
  (searchDrinkerF91, .mp 65 66),
  (searchDrinkerF94, .prop 0 searchDrinkerF91 searchDrinkerF83 searchDrinkerF91),
  (searchDrinkerF93, .mp 67 68),
  (searchDrinkerF97, .prop 1 searchDrinkerF83 searchDrinkerF85 searchDrinkerF90),
  (searchDrinkerF96, .mp 69 70),
  (searchDrinkerF95, .mp 62 71),
  (searchDrinkerF90, .mp 61 72),
  (searchDrinkerF103, .prop 0 searchDrinkerF3 searchDrinkerF101 searchDrinkerF2),
  (searchDrinkerF105, .prop 2 searchDrinkerF2 searchDrinkerF100 searchDrinkerF2),
  (searchDrinkerF107, .prop 0 searchDrinkerF105 searchDrinkerF3 searchDrinkerF2),
  (searchDrinkerF106, .mp 75 76),
  (searchDrinkerF110, .prop 1 searchDrinkerF3 searchDrinkerF102 searchDrinkerF104),
  (searchDrinkerF109, .mp 77 78),
  (searchDrinkerF108, .mp 74 79),
  (searchDrinkerF112, .prop 0 searchDrinkerF108 searchDrinkerF4 searchDrinkerF108),
  (searchDrinkerF111, .mp 80 81),
  (searchDrinkerF115, .prop 1 searchDrinkerF4 searchDrinkerF3 searchDrinkerF104),
  (searchDrinkerF114, .mp 82 83),
  (searchDrinkerF113, .mp 0 84),
  (searchDrinkerF118, .prop 1 searchDrinkerF4 searchDrinkerF2 searchDrinkerF100),
  (searchDrinkerF117, .mp 85 86),
  (searchDrinkerF116, .mp 73 87),
  (searchDrinkerF122, .prop 0 searchDrinkerF116 searchDrinkerF120 searchDrinkerF116),
  (searchDrinkerF124, .prop 0 searchDrinkerF120 searchDrinkerF4 searchDrinkerF4),
  (searchDrinkerF128, .prop 0 searchDrinkerF120 searchDrinkerF126 searchDrinkerF4),
  (searchDrinkerF130, .prop 2 searchDrinkerF119 searchDrinkerF125 searchDrinkerF4),
  (searchDrinkerF132, .prop 0 searchDrinkerF130 searchDrinkerF120 searchDrinkerF4),
  (searchDrinkerF131, .mp 92 93),
  (searchDrinkerF135, .prop 1 searchDrinkerF120 searchDrinkerF127 searchDrinkerF129),
  (searchDrinkerF134, .mp 94 95),
  (searchDrinkerF133, .mp 91 96),
  (searchDrinkerF137, .prop 2 searchDrinkerF123 searchDrinkerF4 searchDrinkerF4),
  (searchDrinkerF139, .prop 0 searchDrinkerF137 searchDrinkerF120 searchDrinkerF4)]

set_option maxRecDepth 100000 in
def searchDrinkerC1 : List (Formula × Just) := [
  (searchDrinkerF138, .mp 98 99),
  (searchDrinkerF142, .prop 1 searchDrinkerF120 searchDrinkerF129 searchDrinkerF136),
  (searchDrinkerF141, .mp 100 101),
  (searchDrinkerF140, .mp 97 102),
  (searchDrinkerF145, .prop 1 searchDrinkerF120 searchDrinkerF123 searchDrinkerF4),
  (searchDrinkerF144, .mp 103 104),
  (searchDrinkerF143, .mp 90 105),
  (searchDrinkerF147, .prop 0 searchDrinkerF143 searchDrinkerF116 searchDrinkerF143),
  (searchDrinkerF146, .mp 106 107),
  (searchDrinkerF150, .prop 1 searchDrinkerF120 searchDrinkerF4 searchDrinkerF100),
  (searchDrinkerF152, .prop 0 searchDrinkerF150 searchDrinkerF116 searchDrinkerF150),
  (searchDrinkerF151, .mp 109 110),
  (searchDrinkerF155, .prop 1 searchDrinkerF116 searchDrinkerF121 searchDrinkerF149),
  (searchDrinkerF154, .mp 111 112),
  (searchDrinkerF153, .mp 89 113),
  (searchDrinkerF158, .prop 1 searchDrinkerF116 searchDrinkerF143 searchDrinkerF148),
  (searchDrinkerF157, .mp 114 115),
  (searchDrinkerF156, .mp 108 116),
  (searchDrinkerF160, .prop 0 searchDrinkerF98 searchDrinkerF119 searchDrinkerF119),
  (searchDrinkerF162, .prop 0 searchDrinkerF98 searchDrinkerF159 searchDrinkerF119),
  (searchDrinkerF164, .prop 1 searchDrinkerF98 searchDrinkerF159 searchDrinkerF98),
  (searchDrinkerF163, .mp 119 120),
  (searchDrinkerF99, .mp 118 121),
  (searchDrinkerF166, .prop 0 searchDrinkerF99 searchDrinkerF148 searchDrinkerF119),
  (searchDrinkerF165, .mp 122 123),
  (searchDrinkerF168, .prop 2 searchDrinkerF99 searchDrinkerF119 searchDrinkerF119),
  (searchDrinkerF171, .prop 1 searchDrinkerF148 searchDrinkerF99 searchDrinkerF119),
  (searchDrinkerF170, .mp 125 126),
  (searchDrinkerF169, .mp 124 127),
  (searchDrinkerF173, .prop 0 searchDrinkerF169 searchDrinkerF116 searchDrinkerF169),
  (searchDrinkerF172, .mp 128 129),
  (searchDrinkerF176, .prop 1 searchDrinkerF116 searchDrinkerF148 searchDrinkerF119),
  (searchDrinkerF175, .mp 130 131),
  (searchDrinkerF174, .mp 117 132),
  (searchDrinkerF119, .mp 88 133)]

def searchDrinkerP0 : List Formula := []
def searchDrinkerP1 : List Formula := searchDrinkerP0 ++ searchDrinkerC0.map Prod.fst

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok0 : checkDeriv searchDrinkerP0 searchDrinkerC0 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 35 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchDrinker_ok1 : checkDeriv searchDrinkerP1 searchDrinkerC1 = true := by decide +kernel

def searchDrinkerT1 : List (Formula × Just) := searchDrinkerC1
def searchDrinkerT0 : List (Formula × Just) := searchDrinkerC0 ++ searchDrinkerT1

theorem searchDrinker_tail1 : checkDeriv searchDrinkerP1 searchDrinkerT1 = true := searchDrinker_ok1
theorem searchDrinker_tail0 : checkDeriv searchDrinkerP0 searchDrinkerT0 = true := by
  rw [searchDrinkerT0, checkDeriv_append, searchDrinker_ok0, Bool.true_and]
  exact searchDrinker_tail1

set_option maxRecDepth 100000 in
/-- The formula above, found by the search and checked by the kernel. -/
theorem searchDrinker_checks : Derives searchDrinkerT0 searchDrinkerF119 :=
  ⟨searchDrinker_tail0, by decide +kernel⟩

end Ant.FOL
