/-
A first-order proof found by `tools/fo_search.py`:

    (forall x. (p | F(x))) <-> (p | forall x. F(x))

A proof for people, following the proof the search found (the derivation
below is a Hilbert proof of the same formula):

    We show (∀x (¬p → F(x))) ↔ (¬p → ∀x F(x)). Suppose not: not both (∀x (¬p → F(x))) → ¬p → ∀x F(x)
        and (¬p → ∀x F(x)) → ∀x (¬p → F(x)).
    By ((∀x (¬p → F(x))) → ¬p → ∀x F(x)) → ¬((¬p → ∀x F(x)) → ∀x (¬p → F(x))), ¬((∀x (¬p → F(x))) →
        ¬p → ∀x F(x)) or ¬((¬p → ∀x F(x)) → ∀x (¬p → F(x))).
    Case ¬((∀x (¬p → F(x))) → ¬p → ∀x F(x)):
      From ¬((∀x (¬p → F(x))) → ¬p → ∀x F(x)): ∀x (¬p → F(x)) and ¬(¬p → ∀x F(x)).
      From ¬(¬p → ∀x F(x)): ¬p and ¬∀x F(x).
      From ¬∀x F(x), take a with ¬F(a).
      Taking a in ∀x (¬p → F(x)): ¬p → F(a).
      From ¬p and ¬p → F(a): F(a).
      This contradicts ¬F(a).
    Case ¬((¬p → ∀x F(x)) → ∀x (¬p → F(x))):
      From ¬((¬p → ∀x F(x)) → ∀x (¬p → F(x))): ¬p → ∀x F(x) and ¬∀x (¬p → F(x)).
      From ¬∀x (¬p → F(x)), take a with ¬(¬p → F(a)).
      From ¬(¬p → F(a)): ¬p and ¬F(a).
      From ¬p and ¬p → ∀x F(x): ∀x F(x).
      Taking a in ∀x F(x): F(a).
      This contradicts ¬F(a).
    This proves (∀x (¬p → F(x))) ↔ (¬p → ∀x F(x)).

The derivation is for the checker of `Lpl/FOL.lean`; the kernel checks it in chunks
(`checkDeriv_append`). By `provable_iff_ant` (`Lpl/FOLAnt.lean`) the ant accepts it.
Generated: do not edit.
-/
import Lpl.FOL

namespace Ant.FOL
-- (forall x. (p | F(x))) <-> (p | forall x. F(x))
-- found by tools/fo_search.py: 126 lines, 165 formulas, checked in 2 chunks

def searchP23F0 : Formula := .atom 1 []
def searchP23F1 : Formula := .neg searchP23F0
def searchP23F2 : Formula := .atom 2 [0]
def searchP23F3 : Formula := .imp searchP23F1 searchP23F2
def searchP23F4 : Formula := .all searchP23F3
def searchP23F5 : Formula := .all searchP23F2
def searchP23F6 : Formula := .imp searchP23F1 searchP23F5
def searchP23F7 : Formula := .imp searchP23F4 searchP23F6
def searchP23F8 : Formula := .imp searchP23F5 searchP23F2
def searchP23F9 : Formula := .imp searchP23F1 searchP23F8
def searchP23F10 : Formula := .imp searchP23F8 searchP23F9
def searchP23F11 : Formula := .imp searchP23F6 searchP23F3
def searchP23F12 : Formula := .imp searchP23F9 searchP23F11
def searchP23F13 : Formula := .imp searchP23F8 searchP23F12
def searchP23F14 : Formula := .imp searchP23F12 searchP23F13
def searchP23F15 : Formula := .imp searchP23F8 searchP23F11
def searchP23F16 : Formula := .imp searchP23F10 searchP23F15
def searchP23F17 : Formula := .imp searchP23F13 searchP23F16
def searchP23F18 : Formula := .all searchP23F11
def searchP23F19 : Formula := .imp searchP23F6 searchP23F4
def searchP23F20 : Formula := .imp searchP23F18 searchP23F19
def searchP23F21 : Formula := .neg searchP23F19
def searchP23F22 : Formula := .imp searchP23F7 searchP23F21
def searchP23F23 : Formula := .imp searchP23F22 searchP23F7
def searchP23F24 : Formula := .imp searchP23F7 searchP23F23
def searchP23F25 : Formula := .imp searchP23F19 searchP23F23
def searchP23F26 : Formula := .imp searchP23F23 searchP23F25
def searchP23F27 : Formula := .imp searchP23F7 searchP23F26
def searchP23F28 : Formula := .imp searchP23F26 searchP23F27
def searchP23F29 : Formula := .imp searchP23F7 searchP23F25
def searchP23F30 : Formula := .imp searchP23F24 searchP23F29
def searchP23F31 : Formula := .imp searchP23F27 searchP23F30
def searchP23F32 : Formula := .neg searchP23F22
def searchP23F33 : Formula := .neg searchP23F32
def searchP23F34 : Formula := .imp searchP23F22 searchP23F33
def searchP23F35 : Formula := .imp searchP23F34 searchP23F22
def searchP23F36 : Formula := .imp searchP23F22 searchP23F35
def searchP23F37 : Formula := .imp searchP23F35 searchP23F22
def searchP23F38 : Formula := .imp searchP23F22 searchP23F37
def searchP23F39 : Formula := .imp searchP23F22 searchP23F22
def searchP23F40 : Formula := .imp searchP23F36 searchP23F39
def searchP23F41 : Formula := .imp searchP23F38 searchP23F40
def searchP23F42 : Formula := .imp searchP23F22 searchP23F21
def searchP23F43 : Formula := .imp searchP23F23 searchP23F42
def searchP23F44 : Formula := .imp searchP23F39 searchP23F43
def searchP23F45 : Formula := .imp searchP23F19 searchP23F43
def searchP23F46 : Formula := .imp searchP23F43 searchP23F45
def searchP23F47 : Formula := .imp searchP23F19 searchP23F42
def searchP23F48 : Formula := .imp searchP23F25 searchP23F47
def searchP23F49 : Formula := .imp searchP23F45 searchP23F48
def searchP23F50 : Formula := .imp searchP23F7 searchP23F48
def searchP23F51 : Formula := .imp searchP23F48 searchP23F50
def searchP23F52 : Formula := .imp searchP23F7 searchP23F47
def searchP23F53 : Formula := .imp searchP23F29 searchP23F52
def searchP23F54 : Formula := .imp searchP23F50 searchP23F53
def searchP23F55 : Formula := .imp searchP23F21 searchP23F19
def searchP23F56 : Formula := .imp searchP23F19 searchP23F55
def searchP23F57 : Formula := .atom 0 []
def searchP23F58 : Formula := .imp searchP23F57 searchP23F57
def searchP23F59 : Formula := .neg searchP23F58
def searchP23F60 : Formula := .neg searchP23F59
def searchP23F61 : Formula := .imp searchP23F60 searchP23F21
def searchP23F62 : Formula := .imp searchP23F21 searchP23F61
def searchP23F63 : Formula := .imp searchP23F19 searchP23F59
def searchP23F64 : Formula := .imp searchP23F61 searchP23F63
def searchP23F65 : Formula := .imp searchP23F21 searchP23F64
def searchP23F66 : Formula := .imp searchP23F64 searchP23F65
def searchP23F67 : Formula := .imp searchP23F21 searchP23F63
def searchP23F68 : Formula := .imp searchP23F62 searchP23F67
def searchP23F69 : Formula := .imp searchP23F65 searchP23F68
def searchP23F70 : Formula := .imp searchP23F21 searchP23F59
def searchP23F71 : Formula := .imp searchP23F55 searchP23F70
def searchP23F72 : Formula := .imp searchP23F67 searchP23F71
def searchP23F73 : Formula := .imp searchP23F19 searchP23F71
def searchP23F74 : Formula := .imp searchP23F71 searchP23F73
def searchP23F75 : Formula := .imp searchP23F19 searchP23F70
def searchP23F76 : Formula := .imp searchP23F56 searchP23F75
def searchP23F77 : Formula := .imp searchP23F73 searchP23F76
def searchP23F78 : Formula := .imp searchP23F22 searchP23F70
def searchP23F79 : Formula := .imp searchP23F70 searchP23F78
def searchP23F80 : Formula := .imp searchP23F19 searchP23F79
def searchP23F81 : Formula := .imp searchP23F79 searchP23F80
def searchP23F82 : Formula := .imp searchP23F19 searchP23F78
def searchP23F83 : Formula := .imp searchP23F75 searchP23F82
def searchP23F84 : Formula := .imp searchP23F80 searchP23F83
def searchP23F85 : Formula := .imp searchP23F22 searchP23F59
def searchP23F86 : Formula := .imp searchP23F42 searchP23F85
def searchP23F87 : Formula := .imp searchP23F78 searchP23F86
def searchP23F88 : Formula := .imp searchP23F19 searchP23F87
def searchP23F89 : Formula := .imp searchP23F87 searchP23F88
def searchP23F90 : Formula := .imp searchP23F19 searchP23F86
def searchP23F91 : Formula := .imp searchP23F82 searchP23F90
def searchP23F92 : Formula := .imp searchP23F88 searchP23F91
def searchP23F93 : Formula := .imp searchP23F19 searchP23F85
def searchP23F94 : Formula := .imp searchP23F47 searchP23F93
def searchP23F95 : Formula := .imp searchP23F90 searchP23F94
def searchP23F96 : Formula := .imp searchP23F7 searchP23F94
def searchP23F97 : Formula := .imp searchP23F94 searchP23F96
def searchP23F98 : Formula := .imp searchP23F7 searchP23F93
def searchP23F99 : Formula := .imp searchP23F52 searchP23F98
def searchP23F100 : Formula := .imp searchP23F96 searchP23F99
def searchP23F101 : Formula := .imp searchP23F33 searchP23F34
def searchP23F102 : Formula := .neg searchP23F34
def searchP23F103 : Formula := .neg searchP23F102
def searchP23F104 : Formula := .imp searchP23F103 searchP23F33
def searchP23F105 : Formula := .imp searchP23F33 searchP23F104
def searchP23F106 : Formula := .imp searchP23F32 searchP23F102
def searchP23F107 : Formula := .imp searchP23F104 searchP23F106
def searchP23F108 : Formula := .imp searchP23F33 searchP23F107
def searchP23F109 : Formula := .imp searchP23F107 searchP23F108
def searchP23F110 : Formula := .imp searchP23F33 searchP23F106
def searchP23F111 : Formula := .imp searchP23F105 searchP23F110
def searchP23F112 : Formula := .imp searchP23F108 searchP23F111
def searchP23F113 : Formula := .imp searchP23F106 searchP23F35
def searchP23F114 : Formula := .imp searchP23F33 searchP23F113
def searchP23F115 : Formula := .imp searchP23F113 searchP23F114
def searchP23F116 : Formula := .imp searchP23F33 searchP23F35
def searchP23F117 : Formula := .imp searchP23F110 searchP23F116
def searchP23F118 : Formula := .imp searchP23F114 searchP23F117
def searchP23F119 : Formula := .imp searchP23F33 searchP23F22
def searchP23F120 : Formula := .imp searchP23F101 searchP23F119
def searchP23F121 : Formula := .imp searchP23F116 searchP23F120
def searchP23F122 : Formula := .imp searchP23F85 searchP23F119
def searchP23F123 : Formula := .imp searchP23F119 searchP23F122
def searchP23F124 : Formula := .imp searchP23F33 searchP23F85
def searchP23F125 : Formula := .imp searchP23F85 searchP23F124
def searchP23F126 : Formula := .imp searchP23F33 searchP23F59
def searchP23F127 : Formula := .imp searchP23F119 searchP23F126
def searchP23F128 : Formula := .imp searchP23F124 searchP23F127
def searchP23F129 : Formula := .imp searchP23F85 searchP23F128
def searchP23F130 : Formula := .imp searchP23F128 searchP23F129
def searchP23F131 : Formula := .imp searchP23F85 searchP23F127
def searchP23F132 : Formula := .imp searchP23F125 searchP23F131
def searchP23F133 : Formula := .imp searchP23F129 searchP23F132
def searchP23F134 : Formula := .imp searchP23F85 searchP23F126
def searchP23F135 : Formula := .imp searchP23F122 searchP23F134
def searchP23F136 : Formula := .imp searchP23F131 searchP23F135
def searchP23F137 : Formula := .imp searchP23F32 searchP23F57
def searchP23F138 : Formula := .imp searchP23F57 searchP23F137
def searchP23F139 : Formula := .imp searchP23F137 searchP23F57
def searchP23F140 : Formula := .imp searchP23F57 searchP23F139
def searchP23F141 : Formula := .imp searchP23F138 searchP23F58
def searchP23F142 : Formula := .imp searchP23F140 searchP23F141
def searchP23F143 : Formula := .imp searchP23F126 searchP23F58
def searchP23F144 : Formula := .imp searchP23F58 searchP23F143
def searchP23F145 : Formula := .imp searchP23F58 searchP23F32
def searchP23F146 : Formula := .imp searchP23F126 searchP23F145
def searchP23F147 : Formula := .imp searchP23F126 searchP23F32
def searchP23F148 : Formula := .imp searchP23F143 searchP23F147
def searchP23F149 : Formula := .imp searchP23F146 searchP23F148
def searchP23F150 : Formula := .imp searchP23F85 searchP23F147
def searchP23F151 : Formula := .imp searchP23F147 searchP23F150
def searchP23F152 : Formula := .imp searchP23F85 searchP23F32
def searchP23F153 : Formula := .imp searchP23F134 searchP23F152
def searchP23F154 : Formula := .imp searchP23F150 searchP23F153
def searchP23F155 : Formula := .imp searchP23F19 searchP23F152
def searchP23F156 : Formula := .imp searchP23F152 searchP23F155
def searchP23F157 : Formula := .imp searchP23F19 searchP23F32
def searchP23F158 : Formula := .imp searchP23F93 searchP23F157
def searchP23F159 : Formula := .imp searchP23F155 searchP23F158
def searchP23F160 : Formula := .imp searchP23F7 searchP23F158
def searchP23F161 : Formula := .imp searchP23F158 searchP23F160
def searchP23F162 : Formula := .imp searchP23F7 searchP23F157
def searchP23F163 : Formula := .imp searchP23F98 searchP23F162
def searchP23F164 : Formula := .imp searchP23F160 searchP23F163

set_option maxRecDepth 100000 in
def searchP23C0 : List (Formula × Just) := [
  (searchP23F7, .allD searchP23F1 searchP23F2),
  (searchP23F8, .allE searchP23F2 0),
  (searchP23F10, .prop 0 searchP23F8 searchP23F1 searchP23F0),
  (searchP23F12, .prop 1 searchP23F1 searchP23F5 searchP23F2),
  (searchP23F14, .prop 0 searchP23F12 searchP23F8 searchP23F0),
  (searchP23F13, .mp 3 4),
  (searchP23F17, .prop 1 searchP23F8 searchP23F9 searchP23F11),
  (searchP23F16, .mp 5 6),
  (searchP23F15, .mp 2 7),
  (searchP23F11, .mp 1 8),
  (searchP23F18, .gen 9),
  (searchP23F20, .allD searchP23F6 searchP23F3),
  (searchP23F19, .mp 10 11),
  (searchP23F24, .prop 0 searchP23F7 searchP23F22 searchP23F4),
  (searchP23F26, .prop 0 searchP23F23 searchP23F19 searchP23F4),
  (searchP23F28, .prop 0 searchP23F26 searchP23F7 searchP23F4),
  (searchP23F27, .mp 14 15),
  (searchP23F31, .prop 1 searchP23F7 searchP23F23 searchP23F25),
  (searchP23F30, .mp 16 17),
  (searchP23F29, .mp 13 18),
  (searchP23F36, .prop 0 searchP23F22 searchP23F34 searchP23F4),
  (searchP23F38, .prop 0 searchP23F22 searchP23F35 searchP23F4),
  (searchP23F41, .prop 1 searchP23F22 searchP23F35 searchP23F22),
  (searchP23F40, .mp 21 22),
  (searchP23F39, .mp 20 23),
  (searchP23F44, .prop 1 searchP23F22 searchP23F7 searchP23F21),
  (searchP23F43, .mp 24 25),
  (searchP23F46, .prop 0 searchP23F43 searchP23F19 searchP23F4),
  (searchP23F45, .mp 26 27),
  (searchP23F49, .prop 1 searchP23F19 searchP23F23 searchP23F42),
  (searchP23F48, .mp 28 29),
  (searchP23F51, .prop 0 searchP23F48 searchP23F7 searchP23F4),
  (searchP23F50, .mp 30 31),
  (searchP23F54, .prop 1 searchP23F7 searchP23F25 searchP23F47),
  (searchP23F53, .mp 32 33),
  (searchP23F52, .mp 19 34),
  (searchP23F56, .prop 0 searchP23F19 searchP23F21 searchP23F4),
  (searchP23F62, .prop 0 searchP23F21 searchP23F60 searchP23F4),
  (searchP23F64, .prop 2 searchP23F19 searchP23F59 searchP23F4),
  (searchP23F66, .prop 0 searchP23F64 searchP23F21 searchP23F4),
  (searchP23F65, .mp 38 39),
  (searchP23F69, .prop 1 searchP23F21 searchP23F61 searchP23F63),
  (searchP23F68, .mp 40 41),
  (searchP23F67, .mp 37 42),
  (searchP23F72, .prop 1 searchP23F21 searchP23F19 searchP23F59),
  (searchP23F71, .mp 43 44),
  (searchP23F74, .prop 0 searchP23F71 searchP23F19 searchP23F4),
  (searchP23F73, .mp 45 46),
  (searchP23F77, .prop 1 searchP23F19 searchP23F55 searchP23F70),
  (searchP23F76, .mp 47 48),
  (searchP23F75, .mp 36 49),
  (searchP23F79, .prop 0 searchP23F70 searchP23F22 searchP23F4),
  (searchP23F81, .prop 0 searchP23F79 searchP23F19 searchP23F4),
  (searchP23F80, .mp 51 52),
  (searchP23F84, .prop 1 searchP23F19 searchP23F70 searchP23F78),
  (searchP23F83, .mp 53 54),
  (searchP23F82, .mp 50 55),
  (searchP23F87, .prop 1 searchP23F22 searchP23F21 searchP23F59),
  (searchP23F89, .prop 0 searchP23F87 searchP23F19 searchP23F4),
  (searchP23F88, .mp 57 58),
  (searchP23F92, .prop 1 searchP23F19 searchP23F78 searchP23F86),
  (searchP23F91, .mp 59 60),
  (searchP23F90, .mp 56 61),
  (searchP23F95, .prop 1 searchP23F19 searchP23F42 searchP23F85),
  (searchP23F94, .mp 62 63),
  (searchP23F97, .prop 0 searchP23F94 searchP23F7 searchP23F4),
  (searchP23F96, .mp 64 65),
  (searchP23F100, .prop 1 searchP23F7 searchP23F47 searchP23F93),
  (searchP23F99, .mp 66 67),
  (searchP23F98, .mp 35 68),
  (searchP23F101, .prop 0 searchP23F33 searchP23F22 searchP23F4),
  (searchP23F105, .prop 0 searchP23F33 searchP23F103 searchP23F4),
  (searchP23F107, .prop 2 searchP23F32 searchP23F102 searchP23F4),
  (searchP23F109, .prop 0 searchP23F107 searchP23F33 searchP23F4),
  (searchP23F108, .mp 72 73),
  (searchP23F112, .prop 1 searchP23F33 searchP23F104 searchP23F106),
  (searchP23F111, .mp 74 75),
  (searchP23F110, .mp 71 76),
  (searchP23F113, .prop 2 searchP23F34 searchP23F22 searchP23F4),
  (searchP23F115, .prop 0 searchP23F113 searchP23F33 searchP23F4),
  (searchP23F114, .mp 78 79),
  (searchP23F118, .prop 1 searchP23F33 searchP23F106 searchP23F35),
  (searchP23F117, .mp 80 81),
  (searchP23F116, .mp 77 82),
  (searchP23F121, .prop 1 searchP23F33 searchP23F34 searchP23F22),
  (searchP23F120, .mp 83 84),
  (searchP23F119, .mp 70 85),
  (searchP23F123, .prop 0 searchP23F119 searchP23F85 searchP23F4),
  (searchP23F122, .mp 86 87),
  (searchP23F125, .prop 0 searchP23F85 searchP23F33 searchP23F4),
  (searchP23F128, .prop 1 searchP23F33 searchP23F22 searchP23F59),
  (searchP23F130, .prop 0 searchP23F128 searchP23F85 searchP23F4),
  (searchP23F129, .mp 90 91),
  (searchP23F133, .prop 1 searchP23F85 searchP23F124 searchP23F127),
  (searchP23F132, .mp 92 93),
  (searchP23F131, .mp 89 94),
  (searchP23F136, .prop 1 searchP23F85 searchP23F119 searchP23F126),
  (searchP23F135, .mp 95 96),
  (searchP23F134, .mp 88 97),
  (searchP23F138, .prop 0 searchP23F57 searchP23F32 searchP23F4)]

set_option maxRecDepth 100000 in
def searchP23C1 : List (Formula × Just) := [
  (searchP23F140, .prop 0 searchP23F57 searchP23F137 searchP23F4),
  (searchP23F142, .prop 1 searchP23F57 searchP23F137 searchP23F57),
  (searchP23F141, .mp 100 101),
  (searchP23F58, .mp 99 102),
  (searchP23F144, .prop 0 searchP23F58 searchP23F126 searchP23F4),
  (searchP23F143, .mp 103 104),
  (searchP23F146, .prop 2 searchP23F58 searchP23F32 searchP23F4),
  (searchP23F149, .prop 1 searchP23F126 searchP23F58 searchP23F32),
  (searchP23F148, .mp 106 107),
  (searchP23F147, .mp 105 108),
  (searchP23F151, .prop 0 searchP23F147 searchP23F85 searchP23F4),
  (searchP23F150, .mp 109 110),
  (searchP23F154, .prop 1 searchP23F85 searchP23F126 searchP23F32),
  (searchP23F153, .mp 111 112),
  (searchP23F152, .mp 98 113),
  (searchP23F156, .prop 0 searchP23F152 searchP23F19 searchP23F4),
  (searchP23F155, .mp 114 115),
  (searchP23F159, .prop 1 searchP23F19 searchP23F85 searchP23F32),
  (searchP23F158, .mp 116 117),
  (searchP23F161, .prop 0 searchP23F158 searchP23F7 searchP23F4),
  (searchP23F160, .mp 118 119),
  (searchP23F164, .prop 1 searchP23F7 searchP23F93 searchP23F157),
  (searchP23F163, .mp 120 121),
  (searchP23F162, .mp 69 122),
  (searchP23F157, .mp 0 123),
  (searchP23F32, .mp 12 124)]

def searchP23P0 : List Formula := []
def searchP23P1 : List Formula := searchP23P0 ++ searchP23C0.map Prod.fst

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 100 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP23_ok0 : checkDeriv searchP23P0 searchP23C0 = true := by decide +kernel

set_option maxHeartbeats 0 in
-- the kernel evaluates the checker on 26 lines: no time limit
set_option maxRecDepth 100000 in
theorem searchP23_ok1 : checkDeriv searchP23P1 searchP23C1 = true := by decide +kernel

def searchP23T1 : List (Formula × Just) := searchP23C1
def searchP23T0 : List (Formula × Just) := searchP23C0 ++ searchP23T1

theorem searchP23_tail1 : checkDeriv searchP23P1 searchP23T1 = true := searchP23_ok1
theorem searchP23_tail0 : checkDeriv searchP23P0 searchP23T0 = true := by
  rw [searchP23T0, checkDeriv_append, searchP23_ok0, Bool.true_and]
  exact searchP23_tail1

set_option maxRecDepth 100000 in
/-- The formula above, found by the search and checked by the kernel. -/
theorem searchP23_checks : Derives searchP23T0 searchP23F32 :=
  ⟨searchP23_tail0, by decide +kernel⟩

end Ant.FOL
