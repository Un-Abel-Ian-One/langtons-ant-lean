import LplCerts.Peirce.Data

/-! Node checks 11520–13469 (generated). -/

set_option linter.style.longLine false

namespace Ant

local infixr:25 " ⇒ " => Form.imp
local prefix:max "∼" => Form.neg

theorem pcRange50 : ∀ i, 11520 ≤ i → i < 11719 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 11520 199 = true)

theorem pcRange51 : ∀ i, 11719 ≤ i → i < 11832 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 11719 113 = true)

theorem pcRange52 : ∀ i, 11832 ≤ i → i < 12332 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 11832 500 = true)

theorem pcRange53 : ∀ i, 12332 ≤ i → i < 12832 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 12332 500 = true)

theorem pcRange54 : ∀ i, 12832 ≤ i → i < 13332 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 12832 500 = true)

theorem pcRange55 : ∀ i, 13332 ≤ i → i < 13470 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i :=
  forall_of_allR (by decide +kernel :
    allR (fun i => decide (SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i)) 13332 138 = true)

theorem pcSpan10 : ∀ i, 11520 ≤ i → i < 13470 →
    SNodeOK pcLook pcLen pcSize pcVal pcMenuIdx pcFind pcFneg i := by
  intro i h1 h2
  by_cases h11719 : i < 11719
  · exact pcRange50 i (by omega) h11719
  by_cases h11832 : i < 11832
  · exact pcRange51 i (by omega) h11832
  by_cases h12332 : i < 12332
  · exact pcRange52 i (by omega) h12332
  by_cases h12832 : i < 12832
  · exact pcRange53 i (by omega) h12832
  by_cases h13332 : i < 13332
  · exact pcRange54 i (by omega) h13332
  exact pcRange55 i (by omega) (by omega)

end Ant
