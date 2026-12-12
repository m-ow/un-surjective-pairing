import SPEta.Labelled.ParallelReduction
import SPEta.Consistency.DistinctFreeVars

/-!
# `Move`, and `η` against an inner `LRule` redex

`Move β`: a `NormStepAt β` step or a `DupStep` in context, at root label `β`.

## Main results

* `not_conv_fvar`: no `x`-free term is convertible to the variable `x`;
* `no_eta_l`: an `η`-redex `λx.(π(π₀X)Y)` whose inner application is an `LRule` redex does not
  exist.

In this file `~` is `Sim`, `≈` is `Conv` between erasures, `η` is `EtaN`, and `π`, `π₀`, `π₁` are
the constants `.D`, `.F`, `.S`.
-/

namespace SPEta

open PreTerm (fv)

set_option autoImplicit false

namespace RProjection

open LabTerm LTerm LabSys LabRename Relation

/-! ## `Move` -/

/-- A `NormStepAt β` step or a `DupStep` in context, at root label `β`. -/
def Move (β : Lab) (a b : LTerm) : Prop := NormStepAt β a b ∨ CStep DupStep β a b

/-! ## `η` against an inner `LRule` redex -/

/-- `erase` does not create free variables. -/
lemma fv_erase {x : ℕ} : ∀ {t : LTerm}, x ∉ LTerm.fv t → x ∉ fv (erase t)
  | .bvar _, _ => by simp [erase, fv]
  | .fvar y, h => by simpa [erase, fv, LTerm.fv] using h
  | .abs t, h => by simpa [erase, fv] using fv_erase (t := t) (by simpa [LTerm.fv] using h)
  | .app t u, h => by
    simp only [LTerm.fv, Finset.mem_union, not_or] at h
    simp [erase, fv, fv_erase h.1, fv_erase h.2]
  | .D, _ | .F, _ | .S, _ => by simp [erase, fv]
  | .pair _ a b, h => by
    simp only [LTerm.fv, Finset.mem_union, not_or] at h
    simpa [erase] using fv_erase h.1

/-- No `x`-free term is convertible to the variable `x` (consistency of λβηSP). -/
lemma not_conv_fvar {x : ℕ} {W : PreTerm} (hW : x ∉ fv W) (h : Conv W (.fvar x)) : False := by
  have h' := LRSystem.Conv.substVar_of_lc x (s := .fvar (x + 1)) (.fvar _) h
  rw [substVar_notMem_fv hW] at h'
  simp only [substVar, ite_true] at h'
  have := conv_fvar (h.symm.trans h')
  omega

/-- An `η`-redex `λx.(π(π₀X)Y)` whose inner application is an `LRule` redex does not exist: `LRule`
needs `π₁X ≈ Y`, `EtaN` needs `Y ≈ x` (an `XTree`) and `π(π₀X) ~ n` with `n` free of `x`. -/
theorem no_eta_l {β : Lab} (hβ : β ≠ .T) (hh : β.head = some false) {x : ℕ} {X Y n : LTerm}
    (hn : x ∉ LTerm.fv n) (hnl : n.lc) (hs : Sim β (.app .D (.app .F X)) n)
    (hY : XTree x (argLab (.app .D (.app .F X)) β) Y)
    (hc : Conv (erase (.app .S X)) (erase Y)) : False := by
  obtain ⟨X', hX', hXX', hl⟩ : ∃ X', x ∉ LTerm.fv X' ∧ Conv (erase X) (erase X') ∧ X'.lc := by
    rcases hs with rfl | hs
    · exact ⟨X, fun h => hn (by simp [LTerm.fv, h]), .refl _,
        (lc_app_inv (lc_app_inv hnl).2).2⟩
    · obtain ⟨_, n₁, rfl, -, h1⟩ := hs.app_left hβ
      have ht : argLab .D β ≠ .T := by
        show β.piFst ≠ .T
        rw [piFst_head hβ hh]; exact Lab.tail_ne_T hβ
      obtain ⟨_, X', rfl, -, h2⟩ := h1.app_left ht
      exact ⟨X', fun h => hn (by simp [LTerm.fv, h]), h2.conv, (lc_app_inv (lc_app_inv hnl).2).2⟩
  have hW : x ∉ fv (PreTerm.app .S (erase X')) := by simpa [fv] using fv_erase hX'
  refine not_conv_fvar hW ?_
  exact (Conv.appR PreTerm.lc.S hXX'.symm).trans (hc.trans (XTree.conv_erase hY))

end RProjection

end SPEta
