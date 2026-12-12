import SPEta.Approx.LRSystem
import SPEta.Abstract.ValleyLemma
import SPEta.Labelled.Normalization.LocalCoherence

/-!
# Coherence of `embed`, and `NormalAt` under `~`

`~` is `Sim β`.

## Main results

* `coherent_embed`: `embed M` of a locally closed λβηSP term `M` is `Coherent` (it has no pairs);
* `normalAt_sim`: `Sim .nil` keeps `NormalAt .nil`.
-/

namespace SPEta

set_option autoImplicit false

namespace LabSys

open LabTerm LTerm LabSys

/-! ## `embed` is `Coherent` -/

lemma embed_openRec (x : ℕ) : ∀ (t : PreTerm) (k : ℕ),
    embed (PreTerm.openRec k (.fvar x) t) = LTerm.openRec k (.fvar x) (embed t)
  | .bvar i, k => by
    by_cases h : i = k
    · simp [PreTerm.openRec, LTerm.openRec, embed, h]
    · simp [PreTerm.openRec, LTerm.openRec, embed, h]
  | .fvar _, _ => rfl
  | .abs t, k => by simp [PreTerm.openRec, LTerm.openRec, embed, embed_openRec x t (k + 1)]
  | .app t u, k => by
    simp [PreTerm.openRec, LTerm.openRec, embed, embed_openRec x t k, embed_openRec x u k]
  | .D, _ | .F, _ | .S, _ => rfl

/-- A pair-free term is coherent everywhere. -/
theorem coherent_embed {M : PreTerm} (hM : PreTerm.lc M) : Coherent (embed M) := by
  induction hM with
  | fvar x => exact .fvar x
  | D => exact .D
  | F => exact .F
  | S => exact .S
  | abs L t _ ih =>
    refine .abs L _ (fun x hx => ?_)
    have := ih x hx
    rwa [show (t ^ PreTerm.fvar x) = PreTerm.openRec 0 (.fvar x) t from rfl,
      embed_openRec] at this
  | app _ _ ih1 ih2 => exact .app ih1 ih2

/-- `Sim .nil` keeps `NormalAt .nil` (by `simNormComm`, applied to the reversed `~`). -/
theorem normalAt_sim {a b : LTerm} (ha : NormalAt .nil a) (h : Sim .nil a b) : NormalAt .nil b := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy, -⟩ := simNormComm .nil _ _ _ ((Sim.equivalence _).symm h) hx
  exact ha ⟨y, hy⟩

end LabSys

end SPEta
