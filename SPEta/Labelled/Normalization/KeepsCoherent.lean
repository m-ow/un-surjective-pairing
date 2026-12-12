import SPEta.Labelled.Normalization.ConfluenceModulo

/-!
# `NormStepAt` keeps `Coherent`

`~` is `Sim β`; `ψ` is `erase`.

## Main results

* `Coherent.sim`: coherence survives `~`;
* `XTree.conv_erase`: an `x`-tree has `ψ` convertible to `x`;
* `conv_erase_of_normStep`: on a coherent term, a `NormRule` step in context changes `ψ` only up to
  conversion (`Cancel` by coherence, `AppDist` and `AbsDist` keep `ψ`, and `EtaN` is one `η`-step on
  `ψ` up to conversion);
* `coherent_of_normStep`, `coherent_of_reflTransGen`: `NormStepAt` steps and reductions keep
  `Coherent`.
-/

namespace SPEta

open PreTerm (openRec openTerm openRec_lc)

set_option autoImplicit false

namespace LabSys

open LabTerm LTerm LabSys

lemma _root_.SPEta.LabSys.Coherent.app_inv {t u : LTerm} (h : Coherent (.app t u)) :
    Coherent t ∧ Coherent u := by
  cases h with
  | app h1 h2 => exact ⟨h1, h2⟩

lemma _root_.SPEta.LabSys.Coherent.pair_inv {α : List Bool} {a b : LTerm}
    (h : Coherent (.pair α a b)) :
    Conv (erase a) (erase b) ∧ Coherent a ∧ Coherent b := by
  cases h with
  | pair hc h1 h2 => exact ⟨hc, h1, h2⟩

lemma _root_.SPEta.LabSys.Coherent.abs_inv {t : LTerm} (h : Coherent (.abs t)) :
    ∃ L : Finset ℕ, ∀ x ∉ L, Coherent (openTerm t (.fvar x)) := by
  cases h with
  | abs L _ h => exact ⟨L, h⟩

/-- `~` keeps `Coherent`. -/
lemma _root_.SPEta.LabSys.Coherent.sim {β : Lab} {t t' : LTerm} (h : Coherent t) (hs : Sim β t t') :
    Coherent t' := by
  rcases hs with rfl | hs
  · exact h
  · exact hs.coherent.2

lemma XTree.conv_erase {x : ℕ} {ℓ : Lab} {m : LTerm} (h : XTree x ℓ m) :
    Conv (erase m) (.fvar x) := by
  induction h with
  | var => exact .refl _
  | tconv _ _ h3 => exact h3
  | pair _ _ ih1 _ => exact ih1

lemma XTree.lc {x : ℕ} {ℓ : Lab} {m : LTerm} (h : XTree x ℓ m) : m.lc := by
  induction h with
  | var => exact .fvar x
  | tconv _ h2 _ => exact h2
  | pair _ _ ih1 ih2 => exact .pair _ ih1 ih2

lemma _root_.SPEta.LabTerm.erase_openTerm_fvar (t : LTerm) (x : ℕ) :
    erase (openTerm t (.fvar x)) = erase t ^ PreTerm.fvar x := erase_openTerm t (.fvar x)

/-- On `ψ`, an `EtaN` step at the root is an `η` step up to conversion. -/
lemma EtaN.conv_erase {β : Lab} {m₁ m₂ n : LTerm} (h : EtaN β (.abs (.app m₁ m₂)) n)
    (hc : Coherent (.abs (.app m₁ m₂))) :
    Conv (erase (.abs (.app m₁ m₂))) (erase n) := by
  cases h with
  | mk L hn hx =>
    obtain ⟨L', hL'⟩ := hc.abs_inv
    have hpn := erase_lc hn
    refine .trans (Conv.abs_cong (L ∪ L') _ (.app (erase n) (.bvar 0)) (fun x hx' => ?_))
      (.red (.eta hpn))
    simp only [Finset.mem_union, not_or] at hx'
    obtain ⟨_, h2, h3⟩ := hx x hx'.1
    have hc1 := ((hL' x hx'.2).app_inv).1
    show Conv (.app (openRec 0 (.fvar x) (erase m₁)) (openRec 0 (.fvar x) (erase m₂)))
      (.app (openRec 0 (.fvar x) (erase n)) (openRec 0 (.fvar x) (.bvar 0)))
    rw [openRec_lc hpn]
    simp only [PreTerm.openRec, ite_true]
    have e1 : Conv (erase m₁ ^ PreTerm.fvar x) (erase n) := by
      rw [← erase_openTerm_fvar]
      rcases h2 with h2 | h2
      · rw [h2]; exact .refl _
      · exact h2.conv
    have e2 : Conv (erase m₂ ^ PreTerm.fvar x) (.fvar x) := by
      rw [← erase_openTerm_fvar]; exact XTree.conv_erase h3
    have l1 : PreTerm.lc (erase m₁ ^ PreTerm.fvar x) := by
      rw [← erase_openTerm_fvar]; exact erase_lc hc1.lc
    exact Conv.app_cong l1 (.fvar x) e1 e2

/-- On a coherent term, a `NormRule` step in context changes `ψ` only up to conversion. -/
theorem conv_erase_of_normStep {β : Lab} {t t' : LTerm} (h : CStep NormRule β t t')
    (hc : Coherent t) :
    Conv (erase t) (erase t') := by
  induction h with
  | @root β t t' hβ hr =>
    rcases hr with (hr | hr | hr) | hr
    · cases hr with
      | mk i _ =>
        obtain ⟨hcc, _, _⟩ := hc.pair_inv
        cases i
        · exact .refl _
        · exact hcc
    · rw [erase_appDist hr]; exact .refl _
    · rw [erase_absDist hr]; exact .refl _
    · cases hr with
      | mk L hn hx => exact EtaN.conv_erase (.mk L hn hx) hc
  | abs L t t' hs ih =>
    obtain ⟨L', hL'⟩ := hc.abs_inv
    refine Conv.abs_cong (L ∪ L') _ _ (fun x hx => ?_)
    simp only [Finset.mem_union, not_or] at hx
    rw [← erase_openTerm_fvar, ← erase_openTerm_fvar]
    exact ih x hx.1 (hL' x hx.2)
  | appL h₀ ih =>
    obtain ⟨h1, h2⟩ := hc.app_inv
    exact Conv.appL (ih h1) (erase_lc h2.lc)
  | appR h₀ ih =>
    obtain ⟨h1, h2⟩ := hc.app_inv
    exact Conv.appR (erase_lc h1.lc) (ih h2)
  | pairL h₀ ih => exact ih hc.pair_inv.2.1
  | pairR => exact .refl _

/-- A `NormRule` step in context keeps `Coherent`. -/
theorem coherent_of_normStep {β : Lab} {t t' : LTerm} (h : CStep NormRule β t t')
    (hc : Coherent t) :
    Coherent t' := by
  induction h with
  | @root β t t' hβ hr =>
    rcases hr with (hr | hr | hr) | hr
    · cases hr with
      | mk i _ =>
        obtain ⟨_, h0, h1⟩ := hc.pair_inv
        cases i
        · exact h0
        · exact h1
    · cases hr with
      | mk =>
        obtain ⟨hp, hr⟩ := hc.app_inv
        obtain ⟨hcc, h0, h1⟩ := hp.pair_inv
        exact .pair (Conv.appL hcc (erase_lc hr.lc)) (.app h0 hr) (.app h1 hr)
    · cases hr with
      | mk =>
        obtain ⟨L, hL⟩ := hc.abs_inv
        refine .pair (Conv.abs_cong L _ _ (fun z hz => ?_))
          (.abs L _ (fun z hz => (hL z hz).pair_inv.2.1))
          (.abs L _ (fun z hz => (hL z hz).pair_inv.2.2))
        rw [← erase_openTerm_fvar, ← erase_openTerm_fvar]; exact (hL z hz).pair_inv.1
    · cases hr with
      | mk L hn hx =>
        obtain ⟨L', hL'⟩ := hc.abs_inv
        obtain ⟨x, hx'⟩ := exists_notMem_finset (L ∪ L')
        simp only [Finset.mem_union, not_or] at hx'
        exact ((hL' x hx'.2).app_inv).1.sim (hx x hx'.1).2.1
  | abs L t t' hs ih =>
    obtain ⟨L', hL'⟩ := hc.abs_inv
    refine .abs (L ∪ L') t' (fun x hx => ?_)
    simp only [Finset.mem_union, not_or] at hx
    exact ih x hx.1 (hL' x hx.2)
  | appL h₀ ih =>
    obtain ⟨h1, h2⟩ := hc.app_inv
    exact .app (ih h1) h2
  | appR h₀ ih =>
    obtain ⟨h1, h2⟩ := hc.app_inv
    exact .app h1 (ih h2)
  | pairL h₀ ih =>
    obtain ⟨hcc, h1, h2⟩ := hc.pair_inv
    exact .pair ((conv_erase_of_normStep h₀ h1).symm.trans hcc) (ih h1) h2
  | pairR h₀ ih =>
    obtain ⟨hcc, h1, h2⟩ := hc.pair_inv
    exact .pair (hcc.trans (conv_erase_of_normStep h₀ h2)) h1 (ih h2)

end LabSys

namespace LabSys

open LabTerm LTerm LabSys

/-- Build `~` between two coherent pairs from `~` between components. -/
lemma simP_pair {β : Lab} (hβ : β ≠ .T) {α : List Bool} {a a' b b' : LTerm}
    (h : Coherent (.pair α a b)) (h' : Coherent (.pair α a' b'))
    (k0 : SimP (compLab α false β) a a') (k1 : SimP (compLab α true β) b b') :
    SimP β (.pair α a b) (.pair α a' b') :=
  .pair hβ h.pair_inv.1 h'.pair_inv.1 k0 k1

end LabSys

namespace LabSys

open LabTerm LTerm LabSys

/-- `NormStepAt` reductions keep `Coherent`. -/
lemma coherent_of_reflTransGen {ℓ : Lab} {a b : LTerm}
    (h : Relation.ReflTransGen (NormStepAt ℓ) a b)
    (ha : Coherent a) : Coherent b := by
  induction h with
  | refl => exact ha
  | tail _ h ih => exact coherent_of_normStep h ih

end LabSys

end SPEta
