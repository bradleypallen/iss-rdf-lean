import ISRDF.RhoDf

/-!
# The regime of the case study against rules (3a) and (3b) of ρdf

New declarations only; nothing earlier in the library is changed.

`Shapes.caseRegime` (in `Patterns.lean`) is the closure regime of the Wikidata case study:
`sub` is transitive, and `ins` passes up `sub`.  `RhoDf.rule` (in `RhoDf.lean`) transcribes
the rules of Muñoz, Pérez and Gutierrez.  The two files were written separately, with
different variables and with the premises of the second rule in a different order.  This
file compares them.

* `caseRegime_rules`: with `ins` the keyword `type` and `sub` the keyword `sc`, the rules of
  `caseRegime` are exactly the ground instances of rules (3a) and (3b) as transcribed in
  `RhoDf.rule`.
* `cl_rho_of_cl_case`: so the closure under the case study's regime lies inside the closure
  under all of rules (2) to (7).
* `case_or_refl_of_cl_rho`: on a graph with no triple whose predicate is `sp`, `dom` or
  `range`, and with the five keywords distinct, the converse holds up to reflexive triples:
  a triple of the closure under rules (2) to (7) is in the closure under the case study's
  regime, or it is `a sp a` or `a sc a` for some `a`.
* `cl_rho_iff_cl_case`: so on such a graph the two closures have the same triples that are
  not of those two reflexive forms; `cl_rho_type_iff` and `cl_rho_sc_iff` are the cases of
  a `type` triple and of an `sc` triple between different terms.

What this does not check: that `RhoDf.rule` agrees with the paper's table; that the graph of
the case study has no triple with one of the three predicates; and anything about the
defaults.
-/

set_option autoImplicit false

namespace ISRDF
namespace RhoDf

variable {Iri Lit Bn : Type} {V : Set Iri}

open Shapes (Vr)

local macro "cmp_simp" : tactic =>
  `(tactic| simp [PRule.inst, PGraph.inst, rule, Triple.map, PTerm.eval, Vocab.kw,
      Shapes.subTransRule, Shapes.instUpRule, Shapes.pt])

local macro "cmp_simp" "at" h:ident : tactic =>
  `(tactic| simp [PRule.inst, PGraph.inst, rule, Triple.map, PTerm.eval, Vocab.kw,
      Shapes.subTransRule, Shapes.instUpRule, Shapes.pt] at $h:ident)

section Rules
variable (voc : Vocab Iri)

/-- The transitivity rule of the case study, at `θ`, is rule (3a) at the matching
substitution. -/
theorem subTrans_inst_eq (θ : Vr → Term Iri Lit Bn) :
    (Shapes.subTransRule voc.sc : PRule Vr Iri Lit).inst θ =
      (rule voc RuleId.r3a).inst
        (fun v => match v with | RV.A => θ Vr.X | RV.B => θ Vr.Y | _ => θ Vr.C) := sorry

/-- The rule of the case study that passes `ins` up `sub`, at `θ`, is rule (3b) at the
matching substitution.  The premises are in the other order; a set does not see that. -/
theorem instUp_inst_eq (θ : Vr → Term Iri Lit Bn) :
    (Shapes.instUpRule voc.ty voc.sc : PRule Vr Iri Lit).inst θ =
      (rule voc RuleId.r3b).inst
        (fun v => match v with | RV.A => θ Vr.Y | RV.B => θ Vr.C | _ => θ Vr.X) := sorry

/-- Rule (3a) at `θ` is the transitivity rule of the case study at the matching
substitution. -/
theorem r3a_inst_eq (θ : RV → Term Iri Lit Bn) :
    (rule (Lit := Lit) voc RuleId.r3a).inst θ =
      (Shapes.subTransRule voc.sc : PRule Vr Iri Lit).inst
        (fun v => match v with | Vr.X => θ RV.A | Vr.Y => θ RV.B | _ => θ RV.C) := sorry

/-- Rule (3b) at `θ` is the second rule of the case study at the matching substitution. -/
theorem r3b_inst_eq (θ : RV → Term Iri Lit Bn) :
    (rule (Lit := Lit) voc RuleId.r3b).inst θ =
      (Shapes.instUpRule voc.ty voc.sc : PRule Vr Iri Lit).inst
        (fun v => match v with | Vr.X => θ RV.X | Vr.Y => θ RV.A | _ => θ RV.B) := sorry

/-- **The rules of the case study's regime are the instances of rules (3a) and (3b).** -/
theorem caseRegime_rules (hins : voc.ty ∈ V) (hsub : voc.sc ∈ V) :
    (Shapes.caseRegime (Lit := Lit) (Bn := Bn) hins hsub).rules =
      {g | ∃ θ : RV → Term Iri Lit Bn,
        g = (rule voc RuleId.r3a).inst θ ∨ g = (rule voc RuleId.r3b).inst θ} := sorry

end Rules

/-- A regime with fewer rules has a smaller closure. -/
theorem cl_mono_rules {R R' : Regime Iri Lit Bn V} (h : R.rules ⊆ R'.rules)
    {X : Graph Iri Lit Bn} {c : Option (Triple (Term Iri Lit Bn))} (hc : Cl R X c) :
    Cl R' X c := sorry

section Closures
variable {voc : Vocab Iri} (hV : voc.In V) {X : Graph Iri Lit Bn}

/-- The case study's regime, with `ins` and `sub` the keywords `type` and `sc`. -/
abbrev caseOf (voc : Vocab Iri) (hV : voc.In V) : Regime Iri Lit Bn V :=
  Shapes.caseRegime (hV Kw.ty) (hV Kw.sc)

/-- The closure under the case study's regime lies inside the closure under rules (2) to
(7). -/
theorem cl_rho_of_cl_case {c : Option (Triple (Term Iri Lit Bn))}
    (hc : Cl (caseOf voc hV) X c) : Cl (rhoRegime voc hV) X c := sorry

/-- Rule (3a) in the closure of the case study's regime. -/
theorem c3a {a b c : Term Iri Lit Bn}
    (h1 : Cl (caseOf voc hV) X (some ⟨a, Term.iri voc.sc, b⟩))
    (h2 : Cl (caseOf voc hV) X (some ⟨b, Term.iri voc.sc, c⟩)) :
    Cl (caseOf voc hV) X (some ⟨a, Term.iri voc.sc, c⟩) := sorry

/-- Rule (3b) in the closure of the case study's regime. -/
theorem c3b {a b x : Term Iri Lit Bn}
    (h1 : Cl (caseOf voc hV) X (some ⟨a, Term.iri voc.sc, b⟩))
    (h2 : Cl (caseOf voc hV) X (some ⟨x, Term.iri voc.ty, a⟩)) :
    Cl (caseOf voc hV) X (some ⟨x, Term.iri voc.ty, b⟩) := sorry

end Closures

section Conservative
variable {voc : Vocab Iri}

/-- The graph has no triple whose predicate is `sp`, `dom` or `range`. -/
def NoSchemaPred (voc : Vocab Iri) (X : Graph Iri Lit Bn) : Prop :=
  ∀ t ∈ X, t.p ≠ Term.iri voc.sp ∧ t.p ≠ Term.iri voc.dom ∧ t.p ≠ Term.iri voc.range

/-- The triple is `a k a` for some `a`. -/
def ReflAt (k : Iri) (t : Triple (Term Iri Lit Bn)) : Prop :=
  ∃ a : Term Iri Lit Bn, t = ⟨a, Term.iri k, a⟩

/-- What the induction keeps for each triple of the closure under rules (2) to (7): it is in
the closure under the case study's regime and its predicate is none of `sp`, `dom`, `range`;
or it is `a sp a`; or it is `a sc a`. -/
def CInv (voc : Vocab Iri) (hV : voc.In V) (X : Graph Iri Lit Bn)
    (t : Triple (Term Iri Lit Bn)) : Prop :=
  (Cl (caseOf voc hV) X (some t) ∧ t.p ≠ Term.iri voc.sp ∧ t.p ≠ Term.iri voc.dom ∧
      t.p ≠ Term.iri voc.range) ∨
    ReflAt voc.sp t ∨ ReflAt voc.sc t

variable (hV : voc.In V) {X : Graph Iri Lit Bn}

local macro "rho_simp" "at" h:ident : tactic =>
  `(tactic| simp [PRule.inst, PGraph.inst, rule, Triple.map, PTerm.eval, Vocab.kw] at $h:ident)

local macro "rho_mem" : tactic =>
  `(tactic| simp [PRule.inst, PGraph.inst, rule, Triple.map, PTerm.eval, Vocab.kw])

/-- A triple with predicate `sp` that satisfies the invariant is `a sp a`. -/
theorem cinv_sp (hd : Function.Injective voc.kw) {a b : Term Iri Lit Bn}
    (h : CInv voc hV X ⟨a, Term.iri voc.sp, b⟩) : a = b := sorry

/-- No triple with predicate `dom` satisfies the invariant. -/
theorem cinv_dom (hd : Function.Injective voc.kw) {a b : Term Iri Lit Bn}
    (h : CInv voc hV X ⟨a, Term.iri voc.dom, b⟩) : False := sorry

/-- No triple with predicate `range` satisfies the invariant. -/
theorem cinv_range (hd : Function.Injective voc.kw) {a b : Term Iri Lit Bn}
    (h : CInv voc hV X ⟨a, Term.iri voc.range, b⟩) : False := sorry

/-- A triple with predicate `sc` that satisfies the invariant is in the closure of the case
study's regime, or it is `a sc a`. -/
theorem cinv_sc (hd : Function.Injective voc.kw) {a b : Term Iri Lit Bn}
    (h : CInv voc hV X ⟨a, Term.iri voc.sc, b⟩) :
    Cl (caseOf voc hV) X (some ⟨a, Term.iri voc.sc, b⟩) ∨ a = b := sorry

/-- A triple with predicate `type` that satisfies the invariant is in the closure of the
case study's regime. -/
theorem cinv_ty (hd : Function.Injective voc.kw) {a b : Term Iri Lit Bn}
    (h : CInv voc hV X ⟨a, Term.iri voc.ty, b⟩) :
    Cl (caseOf voc hV) X (some ⟨a, Term.iri voc.ty, b⟩) := sorry

/-- The invariant for a triple of the case study's closure with predicate `sc` or `type`. -/
theorem cinv_of_case (hd : Function.Injective voc.kw) {a b : Term Iri Lit Bn} {k : Kw}
    (hk : k = Kw.sc ∨ k = Kw.ty)
    (h : Cl (caseOf voc hV) X (some ⟨a, Term.iri (voc.kw k), b⟩)) :
    CInv voc hV X ⟨a, Term.iri (voc.kw k), b⟩ := sorry

/-- The invariant holds of every triple of the closure under rules (2) to (7), on a graph
with no triple whose predicate is `sp`, `dom` or `range`. -/
theorem cinv_of_cl_rho (hd : Function.Injective voc.kw) (hX : NoSchemaPred voc X) :
    ∀ c, Cl (rhoRegime voc hV) X c → ∀ t, c = some t → CInv voc hV X t := sorry

/-- **On a graph with no `sp`, `dom` or `range` triple, rules (2) to (7) add only reflexive
triples to what the case study's regime derives.** -/
theorem case_or_refl_of_cl_rho (hd : Function.Injective voc.kw) (hX : NoSchemaPred voc X)
    {t : Triple (Term Iri Lit Bn)} (h : Cl (rhoRegime voc hV) X (some t)) :
    Cl (caseOf voc hV) X (some t) ∨ ReflAt voc.sp t ∨ ReflAt voc.sc t := sorry

/-- The two closures have the same triples that are not `a sp a` or `a sc a`. -/
theorem cl_rho_iff_cl_case (hd : Function.Injective voc.kw) (hX : NoSchemaPred voc X)
    {t : Triple (Term Iri Lit Bn)} (h1 : ¬ ReflAt voc.sp t) (h2 : ¬ ReflAt voc.sc t) :
    Cl (rhoRegime voc hV) X (some t) ↔ Cl (caseOf voc hV) X (some t) := sorry

/-- The two closures have the same `type` triples. -/
theorem cl_rho_type_iff (hd : Function.Injective voc.kw) (hX : NoSchemaPred voc X)
    (x c : Term Iri Lit Bn) :
    Cl (rhoRegime voc hV) X (some ⟨x, Term.iri voc.ty, c⟩) ↔
      Cl (caseOf voc hV) X (some ⟨x, Term.iri voc.ty, c⟩) := sorry

/-- The two closures have the same `sc` triples between different terms. -/
theorem cl_rho_sc_iff (hd : Function.Injective voc.kw) (hX : NoSchemaPred voc X)
    {a b : Term Iri Lit Bn} (hab : a ≠ b) :
    Cl (rhoRegime voc hV) X (some ⟨a, Term.iri voc.sc, b⟩) ↔
      Cl (caseOf voc hV) X (some ⟨a, Term.iri voc.sc, b⟩) := sorry

end Conservative

end RhoDf
end ISRDF
