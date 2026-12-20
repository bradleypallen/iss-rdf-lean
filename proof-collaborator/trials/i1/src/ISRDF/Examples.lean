import ISRDF.Entries

/-!
# Implication-Space Semantics for RDF — Part 5: examples and counterexamples

Concrete entry sets over the empty regime, showing that the hypotheses of the general
theorem are inhabited by a nonmonotone base and that the structural failures are real.
Everything is parametric in `Iri Lit Bn` and in `V`: the predicates of the entries are
IRIs assumed to lie in `V`, and the named terms carry distinctness hypotheses.  The carrier
types are instantiated only in `E0_instance_nat`, which exhibits one closed instance.

* **Schemas.**  `Schema`, `schemaEntries`: all ground instances of a set of two-variable
  entries `X p Y |~ c unless d₁, …`, as an `Entries`.  This is the pattern-to-ground step
  for this fragment (one premise `X p Y`, defeaters without variables of their own, no
  guards).
* **Example 1.**  `E0`: all ground instances of `X p Y |~ X q X unless X p X`.
  `E0_nonmonotone` (1a) and `E0_def11_vs_skolem` (1b, Definition 11 against the Skolem
  reading), with `E0_admissible` and `E0_def11_vs_skolem_exists` showing that the
  hypotheses of 1b are satisfiable.
* **Example 3.**  `cautious_monotony_fails` (entry `X p Y |~ X q Y unless X q X`) and
  `cut_fails` (entries `X p Y |~ X q Y` and `X q Y |~ X r Y`), each also stated for the
  base relation (`cautious_monotony_fails_rel`, `cut_fails_rel`).
* **Example 2.**  `redundant_bnode_not_inert` (entry `X p Y |~ Y q Y unless Y p Y`): two
  graphs that simply entail each other have consequences that do not.
-/

set_option autoImplicit false

namespace ISRDF
namespace Examples

variable {Iri Lit Bn : Type} {V : Set Iri}

/-! ## Triples with an IRI predicate -/

/-- The triple `s p o` with an IRI in predicate position. -/
abbrev tri (s : Term Iri Lit Bn) (p : Iri) (o : Term Iri Lit Bn) : Triple (Term Iri Lit Bn) :=
  ⟨s, Term.iri p, o⟩

theorem tri_inj {s o s' o' : Term Iri Lit Bn} {p p' : Iri} :
    tri s p o = tri s' p' o' ↔ s = s' ∧ p = p' ∧ o = o' := sorry

theorem mem_terms_tri {s o x : Term Iri Lit Bn} {p : Iri} :
    x ∈ (tri s p o).terms ↔ x = s ∨ x = Term.iri p ∨ x = o := sorry

theorem tri_mem_lex {N : Set (Term Iri Lit Bn)} {s o : Term Iri Lit Bn} {p : Iri}
    (hs : s ∈ N) (hp : Term.iri p ∈ N) (ho : o ∈ N) : tri s p o ∈ Lex N := sorry

theorem ground_singleton {s o : Term Iri Lit Bn} {p : Iri} (hs : s.IsName) (ho : o.IsName) :
    Graph.Ground ({tri s p o} : Graph Iri Lit Bn) := sorry

/-- For a single conclusion the base relation is membership in `Cons`. -/
theorem rel_singleton (C : ConsBase Iri Lit Bn V) (N : Set (Term Iri Lit Bn))
    {Γ : Graph Iri Lit Bn} {t : Triple (Term Iri Lit Bn)} :
    (C.base N).rel Γ {t} ↔ t ∈ C.cons Γ := sorry

/-! ## Two-variable schemas -/

/-- A position in a schema: the first variable, the second variable, or a constant IRI. -/
inductive Slot (Iri : Type)
  | fst
  | snd
  | const (v : Iri)

/-- The term at a slot under the assignment `X := x`, `Y := y`. -/
def Slot.eval (x y : Term Iri Lit Bn) (z : Slot Iri) : Term Iri Lit Bn :=
  match z with
  | Slot.fst => x
  | Slot.snd => y
  | Slot.const v => Term.iri v

/-- The constant of a slot, if any, lies in `V`. -/
def Slot.InV (V : Set Iri) (z : Slot Iri) : Prop :=
  match z with
  | Slot.const v => v ∈ V
  | _ => True

theorem Slot.eval_map {ρ : Term Iri Lit Bn → Term Iri Lit Bn} (hρ : FixesLV V ρ)
    (x y : Term Iri Lit Bn) {z : Slot Iri} (hz : z.InV V) :
    ρ (z.eval x y) = z.eval (ρ x) (ρ y) := sorry

theorem map_eval {ρ : Term Iri Lit Bn → Term Iri Lit Bn} (hρ : FixesLV V ρ)
    (x y : Term Iri Lit Bn) {t : Triple (Slot Iri)} (ht : ∀ z ∈ t.terms, z.InV V) :
    Triple.map ρ (t.map (Slot.eval x y)) = t.map (Slot.eval (ρ x) (ρ y)) := sorry

theorem inV_terms {a b c : Slot Iri} (ha : a.InV V) (hb : b.InV V) (hc : c.InV V) :
    ∀ z ∈ (Triple.mk a b c).terms, z.InV V := sorry

/-- The entry schema `X p Y |~ concl unless d₁, …`: one premise `X p Y`, a conclusion and
single-triple defeaters over `X`, `Y` and constants. -/
structure Schema (Iri : Type) where
  p : Iri
  concl : Triple (Slot Iri)
  defeaters : Set (Triple (Slot Iri))

/-- The constants of a schema lie in `V`. -/
structure Schema.Over (V : Set Iri) (s : Schema Iri) : Prop where
  hp : s.p ∈ V
  hconcl : ∀ z ∈ s.concl.terms, z.InV V
  hdef : ∀ d ∈ s.defeaters, ∀ z ∈ d.terms, z.InV V

/-- The ground instance of a schema at `X := x`, `Y := y`. -/
def Schema.inst (s : Schema Iri) (x y : Term Iri Lit Bn) : Entry Iri Lit Bn where
  prem := {tri x s.p y}
  concl := some (s.concl.map (Slot.eval x y))
  defeaters := {D | ∃ d ∈ s.defeaters, D = {d.map (Slot.eval x y)}}

/-- All ground instances of a set of schemas over `V` form an `Entries`: they are
range-restricted and closed under renamings. -/
def schemaEntries (S : Set (Schema Iri)) (hS : ∀ s ∈ S, s.Over V) : Entries Iri Lit Bn V where
  entries := {e | ∃ s ∈ S, ∃ x y, e = s.inst x y}
  range := by
    rintro _ ⟨s, hs, x, y, rfl⟩ c hc t ht
    rw [← Option.some.inj hc] at ht
    obtain ⟨z, hz, rfl⟩ := (Triple.mem_terms_map _ _).1 ht
    cases z with
    | fst => exact Or.inl ⟨tri x s.p y, Set.mem_singleton _, mem_terms_tri.2 (Or.inl rfl)⟩
    | snd =>
      exact Or.inl ⟨tri x s.p y, Set.mem_singleton _, mem_terms_tri.2 (Or.inr (Or.inr rfl))⟩
    | const v => exact Or.inr ⟨v, (hS s hs).hconcl _ hz, rfl⟩
  uniform := by
    rintro ρ ρ' hρ hρ' _ ⟨s, hs, x, y, rfl⟩ hinv
    have hx : ρ' (ρ x) = x :=
      hinv (tri x s.p y) (Set.mem_singleton _) x (mem_terms_tri.2 (Or.inl rfl))
    have hy : ρ' (ρ y) = y :=
      hinv (tri x s.p y) (Set.mem_singleton _) y (mem_terms_tri.2 (Or.inr (Or.inr rfl)))
    refine ⟨s.inst (ρ x) (ρ y), ⟨s, hs, ρ x, ρ y, rfl⟩, ?_, ?_, ?_⟩
    · show ({tri (ρ x) s.p (ρ y)} : Graph Iri Lit Bn) = Graph.mapT ρ {tri x s.p y}
      rw [Graph.mapT, Set.image_singleton]
      show ({tri (ρ x) s.p (ρ y)} : Graph Iri Lit Bn) = {⟨ρ x, ρ (Term.iri s.p), ρ y⟩}
      rw [hρ.2 s.p (hS s hs).hp]
    · show some (s.concl.map (Slot.eval (ρ x) (ρ y))) =
        some (Triple.map ρ (s.concl.map (Slot.eval x y)))
      rw [map_eval hρ x y (hS s hs).hconcl]
    · rintro _ ⟨d, hd, rfl⟩
      refine ⟨d, hd, ?_⟩
      rw [Graph.mapT, Set.image_singleton, map_eval hρ' (ρ x) (ρ y) ((hS s hs).hdef d hd),
        hx, hy]

/-- The base of a set of schemas over the empty regime. -/
abbrev schemaBase (S : Set (Schema Iri)) (hS : ∀ s ∈ S, s.Over V) : ConsBase Iri Lit Bn V :=
  (emptyRegime Iri Lit Bn V).entriesBase (schemaEntries S hS)

/-- `Cons` for a set of schemas over the empty regime: `K` together with the conclusions of
the instances whose premise is in `K` and none of whose defeaters is. -/
theorem mem_cons_schema (S : Set (Schema Iri)) (hS : ∀ s ∈ S, s.Over V)
    {K : Graph Iri Lit Bn} {t : Triple (Term Iri Lit Bn)} :
    t ∈ (schemaBase S hS).cons K ↔
      t ∈ K ∨ ∃ s ∈ S, ∃ x y, tri x s.p y ∈ K ∧
        (∀ d ∈ s.defeaters, d.map (Slot.eval x y) ∉ K) ∧ s.concl.map (Slot.eval x y) = t := sorry

variable {p q r : Iri}

/-! ## Example 1: `X p Y |~ X q X unless X p X` -/

/-- The schema `X p Y |~ X q X unless X p X`. -/
def s0 (p q : Iri) : Schema Iri :=
  ⟨p, ⟨Slot.fst, Slot.const q, Slot.fst⟩, {⟨Slot.fst, Slot.const p, Slot.fst⟩}⟩

theorem s0_over (hp : p ∈ V) (hq : q ∈ V) :
    ∀ s ∈ ({s0 p q} : Set (Schema Iri)), s.Over V := sorry

/-- **Example 1.** `E0`: all ground instances of `X p Y |~ X q X unless X p X`.  It is an
`Entries` (range restriction and uniformity hold). -/
abbrev E0 (hp : p ∈ V) (hq : q ∈ V) : Entries Iri Lit Bn V :=
  schemaEntries {s0 p q} (s0_over hp hq)

/-- The base of `E0` over the empty regime. -/
abbrev E0base (hp : p ∈ V) (hq : q ∈ V) : ConsBase Iri Lit Bn V :=
  (emptyRegime Iri Lit Bn V).entriesBase (E0 hp hq)

theorem mem_cons_E0 (hp : p ∈ V) (hq : q ∈ V) {K : Graph Iri Lit Bn}
    {t : Triple (Term Iri Lit Bn)} :
    t ∈ (E0base hp hq).cons K ↔
      t ∈ K ∨ ∃ x y, tri x p y ∈ K ∧ tri x p x ∉ K ∧ t = tri x q x := sorry

/-- **Example 1a (Nonmonotone).** `a q a` is a consequence of `{a p c}` and is not a
consequence of the larger `{a p c, a p a}`. -/
theorem E0_nonmonotone (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q) {a c : Term Iri Lit Bn}
    (hac : a ≠ c) :
    tri a q a ∈ (E0base hp hq).cons {tri a p c} ∧
      tri a q a ∉ (E0base hp hq).cons {tri a p c, tri a p a} := sorry

section Def11
variable {N : Set (Term Iri Lit Bn)}

/-- Example 1b, the Skolem side: for `G = {a p _:b}` and `H = {a q a}`, implication from
the Skolemization of `G` to `H` holds in the fit models (by `Regime.entries_general`). -/
theorem E0_skolem_side (hp : p ∈ V) (hq : q ∈ V) {a : Term Iri Lit Bn} (ha : a.IsName)
    {b : Bn} (hA : Admissible N {tri a p (Term.bnode b)} {tri a q a} V) (hN : N.Nonempty)
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V {tri a p (Term.bnode b)} {tri a q a} νsk σ) :
    FitEnt ((E0base hp hq).base N) (Graph.inst νsk {tri a p (Term.bnode b)}) {tri a q a} := sorry

/-- Example 1b, the Definition 11 side: for the same `G` and `H`, implication from `G`
itself to `H` fails.  The witness is the instance `_:b := a` of `G`, namely `{a p a}`,
where the defeater is present. -/
theorem E0_def11_side_fails (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q) {a : Term Iri Lit Bn}
    (ha : a.IsName) {b : Bn} (haN : a ∈ N) (hpN : Term.iri p ∈ N) (hqN : Term.iri q ∈ N) :
    ¬ FitEnt ((E0base hp hq).base N) {tri a p (Term.bnode b)} {tri a q a} := sorry

/-- **Example 1b (Definition 11 against the Skolem reading).** For `G = {a p _:b}` and
`H = {a q a}`: reading `G` through its Skolemization grants `H`; reading `G` by
Definition 11 denies it. -/
theorem E0_def11_vs_skolem (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q) {a : Term Iri Lit Bn}
    (ha : a.IsName) {b : Bn} (hA : Admissible N {tri a p (Term.bnode b)} {tri a q a} V)
    {νsk : Bn → Term Iri Lit Bn} {σ : Term Iri Lit Bn → Term Iri Lit Bn}
    (hS : SkolemPair N V {tri a p (Term.bnode b)} {tri a q a} νsk σ) :
    FitEnt ((E0base hp hq).base N) (Graph.inst νsk {tri a p (Term.bnode b)}) {tri a q a} ∧
      ¬ FitEnt ((E0base hp hq).base N) {tri a p (Term.bnode b)} {tri a q a} := sorry

end Def11

/-- The hypotheses of Example 1b are satisfiable: given one more IRI `s` outside `V` and
different from `a`, the set `{a} ∪ V ∪ {s}` is admissible for `G = {a p _:b}` and
`H = {a q a}`. -/
theorem E0_admissible (hp : p ∈ V) (hq : q ∈ V) {a : Term Iri Lit Bn} (ha : a.IsName)
    (b : Bn) {s : Iri} (hs : s ∉ V) (has : a ≠ Term.iri s) :
    Admissible ({a} ∪ ((fun v => Term.iri v) '' V) ∪ {Term.iri s})
      ({tri a p (Term.bnode b)} : Graph Iri Lit Bn) {tri a q a} V := sorry

/-- Example 1b with its hypotheses discharged: there are an admissible `N` and a
Skolemization for which the two readings come apart. -/
theorem E0_def11_vs_skolem_exists (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q)
    {a : Term Iri Lit Bn} (ha : a.IsName) (b : Bn) {s : Iri} (hs : s ∉ V)
    (has : a ≠ Term.iri s) :
    ∃ (N : Set (Term Iri Lit Bn)) (νsk : Bn → Term Iri Lit Bn),
      FitEnt ((E0base hp hq).base N) (Graph.inst νsk {tri a p (Term.bnode b)}) {tri a q a} ∧
        ¬ FitEnt ((E0base hp hq).base N) {tri a p (Term.bnode b)} {tri a q a} := sorry

/-- A closed instance (`Iri := ℕ`, `Lit := Empty`, `Bn := Unit`, `V := {0, 1}`): the
hypotheses of the general theorem are inhabited by a base on which Definition 11 in
antecedent position and the Skolem reading disagree. -/
theorem E0_instance_nat :
    ∃ (V : Set ℕ) (C : ConsBase ℕ Empty Unit V) (N : Set (Term ℕ Empty Unit))
      (νsk : Unit → Term ℕ Empty Unit) (G H : Graph ℕ Empty Unit),
      FitEnt (C.base N) (G.inst νsk) H ∧ ¬ FitEnt (C.base N) G H := sorry

/-! ## Example 3: Cautious Monotony and Cut fail at default conclusions -/

/-- The schema `X p Y |~ X q Y unless X q X`. -/
def sCM (p q : Iri) : Schema Iri :=
  ⟨p, ⟨Slot.fst, Slot.const q, Slot.snd⟩, {⟨Slot.fst, Slot.const q, Slot.fst⟩}⟩

theorem sCM_over (hp : p ∈ V) (hq : q ∈ V) :
    ∀ s ∈ ({sCM p q} : Set (Schema Iri)), s.Over V := sorry

/-- The base of `X p Y |~ X q Y unless X q X` over the empty regime. -/
abbrev CMbase (hp : p ∈ V) (hq : q ∈ V) : ConsBase Iri Lit Bn V :=
  schemaBase {sCM p q} (sCM_over hp hq)

theorem mem_cons_CM (hp : p ∈ V) (hq : q ∈ V) {K : Graph Iri Lit Bn}
    {t : Triple (Term Iri Lit Bn)} :
    t ∈ (CMbase hp hq).cons K ↔
      t ∈ K ∨ ∃ x y, tri x p y ∈ K ∧ tri x q x ∉ K ∧ t = tri x q y := sorry

/-- **Example 3 (Cautious Monotony fails).** With the entry `X p Y |~ X q Y unless X q X`
and `Γ = {a p a, a p c}`: `a q a` and `a q c` are both consequences of `Γ`, and `a q c` is
not a consequence of `Γ ∪ {a q a}`.  The added `a q a` is a default conclusion. -/
theorem cautious_monotony_fails (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q)
    {a c : Term Iri Lit Bn} (hac : a ≠ c) :
    tri a q a ∈ (CMbase hp hq).cons {tri a p a, tri a p c} ∧
      tri a q c ∈ (CMbase hp hq).cons {tri a p a, tri a p c} ∧
      tri a q c ∉ (CMbase hp hq).cons ({tri a p a, tri a p c} ∪ {tri a q a}) := sorry

/-- Example 3 (Cautious Monotony fails), for the base relation: `Γ |~ A` and `Γ |~ B`,
but not `Γ, A |~ B`. -/
theorem cautious_monotony_fails_rel (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q)
    {a c : Term Iri Lit Bn} (hac : a ≠ c) (N : Set (Term Iri Lit Bn)) :
    ((CMbase hp hq).base N).rel {tri a p a, tri a p c} {tri a q a} ∧
      ((CMbase hp hq).base N).rel {tri a p a, tri a p c} {tri a q c} ∧
      ¬ ((CMbase hp hq).base N).rel ({tri a p a, tri a p c} ∪ {tri a q a}) {tri a q c} := sorry

/-- The schema `X p Y |~ X q Y`, with no defeaters. -/
def sChain (p q : Iri) : Schema Iri := ⟨p, ⟨Slot.fst, Slot.const q, Slot.snd⟩, ∅⟩

theorem sCut_over (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V) :
    ∀ s ∈ ({sChain p q, sChain q r} : Set (Schema Iri)), s.Over V := sorry

/-- The base of `X p Y |~ X q Y` and `X q Y |~ X r Y` over the empty regime. -/
abbrev CutBase (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V) : ConsBase Iri Lit Bn V :=
  schemaBase {sChain p q, sChain q r} (sCut_over hp hq hr)

theorem mem_cons_Cut (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V) {K : Graph Iri Lit Bn}
    {t : Triple (Term Iri Lit Bn)} :
    t ∈ (CutBase hp hq hr).cons K ↔
      t ∈ K ∨ (∃ x y, tri x p y ∈ K ∧ t = tri x q y) ∨
        (∃ x y, tri x q y ∈ K ∧ t = tri x r y) := sorry

/-- **Example 3 (Cut fails).** With the entries `X p Y |~ X q Y` and `X q Y |~ X r Y` and
`Γ = {a p c}`: `a q c` is a consequence of `Γ`, `a r c` is a consequence of `Γ ∪ {a q c}`,
and `a r c` is not a consequence of `Γ`.  No defeater is involved: defaults are drawn in
one round and do not see each other's conclusions. -/
theorem cut_fails (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V) (hpq : p ≠ q) (hqr : q ≠ r)
    (hpr : p ≠ r) (a c : Term Iri Lit Bn) :
    tri a q c ∈ (CutBase hp hq hr).cons {tri a p c} ∧
      tri a r c ∈ (CutBase hp hq hr).cons ({tri a p c} ∪ {tri a q c}) ∧
      tri a r c ∉ (CutBase hp hq hr).cons {tri a p c} := sorry

/-- Example 3 (Cut fails), for the base relation: `Γ |~ A` and `Γ, A |~ B`, but not
`Γ |~ B`. -/
theorem cut_fails_rel (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V) (hpq : p ≠ q) (hqr : q ≠ r)
    (hpr : p ≠ r) (a c : Term Iri Lit Bn) (N : Set (Term Iri Lit Bn)) :
    ((CutBase hp hq hr).base N).rel {tri a p c} {tri a q c} ∧
      ((CutBase hp hq hr).base N).rel ({tri a p c} ∪ {tri a q c}) {tri a r c} ∧
      ¬ ((CutBase hp hq hr).base N).rel {tri a p c} {tri a r c} := sorry

/-! ## Example 2: redundant blank-node triples are not inert -/

/-- The schema `X p Y |~ Y q Y unless Y p Y`. -/
def sInert (p q : Iri) : Schema Iri :=
  ⟨p, ⟨Slot.snd, Slot.const q, Slot.snd⟩, {⟨Slot.snd, Slot.const p, Slot.snd⟩}⟩

theorem sInert_over (hp : p ∈ V) (hq : q ∈ V) :
    ∀ s ∈ ({sInert p q} : Set (Schema Iri)), s.Over V := sorry

/-- The base of `X p Y |~ Y q Y unless Y p Y` over the empty regime. -/
abbrev InertBase (hp : p ∈ V) (hq : q ∈ V) : ConsBase Iri Lit Bn V :=
  schemaBase {sInert p q} (sInert_over hp hq)

theorem mem_cons_Inert (hp : p ∈ V) (hq : q ∈ V) {K : Graph Iri Lit Bn}
    {t : Triple (Term Iri Lit Bn)} :
    t ∈ (InertBase hp hq).cons K ↔
      t ∈ K ∨ ∃ x y, tri x p y ∈ K ∧ tri y p y ∉ K ∧ t = tri y q y := sorry

/-- **Example 2 (Redundant blank-node triples are not inert).** With the entry
`X p Y |~ Y q Y unless Y p Y`: the graphs `G1 = {a p a}` and `G2 = {a p a, a p _:b}`
simply entail each other, yet `Cons(G2)` simply entails `{_:b' q _:b'}` and `Cons(G1)` does
not.  The triple `a p _:b` is redundant for simple entailment and still triggers a default,
because `_:b` is read as a constant and `_:b p _:b` is absent. -/
theorem redundant_bnode_not_inert (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q)
    {a : Term Iri Lit Bn} (ha : a.IsName) (b b' : Bn) :
    SimpleEntails ({tri a p a} : Graph Iri Lit Bn) {tri a p a, tri a p (Term.bnode b)} ∧
      SimpleEntails ({tri a p a, tri a p (Term.bnode b)} : Graph Iri Lit Bn) {tri a p a} ∧
      SimpleEntails ((InertBase hp hq).cons {tri a p a, tri a p (Term.bnode b)})
        {tri (Term.bnode b') q (Term.bnode b')} ∧
      ¬ SimpleEntails ((InertBase hp hq).cons {tri a p a})
        {tri (Term.bnode b') q (Term.bnode b')} := sorry

end Examples
end ISRDF
