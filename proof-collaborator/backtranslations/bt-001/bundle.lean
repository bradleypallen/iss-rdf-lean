-- ===== module ISRDF.Rdf =====

import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Function

set_option autoImplicit false

namespace ISRDF

section Syntax
variable (Iri Lit Bn : Type)

inductive Term
  | iri   (x : Iri)
  | lit   (x : Lit)
  | bnode (b : Bn)

structure Triple (α : Type) where
  s : α
  p : α
  o : α
end Syntax

variable {Iri Lit Bn : Type}

namespace Term

def IsName : Term Iri Lit Bn → Prop
  | bnode _ => False
  | _       => True

def subst (μ : Bn → Term Iri Lit Bn) : Term Iri Lit Bn → Term Iri Lit Bn
  | bnode b => μ b
  | t       => t

end Term

namespace Triple
variable {α β : Type}

def map (f : α → β) (t : Triple α) : Triple β := ⟨f t.s, f t.p, f t.o⟩

def terms (t : Triple α) : Set α := {t.s, t.p, t.o}

end Triple

abbrev Graph (Iri Lit Bn : Type) := Set (Triple (Term Iri Lit Bn))

namespace Graph
variable (G : Graph Iri Lit Bn)

def mapT (f : Term Iri Lit Bn → Term Iri Lit Bn) (G : Graph Iri Lit Bn) : Graph Iri Lit Bn :=
  Triple.map f '' G

def inst (μ : Bn → Term Iri Lit Bn) (G : Graph Iri Lit Bn) : Graph Iri Lit Bn :=
  mapT (Term.subst μ) G

def bnodes : Set Bn := {b | ∃ t ∈ G, Term.bnode b ∈ t.terms}

def names : Set (Term Iri Lit Bn) := {x | x.IsName ∧ ∃ t ∈ G, x ∈ t.terms}

def terms : Set (Term Iri Lit Bn) := {x | ∃ t ∈ G, x ∈ t.terms}

def Ground : Prop := ∀ t ∈ G, ∀ x ∈ t.terms, Term.IsName x

def Over (N : Set (Term Iri Lit Bn)) : Prop := ∀ t ∈ G, ∀ x ∈ t.terms, x ∈ N

def Standard : Prop :=
  ∀ t ∈ G, (∀ l, t.s ≠ Term.lit l) ∧ ∃ x, t.p = Term.iri x

end Graph

def SimpleEntails (G H : Graph Iri Lit Bn) : Prop := ∃ μ, Graph.inst μ H ⊆ G

def SimpleEntailsStd (G H : Graph Iri Lit Bn) : Prop :=
  ∃ μ, Graph.inst μ H ⊆ G ∧ (Graph.inst μ H).Standard

structure Rule (Iri Lit Bn : Type) where
  prem  : Graph Iri Lit Bn
  concl : Option (Triple (Term Iri Lit Bn))

def FixesLV (V : Set Iri) (ρ : Term Iri Lit Bn → Term Iri Lit Bn) : Prop :=
  (∀ l, ρ (Term.lit l) = Term.lit l) ∧ ∀ v ∈ V, ρ (Term.iri v) = Term.iri v

def Rule.map (ρ : Term Iri Lit Bn → Term Iri Lit Bn) (r : Rule Iri Lit Bn) : Rule Iri Lit Bn :=
  ⟨Graph.mapT ρ r.prem, r.concl.map (Triple.map ρ)⟩

structure Regime (Iri Lit Bn : Type) (V : Set Iri) where
  rules : Set (Rule Iri Lit Bn)

  range : ∀ r ∈ rules, ∀ c, r.concl = some c →
    ∀ x ∈ c.terms, x ∈ r.prem.terms ∨ ∃ v ∈ V, x = Term.iri v

  uniform : ∀ ρ, FixesLV V ρ → ∀ r ∈ rules, r.map ρ ∈ rules

variable {V : Set Iri}

inductive Cl (R : Regime Iri Lit Bn V) (X : Graph Iri Lit Bn) :
    Option (Triple (Term Iri Lit Bn)) → Prop
  | base {t} : t ∈ X → Cl R X (some t)
  | step {r} : r ∈ R.rules → (∀ a ∈ r.prem, Cl R X (some a)) → Cl R X r.concl

namespace Regime
variable (R : Regime Iri Lit Bn V)

def clPos (X : Graph Iri Lit Bn) : Graph Iri Lit Bn := {t | Cl R X (some t)}

def Inconsistent (X : Graph Iri Lit Bn) : Prop := Cl R X none

def Entails (G H : Graph Iri Lit Bn) : Prop :=
  R.Inconsistent G ∨ SimpleEntails (R.clPos G) H

end Regime

def emptyRegime (Iri Lit Bn : Type) (V : Set Iri) : Regime Iri Lit Bn V where
  rules := ∅
  range := fun _ h => (Set.notMem_empty _ h).elim
  uniform := fun _ _ _ h => (Set.notMem_empty _ h).elim

end ISRDF

-- ===== module ISRDF.Semantics =====

import ISRDF.Rdf
import Mathlib.Tactic.Set

set_option autoImplicit false

namespace ISRDF

variable {Iri Lit Bn : Type} {V : Set Iri}

abbrev ISpace (Br : Type) := Set Br × Set Br

section Roles
variable {Br : Type}

def ISpace.add (p q : ISpace Br) : ISpace Br := (p.1 ∪ q.1, p.2 ∪ q.2)

def RSR (I H : Set (ISpace Br)) : Set (ISpace Br) := {q | ∀ p ∈ H, p.add q ∈ I}

def Role (I H : Set (ISpace Br)) : Set (Set (ISpace Br)) := {x | RSR I H = RSR I x}

def adj (H J : Set (ISpace Br)) : Set (ISpace Br) := {p | ∃ a ∈ H, ∃ b ∈ J, p = a.add b}

def adjFam {ι : Type} (x : Set ι) (g : ι → Set (ISpace Br)) : Set (ISpace Br) :=
  {p | ∃ f : ι → ISpace Br, (∀ i ∈ x, f i ∈ g i) ∧ p = (⋃ i ∈ x, (f i).1, ⋃ i ∈ x, (f i).2)}

def powSymj {ι : Type} (X : Set ι) (g : ι → Set (ISpace Br)) : Set (ISpace Br) :=
  ⋃ x ∈ {x : Set ι | x ⊆ X ∧ x.Nonempty}, adjFam x g

def CEnt (I Gpos Dneg : Set (ISpace Br)) : Prop := ⋃₀ Role I (adj Gpos Dneg) ⊆ I

def IC (Br : Type) : Set (ISpace Br) := {p | (p.1 ∩ p.2).Nonempty}
end Roles

structure Model (Iri Lit Bn : Type) where
  Obj : Type
  I : Set (ISpace (Triple Obj))
  interp : Term Iri Lit Bn → Obj

def IMap (N : Set (Term Iri Lit Bn)) (H : Graph Iri Lit Bn) : Set (Bn → Term Iri Lit Bn) :=
  {μ | ∀ b ∈ H.bnodes, μ b ∈ N}

def Lex (N : Set (Term Iri Lit Bn)) : Graph Iri Lit Bn := {t | ∀ x ∈ t.terms, x ∈ N}

namespace Model
variable (M : Model Iri Lit Bn)

def br (t : Triple (Term Iri Lit Bn)) : Triple M.Obj := t.map M.interp

def brG (G : Graph Iri Lit Bn) : Set (Triple M.Obj) := M.br '' G

def SentEnt (Γ Δ : Graph Iri Lit Bn) : Prop :=
  CEnt M.I (adjFam Γ fun t => {({M.br t}, ∅)}) (adjFam Δ fun t => {(∅, {M.br t})})

def groundPos (G : Graph Iri Lit Bn) : Set (ISpace (Triple M.Obj)) := {(M.brG G, ∅)}

def groundNeg (G : Graph Iri Lit Bn) : Set (ISpace (Triple M.Obj)) :=
  {p | ∃ S, S.Nonempty ∧ S ⊆ M.brG G ∧ p = (∅, S)}

def pos (N : Set (Term Iri Lit Bn)) (G : Graph Iri Lit Bn) : Set (ISpace (Triple M.Obj)) :=
  powSymj (IMap N G) fun ν => M.groundPos (G.inst ν)

def neg (N : Set (Term Iri Lit Bn)) (H : Graph Iri Lit Bn) : Set (ISpace (Triple M.Obj)) :=
  adjFam (IMap N H) fun μ => M.groundNeg (H.inst μ)

def GEnt (N : Set (Term Iri Lit Bn)) (G H : Graph Iri Lit Bn) : Prop :=
  CEnt M.I (M.pos N G) (M.neg N H)

def Incoherent (N : Set (Term Iri Lit Bn)) (G : Graph Iri Lit Bn) : Prop :=
  CEnt M.I (M.pos N G) {(∅, ∅)}

end Model

structure Base (N : Set (Term Iri Lit Bn)) where
  rel : Graph Iri Lit Bn → Graph Iri Lit Bn → Prop
  containment : ∀ Γ Δ, Γ ⊆ Lex N → Δ ⊆ Lex N → (Γ ∩ Δ).Nonempty → rel Γ Δ

variable {N : Set (Term Iri Lit Bn)}

def Model.Fit (M : Model Iri Lit Bn) (B : Base N) : Prop :=
  ∀ Γ Δ, Γ ⊆ Lex N → Δ ⊆ Lex N → B.rel Γ Δ → M.SentEnt Γ Δ

def Base.frame (B : Base N) : Set (ISpace (Triple (Term Iri Lit Bn))) :=
  IC _ ∪ {p | ∃ Γ Δ, Γ ⊆ Lex N ∧ Δ ⊆ Lex N ∧ B.rel Γ Δ ∧ p = (Γ, Δ)}

abbrev Base.herbrand (B : Base N) : Model Iri Lit Bn :=
  ⟨Term Iri Lit Bn, B.frame, fun x => x⟩

def canonicalBase (N : Set (Term Iri Lit Bn)) : Base N :=
  ⟨fun Γ Δ => (Γ ∩ Δ).Nonempty, fun _ _ _ _ h => h⟩

def Regime.base (R : Regime Iri Lit Bn V) (N : Set (Term Iri Lit Bn)) : Base N where
  rel Γ Δ := R.Inconsistent Γ ∨ (Δ ∩ R.clPos Γ).Nonempty
  containment := fun Γ _ _ _ ⟨t, ht, ht'⟩ => Or.inr ⟨t, ht', R.subset_clPos Γ ht⟩

section Structural
variable (R : Regime Iri Lit Bn V)

end Structural

def FitEnt (B : Base N) (G H : Graph Iri Lit Bn) : Prop :=
  ∀ M : Model Iri Lit Bn, M.Fit B → M.GEnt N G H

theorem recovery (B : Base N) {G H : Graph Iri Lit Bn} (hG : G.names ⊆ N) (hH : H.names ⊆ N) :
    FitEnt B G H ↔ B.herbrand.GEnt N G H := sorry

structure Admissible (N : Set (Term Iri Lit Bn)) (G H : Graph Iri Lit Bn) (V : Set Iri) : Prop where
  names : ∀ x ∈ N, Term.IsName x
  hG : G.names ⊆ N
  hH : H.names ⊆ N
  hV : ∀ v ∈ V, Term.iri v ∈ N
  skolem : ∃ sk : Bn → Iri, Set.InjOn sk G.bnodes ∧ ∀ b ∈ G.bnodes,
    Term.iri (sk b) ∈ N ∧ Term.iri (sk b) ∉ G.names ∪ H.names ∪ ((fun v => Term.iri v) '' V)

section Skolem
open Classical

noncomputable def skolemInv (sk : Bn → Iri) (S : Set Bn) (x : Term Iri Lit Bn) : Term Iri Lit Bn :=
  if h : ∃ b ∈ S, x = Term.iri (sk b) then Term.bnode h.choose else x

end Skolem

variable (R : Regime Iri Lit Bn V)

end ISRDF
