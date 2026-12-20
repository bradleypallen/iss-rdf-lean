# The argument for `ISRDF.emptyRegime_cl`

**What is proved.** Let X be a graph and let c be a triple or ⊥. If c lies in the closure of X under the empty regime, then c is a triple of X: there is a t ∈ X with c = t. In particular ⊥ is not in that closure.

```lean
∀ {Iri Lit Bn : Type} {V : Set Iri} {X : ISRDF.Graph Iri Lit Bn}
  {c : Option (ISRDF.Triple (ISRDF.Term Iri Lit Bn))},
  ISRDF.Cl (ISRDF.emptyRegime Iri Lit Bn V) X c → ∃ t ∈ X, c = some t
```

## 1. The key idea

The closure of X under a regime is built in two ways: by taking a triple of X, or by applying a rule of the regime. The empty regime has no rules, so only the first way is ever available and the closure adds nothing to X.

## 2. The claims, in order

- **c1** (case `base`, line 317): Base case: c is a triple t' that was put into the closure because t' ∈ X. Then there is a t ∈ X with t' = t.
  - Because: It follows from the membership t' ∈ X itself, taking t to be t'.
  - Lean: `t✝ : Triple (Term Iri Lit Bn); ht : t✝ ∈ X ⊢ ∃ t ∈ X, some t✝ = some t`
- **c2** (case `step`, line 318): Rule case: c is the conclusion of a rule r of the empty regime, all of whose premises are in the closure and, by the induction hypothesis, are triples of X. Then the conclusion of r is a triple of X.
  - Because: It holds vacuously, because the rule set of the empty regime is the empty set and so there is no such rule r.
  - Lean: `r✝ : Rule Iri Lit Bn; hr : r✝ ∈ (emptyRegime Iri Lit Bn V).rules; a✝ : ∀ a ∈ r✝.prem, Cl (emptyRegime Iri Lit Bn V) X (some a); a_ih✝ : ∀ a ∈ r✝.prem, ∃ t ∈ X, some a = some t ⊢ ∃ t ∈ X, r✝.concl = some t`

## 3. Step by step


### Main line

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s1 | 316 | Argue by induction on the way c entered the closure of X under the empty regime. This leaves two cases: c is a triple of X, or c is the conclusion of a rule of the regime applied to premises already in the closure. | to show: ∃ t ∈ X, c = some t | this goal is finished |

### Inside c1: Base case: c is a triple t' that was put into the closure because t' ∈ X. Then there is a t ∈ X with t' = t.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s2 | 317 | Take the base case: c is a triple t' together with the fact that t' ∈ X. What must be shown is that some t ∈ X equals t'. | to show: ∃ t ∈ X, some t✝ = some t | this goal is finished |
| s3 | 317 | Choose t to be t' itself. It lies in X by the fact just named, and t' = t' holds trivially. | to show: ∃ t ∈ X, some t✝ = some t | this goal is finished |

### Inside c2: Rule case: c is the conclusion of a rule r of the empty regime, all of whose premises are in the closure and, by the induction hypothesis, are triples of X. Then the conclusion of r is a triple of X.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s4 | 318 | Take the rule case: c is the conclusion of a rule r, together with the fact that r is one of the rules of the empty regime. The facts about the premises of r, including the induction hypothesis, are set aside and not used. | to show: ∃ t ∈ X, r✝.concl = some t | this goal is finished |
| s5 | 318 | The rules of the empty regime form the empty set, and nothing is a member of the empty set, so the assumption that r is one of those rules is contradictory. From a contradiction anything follows, which disposes of this case. | to show: ∃ t ∈ X, r✝.concl = some t | this goal is finished |

## Where each hypothesis is used

| Hypothesis | In words | Enters at | Why it is needed | Checked by Lean |
| --- | --- | --- | --- | --- |
| `h` : ISRDF.Cl (ISRDF.emptyRegime Iri Lit Bn V) X c | c, which is either a triple or ⊥, belongs to the closure of X under the empty regime. | s1 | The argument is an induction on how c came to be in the closure, so this membership is the thing the whole proof takes apart. | unchecked |

## Notation

| In the proof | Written here as | Meaning |
| --- | --- | --- |
| `Regime Iri Lit Bn V` | a regime R over V | an entailment regime over the vocabulary V of IRIs (Definition 4) |
| `emptyRegime Iri Lit Bn V` | the empty regime | the regime with no rules (R = ∅), whose entailment is simple entailment |

---

The steps, states and hypothesis uses above are generated from the Lean proof. The wording is the model's and is not checked by Lean.
