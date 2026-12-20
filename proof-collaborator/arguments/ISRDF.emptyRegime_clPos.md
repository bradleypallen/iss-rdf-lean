# The argument for `ISRDF.emptyRegime_clPos`

**What is proved.** For every vocabulary V and every graph X, under the empty regime over V, cl(X) = X.

```lean
∀ {Iri Lit Bn : Type} (V : Set Iri) (X : ISRDF.Graph Iri Lit Bn),
  (ISRDF.emptyRegime Iri Lit Bn V).clPos X = X
```

## 1. The key idea

By a lemma about the empty regime, every element of the closure of X is a triple of X; and by the base clause in the definition of the closure, every triple of X is in its closure. So cl(X) and X have the same triples. The lemma, proved separately, is where the empty regime's having no rules is used.

## 2. The claims, in order

- **c1** (case `mp`, line 324): First direction of the equivalence: if a triple t is in cl(X) under the empty regime, then t is in X.
  - Because: It follows from the lemma that, under the empty regime, every element of the closure of X is a triple of X.
  - Lean: `t ∈ (emptyRegime Iri Lit Bn V).clPos X → t ∈ X`
  - **c2** (claim `ht', e`, line 325): There is a triple t' in X such that t and t', each regarded as an element of the closure (a triple rather than ⊥), are the same element.
    - Because: It follows from applying the lemma on the closure under the empty regime to the assumption that t is in cl(X).
    - Lean: `ht' : t' ∈ X; e : some t = some t'`
- **c3** (case `mpr`, line 327): Second direction of the equivalence: if a triple t is in X, then t is in cl(X) under the empty regime.
  - Because: It follows from the base clause in the definition of the closure, which puts every triple of X into the closure of X.
  - Lean: `t ∈ X → t ∈ (emptyRegime Iri Lit Bn V).clPos X`

## 3. Step by step


### Main line

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s1 | 322 | To show that the two graphs cl(X) and X are equal, fix an arbitrary triple t and show that t is in cl(X) exactly when t is in X. | to show: (emptyRegime Iri Lit Bn V).clPos X = X | now known: t : Triple (Term Iri Lit Bn); left to show: t ∈ (emptyRegime Iri Lit Bn V).clPos X ↔ t ∈ X |
| s2 | 323 | Split the 'exactly when' into its two directions: from t in cl(X) to t in X, and from t in X to t in cl(X). | to show: t ∈ (emptyRegime Iri Lit Bn V).clPos X ↔ t ∈ X | splits into 2 goals: mp: t ∈ (emptyRegime Iri Lit Bn V).clPos X → t ∈ X; mpr: t ∈ X → t ∈ (emptyRegime Iri Lit Bn V).clPos X |

### Inside c1: First direction of the equivalence: if a triple t is in cl(X) under the empty regime, then t is in X.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s3 | 324 | Prove the first direction: assuming t is in cl(X), use the lemma that the closure under the empty regime contains only triples of X to conclude that t is in X. | to show: t ∈ (emptyRegime Iri Lit Bn V).clPos X → t ∈ X | this goal is finished |
| s4 | 324 | Assume that t is in cl(X) under the empty regime; it remains to show that t is in X. | to show: t ∈ (emptyRegime Iri Lit Bn V).clPos X → t ∈ X | now known: h : t ∈ (emptyRegime Iri Lit Bn V).clPos X; left to show: t ∈ X |

### Inside c2: There is a triple t' in X such that t and t', each regarded as an element of the closure (a triple rather than ⊥), are the same element.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s5 | 325 | Apply the lemma that, under the empty regime, every element of the closure of X is a triple of X. Since t is in cl(X), this gives a triple t' in X that is the same element of the closure as t. | to show: t ∈ X | now known: t' : Triple (Term Iri Lit Bn); now known: ht' : t' ∈ X; now known: e : some t = some t' |

### Inside c1: First direction of the equivalence: if a triple t is in cl(X) under the empty regime, then t is in X.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s6 | 326 | Two triples that are the same element of the closure are the same triple, so t = t'. Replacing t' by t in the fact that t' is in X gives that t is in X, which finishes this direction. | to show: t ∈ X | this goal is finished |

### Inside c3: Second direction of the equivalence: if a triple t is in X, then t is in cl(X) under the empty regime.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s7 | 327 | Prove the second direction: a triple of X is in cl(X) by the base clause of the closure. | to show: t ∈ X → t ∈ (emptyRegime Iri Lit Bn V).clPos X | this goal is finished |
| s8 | 327 | Given that t is in X, the base clause in the definition of the closure says that t is in the closure of X, and since t is a triple rather than ⊥ this is exactly t in cl(X). | to show: t ∈ X → t ∈ (emptyRegime Iri Lit Bn V).clPos X | this goal is finished |

## Where each hypothesis is used

| Hypothesis | In words | Enters at | Why it is needed | Checked by Lean |
| --- | --- | --- | --- | --- |
| _(none)_ | | | | |

## Notation

| In the proof | Written here as | Meaning |
| --- | --- | --- |
| `Regime Iri Lit Bn V` | a regime R over V | an entailment regime over the vocabulary V of IRIs (Definition 4) |
| `emptyRegime Iri Lit Bn V` | the empty regime | the regime with no rules (R = ∅), whose entailment is simple entailment |

---

The steps, states and hypothesis uses above are generated from the Lean proof. The wording is the model's and is not checked by Lean.
