# The argument for `ISRDF.emptyRegime_entails_iff`

**What is proved.** For every vocabulary V and all graphs G and H: G entails H under the empty regime over V if and only if G simply entails H, that is, if and only if some μ has μ(H) ⊆ G.

```lean
∀ {Iri Lit Bn : Type} (V : Set Iri) (G H : ISRDF.Graph Iri Lit Bn),
  (ISRDF.emptyRegime Iri Lit Bn V).Entails G H ↔ ISRDF.SimpleEntails G H
```

## 1. The key idea

R-entailment of H by G means: either G is R-inconsistent, or cl(G) simply entails H. For the empty regime the first alternative never holds and cl(G) is just G, so what is left is exactly that G simply entails H.

## 2. The claims, in order

_The proof has no named intermediate claims._

## 3. Step by step


### Main line

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s1 | 337 | Unpack 'G entails H under the empty regime' into its two alternatives, 'G is inconsistent under the empty regime' or 'cl(G) simply entails H', then drop the first alternative and replace cl(G) by G. Both sides of the equivalence are then the same statement, that G simply entails H. **By automation.** Fact: (emptyRegime Iri Lit Bn V).Entails G H ↔ SimpleEntails G H. Reason: By definition, G R-entails H when G is R-inconsistent or cl(G) simply entails H. Two facts already established about the empty regime settle the rest: no graph is inconsistent under it, so the first alternative is false, and cl(X) = X for every graph X, so the second alternative reads 'G simply entails H'. | to show: (emptyRegime Iri Lit Bn V).Entails G H ↔ SimpleEntails G H | this goal is finished |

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
