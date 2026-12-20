# The argument for `ISRDF.simple_entailment_recovery`

**What is proved.** Let R be the empty regime over the empty vocabulary V = ∅, and suppose N is admissible for G, H and ∅. Then G ⊨_B H for the base B = B_R if and only if G simply entails H.

```lean
∀ {Iri Lit Bn : Type} {N : Set (ISRDF.Term Iri Lit Bn)} {G H : ISRDF.Graph Iri Lit Bn},
  ISRDF.Admissible N G H ∅ →
    (ISRDF.FitEnt ((ISRDF.emptyRegime Iri Lit Bn ∅).base N) G H ↔ ISRDF.SimpleEntails G H)
```

## 1. The key idea

Two equivalences are chained. Theorem 2 (closure regimes) turns implication in all models fit for B_R into R-entailment for any regime R, and for the empty regime R-entailment is simple entailment.

## 2. The claims, in order

_The proof has no named intermediate claims._

## 3. Step by step

_The proof is a single term, with no separate steps to show._

## Where each hypothesis is used

| Hypothesis | In words | Enters at | Why it is needed | Checked by Lean |
| --- | --- | --- | --- | --- |
| `hA` : ISRDF.Admissible N G H ∅ | N is admissible for G, H and the empty vocabulary V = ∅ (Definition 12). | in the single term that is the proof | It is the hypothesis of Theorem 2 (closure regimes), which is applied to the empty regime to get that G ⊨_B H for B = B_R holds exactly when G R-entails H. The second equivalence, between entailment under the empty regime and simple entailment, does not use it. | unchecked |

## Notation

| In the proof | Written here as | Meaning |
| --- | --- | --- |
| `N` | N | the name set |

---

The steps, states and hypothesis uses above are generated from the Lean proof. The wording is the model's and is not checked by Lean.
