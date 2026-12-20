# The argument for `ISRDF.closure_regimes`

**What is proved.** Let R be a regime over V, and suppose N is admissible for G, H and V. Then G ⊨_B H with B = B_R if and only if G R-entails H.

```lean
∀ {Iri Lit Bn : Type} {V : Set Iri} {N : Set (ISRDF.Term Iri Lit Bn)}
  (R : ISRDF.Regime Iri Lit Bn V) {G H : ISRDF.Graph Iri Lit Bn},
  ISRDF.Admissible N G H V → (ISRDF.FitEnt (R.base N) G H ↔ R.Entails G H)
```

## 1. The key idea

Two equivalences are chained through the Herbrand model of B_R. Theorem 1 (Recovery) replaces implication in all models fit for B_R by implication in the single model H_B with B = B_R, and Lemma 7 (Witness characterization) says that implication in that model is exactly R-entailment.

## 2. The claims, in order

_The proof has no named intermediate claims._

## 3. Step by step

_The proof is a single term, with no separate steps to show._

## Where each hypothesis is used

| Hypothesis | In words | Enters at | Why it is needed | Checked by Lean |
| --- | --- | --- | --- | --- |
| `hA` : ISRDF.Admissible N G H V | N is admissible for G, H and V (Definition 12). | in the single term that is the proof | It is used twice. Two of its clauses, that the names of G lie in N and that the names of H lie in N, are the conditions under which Theorem 1 (Recovery) applies to B_R; and the hypothesis as a whole is what Lemma 7 (Witness characterization) asks for in order to equate ⟦G⟧ \|~ ⟦H⟧ in the Herbrand model of B_R with R-entailment of H by G. | unchecked |

## Notation

| In the proof | Written here as | Meaning |
| --- | --- | --- |
| `N` | N | the name set |
| `Regime Iri Lit Bn V` | a regime R over V | an entailment regime over the vocabulary V of IRIs (Definition 4) |
| `R.base N` | B_R | the base specified by the regime R (Definition 13) |
| `R.Entails G H` | G R-entails H | entailment of H by G under the regime R |
| `Admissible N G H V` | N is admissible for G, H and V | Definition 12 |

---

The steps, states and hypothesis uses above are generated from the Lean proof. The wording is the model's and is not checked by Lean.
