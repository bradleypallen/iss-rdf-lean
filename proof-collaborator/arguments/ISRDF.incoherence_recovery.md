# The argument for `ISRDF.incoherence_recovery`

**What is proved.** Let R be a regime over V and let N be admissible for G, the empty graph and V. Then ⟦G⟧ is incoherent in the Herbrand model H_{B_R} if and only if G is R-inconsistent.

```lean
∀ {Iri Lit Bn : Type} {V : Set Iri} {N : Set (ISRDF.Term Iri Lit Bn)}
  (R : ISRDF.Regime Iri Lit Bn V) {G : ISRDF.Graph Iri Lit Bn},
  ISRDF.Admissible N G ∅ V → ((R.base N).herbrand.Incoherent N G ↔ R.Inconsistent G)
```

> Proof-contract status: **restatable_with_weak_points**. See the weak points below.

## 1. The key idea

In the Herbrand model H_{B_R}, incoherence of ⟦G⟧ says that for every nonempty set x of maps in IMap(N, G) the pair ⟨⋃_{ν ∈ x} ν(G), ∅⟩ is in the frame of B_R, and with an empty succedent that can only mean the union of instances is R-inconsistent. R-inconsistency is preserved by any map on terms that fixes L ∪ V, so it passes from G to every instance ν(G), and it passes back from the Skolem instance ν_sk(G) to G along the map σ with σ(ν_sk(G)) = G.

## 2. The claims, in order

- **c1** (case `mp`, line 683): First direction: if for every nonempty set x of maps in IMap(N, G) the pair ⟨⋃_{ν ∈ x} ν(G), ∅⟩ is in the frame of B_R, then G is R-inconsistent.
  - Because: Supposing G is not R-inconsistent, the assumption applied to the single map ν_sk forces ν_sk(G) to be R-inconsistent, and the map σ carries that back to G, a contradiction.
  - Lean: `(∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame) → R.Inconsistent G`
  - **c2** (claim `hνsk, hσ, hσG`, line 685): There are a map ν_sk in IMap(N, G) and a map σ on terms such that σ fixes L ∪ V and σ(ν_sk(G)) = G.
    - Because: This is the Skolemization lemma (Lemma 5) applied to the admissibility of N.
    - Lean: `hνsk : νsk ∈ IMap N G; hσ : FixesLV V σ; hσG : Graph.mapT σ (Graph.inst νsk G) = G`
  - **c3** (claim `hpair`, line 686): The pair ⟨⋃_{ν ∈ {ν_sk}} ν(G), ∅⟩ is in the frame of B_R.
    - Because: It is the assumption of this direction applied to the set {ν_sk}, which is nonempty and contained in IMap(N, G).
    - Lean: `hpair : (⋃ ν ∈ {νsk}, Graph.inst ν G, ∅) ∈ (R.base N).frame`
  - **c4** (claim `hΓlex`, line 688): ν_sk(G) ⊆ Lex(N).
    - Because: The names of G lie in N by admissibility and ν_sk is in IMap(N, G), so every term of ν_sk(G) is in N.
    - Lean: `hΓlex : Graph.inst νsk G ⊆ Lex N`
  - **c5** (claim `hi`, line 689): Either ν_sk(G) is R-inconsistent or some triple lies in both ∅ and cl(ν_sk(G)); in the first of these cases, ν_sk(G) is R-inconsistent.
    - Because: The pair ⟨ν_sk(G), ∅⟩ is in the frame of B_R and both of its components lie in Lex(N), so the characterization of that frame gives exactly these two alternatives.
    - Lean: `hi : R.Inconsistent (Graph.inst νsk G)`
  - **c6** (case `mp.inl`, line 690): The case in which ν_sk(G) is R-inconsistent: this is contradictory.
    - Because: Since σ fixes L ∪ V, σ(ν_sk(G)) is R-inconsistent, and σ(ν_sk(G)) = G, against the supposition that G is not R-inconsistent.
    - Lean: `False`
  - **c7** (case `mp.inr`, line 693): The case in which some triple t lies in ∅ and in cl(ν_sk(G)): this is contradictory.
    - Because: No triple belongs to the empty set.
    - Lean: `False`
- **c8** (case `mpr`, line 694): Second direction: if G is R-inconsistent, then for every nonempty set x of maps in IMap(N, G) the pair ⟨⋃_{ν ∈ x} ν(G), ∅⟩ is in the frame of B_R.
  - Because: By the characterization of the frame of B_R it is enough that ⋃_{ν ∈ x} ν(G) is R-inconsistent, and this follows from the R-inconsistency of a single instance ν₀(G) with ν₀ in x, since R-inconsistency passes to larger sets.
  - Lean: `R.Inconsistent G → ∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame`
  - **c9** (claim `hΓlex`, line 695): ⋃_{ν ∈ x} ν(G) ⊆ Lex(N).
    - Because: Each ν in x is in IMap(N, G) and the names of G lie in N, so each ν(G) is contained in Lex(N).
    - Lean: `hΓlex : ⋃ ν ∈ x, Graph.inst ν G ⊆ Lex N`
    - **c10** (claim `hν`, line 698): The triple t under consideration lies in ν(G) for some map ν in x.
      - Because: This is what it means for t to belong to the union ⋃_{ν ∈ x} ν(G).
      - Lean: `hν : ν ∈ x`
  - **c11** (claim `hν₀`, line 702): There is a map ν₀ in x.
    - Because: x is nonempty.
    - Lean: `hν₀ : ν₀ ∈ x`

## 3. Step by step


### Main line

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s1 | 680 | Restate incoherence of ⟦G⟧ in H_{B_R} in unfolded form: for every nonempty set x of maps in IMap(N, G), the pair ⟨⋃_{ν ∈ x} B(ν(G)), ∅⟩ is among the good implications of H_{B_R}. | to show: (R.base N).herbrand.Incoherent N G ↔ R.Inconsistent G | left to show: (∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, (R.base N).herbrand.brG (Graph.inst ν G), ∅) ∈ (R.base N).herbrand.I) ↔ R.Inconsistent G |
| s2 | 681 | In the Herbrand model B(Γ) = Γ, so B(ν(G)) is just ν(G); and the good implications of H_{B_R} are the frame of B_R. The condition becomes: ⟨⋃_{ν ∈ x} ν(G), ∅⟩ is in the frame of B_R for every nonempty x ⊆ IMap(N, G). | to show: (∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, (R.base N).herbrand.brG (Graph.inst ν G), ∅) ∈ (R.base N).herbrand.I) ↔ R.Inconsistent G | left to show: (∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame) ↔ R.Inconsistent G |
| s3 | 682 | Split the equivalence into its two directions and prove each separately. | to show: (∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame) ↔ R.Inconsistent G | splits into 2 goals: mp: (∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame) → R.Inconsistent G; mpr: R.Inconsistent G → ∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame |

### Inside c1: First direction: if for every nonempty set x of maps in IMap(N, G) the pair ⟨⋃_{ν ∈ x} ν(G), ∅⟩ is in the frame of B_R, then G is R-inconsistent.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s4 | 683 | Prove the first direction: from the condition on the frame of B_R, derive that G is R-inconsistent, by contradiction through the Skolem instance ν_sk(G). | to show: (∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame) → R.Inconsistent G | this goal is finished |
| s5 | 683 | Assume that for every nonempty x ⊆ IMap(N, G) the pair ⟨⋃_{ν ∈ x} ν(G), ∅⟩ is in the frame of B_R. It remains to show that G is R-inconsistent. | to show: (∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame) → R.Inconsistent G | now known: h : ∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame; left to show: R.Inconsistent G |
| s6 | 684 | Suppose, for contradiction, that G is not R-inconsistent. | to show: R.Inconsistent G | now known: hcons : ¬R.Inconsistent G; left to show: False |

### Inside c2: There are a map ν_sk in IMap(N, G) and a map σ on terms such that σ fixes L ∪ V and σ(ν_sk(G)) = G.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s7 | 685 | Apply the Skolemization lemma to the admissibility of N to get a map ν_sk in IMap(N, G) and a map σ on terms that fixes L ∪ V and satisfies σ(ν_sk(G)) = G. The lemma's remaining clause, about the second graph, is not kept. | to show: False | now known: νsk : Bn → Term Iri Lit Bn; now known: σ : Term Iri Lit Bn → Term Iri Lit Bn; now known: hνsk : νsk ∈ IMap N G; now known: hσ : FixesLV V σ; now known: hσG : Graph.mapT σ (Graph.inst νsk G) = G |

### Inside c3: The pair ⟨⋃_{ν ∈ {ν_sk}} ν(G), ∅⟩ is in the frame of B_R.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s8 | 686 | Apply the assumption to the set {ν_sk}, which is nonempty and contained in IMap(N, G), to get that ⟨⋃_{ν ∈ {ν_sk}} ν(G), ∅⟩ is in the frame of B_R. | to show: False | now known: hpair : (⋃ ν ∈ {νsk}, Graph.inst ν G, ∅) ∈ (R.base N).frame |
| s9 | 686 | Check that {ν_sk} ⊆ IMap(N, G), as the assumption requires of the set it is applied to. **By automation.** Fact: {νsk} ⊆ IMap N G. Reason: A one-element set is contained in a set exactly when its element belongs to it, and ν_sk is in IMap(N, G) by the Skolemization lemma. | to show: {νsk} ⊆ IMap N G | this goal is finished |

### Inside c1: First direction: if for every nonempty set x of maps in IMap(N, G) the pair ⟨⋃_{ν ∈ x} ν(G), ∅⟩ is in the frame of B_R, then G is R-inconsistent.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s10 | 687 | A union over the one-element set {ν_sk} is just its single member, so the fact now reads: ⟨ν_sk(G), ∅⟩ is in the frame of B_R. | to show: False | hpair changes from: (⋃ ν ∈ {νsk}, Graph.inst ν G, ∅) ∈ (R.base N).frame to: (Graph.inst νsk G, ∅) ∈ (R.base N).frame |

### Inside c4: ν_sk(G) ⊆ Lex(N).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s11 | 688 | Record that ν_sk(G) ⊆ Lex(N): the names of G lie in N by admissibility, and ν_sk is in IMap(N, G). | to show: False | now known: hΓlex : Graph.inst νsk G ⊆ Lex N |

### Inside c5: Either ν_sk(G) is R-inconsistent or some triple lies in both ∅ and cl(ν_sk(G)); in the first of these cases, ν_sk(G) is R-inconsistent.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s12 | 689 | Apply the characterization of the frame of B_R to the pair ⟨ν_sk(G), ∅⟩, both of whose components lie in Lex(N) (the empty set trivially). It gives two cases: ν_sk(G) is R-inconsistent, or some triple t lies in ∅ and in cl(ν_sk(G)). | to show: False | now known: hi : R.Inconsistent (Graph.inst νsk G); splits into 2 goals: mp.inl: False; mp.inr: False |

### Inside c6: The case in which ν_sk(G) is R-inconsistent: this is contradictory.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s13 | 690 | Treat the case in which ν_sk(G) is R-inconsistent: transport the inconsistency along σ to G, contradicting the supposition. | to show: False | this goal is finished |
| s14 | 690 | Since G was supposed not to be R-inconsistent, the contradiction is reached once G is shown to be R-inconsistent; so that is now the thing to show. | to show: False | left to show: R.Inconsistent G |
| s15 | 691 | Because σ fixes L ∪ V, it preserves R-inconsistency; so from ν_sk(G) being R-inconsistent, σ(ν_sk(G)) is R-inconsistent. | to show: R.Inconsistent G | now known: this : R.Inconsistent (Graph.mapT σ (Graph.inst νsk G)) |
| s16 | 692 | Replace σ(ν_sk(G)) by G, using σ(ν_sk(G)) = G. The fact just obtained now says that G is R-inconsistent, which is what was to be shown. | to show: R.Inconsistent G | this goal is finished |

### Inside c7: The case in which some triple t lies in ∅ and in cl(ν_sk(G)): this is contradictory.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s17 | 693 | Treat the case in which some triple t lies in ∅ and in cl(ν_sk(G)): this cannot happen. | to show: False | this goal is finished |
| s18 | 693 | The triple t is supposed to belong to the empty set, and that is already the contradiction. | to show: False | this goal is finished |

### Inside c8: Second direction: if G is R-inconsistent, then for every nonempty set x of maps in IMap(N, G) the pair ⟨⋃_{ν ∈ x} ν(G), ∅⟩ is in the frame of B_R.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s19 | 694 | Prove the second direction: from G being R-inconsistent, derive the condition on the frame of B_R for every nonempty set of maps in IMap(N, G). | to show: R.Inconsistent G → ∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame | this goal is finished |
| s20 | 694 | Assume G is R-inconsistent, and take any set x of maps with x ⊆ IMap(N, G) and x nonempty. It remains to show that ⟨⋃_{ν ∈ x} ν(G), ∅⟩ is in the frame of B_R. | to show: R.Inconsistent G → ∀ x ⊆ IMap N G, x.Nonempty → (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame | now known: hi : R.Inconsistent G; now known: x : Set (Bn → Term Iri Lit Bn); now known: hx : x ⊆ IMap N G; now known: hne : x.Nonempty; left to show: (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame |

### Inside c9: ⋃_{ν ∈ x} ν(G) ⊆ Lex(N).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s21 | 695 | First establish that ⋃_{ν ∈ x} ν(G) ⊆ Lex(N), which is needed before the characterization of the frame of B_R can be applied. | to show: (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame | now known: hΓlex : ⋃ ν ∈ x, Graph.inst ν G ⊆ Lex N |
| s22 | 696 | Take a triple t in ⋃_{ν ∈ x} ν(G); it must be shown that t is in Lex(N). | to show: ⋃ ν ∈ x, Graph.inst ν G ⊆ Lex N | now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ ⋃ ν ∈ x, Graph.inst ν G; left to show: t ∈ Lex N |
| s23 | 697 | Spell out membership in the union: there is some map in x under which t belongs to the instance of G. | to show: t ∈ Lex N | ht changes from: t ∈ ⋃ ν ∈ x, Graph.inst ν G to: ∃ i ∈ x, t ∈ Graph.inst i G |

### Inside c10: The triple t under consideration lies in ν(G) for some map ν in x.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s24 | 698 | Fix such a map: a ν in x with t in ν(G). | to show: t ∈ Lex N | now known: ν : Bn → Term Iri Lit Bn; now known: hν : ν ∈ x; ht changes from: ∃ i ∈ x, t ∈ Graph.inst i G to: t ∈ Graph.inst ν G |

### Inside c9: ⋃_{ν ∈ x} ν(G) ⊆ Lex(N).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s25 | 699 | Since ν is in x and x ⊆ IMap(N, G), ν is in IMap(N, G); as the names of G lie in N by admissibility, ν(G) ⊆ Lex(N), and so t is in Lex(N). | to show: t ∈ Lex N | this goal is finished |

### Inside c8: Second direction: if G is R-inconsistent, then for every nonempty set x of maps in IMap(N, G) the pair ⟨⋃_{ν ∈ x} ν(G), ∅⟩ is in the frame of B_R.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s26 | 700 | Apply the characterization of the frame of B_R, legitimate because ⋃_{ν ∈ x} ν(G) and ∅ both lie in Lex(N). It now suffices to show that ⋃_{ν ∈ x} ν(G) is R-inconsistent or that some triple lies in both ∅ and cl(⋃_{ν ∈ x} ν(G)). | to show: (⋃ ν ∈ x, Graph.inst ν G, ∅) ∈ (R.base N).frame | left to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty (∅ ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)) |
| s27 | 701 | Choose the first alternative: show that ⋃_{ν ∈ x} ν(G) is R-inconsistent. | to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty (∅ ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)) | left to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) |

### Inside c11: There is a map ν₀ in x.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s28 | 702 | Since x is nonempty, pick a map ν₀ in x. | to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) | now known: ν₀ : Bn → Term Iri Lit Bn; now known: hν₀ : ν₀ ∈ x |

### Inside c8: Second direction: if G is R-inconsistent, then for every nonempty set x of maps in IMap(N, G) the pair ⟨⋃_{ν ∈ x} ν(G), ∅⟩ is in the frame of B_R.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s29 | 703 | ν₀, extended to terms, fixes L ∪ V, so it preserves R-inconsistency: as G is R-inconsistent, so is ν₀(G). Since ν₀ is in x, ν₀(G) ⊆ ⋃_{ν ∈ x} ν(G), and R-inconsistency passes to larger sets, so the union is R-inconsistent. | to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) | this goal is finished |

## Where each hypothesis is used

| Hypothesis | In words | Enters at | Why it is needed | Checked by Lean |
| --- | --- | --- | --- | --- |
| `hA` : ISRDF.Admissible N G ∅ V | N is admissible for G, the empty graph and V. | s7, s11, s25 | It supplies the Skolemizing map ν_sk and the map σ that undoes it, used to go from incoherence to R-inconsistency. Its clause that the names of G lie in N places every instance of G under a map in IMap(N, G) inside Lex(N), which is what allows the characterization of the frame of B_R to be applied in both directions. | unchecked |

## Weak points

Places where the proof is accepted by Lean but is not shaped like an argument.

- **C3-anonymous@s15** — an intermediate fact is introduced without a name; name it so the argument can refer to it. The fact that σ(ν_sk(G)) is R-inconsistent is introduced without a name and is at once rewritten into the conclusion that G is R-inconsistent. Lean accepts this, but it is the one place in this direction where the regime's invariance under maps fixing L ∪ V does its work, and an unnamed fact cannot be pointed to when the argument is restated.

## Notation

| In the proof | Written here as | Meaning |
| --- | --- | --- |
| `N` | N | the name set |
| `Lex N` | Lex(N) | the triples all of whose terms are in N |
| `Regime Iri Lit Bn V` | a regime R over V | an entailment regime over the vocabulary V of IRIs (Definition 4) |
| `R.base N` | B_R | the base specified by the regime R (Definition 13) |
| `νsk` | ν_sk | the Skolemizing instance mapping of Lemma 5, sending the blank nodes of G to fresh IRIs in N |

---

The steps, states and hypothesis uses above are generated from the Lean proof. The wording is the model's and is not checked by Lean.
