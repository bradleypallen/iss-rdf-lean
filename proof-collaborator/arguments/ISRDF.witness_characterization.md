# The argument for `ISRDF.witness_characterization`

**What is proved.** Let R be a regime over V and let N be admissible for G, H and V. Then ⟦G⟧ |~ ⟦H⟧ in H_{B_R}, the Herbrand model of the base B_R, if and only if G R-entails H.

```lean
∀ {Iri Lit Bn : Type} {V : Set Iri} {N : Set (ISRDF.Term Iri Lit Bn)}
  (R : ISRDF.Regime Iri Lit Bn V) {G H : ISRDF.Graph Iri Lit Bn},
  ISRDF.Admissible N G H V → ((R.base N).herbrand.GEnt N G H ↔ R.Entails G H)
```

## 1. The key idea

In the Herbrand model of B_R a pair ⟨Γ, Δ⟩ over Lex(N) is a good implication exactly when Γ is R-inconsistent or Δ meets cl(Γ), so the question is whether every selection of a nonempty part from each instance of H must hit the closure of the chosen instances of G. A witness μ₀ with μ₀(H) ⊆ cl(G) forces this, because composing it with any instance ν₀ of G gives a coordinate ν₀∘μ₀ whose whole instance lies in the closure; and with no witness, the Skolem instance Γ = ν_sk(G) together with the selection 'the part of each μ(H) outside cl(Γ)' is a pair that cannot be good, because the map σ undoing the Skolemization carries closure facts about Γ back to G.

## 2. The claims, in order

- **c1** (case `mp`, line 612): The 'only if' direction: suppose that for every nonempty set x of maps in IMap(N, G), and every selection S of a nonempty part S(μ) ⊆ μ(H) for each μ in IMap(N, H), the pair ⟨⋃_{ν∈x} ν(G), ⋃_{μ∈IMap(N,H)} S(μ)⟩ is in the frame of B_R. Then G R-entails H.
  - Because: If G did not R-entail H, the Skolem instance Γ = ν_sk(G) and the selection S(μ) = μ(H) \ cl(Γ) would give a pair that the supposition puts in the frame, while the description of the frame of B_R says it cannot be there.
  - Lean: `(∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame) → R.Entails G H`
  - **c2** (claim `hcons, hnowit`, line 616): G is not R-inconsistent, and there is no map μ on blank nodes with μ(H) ⊆ cl(G).
    - Because: This is what denying 'G R-entails H' comes to, since G R-entails H means that G is R-inconsistent or cl(G) simply entails H.
    - Lean: `hcons : ¬R.Inconsistent G; hnowit : ∀ (x : Bn → Term Iri Lit Bn), ¬Graph.inst x H ⊆ R.clPos G`
  - **c3** (claim `hνsk, hσ, hσG, hσH`, line 617): There are a map ν_sk in IMap(N, G) and a map σ on terms such that σ fixes L ∪ V, σ(ν_sk(G)) = G, and σ(x) = x for every term x occurring in a triple of H.
    - Because: This is Lemma 5 (Skolemization) applied to the admissibility of N for G, H and V.
    - Lean: `hνsk : νsk ∈ IMap N G; hσ : FixesLV V σ; hσG : Graph.mapT σ (Graph.inst νsk G) = G; hσH : ∀ t ∈ H, ∀ x ∈ t.terms, σ x = x`
  - **c4** (claim `hΓdef`, line 618): Γ denotes the Skolem instance ν_sk(G).
    - Because: It is a definition, introduced so that the instance can be referred to by one letter.
    - Lean: `hΓdef : Γ = Graph.inst νsk G`
  - **c5** (claim `hΓcons`, line 619): Γ is not R-inconsistent.
    - Because: A map fixing L ∪ V sends R-inconsistent sets to R-inconsistent sets, so if Γ were R-inconsistent then σ(Γ) = G would be too, and G is not.
    - Lean: `hΓcons : ¬R.Inconsistent Γ`
    - **c6** (claim `hiσ`, line 622): σ(Γ) is R-inconsistent.
      - Because: Γ is R-inconsistent by the supposition being refuted, and σ fixes L ∪ V, so it sends R-inconsistent sets to R-inconsistent sets.
      - Lean: `hiσ : R.Inconsistent (Graph.mapT σ Γ)`
  - **c7** (claim `hSne`, line 624): For every μ in IMap(N, H), the set μ(H) \ cl(Γ) is nonempty.
    - Because: Otherwise μ(H) ⊆ cl(Γ), and applying σ would give (σ∘μ)(H) ⊆ cl(G), a witness of the kind that the denial of R-entailment rules out, since it says no map sends H into cl(G).
    - Lean: `hSne : ∀ μ ∈ IMap N H, Set.Nonempty (Graph.inst μ H \ R.clPos Γ)`
  - **c8** (claim `hpair`, line 633): The pair ⟨⋃_{ν∈{ν_sk}} ν(G), ⋃_{μ∈IMap(N,H)} (μ(H) \ cl(Γ))⟩ is in the frame of B_R.
    - Because: It is the supposition of this direction applied to x = {ν_sk} and S(μ) = μ(H) \ cl(Γ), which is allowed because ν_sk is in IMap(N, G) and each μ(H) \ cl(Γ) is a nonempty part of μ(H).
    - Lean: `hpair : (⋃ ν ∈ {νsk}, Graph.inst ν G, ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ) ∈ (R.base N).frame`
  - **c9** (claim `hΓlex`, line 636): Γ ⊆ Lex(N).
    - Because: The names of G lie in N by admissibility and ν_sk sends the blank nodes of G into N, so every term of ν_sk(G) is in N.
    - Lean: `hΓlex : Γ ⊆ Lex N`
  - **c10** (claim `hΔlex`, line 637): ⋃_{μ∈IMap(N,H)} (μ(H) \ cl(Γ)) ⊆ Lex(N).
    - Because: Each triple of the union lies in μ(H) for some μ in IMap(N, H), and μ(H) ⊆ Lex(N) because the names of H lie in N.
    - Lean: `hΔlex : ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ ⊆ Lex N`
    - **c11** (claim `hμ`, line 640): The triple t under consideration lies in S(μ) for some μ in IMap(N, H).
      - Because: This is what membership of t in the union ⋃_{μ∈IMap(N,H)} S(μ) says.
      - Lean: `hμ : μ ∈ IMap N H`
  - **c12** (claim `hi`, line 642): Either Γ is R-inconsistent, or some triple t lies both in ⋃_{μ∈IMap(N,H)} (μ(H) \ cl(Γ)) and in cl(Γ); the first alternative is the fact named here.
    - Because: Γ and the union are both inside Lex(N), so the description of the frame of B_R applies to the pair ⟨Γ, ⋃_{μ∈IMap(N,H)} (μ(H) \ cl(Γ))⟩, which was shown to be in the frame, and yields these two alternatives.
    - Lean: `hi : R.Inconsistent Γ`
  - **c13** (case `mp.inl`, line 643): First case, in which Γ is R-inconsistent: this is a contradiction.
    - Because: Γ was shown earlier not to be R-inconsistent, since an R-inconsistency of Γ would pass along σ to G.
    - Lean: `False`
  - **c14** (case `mp.inr`, line 644): Second case, in which some t lies in the union of the sets μ(H) \ cl(Γ) and also in cl(Γ): this is a contradiction.
    - Because: Every member of that union was chosen outside cl(Γ).
    - Lean: `False`
    - **c15** (claim `hnot`, line 645): The triple t is not in cl(Γ).
      - Because: t belongs to μ(H) \ cl(Γ) for some μ in IMap(N, H).
      - Lean: `hnot : t ∉ R.clPos Γ`
- **c16** (case `mpr`, line 647): The 'if' direction: suppose G R-entails H. Then for every nonempty set x of maps in IMap(N, G), and every selection S of a nonempty part S(μ) ⊆ μ(H) for each μ in IMap(N, H), the pair ⟨⋃_{ν∈x} ν(G), ⋃_{μ∈IMap(N,H)} S(μ)⟩ is in the frame of B_R.
  - Because: Fixing one ν₀ in x, an R-inconsistency of G passes to ν₀(G) and so to the union, while a witness μ₀ gives the coordinate ν₀∘μ₀, whose selected part lies in the closure of the union.
  - Lean: `R.Entails G H → ∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame`
  - **c17** (claim `hΓlex`, line 649): ⋃_{ν∈x} ν(G) ⊆ Lex(N).
    - Because: Each triple of the union lies in ν(G) for some ν in x ⊆ IMap(N, G), and ν(G) ⊆ Lex(N) because the names of G lie in N.
    - Lean: `hΓlex : ⋃ ν ∈ x, Graph.inst ν G ⊆ Lex N`
    - **c18** (claim `hν`, line 652): The triple t under consideration lies in ν(G) for some ν in x.
      - Because: This is what membership of t in the union ⋃_{ν∈x} ν(G) says.
      - Lean: `hν : ν ∈ x`
  - **c19** (claim `hΔlex`, line 654): ⋃_{μ∈IMap(N,H)} S(μ) ⊆ Lex(N).
    - Because: Each triple of the union lies in S(μ) ⊆ μ(H) for some μ in IMap(N, H), and μ(H) ⊆ Lex(N) because the names of H lie in N.
    - Lean: `hΔlex : ⋃ μ ∈ IMap N H, S μ ⊆ Lex N`
    - **c20** (claim `hμ`, line 657): The triple t under consideration lies in S(μ) for some μ in IMap(N, H).
      - Because: This is what membership of t in the union ⋃_{μ∈IMap(N,H)} S(μ) says.
      - Lean: `hμ : μ ∈ IMap N H`
  - **c21** (claim `hν₀`, line 660): There is a map ν₀ in x.
    - Because: x is nonempty.
    - Lean: `hν₀ : ν₀ ∈ x`
  - **c22** (claim `hsub`, line 661): ν₀(G) ⊆ ⋃_{ν∈x} ν(G).
    - Because: ν₀ is one of the members of x over which the union is taken.
    - Lean: `hsub : Graph.inst ν₀ G ⊆ ⋃ ν ∈ x, Graph.inst ν G`
  - **c23** (claim `hi`, line 662): Either G is R-inconsistent, or there is a map μ₀ with μ₀(H) ⊆ cl(G); the first alternative is the fact named here.
    - Because: These are the two ways in which G can R-entail H, by the definition of R-entailment.
    - Lean: `hi : R.Inconsistent G`
  - **c24** (case `mpr.inl`, line 663): First case, in which G is R-inconsistent: ⋃_{ν∈x} ν(G) is R-inconsistent or ⋃_{μ} S(μ) meets cl(⋃_{ν∈x} ν(G)).
    - Because: The first alternative holds: ν₀, extended to terms, fixes L ∪ V, so ν₀(G) is R-inconsistent, and ν₀(G) is contained in the union.
    - Lean: `R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))`
  - **c25** (case `mpr.inr`, line 665): Second case, in which μ₀(H) ⊆ cl(G) for some μ₀: ⋃_{ν∈x} ν(G) is R-inconsistent or ⋃_{μ} S(μ) meets cl(⋃_{ν∈x} ν(G)).
    - Because: The second alternative holds: any triple b selected in S(ν₀∘μ₀) lies in ν₀(μ₀(H)), which is inside cl(⋃_{ν∈x} ν(G)).
    - Lean: `R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G))`
    - **c26** (claim `hμ'`, line 666): The composite ν₀∘μ₀, sending a blank node b to ν₀ (extended to terms) applied to μ₀(b), is in IMap(N, H).
      - Because: This is Lemma 4 (Witness coordinate), applied to μ₀(H) ⊆ cl(G) and ν₀ in IMap(N, G), under admissibility.
      - Lean: `hμ' : (fun b => Term.subst ν₀ (μ₀ b)) ∈ IMap N H`
    - **c27** (claim `hb`, line 667): There is a triple b in S(ν₀∘μ₀).
      - Because: S(μ) is nonempty for every μ in IMap(N, H), and ν₀∘μ₀ is such a μ, as Lemma 4 (Witness coordinate) has just shown.
      - Lean: `hb : b ∈ S fun b => Term.subst ν₀ (μ₀ b)`
    - **c28** (claim `hb'`, line 669): b is in (ν₀∘μ₀)(H).
      - Because: S(ν₀∘μ₀) ⊆ (ν₀∘μ₀)(H) by the condition on the selection S, and b is in S(ν₀∘μ₀).
      - Lean: `hb' : b ∈ Graph.inst (fun b => Term.subst ν₀ (μ₀ b)) H`
    - **c29** (claim `hchain`, line 671): ν₀(μ₀(H)) ⊆ cl(⋃_{ν∈x} ν(G)).
      - Because: μ₀(H) ⊆ cl(G) gives ν₀(μ₀(H)) ⊆ ν₀(cl(G)); this is inside cl(ν₀(G)) because ν₀ fixes L ∪ V; and cl(ν₀(G)) ⊆ cl(⋃_{ν∈x} ν(G)) because closure is monotone and ν₀(G) is part of the union.
      - Lean: `hchain : Graph.inst ν₀ (Graph.inst μ₀ H) ⊆ R.clPos (⋃ ν ∈ x, Graph.inst ν G)`

## 3. Step by step


### Main line

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s1 | 609 | Replace '⟦G⟧ \|~ ⟦H⟧ in the Herbrand model' by what it unfolds to: for every nonempty set x of maps in IMap(N, G), and every selection S of a nonempty set S(μ) ⊆ B(μ(H)) for each μ in IMap(N, H), the pair ⟨⋃_{ν∈x} B(ν(G)), ⋃_{μ∈IMap(N,H)} S(μ)⟩ is a good implication of the model. | to show: (R.base N).herbrand.GEnt N G H ↔ R.Entails G H | left to show: (∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (R.base N).herbrand.Obj)), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ (R.base N).herbrand.brG (Graph.inst μ H)) → (⋃ ν ∈ x, (R.base N).herbrand.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).herbrand.I) ↔ R.Entails G H |
| s2 | 610 | Use that in the Herbrand model B(Γ) = Γ: the bearers of an instance are its triples themselves, and the good implications of the model are the frame of B_R. The condition now speaks of pairs ⟨⋃_{ν∈x} ν(G), ⋃_{μ} S(μ)⟩ in the frame of B_R. | to show: (∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (R.base N).herbrand.Obj)), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ (R.base N).herbrand.brG (Graph.inst μ H)) → (⋃ ν ∈ x, (R.base N).herbrand.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).herbrand.I) ↔ R.Entails G H | left to show: (∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame) ↔ R.Entails G H |
| s3 | 611 | Split the 'if and only if' into its two directions, to be proved separately. | to show: (∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame) ↔ R.Entails G H | splits into 2 goals: mp: (∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame) → R.Entails G H; mpr: R.Entails G H → ∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame |

### Inside c1: The 'only if' direction: suppose that for every nonempty set x of maps in IMap(N, G), and every selection S of a nonempty part S(μ) ⊆ μ(H) for each μ in IMap(N, H), the pair ⟨⋃_{ν∈x} ν(G), ⋃_{μ∈IMap(N,H)} S(μ)⟩ is in the frame of B_R. Then G R-entails H.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s4 | 612 | Prove the 'only if' direction: if every such pair is in the frame of B_R, then G R-entails H. The argument is by contradiction, using the Skolem instance of G. | to show: (∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame) → R.Entails G H | this goal is finished |
| s5 | 613 | Assume the condition on pairs: for every nonempty x ⊆ IMap(N, G) and every selection S of nonempty parts S(μ) ⊆ μ(H), the pair ⟨⋃_{ν∈x} ν(G), ⋃_{μ} S(μ)⟩ is in the frame of B_R. It remains to show that G R-entails H. | to show: (∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame) → R.Entails G H | now known: h : ∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame; left to show: R.Entails G H |
| s6 | 614 | Suppose, for a contradiction, that G does not R-entail H. | to show: R.Entails G H | now known: hne : ¬R.Entails G H; left to show: False |
| s7 | 615 | Spell out that supposition using the definitions of R-entailment and simple entailment: G is not R-inconsistent, and no map μ on blank nodes has μ(H) ⊆ cl(G). | to show: False | hne changes from: ¬R.Entails G H to: ¬R.Inconsistent G ∧ ∀ (x : Bn → Term Iri Lit Bn), ¬Graph.inst x H ⊆ R.clPos G |

### Inside c2: G is not R-inconsistent, and there is no map μ on blank nodes with μ(H) ⊆ cl(G).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s8 | 616 | Separate the supposition into its two parts: G is not R-inconsistent, and no μ has μ(H) ⊆ cl(G). | to show: False | now known: hcons : ¬R.Inconsistent G; now known: hnowit : ∀ (x : Bn → Term Iri Lit Bn), ¬Graph.inst x H ⊆ R.clPos G |

### Inside c3: There are a map ν_sk in IMap(N, G) and a map σ on terms such that σ fixes L ∪ V, σ(ν_sk(G)) = G, and σ(x) = x for every term x occurring in a triple of H.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s9 | 617 | Apply Lemma 5 (Skolemization) to the admissibility of N: obtain ν_sk in IMap(N, G) and a map σ on terms that fixes L ∪ V, satisfies σ(ν_sk(G)) = G, and leaves every term occurring in H unchanged. | to show: False | now known: νsk : Bn → Term Iri Lit Bn; now known: σ : Term Iri Lit Bn → Term Iri Lit Bn; now known: hνsk : νsk ∈ IMap N G; now known: hσ : FixesLV V σ; now known: hσG : Graph.mapT σ (Graph.inst νsk G) = G; now known: hσH : ∀ t ∈ H, ∀ x ∈ t.terms, σ x = x |

### Inside c4: Γ denotes the Skolem instance ν_sk(G).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s10 | 618 | Write Γ for the Skolem instance ν_sk(G). The property of σ now reads σ(Γ) = G. | to show: False | now known: Γ : Graph Iri Lit Bn; now known: hΓdef : Γ = Graph.inst νsk G; hσG changes from: Graph.mapT σ (Graph.inst νsk G) = G to: Graph.mapT σ Γ = G |

### Inside c5: Γ is not R-inconsistent.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s11 | 619 | Establish that Γ is not R-inconsistent, by transporting an inconsistency of Γ along σ to G. | to show: False | now known: hΓcons : ¬R.Inconsistent Γ |
| s12 | 620 | Suppose Γ is R-inconsistent; a contradiction is to be derived. | to show: ¬R.Inconsistent Γ | now known: hi : R.Inconsistent Γ; left to show: False |
| s13 | 621 | Since G is not R-inconsistent, it is enough to show that G is R-inconsistent. | to show: False | left to show: R.Inconsistent G |

### Inside c6: σ(Γ) is R-inconsistent.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s14 | 622 | Because σ fixes L ∪ V, it sends R-inconsistent sets to R-inconsistent sets; so from the supposition that Γ is R-inconsistent, σ(Γ) is R-inconsistent. | to show: R.Inconsistent G | now known: hiσ : R.Inconsistent (Graph.mapT σ Γ) |

### Inside c5: Γ is not R-inconsistent.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s15 | 623 | Since σ(Γ) = G, the R-inconsistency of σ(Γ) is the R-inconsistency of G, which is what was needed. | to show: R.Inconsistent G | this goal is finished |

### Inside c7: For every μ in IMap(N, H), the set μ(H) \ cl(Γ) is nonempty.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s16 | 624 | Establish that for every μ in IMap(N, H) some triple of μ(H) lies outside cl(Γ), by showing that otherwise σ∘μ would be a witness for G. | to show: False | now known: hSne : ∀ μ ∈ IMap N H, Set.Nonempty (Graph.inst μ H \ R.clPos Γ) |
| s17 | 625 | Fix a map μ in IMap(N, H). It remains to show that μ(H) \ cl(Γ) is nonempty. | to show: ∀ μ ∈ IMap N H, Set.Nonempty (Graph.inst μ H \ R.clPos Γ) | now known: μ : Bn → Term Iri Lit Bn; now known: a✝ : μ ∈ IMap N H; left to show: Set.Nonempty (Graph.inst μ H \ R.clPos Γ) |
| s18 | 626 | Restate the goal: μ(H) \ cl(Γ) is nonempty exactly when μ(H) is not contained in cl(Γ). | to show: Set.Nonempty (Graph.inst μ H \ R.clPos Γ) | left to show: ¬Graph.inst μ H ⊆ R.clPos Γ |
| s19 | 627 | Suppose μ(H) ⊆ cl(Γ); a contradiction is to be derived. | to show: ¬Graph.inst μ H ⊆ R.clPos Γ | now known: hsub : Graph.inst μ H ⊆ R.clPos Γ; left to show: False |
| s20 | 628 | No map sends H into cl(G); apply this to the map σ∘μ, sending a blank node b to σ(μ(b)). It is then enough to show (σ∘μ)(H) ⊆ cl(G). | to show: False | left to show: Graph.inst (fun b => σ (μ b)) H ⊆ R.clPos G |
| s21 | 629 | Because σ leaves every term of H unchanged, (σ∘μ)(H) is the same set as σ(μ(H)). The goal becomes σ(μ(H)) ⊆ cl(G). | to show: Graph.inst (fun b => σ (μ b)) H ⊆ R.clPos G | left to show: Graph.mapT σ (Graph.inst μ H) ⊆ R.clPos G |
| s22 | 630 | Prove it by a chain: σ(μ(H)) ⊆ σ(cl(Γ)) because μ(H) ⊆ cl(Γ); σ(cl(Γ)) ⊆ cl(σ(Γ)) because σ fixes L ∪ V; and cl(σ(Γ)) = cl(G) because σ(Γ) = G. | to show: Graph.mapT σ (Graph.inst μ H) ⊆ R.clPos G | this goal is finished |
| s23 | 632 | The last link: cl(σ(Γ)) = cl(G), because Γ is ν_sk(G) and σ(ν_sk(G)) = G. | to show: R.clPos (Graph.mapT σ Γ) = R.clPos G | this goal is finished |

### Inside c8: The pair ⟨⋃_{ν∈{ν_sk}} ν(G), ⋃_{μ∈IMap(N,H)} (μ(H) \ cl(Γ))⟩ is in the frame of B_R.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s24 | 633 | Apply the assumed condition on pairs to x = {ν_sk} and the selection S(μ) = μ(H) \ cl(Γ), which is a nonempty part of μ(H) for each μ in IMap(N, H). This gives that ⟨⋃_{ν∈{ν_sk}} ν(G), ⋃_{μ} (μ(H) \ cl(Γ))⟩ is in the frame of B_R. | to show: False | now known: hpair : (⋃ ν ∈ {νsk}, Graph.inst ν G, ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ) ∈ (R.base N).frame |
| s25 | 633 | Check the side condition that the chosen x is a set of maps in IMap(N, G): {ν_sk} ⊆ IMap(N, G). **By automation.** Fact: {νsk} ⊆ IMap N G. Reason: A one-element set is contained in a set exactly when its element belongs to it, and ν_sk is in IMap(N, G) by the Skolemization lemma. | to show: {νsk} ⊆ IMap N G | this goal is finished |

### Inside c1: The 'only if' direction: suppose that for every nonempty set x of maps in IMap(N, G), and every selection S of a nonempty part S(μ) ⊆ μ(H) for each μ in IMap(N, H), the pair ⟨⋃_{ν∈x} ν(G), ⋃_{μ∈IMap(N,H)} S(μ)⟩ is in the frame of B_R. Then G R-entails H.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s26 | 635 | A union over the one-element set {ν_sk} is just its single term, so the left side of the pair is ν_sk(G), that is, Γ. | to show: False | hpair changes from: (⋃ ν ∈ {νsk}, Graph.inst ν G, ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ) ∈ (R.base N).frame to: (Graph.inst νsk G, ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ) ∈ (R.base N).frame |

### Inside c9: Γ ⊆ Lex(N).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s27 | 636 | Record that Γ ⊆ Lex(N): the names of G lie in N by admissibility, and ν_sk sends the blank nodes of G into N. | to show: False | now known: hΓlex : Γ ⊆ Lex N |

### Inside c10: ⋃_{μ∈IMap(N,H)} (μ(H) \ cl(Γ)) ⊆ Lex(N).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s28 | 637 | Establish that the right side of the pair, ⋃_{μ} (μ(H) \ cl(Γ)), is contained in Lex(N). | to show: False | now known: hΔlex : ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ ⊆ Lex N |
| s29 | 638 | Take an arbitrary triple t in the union; it remains to show that t is in Lex(N). | to show: ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ ⊆ Lex N | now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ; left to show: t ∈ Lex N |
| s30 | 639 | Unpack membership in the union: t is in μ(H) \ cl(Γ) for some μ in IMap(N, H). | to show: t ∈ Lex N | ht changes from: t ∈ ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ to: ∃ i ∈ IMap N H, t ∈ Graph.inst i H \ R.clPos Γ |

### Inside c11: The triple t under consideration lies in S(μ) for some μ in IMap(N, H).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s31 | 640 | Name such a μ and keep only the facts that μ is in IMap(N, H) and t is in μ(H); the fact that t is outside cl(Γ) is discarded here. | to show: t ∈ Lex N | now known: μ : Bn → Term Iri Lit Bn; now known: hμ : μ ∈ IMap N H; ht changes from: ∃ i ∈ IMap N H, t ∈ Graph.inst i H \ R.clPos Γ to: t ∈ Graph.inst μ H |

### Inside c10: ⋃_{μ∈IMap(N,H)} (μ(H) \ cl(Γ)) ⊆ Lex(N).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s32 | 641 | Since the names of H lie in N by admissibility and μ is in IMap(N, H), μ(H) ⊆ Lex(N); so t is in Lex(N). | to show: t ∈ Lex N | this goal is finished |

### Inside c12: Either Γ is R-inconsistent, or some triple t lies both in ⋃_{μ∈IMap(N,H)} (μ(H) \ cl(Γ)) and in cl(Γ); the first alternative is the fact named here.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s33 | 642 | Both sides of the pair lie in Lex(N), so the description of the frame of B_R applies: the pair is in the frame only if Γ is R-inconsistent or some triple t lies both in ⋃_{μ} (μ(H) \ cl(Γ)) and in cl(Γ). Treat the two cases in turn. | to show: False | now known: hi : R.Inconsistent Γ; splits into 2 goals: mp.inl: False; mp.inr: False |

### Inside c13: First case, in which Γ is R-inconsistent: this is a contradiction.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s34 | 643 | First case: Γ is R-inconsistent. This contradicts the earlier fact that Γ is not R-inconsistent. | to show: False | this goal is finished |
| s35 | 643 | The contradiction itself: Γ was shown not to be R-inconsistent, and in this case it is. | to show: False | this goal is finished |

### Inside c14: Second case, in which some t lies in the union of the sets μ(H) \ cl(Γ) and also in cl(Γ): this is a contradiction.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s36 | 644 | Second case: a triple t lies in the union of the sets μ(H) \ cl(Γ) and also in cl(Γ). Unpacking the union shows t is outside cl(Γ), a contradiction. | to show: False | this goal is finished |
| s37 | 644 | Unpack membership in the union: t is in μ(H) \ cl(Γ) for some μ in IMap(N, H). | to show: False | ht changes from: t ∈ ⋃ μ ∈ IMap N H, Graph.inst μ H \ R.clPos Γ to: ∃ i ∈ IMap N H, t ∈ Graph.inst i H \ R.clPos Γ |

### Inside c15: The triple t is not in cl(Γ).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s38 | 645 | Take such a μ and keep only the fact that t is not in cl(Γ). | to show: False | now known: μ : Bn → Term Iri Lit Bn; now known: hnot : t ∉ R.clPos Γ |

### Inside c14: Second case, in which some t lies in the union of the sets μ(H) \ cl(Γ) and also in cl(Γ): this is a contradiction.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s39 | 646 | t is in cl(Γ) and t is not in cl(Γ): a contradiction, which finishes the 'only if' direction. | to show: False | this goal is finished |

### Inside c16: The 'if' direction: suppose G R-entails H. Then for every nonempty set x of maps in IMap(N, G), and every selection S of a nonempty part S(μ) ⊆ μ(H) for each μ in IMap(N, H), the pair ⟨⋃_{ν∈x} ν(G), ⋃_{μ∈IMap(N,H)} S(μ)⟩ is in the frame of B_R.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s40 | 647 | Prove the 'if' direction: if G R-entails H, then every pair ⟨⋃_{ν∈x} ν(G), ⋃_{μ} S(μ)⟩ of the stated kind is in the frame of B_R. | to show: R.Entails G H → ∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame | this goal is finished |
| s41 | 648 | Assume G R-entails H. Fix a nonempty set x ⊆ IMap(N, G) and a selection S with S(μ) nonempty and S(μ) ⊆ μ(H) for every μ in IMap(N, H). It remains to show that ⟨⋃_{ν∈x} ν(G), ⋃_{μ} S(μ)⟩ is in the frame of B_R. | to show: R.Entails G H → ∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn))), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H) → (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame | now known: h : R.Entails G H; now known: x : Set (Bn → Term Iri Lit Bn); now known: hx : x ⊆ IMap N G; now known: hne : x.Nonempty; now known: S : (Bn → Term Iri Lit Bn) → Set (Triple (Term Iri Lit Bn)); now known: hS : ∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ Graph.inst μ H; left to show: (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame |

### Inside c17: ⋃_{ν∈x} ν(G) ⊆ Lex(N).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s42 | 649 | Establish that the left side of the pair, ⋃_{ν∈x} ν(G), is contained in Lex(N). | to show: (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame | now known: hΓlex : ⋃ ν ∈ x, Graph.inst ν G ⊆ Lex N |
| s43 | 650 | Take an arbitrary triple t in ⋃_{ν∈x} ν(G); it remains to show that t is in Lex(N). | to show: ⋃ ν ∈ x, Graph.inst ν G ⊆ Lex N | now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ ⋃ ν ∈ x, Graph.inst ν G; left to show: t ∈ Lex N |
| s44 | 651 | Unpack membership in the union: t is in ν(G) for some ν in x. | to show: t ∈ Lex N | ht changes from: t ∈ ⋃ ν ∈ x, Graph.inst ν G to: ∃ i ∈ x, t ∈ Graph.inst i G |

### Inside c18: The triple t under consideration lies in ν(G) for some ν in x.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s45 | 652 | Name such a ν: ν is in x and t is in ν(G). | to show: t ∈ Lex N | now known: ν : Bn → Term Iri Lit Bn; now known: hν : ν ∈ x; ht changes from: ∃ i ∈ x, t ∈ Graph.inst i G to: t ∈ Graph.inst ν G |

### Inside c17: ⋃_{ν∈x} ν(G) ⊆ Lex(N).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s46 | 653 | ν is in IMap(N, G) because x ⊆ IMap(N, G), and the names of G lie in N by admissibility, so ν(G) ⊆ Lex(N); hence t is in Lex(N). | to show: t ∈ Lex N | this goal is finished |

### Inside c19: ⋃_{μ∈IMap(N,H)} S(μ) ⊆ Lex(N).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s47 | 654 | Establish that the right side of the pair, ⋃_{μ∈IMap(N,H)} S(μ), is contained in Lex(N). | to show: (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame | now known: hΔlex : ⋃ μ ∈ IMap N H, S μ ⊆ Lex N |
| s48 | 655 | Take an arbitrary triple t in ⋃_{μ} S(μ); it remains to show that t is in Lex(N). | to show: ⋃ μ ∈ IMap N H, S μ ⊆ Lex N | now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ ⋃ μ ∈ IMap N H, S μ; left to show: t ∈ Lex N |
| s49 | 656 | Unpack membership in the union: t is in S(μ) for some μ in IMap(N, H). | to show: t ∈ Lex N | ht changes from: t ∈ ⋃ μ ∈ IMap N H, S μ to: ∃ i ∈ IMap N H, t ∈ S i |

### Inside c20: The triple t under consideration lies in S(μ) for some μ in IMap(N, H).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s50 | 657 | Name such a μ: μ is in IMap(N, H) and t is in S(μ). | to show: t ∈ Lex N | now known: μ : Bn → Term Iri Lit Bn; now known: hμ : μ ∈ IMap N H; ht changes from: ∃ i ∈ IMap N H, t ∈ S i to: t ∈ S μ |

### Inside c19: ⋃_{μ∈IMap(N,H)} S(μ) ⊆ Lex(N).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s51 | 658 | S(μ) ⊆ μ(H), so t is in μ(H); and μ(H) ⊆ Lex(N) because the names of H lie in N by admissibility and μ is in IMap(N, H). Hence t is in Lex(N). | to show: t ∈ Lex N | this goal is finished |

### Inside c16: The 'if' direction: suppose G R-entails H. Then for every nonempty set x of maps in IMap(N, G), and every selection S of a nonempty part S(μ) ⊆ μ(H) for each μ in IMap(N, H), the pair ⟨⋃_{ν∈x} ν(G), ⋃_{μ∈IMap(N,H)} S(μ)⟩ is in the frame of B_R.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s52 | 659 | Both sides lie in Lex(N), so by the description of the frame of B_R it is enough to show: ⋃_{ν∈x} ν(G) is R-inconsistent, or ⋃_{μ} S(μ) has a triple in common with cl(⋃_{ν∈x} ν(G)). | to show: (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, S μ) ∈ (R.base N).frame | left to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)) |

### Inside c21: There is a map ν₀ in x.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s53 | 660 | Since x is nonempty, pick a map ν₀ in x. | to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)) | now known: ν₀ : Bn → Term Iri Lit Bn; now known: hν₀ : ν₀ ∈ x |

### Inside c22: ν₀(G) ⊆ ⋃_{ν∈x} ν(G).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s54 | 661 | Note that ν₀(G) ⊆ ⋃_{ν∈x} ν(G), since ν₀ is one of the maps the union ranges over. | to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)) | now known: hsub : Graph.inst ν₀ G ⊆ ⋃ ν ∈ x, Graph.inst ν G |

### Inside c23: Either G is R-inconsistent, or there is a map μ₀ with μ₀(H) ⊆ cl(G); the first alternative is the fact named here.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s55 | 662 | Unpack 'G R-entails H' into its two cases: G is R-inconsistent, or there is a map μ₀ with μ₀(H) ⊆ cl(G). Treat them in turn. | to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)) | now known: hi : R.Inconsistent G; splits into 2 goals: mpr.inl: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)); mpr.inr: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)) |

### Inside c24: First case, in which G is R-inconsistent: ⋃_{ν∈x} ν(G) is R-inconsistent or ⋃_{μ} S(μ) meets cl(⋃_{ν∈x} ν(G)).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s56 | 663 | First case: G is R-inconsistent. Show the first alternative, that ⋃_{ν∈x} ν(G) is R-inconsistent. | to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)) | this goal is finished |
| s57 | 663 | Choose to prove the first alternative: ⋃_{ν∈x} ν(G) is R-inconsistent. | to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)) | left to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) |
| s58 | 664 | ν₀, extended to terms, fixes L ∪ V, so ν₀(G) is R-inconsistent because G is; and since ν₀(G) ⊆ ⋃_{ν∈x} ν(G), the larger set is R-inconsistent too. | to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) | this goal is finished |

### Inside c25: Second case, in which μ₀(H) ⊆ cl(G) for some μ₀: ⋃_{ν∈x} ν(G) is R-inconsistent or ⋃_{μ} S(μ) meets cl(⋃_{ν∈x} ν(G)).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s59 | 665 | Second case: μ₀(H) ⊆ cl(G). Show the second alternative, by exhibiting a triple selected by S at the coordinate ν₀∘μ₀ that lies in cl(⋃_{ν∈x} ν(G)). | to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)) | this goal is finished |
| s60 | 665 | Choose to prove the second alternative: ⋃_{μ} S(μ) has a triple in common with cl(⋃_{ν∈x} ν(G)). | to show: R.Inconsistent (⋃ ν ∈ x, Graph.inst ν G) ∨ Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)) | left to show: Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)) |

### Inside c26: The composite ν₀∘μ₀, sending a blank node b to ν₀ (extended to terms) applied to μ₀(b), is in IMap(N, H).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s61 | 666 | Apply Lemma 4 (Witness coordinate): since μ₀(H) ⊆ cl(G) and ν₀ is in IMap(N, G) (because ν₀ is in x ⊆ IMap(N, G)), the composite ν₀∘μ₀, sending b to ν₀ applied to μ₀(b), is in IMap(N, H). | to show: Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)) | now known: hμ' : (fun b => Term.subst ν₀ (μ₀ b)) ∈ IMap N H |

### Inside c27: There is a triple b in S(ν₀∘μ₀).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s62 | 667 | The selection S gives a nonempty set at every map in IMap(N, H), in particular at ν₀∘μ₀; pick a triple b in S(ν₀∘μ₀). | to show: Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)) | now known: b : Triple (Term Iri Lit Bn); now known: hb : b ∈ S fun b => Term.subst ν₀ (μ₀ b) |

### Inside c25: Second case, in which μ₀(H) ⊆ cl(G) for some μ₀: ⋃_{ν∈x} ν(G) is R-inconsistent or ⋃_{μ} S(μ) meets cl(⋃_{ν∈x} ν(G)).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s63 | 668 | Offer b as the common triple. It is in ⋃_{μ} S(μ) because it is in S(ν₀∘μ₀) and ν₀∘μ₀ is in IMap(N, H); it remains to show that b is in cl(⋃_{ν∈x} ν(G)). | to show: Set.Nonempty ((⋃ μ ∈ IMap N H, S μ) ∩ R.clPos (⋃ ν ∈ x, Graph.inst ν G)) | left to show: b ∈ R.clPos (⋃ ν ∈ x, Graph.inst ν G) |

### Inside c28: b is in (ν₀∘μ₀)(H).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s64 | 669 | Since S(ν₀∘μ₀) ⊆ (ν₀∘μ₀)(H), the triple b is in (ν₀∘μ₀)(H). | to show: b ∈ R.clPos (⋃ ν ∈ x, Graph.inst ν G) | now known: hb' : b ∈ Graph.inst (fun b => Term.subst ν₀ (μ₀ b)) H |

### Inside c25: Second case, in which μ₀(H) ⊆ cl(G) for some μ₀: ⋃_{ν∈x} ν(G) is R-inconsistent or ⋃_{μ} S(μ) meets cl(⋃_{ν∈x} ν(G)).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s65 | 670 | Instantiating H by μ₀ and then by ν₀ gives the same graph as instantiating by the composite, so b is in ν₀(μ₀(H)). | to show: b ∈ R.clPos (⋃ ν ∈ x, Graph.inst ν G) | hb' changes from: b ∈ Graph.inst (fun b => Term.subst ν₀ (μ₀ b)) H to: b ∈ Graph.inst ν₀ (Graph.inst μ₀ H) |

### Inside c29: ν₀(μ₀(H)) ⊆ cl(⋃_{ν∈x} ν(G)).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s66 | 671 | Show ν₀(μ₀(H)) ⊆ cl(⋃_{ν∈x} ν(G)) by a chain: ν₀(μ₀(H)) ⊆ ν₀(cl(G)) because μ₀(H) ⊆ cl(G); ν₀(cl(G)) ⊆ cl(ν₀(G)) because ν₀, extended to terms, fixes L ∪ V; and cl(ν₀(G)) ⊆ cl(⋃_{ν∈x} ν(G)) because closure is monotone and ν₀(G) is part of the union. | to show: b ∈ R.clPos (⋃ ν ∈ x, Graph.inst ν G) | now known: hchain : Graph.inst ν₀ (Graph.inst μ₀ H) ⊆ R.clPos (⋃ ν ∈ x, Graph.inst ν G) |

### Inside c25: Second case, in which μ₀(H) ⊆ cl(G) for some μ₀: ⋃_{ν∈x} ν(G) is R-inconsistent or ⋃_{μ} S(μ) meets cl(⋃_{ν∈x} ν(G)).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s67 | 675 | b is in ν₀(μ₀(H)), which is contained in cl(⋃_{ν∈x} ν(G)); so b is in that closure, which finishes the 'if' direction. | to show: b ∈ R.clPos (⋃ ν ∈ x, Graph.inst ν G) | this goal is finished |

## Where each hypothesis is used

| Hypothesis | In words | Enters at | Why it is needed | Checked by Lean |
| --- | --- | --- | --- | --- |
| `hA` : ISRDF.Admissible N G H V | N is admissible for G, H and V: N consists of names, contains the names of G, the names of H and the IRIs of V, and has fresh IRIs available to Skolemize the blank nodes of G. | s9, s27, s32, s46, s51, s61 | In the 'only if' direction it supplies, through Lemma 5, the Skolemizing instance ν_sk and the map σ that undoes it, and it puts both Γ = ν_sk(G) and the union of the sets μ(H) \ cl(Γ) inside Lex(N), because the names of G and of H lie in N. In the 'if' direction it puts the union of the instances ν(G) for ν in x and the union of the selected parts S(μ) inside Lex(N) for the same reason, so that the description of the frame of B_R applies, and it is what Lemma 4 needs to place the composite ν₀∘μ₀ in IMap(N, H). | unchecked |

## Notation

| In the proof | Written here as | Meaning |
| --- | --- | --- |
| `N` | N | the name set |
| `Graph.inst μ H` | μ(H) | the instance of H under μ, a map from blank nodes to terms |
| `IMap N H` | IMap(N, H) | the maps sending the blank nodes of H into N |
| `Lex N` | Lex(N) | the triples all of whose terms are in N |
| `Regime Iri Lit Bn V` | a regime R over V | an entailment regime over the vocabulary V of IRIs (Definition 4) |
| `R.base N` | B_R | the base specified by the regime R (Definition 13) |
| `R.Entails G H` | G R-entails H | entailment of H by G under the regime R |
| `Admissible N G H V` | N is admissible for G, H and V | Definition 12 |
| `νsk` | ν_sk | the Skolemizing instance mapping of Lemma 5, sending the blank nodes of G to fresh IRIs in N |
| `Term.subst ν` | ν, extended to terms | ν applied to blank nodes, leaving IRIs and literals alone (Definition 2) |

---

The steps, states and hypothesis uses above are generated from the Lean proof. The wording is the model's and is not checked by Lean.
