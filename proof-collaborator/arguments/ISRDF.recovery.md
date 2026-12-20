# The argument for `ISRDF.recovery`

**What is proved.** Theorem 1 (Recovery). Let B be a base over the name set N, and let G and H be graphs whose names lie in N. Then G ⊨_B H if and only if ⟦G⟧ |~ ⟦H⟧ in the Herbrand model H_B.

```lean
∀ {Iri Lit Bn : Type} {N : Set (ISRDF.Term Iri Lit Bn)} (B : ISRDF.Base N)
  {G H : ISRDF.Graph Iri Lit Bn},
  G.names ⊆ N → H.names ⊆ N → (ISRDF.FitEnt B G H ↔ B.herbrand.GEnt N G H)
```

## 1. The key idea

The Herbrand model H_B is itself fit for B, so anything holding in all fit models holds in it. Conversely, any instance of the implication that a fit model M must validate can be pulled back to a pair ⟨Γ, Δ⟩ of sets of ground triples over N: the Herbrand model, where bearers are the triples themselves, puts that pair in the frame of B, hence makes it an implication of the base, and fitness of M then carries it back to the bearers in M.

## 2. The claims, in order

- **c1** (case `mp`, line 425): First direction: if G ⊨_B H, then ⟦G⟧ |~ ⟦H⟧ in H_B.
  - Because: H_B is fit for B, so it is one of the models that G ⊨_B H speaks about.
  - Lean: `FitEnt B G H → B.herbrand.GEnt N G H`
- **c2** (case `mpr`, line 427): Second direction: if ⟦G⟧ |~ ⟦H⟧ in H_B, then G ⊨_B H, that is, ⟦G⟧ |~ ⟦H⟧ in every model M that is fit for B.
  - Because: Each pair that M must count as a good implication is the pair of bearers ⟨B(Γ), B(Δ)⟩ of a pair of ground graphs that the Herbrand hypothesis places in the frame of B, and fitness of M together with the positional criterion carries such a pair over to M.
  - Lean: `B.herbrand.GEnt N G H → FitEnt B G H`
  - **c3** (claim `hΓdef`, line 431): Let Γ be the union of the instances ν(G) over all ν in x.
    - Because: This is a definition: Γ collects the ground triples whose bearers make up the left-hand side of the pair to be shown good in M.
    - Lean: `hΓdef : Γ = ⋃ ν ∈ x, Graph.inst ν G`
  - **c4** (claim `hΔdef`, line 432): Let Δ be the union, over all μ in IMap(N, H), of the set of triples t in μ(H) whose bearer B(t) in M lies in S(μ).
    - Because: This is a definition: Δ collects the ground triples whose bearers make up the right-hand side of the pair to be shown good in M.
    - Lean: `hΔdef : Δ = ⋃ μ ∈ IMap N H, {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}`
  - **c5** (claim `hΓ`, line 433): Γ ⊆ Lex(N).
    - Because: Every triple of Γ lies in some ν(G) with ν in x ⊆ IMap(N, G), and such an instance lies in Lex(N) because the names of G lie in N.
    - Lean: `hΓ : Γ ⊆ Lex N`
    - **c6** (claim `hν`, line 436): There is a map ν in x such that t lies in ν(G).
      - Because: t lies in Γ, and Γ is the union of the ν(G) over ν in x.
      - Lean: `hν : ν ∈ x`
  - **c7** (claim `hΔ`, line 438): Δ ⊆ Lex(N).
    - Because: Every triple of Δ lies in some μ(H) with μ in IMap(N, H), and such an instance lies in Lex(N) because the names of H lie in N.
    - Lean: `hΔ : Δ ⊆ Lex N`
    - **c8** (claim `hμ`, line 441): There is a map μ in IMap(N, H) such that t lies in μ(H).
      - Because: t lies in Δ, and Δ is a union over μ in IMap(N, H) of subsets of μ(H).
      - Lean: `hμ : μ ∈ IMap N H`
  - **c9** (claim `hpair`, line 444): The pair ⟨Γ, Δ⟩ belongs to the frame of B.
    - Because: It follows from the hypothesis ⟦G⟧ |~ ⟦H⟧ in H_B, applied to the set x and the family μ ↦ Δ ∩ μ(H), since in H_B bearers are the triples themselves and the sets Δ ∩ μ(H) have union Δ.
    - Lean: `hpair : (Γ, Δ) ∈ B.frame`
    - **c10** (claim `hgood`, line 445): With bearers computed in H_B, the pair ⟨⋃ B(ν(G)) over ν in x, ⋃ (Δ ∩ μ(H)) over μ in IMap(N, H)⟩ is a good implication of H_B.
      - Because: It is the hypothesis ⟦G⟧ |~ ⟦H⟧ in H_B, in its unfolded form, applied to the nonempty set x ⊆ IMap(N, G) and to the family μ ↦ Δ ∩ μ(H), which is admissible because each Δ ∩ μ(H) with μ in IMap(N, H) is nonempty and contained in μ(H), and μ(H) is B(μ(H)) in H_B.
      - Lean: `hgood : (⋃ ν ∈ x, B.herbrand.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H) ∈ B.herbrand.I`
      - **c11** (claim `hb`, line 449): There is a bearer b in S(μ).
        - Because: S(μ) is nonempty, by the assumption on the family S.
        - Lean: `hb : b ∈ S μ`
      - **c12** (claim `ht`, line 450): The bearer b is B(t) for some triple t in μ(H); in particular B(t) lies in S(μ).
        - Because: b lies in S(μ), and S(μ) is contained in B(μ(H)) by the assumption on the family S.
        - Lean: `ht : t ∈ Graph.inst μ H`
    - **c13** (claim `hΔeq`, line 455): The union of the sets Δ ∩ μ(H) over all μ in IMap(N, H) equals Δ.
      - Because: Each set Δ ∩ μ(H) is part of Δ, and by the definition of Δ every triple of Δ lies in some μ(H) with μ in IMap(N, H).
      - Lean: `hΔeq : ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H = Δ`
      - **c14** (case `h₁`, line 457): First inclusion: the union of the sets Δ ∩ μ(H) over μ in IMap(N, H) is contained in Δ.
        - Because: Every member of Δ ∩ μ(H) is a member of Δ.
        - Lean: `⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H ⊆ Δ`
      - **c15** (case `h₂`, line 461): Second inclusion: Δ is contained in the union of the sets Δ ∩ μ(H) over μ in IMap(N, H).
        - Because: By the definition of Δ, each of its triples lies in μ(H) for some μ in IMap(N, H), and so lies in Δ ∩ μ(H).
        - Lean: `Δ ⊆ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H`
        - **c16** (claim `ht'`, line 462): t lies in Δ (a second copy of the assumption on t).
          - Because: It is the assumption on t restated, so that one copy can be unfolded while the other is kept as it is.
          - Lean: `ht' : t ∈ Δ`
        - **c17** (claim `hμ, htμ`, line 464): There is a map μ in IMap(N, H) such that t lies in μ(H).
          - Because: t lies in Δ, and Δ is a union over μ in IMap(N, H) of subsets of μ(H).
          - Lean: `hμ : μ ∈ IMap N H; htμ : t ∈ Graph.inst μ H`
  - **c18** (claim `hrel`, line 468): Γ implies Δ in the base B, that is, ⟨Γ, Δ⟩ is one of the implications of B.
    - Because: Γ and Δ are contained in Lex(N) and ⟨Γ, Δ⟩ belongs to the frame of B, and for such pairs membership in the frame yields an implication of the base.
    - Lean: `hrel : B.rel Γ Δ`
  - **c19** (claim `hM'`, line 469): The pair ⟨B(Γ), B(Δ)⟩ of bearers in M is a good implication of M.
    - Because: M is fit for B, so the base implication from Γ to Δ holds in M, and by the positional criterion (Proposition 1) this says exactly that ⟨B(Γ), B(Δ)⟩ is a good implication of M.
    - Lean: `hM' : (M.brG Γ, M.brG Δ) ∈ M.I`
  - **c20** (case `e'_3`, line 471): Left components agree: the union of the bearers B(ν(G)) over ν in x equals B(Γ).
    - Because: Γ is the union of the ν(G) over ν in x, and the bearers of a union are the union of the bearers.
    - Lean: `⋃ ν ∈ x, M.brG (Graph.inst ν G) = M.brG Γ`
  - **c21** (case `e'_4`, line 472): Right components agree: the union of the sets S(μ) over μ in IMap(N, H) equals B(Δ).
    - Because: For each μ, the bearers of the triples of μ(H) whose bearer lies in S(μ) are exactly S(μ), since S(μ) ⊆ B(μ(H)); taking the union over μ gives the equality.
    - Lean: `⋃ μ ∈ IMap N H, S μ = M.brG Δ`
    - **c22** (case `e'_4.h₁`, line 476): First inclusion, for a fixed μ: S(μ) is contained in the set of bearers B(t) of triples t in μ(H) with B(t) in S(μ).
      - Because: Every member of S(μ) is the bearer of some triple of μ(H), since S(μ) ⊆ B(μ(H)).
      - Lean: `S μ ⊆ M.br '' {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}`
      - **c23** (claim `ht`, line 477): The bearer b is B(t) for some triple t in μ(H); in particular B(t) lies in S(μ).
        - Because: b lies in S(μ), and S(μ) is contained in B(μ(H)) by the assumption on the family S.
        - Lean: `ht : t ∈ Graph.inst μ H`
    - **c24** (case `e'_4.h₂`, line 479): Second inclusion, for a fixed μ: the set of bearers B(t) of triples t in μ(H) with B(t) in S(μ) is contained in S(μ).
      - Because: Each member of that set is a bearer B(t) that lies in S(μ) by the very condition defining the set.
      - Lean: `M.br '' {t | t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} ⊆ S μ`

## 3. Step by step


### Main line

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s1 | 424 | Split the 'if and only if' into its two directions: from G ⊨_B H to ⟦G⟧ \|~ ⟦H⟧ in H_B, and back. | to show: FitEnt B G H ↔ B.herbrand.GEnt N G H | splits into 2 goals: mp: FitEnt B G H → B.herbrand.GEnt N G H; mpr: B.herbrand.GEnt N G H → FitEnt B G H |

### Inside c1: First direction: if G ⊨_B H, then ⟦G⟧ |~ ⟦H⟧ in H_B.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s2 | 425 | Settle the first direction: H_B is one of the models fit for B, so an implication holding in all fit models holds in H_B. | to show: FitEnt B G H → B.herbrand.GEnt N G H | this goal is finished |
| s3 | 425 | Assume G ⊨_B H; it remains to show ⟦G⟧ \|~ ⟦H⟧ in H_B. | to show: FitEnt B G H → B.herbrand.GEnt N G H | now known: h : FitEnt B G H; left to show: B.herbrand.GEnt N G H |
| s4 | 426 | Apply the assumption to the model H_B, which is fit for B; this gives ⟦G⟧ \|~ ⟦H⟧ in H_B. | to show: B.herbrand.GEnt N G H | this goal is finished |

### Inside c2: Second direction: if ⟦G⟧ |~ ⟦H⟧ in H_B, then G ⊨_B H, that is, ⟦G⟧ |~ ⟦H⟧ in every model M that is fit for B.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s5 | 427 | Settle the second direction: for an arbitrary model M fit for B, pull each pair that M must count as good back to a pair ⟨Γ, Δ⟩ of ground graphs over N, obtain that pair from the Herbrand model, and carry it to M by fitness. | to show: B.herbrand.GEnt N G H → FitEnt B G H | this goal is finished |
| s6 | 427 | Assume ⟦G⟧ \|~ ⟦H⟧ in H_B, and take any model M that is fit for B; it remains to show ⟦G⟧ \|~ ⟦H⟧ in M. | to show: B.herbrand.GEnt N G H → FitEnt B G H | now known: hHerb : B.herbrand.GEnt N G H; now known: M : Model Iri Lit Bn; now known: hM : M.Fit B; left to show: M.GEnt N G H |
| s7 | 428 | Replace '⟦G⟧ \|~ ⟦H⟧ in M' by its unfolded criterion: for every nonempty set x ⊆ IMap(N, G) and every family S assigning to each μ in IMap(N, H) a nonempty set S(μ) ⊆ B(μ(H)), the pair ⟨⋃ B(ν(G)) over ν in x, ⋃ S(μ) over μ in IMap(N, H)⟩ is a good implication of M. | to show: M.GEnt N G H | left to show: ∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple M.Obj)), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ M.brG (Graph.inst μ H)) → (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I |
| s8 | 429 | Fix a nonempty set x ⊆ IMap(N, G) and a family S with each S(μ), for μ in IMap(N, H), nonempty and contained in B(μ(H)); it remains to show that ⟨⋃ B(ν(G)) over ν in x, ⋃ S(μ) over μ in IMap(N, H)⟩ is a good implication of M. | to show: ∀ x ⊆ IMap N G, x.Nonempty → ∀ (S : (Bn → Term Iri Lit Bn) → Set (Triple M.Obj)), (∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ M.brG (Graph.inst μ H)) → (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I | now known: x : Set (Bn → Term Iri Lit Bn); now known: hx : x ⊆ IMap N G; now known: hne : x.Nonempty; now known: S : (Bn → Term Iri Lit Bn) → Set (Triple M.Obj); now known: hS : ∀ μ ∈ IMap N H, (S μ).Nonempty ∧ S μ ⊆ M.brG (Graph.inst μ H); left to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I |

### Inside c3: Let Γ be the union of the instances ν(G) over all ν in x.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s9 | 431 | Give the name Γ to the union of the instances ν(G) over ν in x. | to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I | now known: Γ : Graph Iri Lit Bn; now known: hΓdef : Γ = ⋃ ν ∈ x, Graph.inst ν G |

### Inside c4: Let Δ be the union, over all μ in IMap(N, H), of the set of triples t in μ(H) whose bearer B(t) in M lies in S(μ).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s10 | 432 | Give the name Δ to the union, over μ in IMap(N, H), of the set of triples t in μ(H) whose bearer B(t) in M lies in S(μ). | to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I | now known: Δ : Graph Iri Lit Bn; now known: hΔdef : Δ = ⋃ μ ∈ IMap N H, {t \| t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} |

### Inside c5: Γ ⊆ Lex(N).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s11 | 433 | Establish that Γ ⊆ Lex(N): every triple of Γ has all its terms in N. | to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I | now known: hΓ : Γ ⊆ Lex N |
| s12 | 434 | Take an arbitrary triple t in Γ; it remains to show that t lies in Lex(N). | to show: Γ ⊆ Lex N | now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ Γ; left to show: t ∈ Lex N |
| s13 | 435 | Unfold the definition of Γ: t lying in Γ means that t lies in ν(G) for some ν in x. | to show: t ∈ Lex N | ht changes from: t ∈ Γ to: ∃ i ∈ x, t ∈ Graph.inst i G |

### Inside c6: There is a map ν in x such that t lies in ν(G).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s14 | 436 | Pick such a map ν: ν is in x and t lies in ν(G). | to show: t ∈ Lex N | now known: ν : Bn → Term Iri Lit Bn; now known: hν : ν ∈ x; ht changes from: ∃ i ∈ x, t ∈ Graph.inst i G to: t ∈ Graph.inst ν G |

### Inside c5: Γ ⊆ Lex(N).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s15 | 437 | Since ν is in x ⊆ IMap(N, G) and the names of G lie in N, the instance ν(G) is contained in Lex(N); hence t lies in Lex(N). | to show: t ∈ Lex N | this goal is finished |

### Inside c7: Δ ⊆ Lex(N).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s16 | 438 | Establish that Δ ⊆ Lex(N): every triple of Δ has all its terms in N. | to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I | now known: hΔ : Δ ⊆ Lex N |
| s17 | 439 | Take an arbitrary triple t in Δ; it remains to show that t lies in Lex(N). | to show: Δ ⊆ Lex N | now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ Δ; left to show: t ∈ Lex N |
| s18 | 440 | Unfold the definition of Δ: t lying in Δ means that for some μ in IMap(N, H), t lies in μ(H) and B(t) lies in S(μ). | to show: t ∈ Lex N | ht changes from: t ∈ Δ to: ∃ i ∈ IMap N H, t ∈ Graph.inst i H ∧ M.br t ∈ S i |

### Inside c8: There is a map μ in IMap(N, H) such that t lies in μ(H).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s19 | 441 | Pick such a map μ, keeping that μ is in IMap(N, H) and t lies in μ(H); the fact about B(t) is not needed here. | to show: t ∈ Lex N | now known: μ : Bn → Term Iri Lit Bn; now known: hμ : μ ∈ IMap N H; ht changes from: ∃ i ∈ IMap N H, t ∈ Graph.inst i H ∧ M.br t ∈ S i to: t ∈ Graph.inst μ H |

### Inside c7: Δ ⊆ Lex(N).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s20 | 442 | Since μ is in IMap(N, H) and the names of H lie in N, the instance μ(H) is contained in Lex(N); hence t lies in Lex(N). | to show: t ∈ Lex N | this goal is finished |

### Inside c9: The pair ⟨Γ, Δ⟩ belongs to the frame of B.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s21 | 444 | Establish that ⟨Γ, Δ⟩ belongs to the frame of B, by applying the hypothesis ⟦G⟧ \|~ ⟦H⟧ in H_B, in its unfolded form, to the set x and to the family μ ↦ Δ ∩ μ(H). | to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I | now known: hpair : (Γ, Δ) ∈ B.frame |

### Inside c10: With bearers computed in H_B, the pair ⟨⋃ B(ν(G)) over ν in x, ⋃ (Δ ∩ μ(H)) over μ in IMap(N, H)⟩ is a good implication of H_B.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s22 | 445 | Apply the hypothesis ⟦G⟧ \|~ ⟦H⟧ in H_B, in its unfolded form, to the nonempty set x ⊆ IMap(N, G) and to the family μ ↦ Δ ∩ μ(H), after checking that this family is admissible: each Δ ∩ μ(H), for μ in IMap(N, H), is nonempty and contained in B(μ(H)) as computed in H_B. This gives that, with bearers computed in H_B, the pair ⟨⋃ B(ν(G)) over ν in x, ⋃ (Δ ∩ μ(H)) over μ in IMap(N, H)⟩ is a good implication of H_B. | to show: (Γ, Δ) ∈ B.frame | now known: hgood : (⋃ ν ∈ x, B.herbrand.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H) ∈ B.herbrand.I |
| s23 | 446 | To check that the family μ ↦ Δ ∩ μ(H) is admissible in H_B, take any μ in IMap(N, H); it remains to show that Δ ∩ μ(H) is nonempty and contained in B(μ(H)) as computed in H_B. | to show: ∀ μ ∈ IMap N H, (Δ ∩ Graph.inst μ H).Nonempty ∧ Δ ∩ Graph.inst μ H ⊆ B.herbrand.brG (Graph.inst μ H) | now known: μ : Bn → Term Iri Lit Bn; now known: hμ : μ ∈ IMap N H; left to show: (Δ ∩ Graph.inst μ H).Nonempty ∧ Δ ∩ Graph.inst μ H ⊆ B.herbrand.brG (Graph.inst μ H) |
| s24 | 447 | In H_B the bearers of a graph are the graph itself, so B(μ(H)) is just μ(H); the containment to show becomes Δ ∩ μ(H) ⊆ μ(H). | to show: (Δ ∩ Graph.inst μ H).Nonempty ∧ Δ ∩ Graph.inst μ H ⊆ B.herbrand.brG (Graph.inst μ H) | left to show: (Δ ∩ Graph.inst μ H).Nonempty ∧ Δ ∩ Graph.inst μ H ⊆ Graph.inst μ H |
| s25 | 448 | The containment Δ ∩ μ(H) ⊆ μ(H) holds because an intersection is contained in each of its two parts; it remains to show that Δ ∩ μ(H) is nonempty. | to show: (Δ ∩ Graph.inst μ H).Nonempty ∧ Δ ∩ Graph.inst μ H ⊆ Graph.inst μ H | left to show: (Δ ∩ Graph.inst μ H).Nonempty |

### Inside c11: There is a bearer b in S(μ).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s26 | 449 | Since S(μ) is nonempty, pick a bearer b in S(μ). | to show: (Δ ∩ Graph.inst μ H).Nonempty | now known: b : Triple M.Obj; now known: hb : b ∈ S μ |

### Inside c12: The bearer b is B(t) for some triple t in μ(H); in particular B(t) lies in S(μ).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s27 | 450 | Since S(μ) ⊆ B(μ(H)) in M, the bearer b is B(t) for some triple t in μ(H); so B(t) lies in S(μ). | to show: (Δ ∩ Graph.inst μ H).Nonempty | now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ Graph.inst μ H; hb changes from: b ∈ S μ to: M.br t ∈ S μ |

### Inside c10: With bearers computed in H_B, the pair ⟨⋃ B(ν(G)) over ν in x, ⋃ (Δ ∩ μ(H)) over μ in IMap(N, H)⟩ is a good implication of H_B.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s28 | 451 | Offer t as the witness that Δ ∩ μ(H) is nonempty: t lies in μ(H), so it remains to show that t lies in Δ. | to show: (Δ ∩ Graph.inst μ H).Nonempty | left to show: t ∈ Δ |
| s29 | 452 | Unfold Δ: it remains to show that t lies in the union, over maps μ' in IMap(N, H), of the set of triples of μ'(H) whose bearer lies in S(μ'). | to show: t ∈ Δ | left to show: t ∈ ⋃ μ ∈ IMap N H, {t \| t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} |
| s30 | 453 | t lies in the piece of that union belonging to μ, because μ is in IMap(N, H), t lies in μ(H), and B(t) lies in S(μ). | to show: t ∈ ⋃ μ ∈ IMap N H, {t \| t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} | this goal is finished |

### Inside c9: The pair ⟨Γ, Δ⟩ belongs to the frame of B.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s31 | 454 | Simplify the statement that ⟨⋃ B(ν(G)) over ν in x, ⋃ (Δ ∩ μ(H)) over μ in IMap(N, H)⟩ is a good implication of H_B: in H_B the bearers B(ν(G)) are the triples of ν(G) themselves, and the good implications of H_B are the frame of B. The statement now reads: ⟨⋃ ν(G) over ν in x, ⋃ (Δ ∩ μ(H)) over μ in IMap(N, H)⟩ belongs to the frame of B. | to show: (Γ, Δ) ∈ B.frame | hgood changes from: (⋃ ν ∈ x, B.herbrand.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H) ∈ B.herbrand.I to: (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H) ∈ B.frame |

### Inside c13: The union of the sets Δ ∩ μ(H) over all μ in IMap(N, H) equals Δ.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s32 | 455 | Establish that the union of the sets Δ ∩ μ(H) over μ in IMap(N, H) is equal to Δ. | to show: (Γ, Δ) ∈ B.frame | now known: hΔeq : ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H = Δ |
| s33 | 456 | Prove this equality of sets by proving the two inclusions separately. | to show: ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H = Δ | splits into 2 goals: h₁: ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H ⊆ Δ; h₂: Δ ⊆ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H |

### Inside c14: First inclusion: the union of the sets Δ ∩ μ(H) over μ in IMap(N, H) is contained in Δ.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s34 | 457 | Settle the first inclusion: every triple in the union of the sets Δ ∩ μ(H) lies in Δ, because each of those sets is part of Δ. | to show: ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H ⊆ Δ | this goal is finished |
| s35 | 457 | Take a triple t in the union of the sets Δ ∩ μ(H); it remains to show that t lies in Δ. | to show: ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H ⊆ Δ | now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H; left to show: t ∈ Δ |
| s36 | 458 | Unfold membership in the union: t lies in Δ ∩ μ(H) for some μ in IMap(N, H). | to show: t ∈ Δ | ht changes from: t ∈ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H to: ∃ i ∈ IMap N H, t ∈ Δ ∩ Graph.inst i H |
| s37 | 459 | Pick such a μ and keep only the part of the fact saying that t lies in Δ. | to show: t ∈ Δ | now known: μ : Bn → Term Iri Lit Bn; ht changes from: ∃ i ∈ IMap N H, t ∈ Δ ∩ Graph.inst i H to: t ∈ Δ |
| s38 | 460 | That t lies in Δ is exactly what was to be shown. | to show: t ∈ Δ | this goal is finished |

### Inside c15: Second inclusion: Δ is contained in the union of the sets Δ ∩ μ(H) over μ in IMap(N, H).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s39 | 461 | Settle the second inclusion: every triple of Δ lies in Δ ∩ μ(H) for some μ in IMap(N, H), because the definition of Δ places it in some μ(H). | to show: Δ ⊆ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H | this goal is finished |
| s40 | 461 | Take a triple t in Δ; it remains to show that t lies in the union of the sets Δ ∩ μ(H) over μ in IMap(N, H). | to show: Δ ⊆ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H | now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ Δ; left to show: t ∈ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H |

### Inside c16: t lies in Δ (a second copy of the assumption on t).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s41 | 462 | Make a second copy of the fact that t lies in Δ, so that the copy can be unfolded while the original is kept. | to show: t ∈ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H | now known: ht' : t ∈ Δ |

### Inside c15: Second inclusion: Δ is contained in the union of the sets Δ ∩ μ(H) over μ in IMap(N, H).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s42 | 463 | Unfold the definition of Δ in the copy: for some μ in IMap(N, H), t lies in μ(H) and B(t) lies in S(μ). | to show: t ∈ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H | ht' changes from: t ∈ Δ to: ∃ i ∈ IMap N H, t ∈ Graph.inst i H ∧ M.br t ∈ S i |

### Inside c17: There is a map μ in IMap(N, H) such that t lies in μ(H).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s43 | 464 | Pick such a map μ, keeping that μ is in IMap(N, H) and t lies in μ(H). | to show: t ∈ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H | now known: μ : Bn → Term Iri Lit Bn; now known: hμ : μ ∈ IMap N H; now known: htμ : t ∈ Graph.inst μ H |

### Inside c15: Second inclusion: Δ is contained in the union of the sets Δ ∩ μ(H) over μ in IMap(N, H).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s44 | 465 | Since t lies in Δ and in μ(H), it lies in Δ ∩ μ(H), which is the piece of the union belonging to μ; so t lies in the union. | to show: t ∈ ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H | this goal is finished |

### Inside c9: The pair ⟨Γ, Δ⟩ belongs to the frame of B.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s45 | 466 | Use the equality just proved, that the union of the sets Δ ∩ μ(H) over μ in IMap(N, H) is Δ, to rewrite the second component of that pair; the statement now reads: ⟨⋃ ν(G) over ν in x, Δ⟩ belongs to the frame of B. | to show: (Γ, Δ) ∈ B.frame | hgood changes from: (⋃ ν ∈ x, Graph.inst ν G, ⋃ μ ∈ IMap N H, Δ ∩ Graph.inst μ H) ∈ B.frame to: (⋃ ν ∈ x, Graph.inst ν G, Δ) ∈ B.frame |
| s46 | 467 | The first component, the union of the ν(G) over ν in x, is Γ by definition, so the statement just reached is exactly the claim that ⟨Γ, Δ⟩ belongs to the frame of B. | to show: (Γ, Δ) ∈ B.frame | this goal is finished |

### Inside c18: Γ implies Δ in the base B, that is, ⟨Γ, Δ⟩ is one of the implications of B.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s47 | 468 | Since Γ and Δ are contained in Lex(N) and ⟨Γ, Δ⟩ belongs to the frame of B, conclude that Γ implies Δ in the base B. | to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I | now known: hrel : B.rel Γ Δ |

### Inside c19: The pair ⟨B(Γ), B(Δ)⟩ of bearers in M is a good implication of M.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s48 | 469 | M is fit for B, so the base implication from Γ to Δ, between subsets of Lex(N), holds in M; by the positional criterion (Proposition 1) this means that ⟨B(Γ), B(Δ)⟩ is a good implication of M. | to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I | now known: hM' : (M.brG Γ, M.brG Δ) ∈ M.I |

### Inside c2: Second direction: if ⟦G⟧ |~ ⟦H⟧ in H_B, then G ⊨_B H, that is, ⟦G⟧ |~ ⟦H⟧ in every model M that is fit for B.

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s49 | 470 | The pair to be shown good in M and the pair ⟨B(Γ), B(Δ)⟩ just shown good have the same form, so it suffices to show that their components agree: ⋃ B(ν(G)) over ν in x equals B(Γ), and ⋃ S(μ) over μ in IMap(N, H) equals B(Δ). | to show: (⋃ ν ∈ x, M.brG (Graph.inst ν G), ⋃ μ ∈ IMap N H, S μ) ∈ M.I | splits into 2 goals: e'_3: ⋃ ν ∈ x, M.brG (Graph.inst ν G) = M.brG Γ; e'_4: ⋃ μ ∈ IMap N H, S μ = M.brG Δ |

### Inside c20: Left components agree: the union of the bearers B(ν(G)) over ν in x equals B(Γ).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s50 | 471 | Settle the agreement of the left components: the union of the B(ν(G)) over ν in x equals B(Γ). | to show: ⋃ ν ∈ x, M.brG (Graph.inst ν G) = M.brG Γ | this goal is finished |
| s51 | 471 | Unfold Γ as the union of the ν(G) and B of a graph as the set of bearers of its triples; the two sides then coincide because the bearers of a union of graphs are the union of their bearers. | to show: ⋃ ν ∈ x, M.brG (Graph.inst ν G) = M.brG Γ | this goal is finished |

### Inside c21: Right components agree: the union of the sets S(μ) over μ in IMap(N, H) equals B(Δ).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s52 | 472 | Settle the agreement of the right components: the union of the S(μ) over μ in IMap(N, H) equals B(Δ). | to show: ⋃ μ ∈ IMap N H, S μ = M.brG Δ | this goal is finished |
| s53 | 472 | Unfold Δ and take bearers piece by piece; it remains to show that ⋃ S(μ) equals the union, over μ in IMap(N, H), of the set of bearers B(t) of triples t in μ(H) with B(t) in S(μ). | to show: ⋃ μ ∈ IMap N H, S μ = M.brG Δ | left to show: ⋃ μ ∈ IMap N H, S μ = ⋃ i ∈ IMap N H, M.br '' {t \| t ∈ Graph.inst i H ∧ M.br t ∈ S i} |
| s54 | 473 | Both sides are unions over the same maps μ, so it suffices to show that the pieces agree: for each μ in IMap(N, H), S(μ) equals the set of bearers B(t) of triples t in μ(H) with B(t) in S(μ). | to show: ⋃ μ ∈ IMap N H, S μ = ⋃ i ∈ IMap N H, M.br '' {t \| t ∈ Graph.inst i H ∧ M.br t ∈ S i} | left to show: ∀ i ∈ IMap N H, S i = M.br '' {t \| t ∈ Graph.inst i H ∧ M.br t ∈ S i} |
| s55 | 474 | Fix a map μ in IMap(N, H); it remains to show the equality of the two pieces for this μ. | to show: ∀ i ∈ IMap N H, S i = M.br '' {t \| t ∈ Graph.inst i H ∧ M.br t ∈ S i} | now known: μ : Bn → Term Iri Lit Bn; now known: hμ : μ ∈ IMap N H; left to show: S μ = M.br '' {t \| t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} |
| s56 | 475 | Prove this equality of sets by proving the two inclusions separately. | to show: S μ = M.br '' {t \| t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} | splits into 2 goals: e'_4.h₁: S μ ⊆ M.br '' {t \| t ∈ Graph.inst μ H ∧ M.br t ∈ S μ}; e'_4.h₂: M.br '' {t \| t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} ⊆ S μ |

### Inside c22: First inclusion, for a fixed μ: S(μ) is contained in the set of bearers B(t) of triples t in μ(H) with B(t) in S(μ).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s57 | 476 | Settle the first inclusion: every bearer in S(μ) is B(t) for some triple t in μ(H), because S(μ) ⊆ B(μ(H)), and that t then has its bearer in S(μ). | to show: S μ ⊆ M.br '' {t \| t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} | this goal is finished |
| s58 | 476 | Take a bearer b in S(μ); it remains to show that b is B(t) for some triple t in μ(H) with B(t) in S(μ). | to show: S μ ⊆ M.br '' {t \| t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} | now known: b : Triple M.Obj; now known: hb : b ∈ S μ; left to show: b ∈ M.br '' {t \| t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} |

### Inside c23: The bearer b is B(t) for some triple t in μ(H); in particular B(t) lies in S(μ).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s59 | 477 | Since S(μ) ⊆ B(μ(H)), the bearer b is B(t) for some triple t in μ(H); so B(t) lies in S(μ), and it remains to show that B(t) belongs to the right-hand set. | to show: b ∈ M.br '' {t \| t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} | now known: t : Triple (Term Iri Lit Bn); now known: ht : t ∈ Graph.inst μ H; hb changes from: b ∈ S μ to: M.br t ∈ S μ; left to show: M.br t ∈ M.br '' {t \| t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} |

### Inside c22: First inclusion, for a fixed μ: S(μ) is contained in the set of bearers B(t) of triples t in μ(H) with B(t) in S(μ).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s60 | 478 | The triple t lies in μ(H) and its bearer lies in S(μ), so B(t) belongs to the right-hand set, with t itself as the witness. | to show: M.br t ∈ M.br '' {t \| t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} | this goal is finished |

### Inside c24: Second inclusion, for a fixed μ: the set of bearers B(t) of triples t in μ(H) with B(t) in S(μ) is contained in S(μ).

| Step | Line | What it does | Before | After |
| --- | --- | --- | --- | --- |
| s61 | 479 | Settle the second inclusion: every member of the right-hand set is a bearer B(t) with B(t) in S(μ), so it lies in S(μ). | to show: M.br '' {t \| t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} ⊆ S μ | this goal is finished |
| s62 | 479 | Take a member of the right-hand set; it is B(t) for a triple t with B(t) in S(μ), and it remains to show that B(t) lies in S(μ). | to show: M.br '' {t \| t ∈ Graph.inst μ H ∧ M.br t ∈ S μ} ⊆ S μ | now known: t : Triple (Term Iri Lit Bn); now known: hb : M.br t ∈ S μ; left to show: M.br t ∈ S μ |
| s63 | 479 | That B(t) lies in S(μ) is exactly the fact just extracted. | to show: M.br t ∈ S μ | this goal is finished |

## Where each hypothesis is used

| Hypothesis | In words | Enters at | Why it is needed | Checked by Lean |
| --- | --- | --- | --- | --- |
| `hG` : G.names ⊆ N | Every name (IRI or literal) occurring in G belongs to N. | s15 | It guarantees that each instance ν(G) with ν in IMap(N, G) lies in Lex(N), so that Γ ⊆ Lex(N) (step s15). That containment is required both to turn membership in the frame of B into an implication of the base and to apply the fitness of M. | unchecked |
| `hH` : H.names ⊆ N | Every name (IRI or literal) occurring in H belongs to N. | s20 | It guarantees that each instance μ(H) with μ in IMap(N, H) lies in Lex(N), so that Δ ⊆ Lex(N) (step s20). That containment is required both to turn membership in the frame of B into an implication of the base and to apply the fitness of M. | unchecked |

## Notation

| In the proof | Written here as | Meaning |
| --- | --- | --- |
| `N` | N | the name set |
| `Graph.inst μ H` | μ(H) | the instance of H under μ, a map from blank nodes to terms |
| `IMap N H` | IMap(N, H) | the maps sending the blank nodes of H into N |
| `Lex N` | Lex(N) | the triples all of whose terms are in N |
| `G.names` | the names of G | the names (IRIs and literals) occurring in G |
| `FitEnt B G H` | G ⊨_B H | implication in all models fit for B (the contents of Definitions 10 and 11) |
| `B.herbrand` | H_B | the Herbrand model of B |
| `B.frame` | the frame of B | the good implications of H_B (Definition 14) |
| `M.br t` | B(t) | the bearer of the triple t in a model M (Definition 9) |
| `M.brG Γ` | B(Γ) | the bearers of Γ in a model M; in the Herbrand model B(Γ) = Γ |
| `M.I` | the good implications of M | the pairs ⟨Γ, Δ⟩ that M counts as good implications |

---

The steps, states and hypothesis uses above are generated from the Lean proof. The wording is the model's and is not checked by Lean.
