# Classifier Fairness Under Partial / Selective Constraint Relaxation: Generalized Figure 1 and Rocq 9.0 Formalization

> **Reference Paper**: Martin C. Cooper and Imane Bousdira, *Fairness of Classifiers in the Presence of Constraints Between Features* (CP 2026, LIPIcs, pp. 15:1–15:18), Section 4 / Figure 1.
> **Machine-Checked Proofs**: [`rocq_proofs/verify_partial_relaxation.v`](../rocq_proofs/verify_partial_relaxation.v) (Rocq 9.0.1, **0 `Admitted`**, **0 axioms — `Closed under the global context`** for all 14 general theorems and 6 minimal counterexamples).

---

## 1. Motivation & Formal Problem

Section 4 (Figure 1) of Cooper & Bousdira (CP 2026) studies an **all-or-nothing** constraint-ignoring question: assuming the entire constraint set $\mathcal{C}$ satisfies a special global structural restriction (purely within protected features $\mathcal{P}$, purely within non-protected features $\mathcal{N}$, or arbitrary), how does ignoring **all** constraints ($\mathbb{F}[\mathcal{C}] \leftrightarrow \mathbb{F}[\emptyset]$) affect the existence of fair/unfair PI-explanations at a decision $x$?

In practice, constraints span both $\mathcal{P}$ and $\mathcal{N}$ simultaneously, and one asks a strictly more general **Selective Constraint Relaxation / Constraint Pruning** question:
- Partition the constraints as $\mathcal{C} = \mathcal{C}_1 \land \mathcal{C}_2$ with $\emptyset \neq \mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2] \subseteq \mathbb{F}[\mathcal{C}_1]$.
- **Retain** a core $\mathcal{C}_1$ and **selectively drop** a non-crossing subset (or isolated component) $\mathcal{C}_2$. How do decision-level and classifier-level fairness change between the relaxed space $\mathbb{F}[\mathcal{C}_1]$ and the full space $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$?
- Cooper & Bousdira's Section 4 / Figure 1 is recovered as the special case $\mathcal{C}_1 = \emptyset$.

### Notation & Preservation Arrows

For a finite Boolean feature set $\mathcal{F} = \mathcal{P} \sqcup \mathcal{N}$ ($|\mathcal{F}| = n$), we follow Definitions 3–5 and 14–15 of Cooper & Bousdira (`WeakAXp`, `AXp`, `PI_exp`, `ConstrainedFTU`, `ExistFair`, `UnivFair`). Downward arrows ($\downarrow$) denote $\mathbb{F}[\mathcal{C}_1] \Rightarrow \mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ (soundness of certifying on the relaxed space); upward arrows ($\uparrow$) denote $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2] \Rightarrow \mathbb{F}[\mathcal{C}_1]$:
- **Decision-level** (for any $x \in \mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$): `Fair↓`, `Fair↑`, `Unfair↓`, `Unfair↑`.
- **Classifier-level**: `Exist↓`, `Exist↑`, `Univ↓`, `Univ↑`. (Note that `FTU↓` holds trivially everywhere since $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2] \subseteq \mathbb{F}[\mathcal{C}_1]$, while `FTU↑` fails whenever $\kappa$ may violate FTU outside $\mathcal{C}_2$.)

---

## 2. Complete Generalized Figure-1 Classification Matrix

| Structural Regime (Retain $\mathcal{C}_1$, Drop $\mathcal{C}_2$) | `Fair↓` | `Fair↑` | `Unfair↓` | `Unfair↑` | `Exist↓` | `Univ↓` | `Exist↑ / Univ↑` | Rocq Theorem / Counterexample |
|---|:---:|:---:|:---:|:---:|:---:|:---:|:---:|---|
| **A1. $\mathcal{C}_1$ no-cross, drop pure-$\mathcal{P}$ $\mathcal{C}_2$** | **✓** | ✗ | ✗ | **✓** | **✓** | **✓** | ✗ | `a1_fair_down`, `a1_unfair_up`, `a1_exist_down`, `a1_univ_down` |
| **A2. $\mathcal{C}_1$ no-cross, drop pure-$\mathcal{N}$ $\mathcal{C}_2$** | **✓** | **✓** | ✗ | ✗ | **✓** | **✓** | ✗ | `a2_fair_down`, `a2_fair_up`, `a2_exist_down`, `a2_univ_down` |
| **B1. $\mathcal{C}_1$ cross, drop pure-$\mathcal{P}$ $\mathcal{C}_2$ (overlapping)** | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | `ce_b1_exist_down_fails`, `ce_b1_univ_down_fails` |
| **B2. $\mathcal{C}_1$ cross, drop pure-$\mathcal{N}$ $\mathcal{C}_2$ (overlapping)** | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | `ce_b2_exist_down_fails`, `ce_b2_univ_down_fails` |
| **C1. $\mathcal{C}_1$ cross, drop pure-$\mathcal{P}$ $\mathcal{C}_2$ (var-disjoint)** | ✗ *(FTU: ✓)* | ✗ *(FTU: ✓)* | ✗ *(FTU: ✓)* | **✓** | **✓** | **✓** | ✗ *(FTU: ✓)* | `c1_unfair_up`, `c1_ftu_*_invariance`, `c1_exist_down`, `c1_univ_down` |
| **C2. $\mathcal{C}_1$ cross, drop pure-$\mathcal{N}$ $\mathcal{C}_2$ (var-disjoint, general)** | ✗ | ✗\* | ✗ | ✗\* | ✗ | ✗\* | ✗ | `ce_c2_exist_down_fails`, `ce_c2_univ_down_fails` |
| **C2′. C2 special case: singleton freeze ($|\mathbb{F}_2|=1$, e.g., $|N_2|=1$)** | ✗ | **✓** | ✗ | **✓** | ✗ | **✓** | ✗ | `c2_singleton_fair_up`, `c2_singleton_unfair_up`, `c2_singleton_univ_down` |
| **D. Drop any satisfiable component $K$ disconnected from $V(\kappa)$** | **✓** | **✓** | **✓** | **✓** | **✓** | **✓** | **✓** | `d_component_exact_pi_invariance`, `d_component_*_invariance` |

---

## 3. Main Theorems (All Proven Axiom-Free in Rocq 9.0)

### Theorem 1 (Regimes A1 & A2 — Full Generalization of Propositions 10, 11, 13)
Whenever the retained core $\mathcal{C}_1$ has **no cross-constraints** between $\mathcal{P}$ and $\mathcal{N}$ (so $\mathbb{F}[\mathcal{C}_1] = \mathbb{P}_1 \times \mathbb{N}_1$):
1. (**A1, pure-$\mathcal{P}$ $\mathcal{C}_2$**): `Fair↓` (`a1_fair_down`), `Unfair↑` (`a1_unfair_up`), `Exist↓` (`a1_exist_down`), and `Univ↓` (`a1_univ_down`) all hold.
2. (**A2, pure-$\mathcal{N}$ $\mathcal{C}_2$**): `Fair↓` (`a2_fair_down`), `Fair↑` (`a2_fair_up`), `Exist↓` (`a2_exist_down`), and `Univ↓` (`a2_univ_down`) all hold. In particular, on any no-cross product space $\mathbb{P} \times \mathbb{N}$, existence of a fair PI at $x$ depends solely on $\mathbb{P}$ and is completely invariant under $\mathcal{N}$-constraints; globally, `ConstrainedFTU <-> ExistFair <-> UnivFair` (`nocross_ftu_iff_exist`, `nocross_ftu_iff_univ`).

### Theorem 2 (Regime D — Exact Safe Component Pruning)
Let $K \subseteq \mathcal{F}$ be a feature subset along which $\mathbb{F}[\mathcal{C}_1]$ splits as a product $\mathbb{F}_{-K} \times \mathbb{F}_K^{(1)}$, let $\mathcal{C}_2$ depend only on $K$ with $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2] = \mathbb{F}_{-K} \times \mathbb{F}_K^{(12)} \neq \emptyset$, and suppose $\kappa$ is independent of $K$ on $\mathbb{F}[\mathcal{C}_1]$. Then:
1. For every $x \in \mathbb{F}[\mathcal{C}_1]$ and $x' \in \mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ agreeing outside $K$, the **exact set of PIs** (and AXps) at $x$ in $\mathbb{F}[\mathcal{C}_1]$ equals the exact set of PIs at $x'$ in $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ (`d_component_exact_pi_invariance`).
2. `ConstrainedFTU`, `ExistFair`, and `UnivFair` are **bidirectionally invariant** (`d_component_ftu/exist/univ_invariance`).

### Theorem 3 (Regime C1 — Disjoint Pure-$\mathcal{P}$ Relaxation Under Arbitrary Cross-Constraints)
Let $\mathcal{C}_1$ contain **arbitrary cross-constraints**, and let $\mathcal{C}_2$ depend solely on a protected subset $P_2 \subseteq \mathcal{P}$ variable-disjoint from $\mathcal{C}_1$ ($\mathbb{F}[\mathcal{C}_1] = \mathbb{F}_1 \times \{0,1\}^{P_2}$, $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2] = \mathbb{F}_1 \times \mathbb{P}_2 \neq \emptyset$). Then:
1. **Unconditional Generalized Prop 13 (`c1_unfair_up`)**: For *every* classifier $\kappa$ and $x \in \mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$, any unfair PI at $x$ in $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ implies the existence of an unfair PI at $x$ in $\mathbb{F}[\mathcal{C}_1]$.
2. **FTU Decoupling & Exact Invariance (`c1_ftu_decouples_P2`, `c1_ftu_*_invariance`)**: Whenever $\kappa$ satisfies Constrained FTU on $\mathbb{F}[\mathcal{C}_1]$, $\kappa$ is automatically independent of $P_2$ on $\mathbb{F}[\mathcal{C}_1]$; hence by Theorem 2, all AXps, PIs, Existential Fairness, and Universal Fairness are **100% bidirectionally invariant**.
3. **Unconditional Classifier-Level Soundness (`c1_exist_down`, `c1_univ_down`)**: `Exist↓` and `Univ↓` hold for *all* classifiers $\kappa$ without any extra hypothesis.

### Theorem 4 (Regime C2′ — Singleton Freeze Phase Transition for Disjoint Pure-$\mathcal{N}$)
Let $N_2 \subseteq \mathcal{N}$ be variable-disjoint from $\mathcal{C}_1$, and suppose $\mathcal{C}_2(N_2)$ fixes $N_2$ to a unique tuple ($|\mathbb{F}_2| = 1$, which covers all non-trivial constraints with $|N_2| = 1$). Then `Fair↑`, `Unfair↑`, and `Univ↓` hold unconditionally (`c2_singleton_fair_up`, `c2_singleton_unfair_up`, `c2_singleton_univ_down`), whereas `Exist↓` already fails at $n = 4$ (CE-5) and `Univ↓` fails as soon as $|\mathbb{F}_2| \ge 2$ at $n = 5$ (CE-6).

---

## 4. Six Minimal Sharp Counterexamples (Machine-Checked in Rocq 9.0 & Python)

Every counterexample below satisfies **global Constrained FTU** on both $\mathbb{F}[\mathcal{C}_1]$ and $\mathbb{F}[\mathcal{C}_1 \land \mathcal{C}_2]$ (indeed, $\kappa$ never reads any protected feature):

| ID | Broken Arrow | Regime | $n$ | $\mathcal{P}$ | Retained Core $\mathcal{C}_1$ | Dropped $\mathcal{C}_2$ | Classifier $\kappa$ | Transition |
|:---:|---|---|:---:|:---:|---|---|---|---|
| **CE-1** | `Exist↓` | **B1** (overlap pure-$\mathcal{P}$) | 4 | $\{p,q\}$ | $(p \to a) \land (q \to b) \land ((a \land b) \to (p \lor q))$ | $p \leftrightarrow q$ | $a \land b$ | `Exist: T -> F` ($8 \to 4$) |
| **CE-2** | `Univ↓` | **B1** (overlap pure-$\mathcal{P}$) | 4 | $\{p,q\}$ | $(p \to (\neg a \land (q \leftrightarrow b))) \land (\neg p \to \neg(\neg q \land \neg a \land b))$ | $p \leftrightarrow q$ | $\neg(a \land b)$ | `Univ: T -> F` ($9 \to 4$) |
| **CE-3** | `Exist↓` | **B2** (overlap pure-$\mathcal{N}$) | 3 | $\{p\}$ | $p \leftrightarrow (a \lor b)$ | $\neg(a \land b)$ | $a \oplus b$ | `Exist: T -> F` ($4 \to 3$) |
| **CE-4** | `Univ↓` | **B2** (overlap pure-$\mathcal{N}$) | 3 | $\{p\}$ | $(p \to (a \lor b)) \land (\neg p \to (a \leftrightarrow b))$ | $\neg(a \land \neg b)$ | $\neg b$ | `Univ: T -> F` ($5 \to 4$) |
| **CE-5** | `Exist↓` | **C2** (disjoint pure-$\mathcal{N}$, $|N_2|=1$) | 4 | $\{p\}$ | $(p \to b) \land (\neg p \to (a \leftrightarrow b))$ | $c = 1$ | $b \land (a \oplus c)$ | `Exist: T -> F` ($8 \to 4$) |
| **CE-6** | `Univ↓` | **C2** (disjoint pure-$\mathcal{N}$, $|N_2|=2$) | 5 | $\{p\}$ | $p \leftrightarrow (a \land b)$ | $c \leftrightarrow d$ | $(\neg c \land \neg d \land a) \lor (c \land d \land b)$ | `Univ: T -> F` ($16 \to 8$) |

**Sharp Asymmetry ($\mathcal{P}$ vs. $\mathcal{N}$)**: Under arbitrary cross-constraints $\mathcal{C}_1$, dropping a variable-disjoint pure-$\mathcal{P}$ constraint is safe (Theorem 3), whereas dropping a variable-disjoint pure-$\mathcal{N}$ constraint still breaks both Existential Fairness (CE-5) and Universal Fairness (CE-6) because **the classifier $\kappa$ itself acts as an implicit coupling bridge** between $N_2$ and $\mathrm{vars}(\mathcal{C}_1)$.

---

## 5. Practical Pruning & Complexity Remark

- **Linear-time exact preprocessing**: Constructing the constraint primal graph $G(\mathcal{C})$ and dropping all satisfiable connected components disconnected from $\mathrm{vars}(\kappa)$ (plus, once FTU is verified, all pure-$\mathcal{P}$ components disjoint from cross-constraints) runs in $O(|V| + |\mathcal{C}| + |\kappa|)$ time and preserves all AXps, PIs, and fairness definitions identically.
- **Complexity barrier for semantic overlapping pruning**: Deciding whether dropping an arbitrary overlapping constraint $\mathcal{C}_2$ preserves fairness for a given $(\mathcal{C}_1, \kappa)$ directly subsumes full constrained fairness verification (take $\mathcal{C}_1 = \emptyset$ and any unconstrained-fair $\kappa$), inheriting the full polynomial-hierarchy hardness established for P1–P5.
