# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can the repetition-count variance of the noisy voter model be sublinear?

## Original statement

    Let $G$ be a connected, locally finite simple graph, possibly infinite, with at least one neighbor at each vertex. Choose a vertex $u$ and fix a noise parameter $0<\varepsilon<1$ and a positive integer lag $d$. Initially the opinions $X_0(v)$ are independent fair bits. At each positive integer time $s$ and vertex $v$, independently sample a refresh indicator of law $\mathrm{Bernoulli}(\varepsilon)$, a fresh fair bit, and a uniformly chosen neighbor $w$ of $v$. All these inputs and the initial bits are mutually independent. In the synchronous update, $X_s(v)$ is the fresh bit on a refresh and is $X_{s-1}(w)$ otherwise.
    
    Write $\zeta_i=\mathbf{1}_{\{X_i(u)=X_{i+d}(u)\}}$ and let $W_t=\sum_{i=1}^{t}\zeta_i$ be the number of repetitions at lag $d$ for start times $1$ through $t$. Can $\operatorname{Var}(W_t)=o(t)$ as $t\to\infty$ for some such graph, observation vertex, noise, and lag?

## Source or original work

    Benjamini, Helman Tov and Zhukovskii, Global information from local observations of the noisy voter model on a graph. §2.2, printed and PDF p. 6, the question immediately after equation (7) and before Lemma 2.3. The model is defined in §1, p. 2, and the positive lag and repetition indicator in §2, pp. 3–5.

## Definitions and assumptions

    Let $G$ be a connected, locally finite simple graph, possibly infinite, with at least one neighbor at each vertex. Choose a vertex $u$ and fix a noise parameter $0<\varepsilon<1$ and a positive integer lag $d$. Initially the opinions $X_0(v)$ are independent fair bits. At each positive integer time $s$ and vertex $v$, independently sample a refresh indicator of law $\mathrm{Bernoulli}(\varepsilon)$, a fresh fair bit, and a uniformly chosen neighbor $w$ of $v$. All these inputs and the initial bits are mutually independent. In the synchronous update, $X_s(v)$ is the fresh bit on a refresh and is $X_{s-1}(w)$ otherwise.
