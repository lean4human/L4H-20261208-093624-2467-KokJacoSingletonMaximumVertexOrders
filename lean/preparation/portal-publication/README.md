# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kok's Conjecture 2.5(a) on linear Jaco graphs with one maximum-degree vertex

## Original statement

    Let $X_n$ be the set of maximum-degree vertices of the finite linear Jaco graph $J_n(x)$. Put $\phi=(1+\sqrt{5})/2$ and let $w(k)=\lfloor k\phi^2\rfloor$ for integers $k\ge 1$ be the upper Wythoff sequence A001950. For every integer $n\ge 3$, the following equivalence holds.
    
    $$
    |X_n|=1 \quad\Longleftrightarrow\quad \exists\,t\in\mathbb{Z}_{\ge 1},\quad
    n=w(t+1)-2=\left\lfloor(t+1)\phi^2\right\rfloor-2.
    $$
    
    The corresponding $p$-graphical realization takes $J_{n(t)}(x)$ for each integer $t\ge 1$, with $n(t)=w(t+1)-2$, $n(t)\ge 3$, and $|X_{n(t)}|=1$.

## Source or original work

    Johan Kok, Integer sequences with conjectured relation with certain graph parameters of the family of linear Jaco graphs, arXiv:2507.16500v1 (22 July 2025), DOI 10.48550/arXiv.2507.16500. Conjecture 2.5(a), §2.2, printed p. 5, with the p-graphical clause on p. 6. Construction and Table 1, pp. 2–4. The arXiv v1 display reads $w(1)$ on the left and has a free index $t$ on the right. The name A001950, its offset 1, and the formula for $a(t)$ determine the indexed reading $w(k)=\lfloor k\phi^2\rfloor$ for $k\ge 1$.

## Definitions and assumptions

    Use the underlying simple undirected graph on $v_1,\dots,v_n$ from Section 2. For $n\ge 3$ start with the path $v_1v_2v_3$ and isolated vertices $v_4,\dots,v_n$. In order $i=3,\dots,n-1$, add the longest consecutive list of forward edges starting with $v_iv_{i+1}$ while keeping the degree of $v_i$ at most $i$. Equivalently compute the infinite right endpoints in increasing order by the recursion
    
    $$
    d_i=\#\{j:1\le j<i,\ i\le R_j\},\qquad R_i=2i-d_i.
    $$
    
    For $1\le i<j\le n$, the edge $v_iv_j$ exists exactly when $j\le R_i$. Here $X_n=\{v_i:\deg_{J_n(x)}(v_i)=\Delta(J_n(x))\}$. In the realization, $p$ returns the order on the selected graphs with a singleton maximum-degree set. The order sequence starts $3,5,8,11,13$.
