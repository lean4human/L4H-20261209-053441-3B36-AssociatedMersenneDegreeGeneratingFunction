# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Degree generating function of associated Mersenne graphs (Question 6.2)

## Original statement

    Let $N_n(k)$ be the number of degree-$k$ vertices of the associated Mersenne graph $\mathcal M_n$. Prove the following exact degree generating function:
    $$
    F(x,y)=\sum_{n,k\ge0}N_n(k)x^n y^k=\frac{U(x,y)}{V(x,y)},
    $$
    where the polynomials in the fraction are given by
    $$
    \begin{aligned}
    A &= 1-x^2,\\
    B &= x^3yA+x^5y^2,\\
    P &= (1-xy)A^2-BA+x(y-1)B^2,\\
    V &= PA^2,\\
    U &= \bigl(1+x(1-y)+x^2(1-y^2)\bigr)PA^2-xP_x A^2+2x A_x PA\\
      &\quad+x(1-y)P\bigl(BA+x(B_x A-BA_x)\bigr).
    \end{aligned}
    $$
    Subscripts $x$ denote differentiation in the length variable $x$, with $y$ held fixed. Interpret the quotient as a formal power series in $x$ over $\mathbb Z[y]$. Since $V(0,y)=1$, its coefficient $[x^n y^k]F$ determines the answer for every $n,k\ge0$.

## Source or original work

    Jianxin Wei and Yujun Yang, Associated Mersenne graphs, arXiv:2407.08237v1 (11 July 2024). §6, Question 6.2, p. 18. “For given n and k, how many vertices of Associated Mersenne graph Mₙ have degree k?” The graph is defined in §1, pp. 3–4. The explicit convention on p. 4 gives one vertex at length zero, while §3.1 on p. 7 gives a conflicting count of zero.

## Definitions and assumptions

    Use binary words of length $n$ with labelled positions in cyclic order. Each maximal run of ones must be immediately followed by a strictly longer run of zeros. Distinct words related by rotation give distinct vertices. Two vertices are adjacent exactly when their Hamming distance is one. The graph definition includes the empty word at $n=0$ and the single word $0$ at $n=1$. At $n=2$, only $00$ satisfies the run condition. Each of these three graphs has a single isolated vertex, so $N_n(k)$ is $1$ for $k=0$ and $0$ for $k>0$ at these lengths.
