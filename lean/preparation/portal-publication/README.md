# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Corry et al.’s Question 6.7 on an activity-preserving order for the coparking bijection

## Original statement

    For every finite matroid $M$ and every cycle system $\mathcal C$ of $M$, does there exist a linear order $\xi$ on the ground set $E(M)$ such that, for every basis $B$ of $M$, the coparking function $\Phi_{\mathcal C,\xi}(B)$ assigned to $B$ by the bijection of Section 5.2 satisfies
    $$
    \deg\bigl(\Phi_{\mathcal C,\xi}(B)\bigr)=|\operatorname{IP}_\xi(B)|.
    $$
    Here $\operatorname{IP}_\xi(B)$ is the set of internally passive elements of $B$ under $\xi$. The same order $\xi$ determines the bijection and the internal passivity of every basis.

## Source or original work

    Scott Corry, Anton Dochtermann, Solís McClain, David Perkinson, and Lixing Yi. Cycle Systems, Coparking Functions, and h-Vectors of Matroids. arXiv:2509.11460v1, 14 September 2025. DOI 10.48550/arXiv.2509.11460. §6.3, Question 6.7 and its lead-in, p. 23 (printed and PDF page). Internal passivity is defined in §6.3, p. 22. The specified bijection is in §5.2, pp. 19–21.

## Definitions and assumptions

    A matroid cycle is a union of circuits. A cycle system $\mathcal C=(C_i)_{i\in[g]}$ consists of $g=|E(M)|-r(M)$ cycles. For every nonempty index set $\sigma\subseteq[g]$, its unique union $C_\sigma$ consists of the elements occurring in exactly one $C_i$ with $i\in\sigma$, and $C_\sigma$ must contain a circuit. A coparking function is a vector $a=(a_i)_{i\in[g]}$ of nonnegative integers such that for every nonempty $\sigma\subseteq[g]$ there is an $i\in\sigma$ with $a_i<|C_i\cap C_\sigma|$. Its degree is $\deg(a)=\sum_{i\in[g]}a_i$.
    
    In Algorithm 2 of Section 5.2, start with all indices active and all coordinates zero. While some indices are active, take the $\xi$-greatest element $e$ of the current unique union of the active cycles and the unique active index $i$ whose cycle contains $e$. If $e\notin B$, remove $i$ from the active indices. If $e\in B$, remove $e$ from the current $C_i$ and add one to $a_i$. The resulting vector is $\Phi_{\mathcal C,\xi}(B)$. An element $e\in B$ is internally passive if some $f\in E(M)\setminus B$ satisfies $f<_\xi e$ and $(B\setminus\{e\})\cup\{f\}$ is a basis of $M$.
