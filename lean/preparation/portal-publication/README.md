# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Koszulness of base algebras of componentwise discrete polymatroids (Ficarra, Question 4.4)

## Original statement

    Let $K$ be a field, $n\ge 1$, and $P\subseteq\mathbb N^n$ a componentwise discrete polymatroid on $[n]$. Is the base algebra $K[F(P)]=K[x^at:a\in F(P)]\subseteq K[x_1,\ldots,x_n,t]$ Koszul in its standard $t$-grading for every such $K$ and $P$?

## Source or original work

    Antonino Ficarra, Shellability of Componentwise Discrete Polymatroids, arXiv:2312.13006v2 (27 December 2023), §4, Question 4.4, p. 7, base-algebra clause.

## Definitions and assumptions

    The set $P$ is finite, contains all coordinate unit vectors, and is closed under taking coordinatewise smaller vectors. Its bases $F(P)$ are the coordinatewise maximal elements of $P$. Write $x^a=\prod_i x_i^{a_i}$. In each ordinary total degree, the exponent vectors of the monomials in the facet ideal $I(P)=(x^a:a\in F(P))$ satisfy polymatroidal exchange. For two vectors $a,b$ in that degree layer and a coordinate $i$ with $a_i>b_i$, there is a coordinate $j$ with $a_j<b_j$ and $a-e_i+e_j$ in the same layer. In the base algebra $B=K[F(P)]$, each generator $x^at$ has degree $1$. Koszulness means $\operatorname{Tor}_i^B(K,K)_d=0$ whenever $d\ne i$, where $K$ is the graded residue field from the augmentation at $t=0$.
