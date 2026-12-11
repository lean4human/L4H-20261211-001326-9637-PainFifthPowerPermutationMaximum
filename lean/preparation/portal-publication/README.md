# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Pain’s fifth-power displacement maximum conjecture for permutations

## Original statement

    Let $S_n$ be the group of permutations of $\{1,\ldots,n\}$. For $\sigma\in S_n$, define the signed fifth-power score
    $$F_{5,n}(\sigma)=\sum_{k=1}^{n}(k-\sigma(k))^5.$$
    For an integer $s$ with $1\le s\le\lfloor n/2\rfloor$, define the permutation $\sigma_{n,s}$ by
    $$\sigma_{n,s}(k)=
    \begin{cases}
    k+s & 1\le k\le n-s,\\
    s+1-(k-(n-s)) & n-s+1\le k\le n.
    \end{cases}$$
    Is it true that for every integer $n\ge 2$ there is an integer $s$ in this range for which the following inequality holds for every $\sigma\in S_n$?
    $$F_{5,n}(\sigma)\le F_{5,n}(\sigma_{n,s}).$$
    
    For the asymptotic analysis within this family, Pain uses the following profile, extended continuously to zero.
    $$G(\alpha)=\frac{1}{3}(1-\alpha)^3\alpha(3-6\alpha+13\alpha^2),\qquad 0\le\alpha\le\tfrac12.$$
    Its unique maximizer $\alpha_*$ is the root of $1-8\alpha+23\alpha^2-26\alpha^3=0$ in $(0,\tfrac12)$, with $\alpha_*\approx0.274$. For any choice of a parameter $s_n$ maximizing the score within the family at size $n$, the corresponding asymptotic parameter ratio is $s_n/n\to\alpha_*$. The conjectured attainment would give the global limit
    $$\lim_{n\to\infty}\frac{\max_{\sigma\in S_n}F_{5,n}(\sigma)}{n^6}=G(\alpha_*)\approx0.0815.$$

## Source or original work

    Jean-Christophe Pain, Maxima of Partial Sums over the Symmetric Group, Integers 26 (2026), A125. DOI 10.5281/zenodo.24472869. Section 3.2, pages 8 and 9. The candidate family is defined by equation 3 on page 6.

## Definitions and assumptions

    The family is considered for integer sizes $n\ge 2$, with $s$ an integer in the displayed range. The score uses signed integer differences. At $n=1$ the only permutation has score zero and there is no admissible family parameter.
