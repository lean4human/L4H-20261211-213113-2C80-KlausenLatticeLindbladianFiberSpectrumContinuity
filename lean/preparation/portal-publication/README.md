# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hausdorff continuity of the fiber spectra of lattice Lindblad generators

## Original statement

    Use matrix-unit vectorization, the relative coordinate $m=y-x$, and the Fourier transform in $x$ with kernel $e^{-\mathrm i q x}$. With the model in the assumptions, define the effective Hamiltonian coefficient at offset $s\in\mathbb Z$ by
    
    $$
    b(s)=h(s)-\frac{\mathrm iG}{2}\sum_{t,w\in I_r}\overline{M(w,t+s)}\,M(w,t).
    $$
    
    For each $q\in[0,2\pi]$, the bounded fiber $A(q)=T(q)+F(q)$ on $\ell^2(\mathbb Z;\mathbb C)$ acts on $u\in\ell^2(\mathbb Z;\mathbb C)$ at $m\in\mathbb Z$ by the following formulas.
    
    $$
    \begin{aligned}
    (T(q)u)(m)
      &=-\mathrm i\sum_{s\in I_{2r}} b(s)e^{-\mathrm i q s}u(m+s)
          +\mathrm i\sum_{s\in I_{2r}}\overline{b(s)}u(m-s),\\
    (F(q)u)(m)
      &=G\sum_{a,b,c\in I_r} e^{-\mathrm i q(a-b)}M(a,b)\overline{M(a+m,c)}\,u(c-b).
    \end{aligned}
    $$
    
    Prove that the complex spectrum of these bounded operators varies continuously in the Hausdorff metric. In full, prove
    
    $$
    \forall q_0\in[0,2\pi]\ \forall\varepsilon>0\ \exists\delta>0\ \forall q\in[0,2\pi],\qquad
    |q-q_0|<\delta\ \Longrightarrow\ d_H\bigl(\sigma(A(q)),\sigma(A(q_0))\bigr)<\varepsilon.
    $$
    
    Here the Hausdorff metric on nonempty compact subsets $X,Y\subset\mathbb C$ is given by
    
    $$
    d_H(X,Y)=\max\left\{\sup_{x\in X}\inf_{y\in Y}|x-y|,\ \sup_{y\in Y}\inf_{x\in X}|x-y|\right\}.
    $$

## Source or original work

    Frederik Ravn Klausen, Spectra of generators of Markovian evolution in the thermodynamic limit: From non-Hermitian to full evolution via tridiagonal Laurent matrices, arXiv:2206.09879v3 (29 September 2025), DOI 10.48550/arXiv.2206.09879. Section Six, subsection Two, Further questions, page fourteen, first bullet, as applied to the first hypothesis of Theorem Four dot Six on page eight.

## Definitions and assumptions

    Let $r$ be any nonnegative integer and let $G>0$ be real. Set $I_r=[-r,r]\cap\mathbb Z$. On the one-particle space $\ell^2(\mathbb Z)$ let $H$ be the bounded self-adjoint Hamiltonian with entries $H_{x,y}=h(x-y)$, where $h:\mathbb Z\to\mathbb C$ satisfies $h(-s)=\overline{h(s)}$ and is zero for $s\notin I_r$. Let $M:\mathbb Z^2\to\mathbb C$ vanish outside $I_r\times I_r$. The jump operators are the lattice translates $(L_k)_{x,y}=M(x-k,y-k)$ for every $k\in\mathbb Z$. These are the finite-range, translation-invariant models in the decomposition of Theorem 3.2, with the Hamiltonian range read as matrix bandwidth. The jump matrix can have any rank.
