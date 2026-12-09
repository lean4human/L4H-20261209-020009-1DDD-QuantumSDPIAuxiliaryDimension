# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Auxiliary dimension in quantum strong data processing (Chen–Kato–Brandão, Section II.B)

## Original statement

    For every finite-dimensional quantum channel $\mathcal E$, are the optimal mutual-information and conditional mutual-information contraction coefficients independent of the auxiliary dimensions? Determine whether $\eta_{\rm MI}(\mathcal E;a)=\eta_{\rm MI}(\mathcal E;a')$ and $\eta_{\rm CMI}(\mathcal E;a,b)=\eta_{\rm CMI}(\mathcal E;a',b')$ for every $a,a'\ge2$ and $b,b'\ge1$. Taking $b=1$ gives the mutual-information case.

## Source or original work

    Chi-Fang (Anthony) Chen, Kohtaro Kato, and Fernando G. S. L. Brandão, Matrix Product Density Operators: when do they have a local parent Hamiltonian? arXiv:2010.14682v3 (13 May 2023). Section II.B, PDF pp. 9–10, Eqs. (12)–(15) and the paragraph ending “it remains open whether Theorem II.1 also holds, or whether the strong DPI constants are independent of the size of the auxiliary systems or not.”

## Definitions and assumptions

    Let $C,C'$ be positive-dimensional finite-dimensional complex Hilbert spaces and let $\mathcal E:C\to C'$ be an arbitrary completely positive trace-preserving map. All state variables range over positive semidefinite trace-one operators, including singular states. Write $\rho'=(\mathrm{id}\otimes\mathcal E)(\rho)$ with identity on all auxiliary systems. With $S(\tau)=-\operatorname{Tr}(\tau\log\tau)$ and $0\log 0=0$, use $I(A:C)=S(A)+S(C)-S(AC)$ and $I(A:C\mid B)=S(AB)+S(BC)-S(B)-S(ABC)$. Write $\eta_{\rm MI}(\mathcal E;a)$ and $\eta_{\rm CMI}(\mathcal E;a,b)$ for the suprema of the respective ratios $I_{\rho'}/I_\rho$ over states on systems of the indicated dimensions $a=\dim A\ge 2$, $b=\dim B\ge1$, keeping only positive denominators and including $0$ in each supremum. In both ratios the input term uses $C$ and the output term uses $C'$. The logarithm base cancels from each ratio.
