# When can a detectable hidden trading rule pay its costs?

## Model

Fix real numbers \(0<\theta<1\) and \(0\le c<\theta\). For positive integers \(m,n\), write \(N=2^m\). The observation is the string \(X_{1-m},\ldots,X_0,X_1,\ldots,X_n\) of signs in \(\{-1,1\}\). The first \(m\) are independent fair signs. For \(1\le t\le n\) set
\[
 W_t=(X_{t-m},\ldots,X_{t-1}),\qquad
 S_t=\sum_{1\le i<t} X_i\mathbf 1_{\{W_i=W_t\}} .
\]
Under \(P_0\) all signs are independent and fair. Under \(P_\theta\), draw a table \((H_w)_{w\in\{-1,1\}^m}\) of independent fair signs and independent identically distributed signs \(E_t\) of mean \(\theta\), with the two families and the initial string mutually independent. Set \(X_t=H_{W_t}E_t\). The table and noises are hidden. Probabilities on observations average over them.

A strategy chooses \(f_t\in[-1,1]\) using only the known parameters, signs observed through time \(t-1\) and independent randomization. Put
\[
 G_n(f)=\sum_{t=1}^n(f_t X_t-c|f_t|),\qquad
 V_{m,n}=\sup_f\mathbb E_\theta G_n(f).
\]
Define
\[
 g_j=\theta\tanh(j\operatorname{artanh}\theta),\quad
 k=\min\{j\ge1:g_j>c\},\quad p=k+1,\quad
 b_j=\frac{(1+\theta)^j+(1-\theta)^j}{2^j},\quad a_j=b_j/2 .
\]
Here the indices are integers. Let \(M_0=M_1=1\) and, for \(r\ge2\), set
\[
 M_r=\frac{\sum_{j=1}^{r-1}\binom rj a_j a_{r-j}M_jM_{r-j}}{1-2a_r}.
\]
Write \(f_t^*=\operatorname{sign}(S_t)\mathbf 1_{\{|S_t|\ge k\}}\) with \(\operatorname{sign}(0)=0\), and \(T_n=\sum_{t=1}^n|f_t^*|\).

## Theorem

All limits are as \(m\to\infty\) along arbitrary positive integer sequences \(n=n(m)\). Write \(s=N^{1-1/p}\), \(\lambda=n^p/N^{p-1}\) and \(B=b_k M_p/p!\).

1. There exist tests of the two observation laws with both error probabilities tending to zero **if and only if** \(n/\sqrt N\to\infty\). If \(n/\sqrt N\to0\), then \(\sup_A|P_0(A)-P_\theta(A)|\to0\).
2. The strategy \(f^*\) attains the supremum for every \(m,n\). Uniformly for \(1\le n\le ms\),
   \[
    \mathbb E_\theta T_n=B\lambda+o(1),\qquad
    V_{m,n}=(g_k-c)B\lambda+o(1).
   \]
   Within this range, if \(\lambda\to\infty\), then \(T_n/\lambda\to B\) and \(G_n(f^*)/\lambda\to (g_k-c)B\) in \(P_\theta\)-probability.
3. In particular, \(V_{m,n}\to0\) if \(n/s\to0\), and \(V_{m,n}\to\kappa(g_k-c)B\) if \(\lambda\to\kappa\in(0,\infty)\). For every sequence with \(n/s\to\infty\), \(V_{m,n}\to\infty\) and \(G_n(f^*)\to+\infty\) in \(P_\theta\)-probability.
4. Consistent testing and \(V_{m,n}\to0\) hold together exactly along sequences with \(n/\sqrt N\to\infty\) and \(n/s\to0\). Such sequences exist exactly for \(c\ge\theta^2\).

## Companion theorem on the hidden transition matrix

Let \(K\) be the random transition matrix on length-\(m\) words that drops the first sign of \(w\) and appends \(z\in\{-1,1\}\) with probability \((1+\theta H_w z)/2\). Let \(u\) be uniform on words and \(\mu=uK^{\lfloor m/8\rfloor}\). There is a finite constant \(C=C(\theta)\) such that for every fixed positive integer \(r\),
\[
 N^{r-1}\mathbb E_H\sum_y\sup_{x,\ t\ge Cm}
 |K^t(x,y)-\mu(y)|^r\longrightarrow0,\qquad
 N^{r-1}\sum_y\mu(y)^r\longrightarrow M_r
 \quad\text{in }L^2(H).
\]
Here \(x,y\) range over all words, \(t\) ranges over integers, and the expectation and the mean-square limit refer to the random table alone.
