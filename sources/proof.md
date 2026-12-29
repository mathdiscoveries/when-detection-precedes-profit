# Proof

We use the notation of the statement. The decisive issue is the distribution of a word after many transitions with the **same** table. We first approximate all long transition probabilities by a short backward calculation, with the error summed over destinations **after** taking the supremum over starts. This order matters when the destination is required to equal a previous state. We then count visit tuples, keeping short returns and pairs of nearby tuples separate.

Put \(q=(1+\theta)/2\), \(\beta=-\log_2 q>0\), and \(\rho=q^2+(1-q)^2=2a_2<1\). Given the table, the successive contexts are a Markov chain with matrix \(K\) and initial law \(u\). We may extend a chain as far as needed with additional independent noises. In the matrix argument, time zero denotes the starting word. All auxiliary paths in a common table use independent noises conditional on that table. Write \(\operatorname{poly}(m)\) for a bound by a fixed polynomial, possibly different at each occurrence. Constants may depend on fixed moment orders and on \(\theta\).

## 1. A bound for a path with some rows already exposed

Choose an integer \(R\) with \(R\beta>1\), and put
\[
 b=2Rm,\qquad L=b+3m,\qquad h=\lfloor m/8\rfloor .
\]
We work for sufficiently large \(m\). At most \(O(m)\) rows may already have been revealed, the other rows still independent and fair. Fix a set \(F\) of \(O(m)\) words containing the revealed rows. For a new path \(Y\), call time \(i\) a contact if \(Y_i\in F\) or \(Y_i=Y_j\) for some \(0\le j<i\). With any fixed start, for \(b\le t\le C_0m\) with \(C_0\) fixed,
\[
 \Pr(t\text{ is a contact})\le \operatorname{poly}(m)/N.                 \tag{1}
\]

Indeed, split times \(0,\ldots,b-1\) into \(R\) blocks of \(2m\) consecutive times. Conditional on the history at a block start, a given time \(i\) in the second half has contact probability at most \((|F|+i)q^m\). Condition further through the state at \(i-m\). For a fixed target, the next \(m\) signs are prescribed. For equality to a state at \(j\le i-m\) the same holds. For \(i-m<j<i\), equality requires a periodic continuation of period \(i-j\), uniquely determined by the last \(i-j\) signs of \(Y_{i-m}\). Each prescribed sign has conditional probability at most \(q\), even with full knowledge of the table. Thus the probability that every second half contains a contact is at most
\[
 (\operatorname{poly}(m)q^m)^R\le \operatorname{poly}(m)/N .
\]
Otherwise, if \(t\) is a contact, there is a contact \(i\le t\) preceded immediately by \(m\) consecutive noncontacts (take the first contact after a clean second half). For each candidate \(i\), condition through \(Y_{i-m}\), exposing rows only upon departure. For any one of the at most \(|F|+i\) prescriptions above, the probability of following it **and** having the \(m\) departures at noncontacts is at most \(2^{-m}\). Each such departure uses a distinct fresh row, and an invalid prescription contributes zero. Summing over \(i\) proves (1).

For a uniform independent start, at **any** \(0\le t\le C_0m\) the probability of even one contact through \(t\) is at most \(\operatorname{poly}(m)/N\). Up to the first contact the signs can be coupled to independent fair signs. In a fair string two specified length-\(\ell\) substrings at distinct offsets agree with probability \(2^{-\ell}\), including overlaps, since the later substring imposes \(\ell\) successive prescribed signs. A union bound proves the assertion.

Here and below, conditioning on earlier paths and exposing all their used rows preserves independence of the unused rows. This follows by sampling each table entry only at its first use. In particular, for any fixed \(A>0,\epsilon>0\), except on a set of tables of probability \(O(N^{-A})\),
\[
 \sup_{x,y,\ t\ge b}K^t(x,y)\ \le U,\qquad
 \sup_{y,\ t\ge0}(uK^t)(y)\ \le U,\qquad U=N^{-1+\epsilon}.          \tag{2}
\]
To see this, take \(J\) independent paths given the table, first with a common fixed start and length \(b\). The probability all end at a given \(y\) is \(\mathbb E_H K^b(x,y)^J\). Expose the paths successively, putting \(y\) and all previously used rows in \(F\). By (1) this moment is at most \((\operatorname{poly}(m)/N)^J\). For \((uK^t)(y)\), \(0\le t<b\), use independent uniform starts and the uniform-start version of the bound. Markov's inequality and a union bound over at most \(N^2+bN\) entries give (2) for \(J\epsilon>A+4\). For longer times use convex combinations of rows of \(K^b\).

## 2. The short backward calculation

Set \(Z_y=N\mu(y)\), so \(Z_y\) is the sum of weights of all length-\(h\) paths ending at \(y\), a path weight being the product of its transition probabilities. At depth \(d\le h\) the predecessor words are the \(2^d\) arbitrary prefixes of length \(d\) followed by the first \(m-d\) signs of \(y\). Call a string regular if all its length-\((m-h)\) substrings at distinct offsets are different. When \(y\) is regular, all these words across all depths, including the root, are distinct. A coincidence across depths would locate the first \(m-h\) signs of \(y\) at two offsets in \(y\). Two such trees are disjoint if their root strings share no length-\((m-h)\) substring.

For a regular root, each edge uses its own predecessor's row. Hence \(Z_y\) has the law of \(Z^{(h)}\) given by
\[
 Z^{(0)}=1,\qquad
 Z^{(d+1)}=Q_1 Z_1^{(d)}+Q_2 Z_2^{(d)},
\]
with independent copies and independent \(Q_i\) taking the values \(q,1-q\) with equal probabilities. The moments \(D_{r,d}=\mathbb E (Z^{(d)})^r\) have \(D_{0,d}=D_{1,d}=1\). At order zero the binomial expansion has only one term. For integers \(r\ge2\), the two distinct terms with \(j=0\) and \(j=r\) each contribute \(a_r D_{r,d}\) by independence, giving
\[
 D_{r,d+1}=2a_r D_{r,d}
   +\sum_{j=1}^{r-1}\binom rj a_j a_{r-j}D_{j,d}D_{r-j,d}.
\]
Since \(2a_r<1\) for \(r\ge2\), induction gives \(D_{r,d}=M_r+O(\gamma_r^d)\) for some \(\gamma_r<1\). Indeed choose a rate strictly between one and the maximum of the lower-order rates and \(2a_r\), then sum the geometric error recursion. In particular
\[
 D_{2,h}=\rho^h+\tfrac12\sum_{d=0}^{h-1}\rho^d.                       \tag{3}
\]

For independent uniform \(y,z\), the probability of an irregular root or a shared substring is \(O(m^2 2^{-(m-h)})\). On these exceptional pairs (2) bounds \(Z_y^r Z_z^r\) by \(N^{2r\epsilon}\) on good tables, and the deterministic bound \(N^{2r}\) suffices on the others. Take \(2r\epsilon<1/4\), \(A>2r+2\). On ordinary pairs use exact independence of the two trees, without conditioning on (2). The same argument for a single root proves, for some \(\xi_r>0\),
\[
 F_r:=N^{-1}\sum_y Z_y^r,\qquad
 \mathbb E_H F_r=M_r+O(N^{-\xi_r}),\qquad
 \mathbb E_H F_r^2=M_r^2+O(N^{-\xi_r}).                               \tag{4}
\]
This proves the second companion assertion. We will also use
\(\mathbb E_H F_2=D_{2,h}+O(\operatorname{poly}(m)2^{2h}2^{-(m-h)})\),
directly from \(Z_y\le 2^h\) on irregular roots.

## 3. The long path has the same terminal second moment

Take an independent uniform word \(x\) and two paths \(A,B\) starting at \(x\), each of length \(L\), with their common table. Use subscripts \(0,\ldots,L\) for states. In this section, regularity of a path refers to its entire string of \(m+L\) signs. The marginal probability that one specified path is irregular is \(O(\operatorname{poly}(m)2^{-(m-h)})\), by coupling with fair signs up to the first repeated state, which itself implies irregularity.

We show
\[
\begin{aligned}
 N\mathbb E_{H,x}\sum_y K^L(x,y)^2 &\le D_{2,h}+O(N^{-\delta}),\\
 N\mathbb E_{H,x}\sum_y K^L(x,y)\mu(y) &\ge D_{2,h}-O(N^{-\delta})
\end{aligned}                                                        \tag{5}
\]
for \(\delta=\beta/16\). The left side of the first inequality is \(N\Pr(A_L=B_L)\). On this equality event the contribution after scaling from either path being irregular is \(O(\operatorname{poly}(m)2^{-(m-h)})\). Indeed expose the irregular path first, including the rows it used, and use (1) with its endpoint included in \(F\) for the other path. This works in either order.

There is a further negligible case. For an index \(s\) with
\[
 L-h-m\le s<L-h,
\]
the probability that \(B_s\) equals any state of \(A\) is at most \(\operatorname{poly}(m)/N\) by exposing \(A\) and using (1), since \(s\ge b\). Given \(A\), the table and \(B\) through \(s\), the probability to end at \(A_L\) is at most \(q^{\min(m,L-s)}\le q^h\), since the last \(\min(m,L-s)\) signs are prescribed. Thus all these cases together contribute \(O(\operatorname{poly}(m)q^h)\) after scaling.

For the remaining matches, any \(B_{L-j}\), \(0\le j\le h\), that occurs in \(A\) must occur at \(A_{L-j}\). Indeed it contains the first \(m-h\) signs of the common endpoint starting at offset \(j\) (offsets start at zero), and that substring occurs only once in \(A\). Let \(t=L-d\) be the earliest alignment in these final \(h+1\) states. From \(t\) on, the paths agree, because the endpoint specifies all the last \(d\le h\) appended signs. If \(d<h\), at \(t-1\) the first signs of the two states differ, since their other \(m-1\) signs agree.

Now condition on the **string** of a regular \(A\), leaving its table entries unobserved. Its used rows have independent posterior laws, each updated by just one departure. The chance of copying that departure at the first use of the row by \(B\) is \(\rho\), by Bayes' rule. Outside those rows a fresh departure is fair. For \(d<h\) the \(m+1\) signs ending at state \(B_t\) are prescribed, namely the opposite preceding sign and the state \(A_t\). Their departure indices are \(t-m-1,\ldots,t-1\), all at least \(L-h-m\). All these departures must be fresh, avoiding \(A\) and previous states of \(B\), by the exclusions and earliest alignment. For \(d=h\) the same statement applies to just the \(m\) signs of \(A_t\). The subsequent \(d\) copies use distinct rows of \(A\) previously unused by \(B\), by regularity of \(B\). Consequently the probabilities for these cases, given \(A\), are bounded above by
\[
 (2N)^{-1}\rho^d\quad(0\le d<h),\qquad N^{-1}\rho^h\quad(d=h).
\]
These are bounds on joint events. One can reveal \(B\) successively, dropping any path that violates the required fresh-row or copying conditions, without conditioning the transition probabilities on future regularity. Summing and using (3) proves the first inequality of (5).

For the second inequality replace \(B\) by a path of length \(h\) with an independent uniform start in the same table. Given the string of a regular \(A\), every string of this short path ending at \(A_L\) consists of \(h\) arbitrary signs followed by \(A_L\). Its states are distinct by the tree argument. Any contact with \(A\) is aligned by the same substring argument, and once aligned the remaining signs copy \(A\). For first alignment \(d<h\) steps before the end, the last \(d\) arbitrary signs match those just before \(A_L\) and the preceding one differs. There are \(2^{h-d-1}\) choices, each of probability \(N^{-1}2^{-(h-d)}\rho^d\), counting the initial word and all departures. For \(d=h\) there is one choice of probability \(N^{-1}\rho^h\). The conditional match probability is exactly \(D_{2,h}/N\). Discarding irregular \(A\) proves (5).

Expanding the square using (5) and the last estimate of Section 2 gives
\[
 N\mathbb E_{H,x}\sum_y (K^L(x,y)-\mu(y))^2=O(N^{-\delta}).
\]
For each table put \(D(y)=\sup_{x,\ t\ge L+b}|K^t(x,y)-\mu(y)|\), over integer times. By the matrix product with last \(L\) steps separated off, on (2)
\[
 D(y)\le U\sum_z|K^L(z,y)-\mu(y)|,\qquad D(y)\le U .
\]
Cauchy–Schwarz in the destinations and then in the average over starting words and tables gives
\[
 \mathbb E_H\left[\mathbf 1_{\{(2)\}}\sum_y D(y)\right]
       =O(N^{\epsilon-\delta/2}).                                     \tag{6}
\]
Off (2) use \(D(y)\le1\). For each fixed \(r\), choose \(r\epsilon<\delta/4\), \(A>r+2\). Multiplying (6) by \((NU)^{r-1}\) on (2) proves the first companion assertion with \(C=4R+3\). In particular all bounds are uniform in the time beyond this cutoff.

## 4. Single tuples and short returns

Fix \(p=k+1\ge2\). Throughout the counting argument let \(n\le mN^{1-1/p}\), take \(A=10p+10\) in (2), and fix
\[
 0<\epsilon<\min\{\delta/(16p),1/(16p^2)\}.
\]
Let \(\mathcal G\) be the event (2) and \(D_0=L+b+2\). Denote by \(C_j\) the number of increasing \(j\)-tuples of scored times with all contexts equal. Let \(Y\) count increasing \(p\)-tuples satisfying all of the following conditions.

* The first time exceeds \(4D_0\) and successive gaps exceed \(4D_0\).
* All contexts agree.
* The ticks at the first \(p-1\) times are all equal.

We prove
\[
 \mathbb E_\theta C_{p+1}=o(1),\qquad
 \mathbb E_\theta Y=\frac{b_{p-1}M_p}{p!}\lambda+o(1),                 \tag{7}
\]
and the expected number of tuples in \(C_p\) failing the time restrictions is \(o(1)\). All additive errors in the counting argument are uniform in the indicated range. Contributions to counts or their second moments from \(\mathcal G^c\) are negligible by (2), even after multiplication by \(n^{2p}\).

For \(1\le d\le4D_0\),
\[
 \mathbb E_H\sum_y K^d(y,y)\le \operatorname{poly}(m).               \tag{8}
\]
The left side divided by \(N\) is the chance of returning at \(d\) from a uniform start. This requires some repeat through \(d\), bounded using the fair coupling of Section 1. This estimate includes periodic words of every period.

Group an increasing \(j\)-tuple (\(j=p,p+1\)) into \(l\) consecutive groups, starting a new group when a gap exceeds \(4D_0\). There are at most \(\operatorname{poly}(m)n^l\) choices. Given a table in \(\mathcal G\), the probability of the common word \(y\) at each group start, conditional on the preceding required states, has a factor at most \(U\) per group, including the initial distribution. Each internal gap \(d\) contributes \(K^d(y,y)\). If any internal gap occurs, retain just one such factor, bound the others by one, and apply (8). The resulting total is at most \(\operatorname{poly}(m)(nU)^l=o(1)\) for each \(l\ge1\). For all gaps long but the first time at most \(4D_0\), the bound is \(\operatorname{poly}(m)n^{j-1}NU^j=o(1)\). For \(j=p+1\) even \(n^{p+1}NU^{p+1}=o(1)\). This proves the required omissions and the first part of (7).

Here is the replacement estimate for the remaining tuples. For separated observations, prescribe the contexts and the individual tick signs. Write their joint probability given \(H\) in time order. More explicitly, at times \(t_1<\cdots<t_a\), write \(y_i,z_i\) for the assigned word and tick and \(y_i'\) for the word obtained from \(y_i\) by shifting and appending \(z_i\). The joint probability is
\[
 (uK^{t_1-1})(y_1)
 \prod_{i=2}^a K^{t_i-t_{i-1}-1}(y_{i-1}',y_i)
 \prod_{i=1}^a \frac{1+\theta H_{y_i}z_i}{2}.
\]
Call the first \(a\) factors the start factors. Whenever the first time exceeds \(D_0\) and gaps are at least \(D_0\), each start factor at \(y\) differs from \(\mu(y)\) by at most \(D(y)\), even with the previous tick specified. This follows since there are at least \(L+b\) transitions left. We may sum over the bounded number of sign assignments after making a product estimate.

In particular, with \(a\le2p\) such starts assigned to \(v\) free word variables (each used at least once), the total absolute replacement error summed over the words and allowed sign assignments on \(\mathcal G\) is at most
\[
 C_p' U^{a-1}N^{v-1}\sum_y D(y).                                    \tag{9}
\]
Here and below \(C_p'\) denotes a finite constant, allowed to change. Telescope the product one factor at a time, bounding all other start factors by \(U\) and all tick probabilities by one. The word at the replaced factor is summed against \(D\), and the remaining \(v-1\) variables have at most \(N\) choices each. By (6) the expectation of (9) restricted to \(\mathcal G\) is \(O(N^{v-a+a\epsilon-\delta/2})\). The replacement model is a probability distribution given the table, so removing the restriction to \(\mathcal G\) costs at most \(O(N^{-A})\) per event for either model.

For a tuple in \(Y\) apply (9) with \(a=p,v=1\). After replacement the mark probability given the common context and table is \(q^{p-1}+(1-q)^{p-1}=b_{p-1}\), regardless of the row orientation. The table average is therefore \(b_{p-1}N^{1-p}\mathbb E_H F_p\) for the marked match. There are \(n^p/p!+O_p(D_0 n^{p-1})\) eligible time tuples, by counting repeated, early or nearby indices. The errors from counting times, (4), (9) and exceptional tables, respectively, are bounded by a constant times
\[
 D_0(n/N)^{p-1}+\lambda N^{-\xi_p}
       +\lambda N^{p\epsilon-\delta/2}+n^p N^{-A}=o(1).
\]
This proves (7). With the mark omitted the same proof gives
\[
 \mathbb E_\theta C_p=M_p\lambda/p!+o(1).                             \tag{10}
\]

## 5. The second moment, including pairs of runs

We claim that for a constant \(C_{\ast}\) independent of \(m,n\),
\[
 \mathbb E_\theta Y^2\le (B\lambda)^2+C_{\ast}\lambda+o(1).                \tag{11}
\]
Take an ordered pair of eligible time tuples. Pair two times across the tuples exactly when their distance is strictly less than \(D_0\). Thus equal times are paired, while times at distance \(D_0\) are not. By the internal spacing these pairs are disjoint and order preserving. View each pair as one block and each other time as a singleton block. Consecutive blocks have a gap of at least \(D_0\) from end to start.

If there are no pairs, (9) applies with \(a=2p,v=2\), even if the two free words happen to coincide. The replaced probability is \(b_{p-1}^2 N^{2-2p} F_p^2\) conditional on the table. With at most \((n^p/p!)^2\) choices, (4) and (9) give a total at most \((B\lambda)^2+o(1)\).

If there are \(1\le l<p\) pairs, drop all tick restrictions. There are at most \(\operatorname{poly}(m)n^{2p-l}\) choices, with \(2p-l\) block starts. For given common words \(y,z\) of the two tuples, keep the transition factor \(K^d(y,z)\) or \(K^d(z,y)\) in one pair, including \(K^0=I\) for simultaneous observations. All other internal probabilities are at most one. The retained factor sums to \(N\) over \(y,z\). On \(\mathcal G\) the total is bounded by
\[
 \operatorname{poly}(m)N(nU)^{2p-l}=o(1)
\]
since \(1-(2p-l)/p\le-1/p\).

Finally suppose all \(p\) times are paired. Drop the tick restrictions again. Write \(d_i\in[0,D_0)\) for the integer distance in pair \(i\), with its orientation recorded separately. Replace the \(p\) block start factors by \(\mu\), retaining all internal transitions. The summed error on \(\mathcal G\) per configuration is at most
\[
 pU^{p-1}\sum_y D(y).
\]
Indeed in each telescoping term keep the internal kernel of the block whose start is replaced. Sum it over the other word, obtaining one even at distance zero. There are at most \(\operatorname{poly}(m)n^p\) choices, so (6) bounds the total expected error on \(\mathcal G\) by \(\operatorname{poly}(m)\lambda N^{p\epsilon-\delta/2}=o(1)\).

The replaced sum is \(\sum_{y,z}\prod_{i=1}^p J_i(y,z)\), where \(J_i(y,z)\) is \(\mu(y)K^{d_i}(y,z)\) or its transpose. By Hölder's inequality this sum is bounded by
\[
 \prod_i\left(\sum_{y,z} J_i(y,z)^p\right)^{1/p}
 \le \left(\sum_y\mu(y)^p\right)
        \prod_i q^{(p-1)\min(d_i,m)/p}.                               \tag{12}
\]
We used \(\max_{y,z}K^d(y,z)\le q^{\min(d,m)}\), from the prescribed last signs. The sum over \(0\le d<D_0\) of \(q^{(p-1)\min(d,m)/p}\) is bounded uniformly, by a geometric sum plus \(O(m)q^{(p-1)m/p}\). Thus summing (12) over distances, orientations and at most \(n^p\) block starts and applying (4) gives \(O(\lambda)\). This handles arbitrarily slow divergence of \(\lambda\) and proves (11).

## 6. From marked tuples to money

Given the observed past, the likelihood of a table is proportional to the product of the probabilities of the observed departures. The contexts are determined by that past, so grouping factors by row gives posterior odds \((q/(1-q))^{S_t}\) for \(H_{W_t}=1\) against \(-1\). Consequently the conditional tick mean is
\[
 e_t=\theta\tanh(S_t\operatorname{artanh}\theta).
\]
Independent randomization leaves this conditional mean unchanged. Maximizing \(f e_t-c|f|\) on \([-1,1]\) gives \((|e_t|-c)^+\), attained by \(f_t^*\), with zero position at ties. The sequence \(g_j\) increases to \(\theta\), so \(k\) is finite. Positions do not affect the observed process. Thus for the predictable cumulative gain
\[
 A_n=\sum_{t=1}^n(|e_t|-c)^+,\qquad V_{m,n}=\mathbb E_\theta A_n,
 \qquad A_n\ge(g_k-c)T_n.                                            \tag{13}
\]

A word with fewer than \(p\) visits gives no trade. With exactly \(p\) visits it gives one trade precisely when the first \(p-1\) ticks all agree, and then its contribution to \(A_n\) is \(g_k-c\). With \(r\ge p+1\) visits, its trade count and predictable gain are at most \(r\), and its marked count is at most \(\binom rp\). Both bounds are at most \((p+1)\binom r{p+1}\). Therefore, by the omissions in Section 4 and (7),
\[
 \mathbb E_\theta |T_n-Y|+\mathbb E_\theta|A_n-(g_k-c)Y|=o(1).
\]
This proves the claimed uniform expectation formulas. If additionally \(\lambda\to\infty\), (7) and (11) give \(Y/\lambda\to B\) in mean square, hence the probability limits for \(T_n/\lambda,A_n/\lambda\). The difference \(G_n(f^*)-A_n\) is a sum of martingale differences \(f_t^*(X_t-e_t)\) with total expected conditional variance at most \(\mathbb E_\theta T_n=O(\lambda)\). Dividing by \(\lambda\) makes this difference vanish in mean square.

For arbitrary \(n/s\to\infty\), apply the preceding result to the prefix of length \(\min(n,\lfloor ms\rfloor)\). Since the positions of this rule are independent of the chosen horizon, \(T_n\to\infty\) in probability, and (13) gives \(V_{m,n}\to\infty\). To control the final realized gain, write \(Z_n'=G_n(f^*)-A_n\). For any real \(v\),
\[
 \mathbb E_\theta\exp(v Z_n'-v^2T_n/2)\le1.                           \tag{14}
\]
Indeed a centered variable supported in an interval of length two has log moment generating function at most \(v^2/2\). Its second derivative is the variance under exponential tilting, at most one by bounding squared distance from the interval midpoint. The value and first derivative vanish at zero. Apply this conditionally on each trade, using zero increment otherwise, and iterate. With \(a=(g_k-c)/2>0\) and \(v=-a\), (14) bounds the probability of \(G_n(f^*)\le aT_n,\ T_n\ge J\) by \(\exp(-a^2J/2)\). Letting \(J\) grow proves divergence in probability.

For example at \(\theta=1/2,c=3/10\), \(k=2\), \(g_2=2/5\), \(M_2=4/3\), \(M_3=20/9\) and the limiting expected profit at \(\kappa=1\) is \(5/216\).

## 7. Testing and comparison of the two scales

For binary signs, conditional mean zero forces equal conditional probabilities, so with the given initial law the martingale null is precisely \(P_0\). The coupling through the first repeated context gives total variation at most \(\binom n2/N\), proving the small-sample assertion.

For \(n/\sqrt N\to\infty\), use the zero-cost rule, irrespective of the trading cost of interest. Denote its trade count and gross gain by \(T^0,G^0\). Here \(k=1\), \(g_1=\theta^2\), and the prefix of length \(n'=\min(n,\lfloor m\sqrt N\rfloor)\) has count divided by \(\lambda'=(n')^2/N\) converging in probability under \(P_\theta\) to \(M_2/2>0\). Reject the null when
\[
 T^0\ge\sqrt{\lambda'}\qquad\text{and}\qquad G^0\ge(\theta^2/2)T^0
\]
using the full record. Under \(P_\theta\), monotonicity of the count and (14) show rejection with probability tending to one. Under \(P_0\) the gross gain is centered conditionally at each step, so the positive-sign version of (14) with \(v=\theta^2/2\) bounds rejection probability by \(\exp(-\theta^4\sqrt{\lambda'}/8)\).

Conversely, on any subsequence with \(n/\sqrt N\) bounded, the log likelihood ratio of the observed record is at most \(C_2\log(1+\theta)\), where \(C_2\) is the number of matching pairs from Section 4. A fresh row contributes likelihood ratio one, and each repeated departure contributes at most \(1+\theta\). By (10) at order two, \(\mathbb E_\theta C_2\) stays bounded. Choose a fixed \(J\) such that \(P_\theta(C_2\le J)\ge1/2\) on the subsequence for all large \(m\). Any rejection event of alternative probability tending to one has null probability at least \((1/2-o(1))(1+\theta)^{-J}\), precluding consistency. This also applies with independent randomization.

Finally \(V_{m,n}\) is nondecreasing in \(n\) by (13). If \(n/s\) stays above some positive constant along a subsequence, a prefix of length \(\lfloor \alpha s\rfloor\) for some fixed \(\alpha>0\) gives a positive limiting expected gain on that subsequence. Thus \(V_{m,n}\to0\) exactly when \(n/s\to0\). Since \(g_1=\theta^2\), we have \(p>2\) exactly when \(c\ge\theta^2\). Only then is \(s/\sqrt N\to\infty\), and for instance the integer part of the geometric mean of the two scales gives consistent tests and vanishing optimal expected profit. When \(p=2\), consistency forces even the realized optimal-rule profit to diverge in probability. This completes the proof.
