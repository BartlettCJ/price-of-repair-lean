# Exact capacity of a reversible memory under repeated faults

*Proof companion to [SweepProofs.lean](SweepProofs.lean), 13 December 2026.*

## The result

In each interval a circuit of NOT, CNOT and Toffoli gates acts on $n$ wires. At the start the $b$ flags are zero. An adversary may flip any wire at any cut, including the two endpoints, up to $r$ times in total. At the end the flags are discarded. Denote the largest number of messages that can be read correctly at every boundary, indefinitely, by $M(n,b,r)$. The schedule can vary with the interval. The [model and proof guide](README.md) gives the full storage convention.

Fix $r\ge1$. For $b\le r$ the adversary can choose any initial flag word, and [the reset obstruction](Capacity.lean) gives $M(n,b,r)=1$ for $n\ge b$. For $b>r$ write
$$
 W_j(a)=\sum_{i=0}^j {b\choose i}a^{j-i}.
$$
There is a unique $\alpha>1$ with $W_r(\alpha)=2^b$, since $W_r(1)<2^b$ and $W_r$ increases strictly and without bound on $[1,\infty)$. Then
$$
 \lim_{n\to\infty}\frac{\log_2 M(n,b,r)}n
     =1-h_2\left(\frac1{1+\alpha}\right),
$$
where $h_2$ is binary entropy. For every strictly smaller positive rate, all sufficiently large widths admit a single circuit repeated unchanged in every interval.

The issue is how to limit the cost of faults during the circuit to the cost already forced by faults at its first cut. An address exchange may turn one hit into two address differences. We arrange for that exception to occur at a prescribed tag weight and move the weight across the register. By choosing the tag length we can make the fraction of auxiliary words needing the larger neighbourhood arbitrarily small.

## 1. The first cut

Write $N_j$ for the closed Hamming neighbourhood of radius $j$, $V_d(t)$ for a ball volume in dimension $d$, and $d=n-b$. For a nonempty subset $A$ of one message support at a boundary, let $B$ be its message support at the next boundary. Using all hits at the first cut gives
$$
 \sum_{i=0}^r {b\choose i}|N_{r-i}(A)|\le 2^b |B|.
$$
Indeed, for each flag pattern of weight $i$ the retained word can fill $N_{r-i}(A)$. All these inputs remain distinct under the clean permutation. Projection loses a factor of at most $2^b$.

Choose $\beta>\alpha$, a rational $a$ strictly between them, and $s=\lfloor d/(1+\beta)\rfloor$. For large $d$, the ratios $V_d(s+r+1)/V_d(s+r)$ and $V_d(s+r)/V_d(s)$ exceed $a$ and $a^r$ respectively. The [cube expansion inequality](Iso.lean) therefore gives $|N_1(C)|\ge a|C|$ for every set of size at most $V_d(s+r)$. Starting with $|A|\le V_d(s)$, iterate until this threshold is exceeded. Beyond it, monotonicity alone gives $|N_j(A)|\ge a^j|A|$ through $j=r$.

Thus $|B|>|A|$, since $W_r(a)>2^b$. Apply the argument to subsets of size $\min(t+1,V_d(s))$ at interval $t$, starting at $t=0$. Induction shows every support has at least that size at the same time. Disjointness gives $M V_d(s)\le 2^d$. Ball entropy, $d/n\to1$ and $\beta\downarrow\alpha$ give the upper bound. This argument permits the supports and gates to change in every interval.

## 2. The available space

Take $1<a<\alpha$, $p=1/(1+a)$ and $0<R<1-h_2(p)$. Use $m$ data bits, $b$ flags, three retained tag words $(v,y,z)$ of lengths $(k,\ell,q)$ and one retained borrowed bit of arbitrary initial value. An address is a data word and a flag word. Write $s=\lfloor pm\rfloor$.

For each of $2^{\lfloor Rm\rfloor}$ centres choose the following nested regions, with the message index suppressed. Let $K_j$ consist of words within $s-(r-j)$ of that centre whose distance to every rival exceeds their distance to this centre by more than $6r+2(r-j)$. Put $S=K_r$ and
$$
 I_j=N_j(S\times\{0^b\}),\qquad
 F_j=K_j\times\{0,1\}^b,\qquad
 G_j=N_{r+2j}(S)\times\{0,1\}^b .
$$
The first neighbourhood acts on addresses, the last on data alone. One address step sends $I_j,F_j$ into $I_{j+1},F_{j+1}$ respectively. Two send $G_j$ into $G_{j+1}$. Both smaller regions lie in $G_j$. Moving towards the centre preserves all margins, so $S$ and then $G_j$ are connected. Different messages have disjoint $G_r$, since their $S$ sets are more than $6r$ apart.

The [simultaneous trimming bound](SweepGrowthData.lean) gives centres for which the losses from every trimmed ball are $o(V_m(s-r))$, uniformly over the messages and levels. To see the scale, one can minimize the sum of pair costs counting intersections of the radius-$s$ ball with a rival's radius-$(s+8r)$ ball. Averaging a replacement centre bounds each centre's total cost by
$$
 (2^{\lfloor Rm\rfloor}-1)V_m(s)V_m(s+8r)/2^m.
$$
The cost is symmetric by translation. The displayed bound is negligible relative to $V_m(s-r)$ by the strict rate inequality and fixed-radius ball ratios. The same cost covers all the trims.

With $V=V_m(s-r)$, grouping the input flags by weight gives
$$
 \frac{|I_j|}{V}\le a^r W_j(a)+o(1),\qquad
 \frac{|F_j|}{V}=2^b a^j+o(1),\qquad
 \frac{|G_j|}{V}\le 2^b a^{2r+2j}+o(1).
$$
The outer set includes every flag word. At each level $a^{r-j}W_j(a)\le W_r(a)<2^b$. This strict inequality pays for the exceptional part of the construction.

## 3. What an individual operation can disturb

Write $w=|v|$ and $h=|y|$ for Hamming weights. For a central weight $c$, let $H_c$ allow changes of at most two in each of $w,h$, arbitrary change in $z$, and one address difference. Allow two address differences if both clock weights are $c$. Ignore the borrowed bit. This is a symmetric reflexive relation.

A tag edge interchanges adjacent tags at a single address. A double exchange acts on one address edge at two adjacent tags of central weight. Both operations compile into elementary gates. On a clean run the intended permutation is exact. With $u>0$ hits, the observed output is within $u$ steps of $H_c$ from the input.

Here is the exceptional case of the [physical calculation](SweepPhys.lean). Toggle the chosen address coordinate at the first tag, ignoring other address bits. Then toggle the differing tag bit conditional on the remaining address and tag coordinates of the two edges. Repeat these two calls. The only possible changes beyond the hit coordinates and borrowed bit are the two targets. A tag edge alone has only the tag target. If there are at most $u$ address differences, distribute them one per step and the at most $u+1$ tag differences at most two per step.

If there are $u+1$ address differences, every hit was on another address coordinate. The two calls targeting the address bit therefore work exactly on it, since they ignore those coordinates. The other tag bits agree at call boundaries. A net change of that address bit forces one of the two tag tests to succeed, so both endpoint tags belong to the chosen pair. Use one step at weight $c$ for two address differences and the possible tag difference. The remaining $u-1$ steps suffice. This calculation uses the compiled calls, including the signed controls and borrowed wire.

## 4. Moving regions

Set
$$
 A_j=8(r+1-j),\quad B_j=A_0+8(j+1),\quad E=B_r+8r+10,\quad
 D=2E+A_0+10,\quad P=2^q,\quad T=PD.
$$
Take $q\ge1$, $\ell\ge8r+12$ and even $k\ge10T$. Put $L=(k-T)/2$ and $U=k-L$. At time $t=uP+i$ with $0\le i<P$ use
$$
 c=L+E+t,\qquad g(z)=c-u-\mathbf1_{\{\operatorname{rank}(z)<i\}},
$$
where the ranks run from $0$ to $P-1$. At each of the $T$ steps, $c$ advances one and $g$ advances one in all but one group. At a single time its values differ by at most one.

For message level $j$ take the **union** of the three rows below. A row specifies allowed addresses for the indicated tags.

| Addresses | Conditions |
|---|---|
| $F_j$ | $L+2(r-j)\le w\le g(z)-A_j$ |
| $I_j$ | $c+A_j\le w\le U+2j$ |
| $G_j$ | $h<8j$ and $g(z)-B_j\le w\le c+B_j$ |

The last band extends past $U+2j$ when necessary. At $t=T$, $c=U+E$ and there are no input layers left. In one final step increase every $g$ by one and keep only the first row.

For a step from old to new use the old centre in $H_c$. The neighbourhood of level $j<r$ lies in level $j+1$ for either choice of times, except that the final step needs no inclusion from old to new. In fact the $g$ references differ by at most two across groups and times. The upper cutoff of the first row gains at least six layers and the lower cutoff of the second moves left by at least seven. The outer cutoffs expand by two. The band grows by at least six on each side and the special threshold grows by eight. Only the band can contain weight $c$. The address inclusions in Section 2 complete the check. At the final step the retained first row has the same margins, including for the comparison from new to old.

## 5. Which vertices may move

Move levels in increasing order in each step. At level $j$, call a vertex free if its address is in $G_j$, its $H_c$ neighbourhood misses the **new** level $j-1$, and that neighbourhood lies in the **old** level $j+1$. Omit tests beyond the range $0,\ldots,r$. Use operations supported on free vertices.

To track a partial permutation, replace level $j$ by its ideal image so far. Each operation fixes the lower levels and preserves the higher ones. The free conditions preserve the neighbourhood inclusions. A clean operation follows the ideal image. For a disturbed operation take the walk of Section 3 from its input. Use the grading before the operation for all but the last step. For the last step from level $i$ to $i+1$, at least one of these two levels is unchanged. If the target is unchanged use the old inclusion, otherwise use the new one. Thus the label increases by at most the hit count. This argument applies after every compiled operation. At the end of a stage the current level may be enlarged to its intended new set.

A loss is an old vertex absent from the new level. Use destinations with addresses in $F_j$, $h\ge8j$ and $w=g(z)+1-A_j$ in groups that advance. Each lies in the new level and outside the old one. During a regular step a loss is either an ordinary input at $w=c+A_j$, or a special vertex at $w=g(z)-B_j$. During the final transfer only band losses remain. Any band loss with address in $F_j$ satisfies $w+A_j\ge g(z)$, since lower weights would have been retained.

The following paths connect every loss and destination through free vertices. Fix two adjacent $y$ words of weights $8j+4,8j+5$.

* At an ordinary input loss or destination move $y$ to the first word through $h\ge8j$. The preceding level has a wider gap at the endpoint and its special words are out of reach. The upper inclusion follows from the endpoint's membership at its own time.
* At a band loss move $y$ to the first word through $h\le8j+5$. Throughout this path the upper band contains every neighbour. In a regular step the preceding band starts at least six layers to the right. In the final step the preceding band has disappeared. A preceding output neighbour would require the address to lie in $F_j$ and the weight to lie near a cutoff at least seven layers below $g(z)-A_j$. These are incompatible with the band loss condition. The preceding input is either out of reach or absent.
* With $y$ fixed, move $v$ monotonically to weight $c$. The upper band still covers the path. In the preceding level the special condition is out of reach. On the left, any weight still close to the preceding output region has address outside $F_j$. On the right, a regular input loss starts below the preceding input cutoff by at least eight, and the final step has no preceding inputs.
* In layers $c,c+1$, connect the weight-$c$ words by exchanging a zero and a one through layer $c+1$. Adjust $z$ to a common group. Both selected $y$ words are free here for all addresses in $G_j$, with the upper band allowing the two-address exception.

The [path proof](SweepPaths.lean) uses connected strips of the Boolean cube. At the common tag a double exchange $P_0$ acts on the desired address edge at both selected $y$ words. Let $J$ swap the first tag at one endpoint with the spare tag obtained by flipping one $z$ bit. Conjugating $J$ by $P_0$ exchanges the spare vertex with the opposite endpoint at the first tag. Conjugating this exchange by $J$ gives exactly the desired address transposition. Connectivity of $G_j$ now connects the central tags. Edge transpositions along paths generate every transposition of endpoints while restoring intermediate vertices. Consequently any matching of losses to distinct destinations is implementable. Different messages have disjoint outer address sets.

## 6. Paying for the paths and returning to the start

Let $\eta_j$ be the fraction of $y$ words with $h<8j$, and $J_0=D+2B_r+1$. All relevant clock weights lie within $3T$ of $k/2$. Write $\lambda$ for the ratio of the smallest to largest binomial layer size in that range. Divide all counts by the largest layer size times $2^\ell P$.

| Step | Upper bound on losses | Lower bound on destinations |
|---|---|---|
| Regular | $\lvert I_j\rvert+\eta_j\lvert G_j\rvert$ | $\lambda(1-\eta_j)(1-1/P)\lvert F_j\rvert$ |
| Final | $J_0\eta_j\lvert G_j\rvert$ | $\lambda(1-\eta_j)\lvert F_j\rvert$ |

In a regular step at most one layer of each kind is lost. At the end the whole remaining band has at most $J_0$ layers. Only the ordinary words in advancing groups are used for destinations.

First choose $q$ large enough to keep $a^r W_j(a)<(1-1/P)2^b a^j$ for all levels. At fixed $r$, $\eta_j$ is a bounded-degree binomial sum divided by $2^\ell$, so it tends to zero. Choose $\ell$ large enough to absorb both band costs using Section 2. Then take even $k$ sufficiently large, since $\lambda\to1$ with $T$ fixed. Finally take $m$ sufficiently large for the uniform address estimates. Both inequalities hold for every message. The paths may share intermediate vertices because each completed transposition restores them.

At entry require data in $S$, flags zero and
$$
 L+E+A_0\le w\le U .
$$
There is no condition on $y,z$ or the borrowed bit. These states lie in level zero. After the final transfer, at level $r$ the data are in $S$ and
$$
 L\le w\le U+E-D+1-A_r \le U-E-A_0 .
$$
Complement the $k$ bits of $v$. Its weight returns to the entry interval. Hits during this last list commute to its entrance and are absorbed by the remaining levels there. The flags reset, and the same circuit works again.

The width is $m+(b+k+\ell+q+1)$ with constant overhead once the target rate is chosen. Thus every sufficiently large total width is covered. Taking $R$ up to $1-h_2(p)$ and $a$ up to $\alpha$ gives the lower bound.
