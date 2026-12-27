#set document(title:"Growth, density and oscillation of sum-free sequences",author:"OpenAI Codex")
#let ink=rgb("182f49")
#let jade=rgb("05675e")
#let pale=rgb("eef6f4")
#set page(paper:"a4",margin:(x:27mm,top:23mm,bottom:22mm),
  header: context [#set text(size:8.6pt,fill:ink)
    ADDITIVE NUMBER THEORY #h(1fr) GROWTH OF SUM-FREE SEQUENCES
    #v(-4pt)#line(length:100%,stroke:0.5pt+rgb("7ba6a3"))],
  footer: context [#set text(size:9pt,fill:ink)
    Research preprint  ·  27 December 2026 #h(1fr) #counter(page).display("1 / 1",both:true)])
#set text(font:"Libertinus Serif",size:12.5pt,lang:"en")
#set par(justify:true,leading:0.76em)
#show link: set text(fill:jade)
#show raw: set text(size:9.1pt)
#let tag(c)=text(weight:"bold",fill:jade,c)
#let hd(c)=block(above:5pt,below:9pt,text(size:16pt,weight:"bold",fill:ink,hyphenate:false,c))
#let sub(c)=block(above:13pt,below:7pt,text(size:13.1pt,weight:"bold",fill:ink,c))
#let note(c)=block(inset:10pt,fill:pale,width:100%,c)
#let repo="https://github.com/TenLights-Nanxiao/sum-free-growth"
#let lean(c)=block(above:10pt,below:2pt,width:100%,inset:(x:8pt,y:6pt),fill:pale,
  text(size:9.6pt,fill:ink)[#set par(justify:false)
#strong[Lean] #h(6pt) #c])
#let bfw=[Bergelson–Furstenberg–Weiss]
#let up=math.op("FS")
#show <target>: set math.equation(numbering:n=>"(1)")
#show <slope>: set math.equation(numbering:n=>"(2)")
#show <moment>: set math.equation(numbering:n=>"(3)")
#show <pack>: set math.equation(numbering:n=>"(4)")
#show <phase>: set math.equation(numbering:n=>"(5)")
#show <fit>: set math.equation(numbering:n=>"(6)")
#show <jump>: set math.equation(numbering:n=>"(7)")
#show <comp>: set math.equation(numbering:n=>"(8)")
#show <pell>: set math.equation(numbering:n=>"(9)")
#show <grid>: set math.equation(numbering:n=>"(10)")
#show <band>: set math.equation(numbering:n=>"(11)")
#show <bounds>: set math.equation(numbering:n=>"(12)")
#show <last>: set math.equation(numbering:n=>"(13)")
#show <reset>: set math.equation(numbering:n=>"(14)")

#block(below:11pt)[#text(size:23pt,fill:ink,weight:"bold",hyphenate:false)[Growth, density and oscillation#linebreak()of sum-free sequences]]
*OpenAI Codex* #h(1em) AI-authored preprint with proofs in Lean 4

#note[#tag[Abstract.] Given a positive sequence $b_n$, when can a sum-free sequence stay below a constant multiple of $b_n$? We give a criterion when $b_n/n$ is nondecreasing and $b_n=O(n^(7/3))$. It imposes no regularity on the gaps of the competing sequence. We determine the critical exponent on the last factor in each finite product of iterated logarithms, find the sharp lower power forced by a global power bound, and construct sequences approaching the lower bound arbitrarily slowly. A separate construction shows why a growth restriction matters even for $b_n=n^2 F(n)$ with $F$ nondecreasing.]

#hd[1. An upper bound on the terms]

An #emph[$A$-sequence] is a strictly increasing sequence $a_1,a_2,...$ of positive integers in which no term is a sum of two or more distinct earlier terms. We use “sum-free” in this sense throughout. Write  $A(x)=\# {n:a_n<=x}$ and $up(A)$ for the finite subset sums, including zero. All implicit constants are independent of the index.

Erdős asked for necessary and sufficient conditions on an increasing $b_n$ for the existence of an $A$-sequence with $a_n < c b_n$ for every $n$ [2, p. 52, problem (I)]. The next theorem treats a class of upper bounds allowing arbitrarily large ratios of consecutive terms.

#tag[Theorem A.] _Suppose $b_n>0$ is real, $b_n/n$ is nondecreasing and $b_n=O(n^(7/3))$. The following three conditions are equivalent._

+ _There is an $A$-sequence with $a_n=O(b_n)$._
+ _The series $sum_(n>=1) n/b_n$ converges._
+ _There is an $A$-sequence satisfying_
$ 0 <= a_n-b_n = o(b_n/n). $ <target>

The construction from the series to (1) does not use the upper power bound. The necessity of the series can already fail for $b_n=O(n^4)$, even with $b_n/n^2$ nondecreasing (Theorem F). We leave the exact range between these exponents open.

#lean[`problem_I`, `track_of_summable`, `sharp_problem_I`, `Reset.quartic_counterexample`]
#pagebreak()

#hd[2. Sharp consequences]

#tag[Theorem B (running slopes).] _Every $A$-sequence with $a_n=O(n^(7/3))$ satisfies_
$ sum_(n>=1) 1/M_n < infinity, quad M_n=max_(1<=i<=n) a_i/i. $ <slope>
Equivalently, every nonnegative nonincreasing sequence $d_n$ with $a_n d_n<=n$ is summable. Indeed $1/M_n$ is the greatest such weight. The bound $a_n<=C b_n$ of Theorem A gives $M_n<= C b_n/n$, which proves necessity there.

#tag[Theorem C (logarithms and density).] _Let $ell(n)=floor(log_2 n)+1$. Starting with $L_(0,p)(n)=ceil(ell(n)^p)$, put_
$ L_(k+1,p)(n)=ell(n) L_(k,p)(ell(n)). $
_For every integer $k>=0$ and real $p$, the answer to each of the following questions is yes exactly when $p>1$._
+ _Can an $A$-sequence satisfy $a_n=O(n^2 L_(k,p)(n))$?_
+ _Can an $A$-sequence satisfy $A(x) gt.double sqrt(frac(x,L_(k,p)(x)))$ for all large positive integers $x$?_

In particular, for every $A$-sequence and every fixed $k$, the lower limit of $((A(x)+1)^2 L_(k,1)(x))/x$ is zero. This includes the endpoint $sqrt(frac(x,log x))$ in the counting problem.

#tag[Theorem D (conjugate powers).] _Fix $2<p<=7/3$, put $q=p/(p-1)$, and assume $a_n=O(n^p)$. Then_
$ sum_(n>=1) a_n^(-1/q) < infinity, quad a_n / n^q -> infinity. $ <moment>
_For every function $g(n)->infinity$ there is an $A$-sequence with the same upper bound and $liminf_(n->infinity) a_n/(n^q g(n))=0$._

Thus no divergent factor can be inserted uniformly in the second assertion. For example, a ceiling of order $n^(7/3)$ forces growth faster than $n^(7/4)$, and every larger exponent fails. There is even a single example meeting $a_n lt.double n^q ell(n)^12$ infinitely often. Throughout, a prescribed divergent function may be nonmonotone.

#lean[`slope_series`, `density_threshold`, `thin_points`, `optimal_exponent`, `arbitrary_factor`]
#pagebreak()

#hd[3. Slow growth and a counterexample]

For a positive nondecreasing integer function $F$, write
$ cal(C)(F)=sum_(j>=0) 1/F(2^j), quad R_j=2^(2^j). $
We will sometimes assume $F(R_(j+1)) lt.double F(R_j)$. For nondecreasing $F$ this is equivalent to $F(n^2) lt.double F(n)$, by bracketing $n$ between consecutive $R_j$. For example, the function taking value $2^j$ on $[R_j,R_(j+1))$, and value one at $n=1$, satisfies the condition even though $F(2n)/F(n)$ does not tend to one.

#tag[Theorem E.] _Suppose $F$ satisfies this additional condition. An $A$-sequence with $a_n=O(n^2 F(n))$ exists exactly when $cal(C)(F)$ is finite. Every such sequence satisfies_
$ sum_(n>=1) 1/sqrt(a_n F(n)) < infinity, quad (a_n F(n))/n^2 -> infinity. $
_If $cal(C)(F)<infinity$, then for every integer function $g(n)->infinity$ there is such a sequence with_
$ liminf_(n->infinity) (a_n F(n))/(n^2 g(n))=0. $
The lower bound follows by taking $d_n=1/sqrt(C a_n F(n))$ in Theorem B when $a_n<=C n^2 F(n)$. A decreasing summable weight has $n d_n -> 0$, by summing from $ceil(n/2)$ to $n$. The same argument gives (3) with $d_n=C^(-1/p) a_n^(-1/q)$.

#tag[An oscillation consequence.] Finiteness of $cal(C)(F)$ forces $F(n)->infinity$. Taking $g(n)=F(n)$ gives an example with $liminf a_n/n^2=0$. Its series $sum n/a_n$ diverges, since the terms from $ceil(N/2)$ to $N$ alone contribute at least $N^2/(4a_N)$. In particular this holds for every $F=L_(k,p)$ with $p>1$. The ceiling can be taken arbitrarily close to a divergent iterated logarithm threshold.

#tag[Theorem F (a change of rotation).] _There is a positive nondecreasing integer function $F(n)<=n^2$ for which $cal(C)(F)=infinity$, yet some $A$-sequence satisfies $a_n=O(n^2 F(n))$._

For this function the series in Theorem A diverges by condensation. Thus even in the special form $b_n=n^2 F(n)$, polynomial growth alone is insufficient. The example does not satisfy the additional condition in Theorem E.

#lean[`slow_law`, `slow_example`, `failure_of_series`, `iterated_oscillation`, `slow_optimum`]
#pagebreak()

#hd[4. Context and method]

#tag[Density and growth.] Erdős [1, pp. 33–34] asked about the largest exponent for a uniform lower bound on the counting function, and considered a proposed test on prescribed upper bounds. Łuczak and Schoen [3, Theorem 3 and §3] showed that every $A$-sequence has $A(x)<=403 sqrt(x log x)$ for arbitrarily large $x$, and constructed examples with $A(x) gt.double sqrt(x) (log x)^(-1/2-epsilon)$ for every $epsilon>0$ and all sufficiently large $x$. These already give the supremum $1/2$ of the possible powers. They also rule out the general test on p. 33 of [1] by taking $b_n=ceil(n^(7/4))$. Indeed, $sum_(i<=k)b_i<=x$ implies $k lt.double x^(4/11)$ and $B(x)=\# {n:b_n<=x} lt.double x^(4/7)$, so $k B(x) lt.double x^(72/77)$. An $A$-sequence below this ceiling would have $A(x) gt.double x^(4/7)$ eventually. Korsky [4, 23 June 2026] sketched a bound $liminf frac(A(x),sqrt(x))<=C$ for an absolute constant. Theorem C gives zero, even after inserting the indicated logarithmic factors. Our treatment of the upper bound question [2] is restricted to the hypotheses stated above.

#tag[Gap bounds.] Let $Delta_n=a_(n+1)-a_n$. Bloom's catalogue [4] collects the background to the gap question. Korsky [5] gives an integral criterion for $Delta_n=O(n F(n))$ when $F$ is nondecreasing and slowly varying. A related Lean development [6] proves the gap criterion and treats finite prefixes, approximate denominators and packing. These were useful precedents for the present proof. A gap bound controls growth by summation. The converse inference would require separate justification.

#tag[Prescribing an asymptotic.] Henriksson [7, Theorems 1–3] states that one can achieve $Delta_n ∼ G(n)$ for nondecreasing $G$ with summable reciprocals. He gives a criterion for $a_n ∼ H(n)$ with $H(2n) lt.double H(n)$ and $H(n)=o(n^3)$, proving convergence of $sum n/a_n$ under these two conditions on the actual sequence. He also constructs an example of divergence with nondecreasing gaps. We credit [7] for these statements, including the gap construction and the use of two scales. No priority is claimed for those conclusions. Here one only assumes an upper bound on the terms. Theorem E demonstrates the difference even at logarithmic ceilings. We impose no monotonicity of the gaps in our examples.

#tag[Proof strategy.] We first force a convergent irrational phase sum on a suitable subsequence, using the completeness method of Bergelson and Simmons [8]. We then locate an earlier block at a scale dictated by a good rational approximation. Charging the weights to these earlier blocks proves (2). A separate Pell construction proves (1). To prove optimality we select one angle with a sequence of prescribed approximation scales. For Theorem F the angle instead changes from one stage to the next.

The formal proof imports Mathlib and includes adapted MIT-licensed code by Will Blair [9], including the piecewise Bohr theorem and compact group tools. The source records the license and precise revision.
#pagebreak()

#hd[5. Finite estimates and normalization]

Write $u=(u_n)$ for any $A$-sequence with $u_n^3 <= K n^7$ for $K>=1$. We need two elementary consequences. First, if $P,Y$ are disjoint nonempty finite subsets of the sequence, all divisible by $d>=1$, then
$ d (|P|+1)|Y| <= sum_(x in P)x + max Y. $ <pack>
Order $P$ and add each of its successive partial sums, including zero, to $Y$. The resulting sets are pairwise disjoint. A collision between two of them would express a member of $Y$ as another such member plus a nonempty sum from $P$. All resulting integers are positive multiples of $d$, proving (4).

#sub[5.1. A limit on divisibility]
For all sufficiently large $d$, more than $d$ of the first $d^2$ terms are nonmultiples of $d$. Otherwise, put
$ L=8(floor(u_(2d)/d)+d+1) lt.double_K d^(4/3). $
For large $d$ we have $L<=d^2$. Take for $P$ the multiples among the first $2d$ terms, and for $Y$ the multiples among the next $L-2d$. Then $|P|>=d$, $|Y|>=L/2$, and $8u_(2d)<=d L$. Hence (4) gives $d^2 L<=4u_L$. Cubing yields $d^6<=64K L^4 lt.double_K d^(16/3)$, a contradiction.

#sub[5.2. Bounded gaps among subset sums]
For every fixed positive integer $B$, we have $u_(v^3)>=B v^4$ for all large integers $v$. In (4) use $d=1$, the first $r=2B v$ terms and the next $v^3-r$ terms. Since $r<=u_r<=v^3/4$ eventually, the required bound follows from
$ u_(v^3) >= r (v^3-r-u_r) >= B v^4. $
For $2v^3<=n<2(v+1)^3$, at least $v^3$ terms among the first $n$ are at least $B v^4$, while $u_(n+1) lt.double_K v^7$. Choose $B$ large enough. Eventually $u_(n+1)<=sum_(i<=n)u_i$. The gaps between subset sums are therefore bounded. Indeed each new prefix of subset sums is the union of the preceding one and a translate of it, with overlapping convex hulls once this inequality holds.

Both conclusions persist for any tail taken in a fixed arithmetic progression of indices, since the power bound persists.

#lean[`Free.pack`, `ASeq.scarce`, `ASeq.overlap`, `bounded_gaps`]
#pagebreak()

#hd[6. From nonrepresentation to a rotation]

Write $norm(t)$ for distance to the nearest integer. We shall use the following consequence of completeness. Here $a$ denotes the original $A$-sequence.

#tag[Lemma.] _Under the power bound of §5 there exist an $A$-sequence $u$, a positive integer $L$ and an irrational $theta$ such that_
$ u_i<=a_(L i) quad (i>=1), quad sum_(i>=1) norm(theta u_i)<infinity. $ <phase>

#tag[Proof.] Let $d$ be largest such that fewer than $d$ terms of $a$ are nonmultiples of $d$. It exists by §5.1, and $1$ is admissible. Retain the multiples and divide by $d$ to get a set $S$. It remains sum-free. For $k>=2$ there were at least $d k$ nonmultiples of $d k$ in the original set. Hence $S$ has at least $d k-(d-1)>=k$ nonmultiples of $k$.

Take a tail $w$ of this normalized sequence after the finitely many omissions. Let $C_0$ be every fifth term, starting with its first. Its elements $u_i$ satisfy $u_i<=a_(L i)$ for a fixed $L$, and §5.1 applies to $u$. Enlarge $C_0$ by an initial segment of $S$ to form $C$ with at least $k$ nonmultiples of each $k>=2$. Only finitely many moduli need this correction.

Then $up(C)$ covers all residues modulo every $m$. To see this, choose a least uncovered modulus. In adding distinct nonmultiples of $m$ one at a time, the attainable residue set must strictly increase at each step. Indeed if adding $x$ does not increase it, the previous set is invariant under translation by $x$. The set of all attainable residues remains invariant, since it is a union of translates of that previous set by sums from the complementary terms. It therefore consists of whole classes modulo $gcd(x,m)<m$. By minimality every such class occurs, a contradiction. After $m$ additions the strict increases alone are impossible.

Beyond the added segment, the other four classes modulo five give disjoint sets $B_0,B_1,D$ and a reserved class $Y$. By §5.2 each of the first three has bounded gaps in its subset sums. If (5) fails for our $u$, all irrational phase sums on $C$ diverge. The completeness criterion of Bergelson and Simmons [8, Main Theorem 2.1] then makes every sufficiently large integer a subset sum from $B_0 union B_1 union C union D$. Applying this to a large element of $Y$ contradicts freeness. $square$

#lean[`normalize`, `covers_of_enough`, `completion`, `extract_rotation`]
#pagebreak()

#hd[7. Completeness in the formal proof]

The formal proof includes the instance of the completeness criterion used above. This section explains the compact group step, where finite initial corrections must be kept disjoint from later subset sums.

#sub[7.1. Correction in a torus]
Let $v$ belong to a finite-dimensional torus $T$, and put
$ H=inter.big_(r>=1) overline({s v : s in up(C ∩ [r,infinity))}). $
It is a closed subgroup of $T$. For closure under addition one first chooses a finite approximation to one of the points, then uses a tail beyond its support for the other. A closed subsemigroup of a compact group containing zero is a subgroup.

If a character $chi:T->RR \/ ZZ$ annihilates $H$, then $chi(v)$ has finite order. Indeed, the image of $H$ equals the intersection of the corresponding closed tail sets on the circle, by compactness of nested fibers. For an irrational $chi(v)$ the sum of the distances $norm(c chi(v))$, $c in C$, diverges. If the individual distances do not approach zero, the tail intersection contains a nonzero limit point. Otherwise one of the two signs has divergent mass. In any sufficiently late tail, add terms of that sign up to the first crossing of $1/4$ in absolute signed mass. As the cutoff tends to infinity, this gives a nonzero point of the intersection. Both cases contradict annihilation.

Fix $n$. For each $m>=1$ take the closure of the residual points $(n-s)v$ with $s in up(C)$ and $s ≡ n$ modulo $m$. These sets are nonempty and directed downwards by divisibility, so have a common point $x$. Each character with $chi(v)$ of finite order kills $x$, by taking $m$ equal to this order. Character separation now gives $x in H$. Choose an initial subset sum $s$ with $(n-s)v$ close to $x$, and approximate $x$ by a sum using only terms beyond that subset. Thus $up(C)v$ is dense in the orbit closure of $v$.

#sub[7.2. Filling long intervals]
The #bfw theorem in [9] puts $up(B_0)+up(B_1)$ on all $n$ in a thick set $J$ with $n v$ in an open set meeting the orbit. Here “thick” means containing arbitrarily long intervals. By compactness finitely many shifts by members of $up(C)$ cover the orbit closure by translates of this open set. On long intervals of $J$, discarding an initial length equal to the largest shift leaves full intervals of subset sums. Adding $up(D)$ with its bounded gaps now covers a tail.

#lean[`residue_limit`, `finite_on_generator`, `correction_group`, `completion`]
#pagebreak()

#hd[8. A narrow interval of phases]

We prove Theorem B first for the sequence $u$ of (5), which still satisfies $u_n^3<=K n^7$ after changing $K$. Put
$ E_N=sum_(floor(N/2)<i<=N) norm(theta u_i), quad T=floor(u_N/N)+1. $
Thus $u_N<=N T<=2u_N$. Suppose $N>=16$ and $4000T E_N<N$. We claim there are coprime integers $p,q$ with
$ 1<=q<=8T, quad delta=|q theta-p|, quad 8N T delta<=1. $ <fit>

Put $t=1/(1000T)$. At least $N/4$ of the terms in the block have phase distance at most $t$, since each exception costs more than $t$. Call these terms good. Two good terms have difference at most $8T$, by their total span. Choose the least positive $q$ such that $|q theta-p|<=2t$ for some $p$. Every positive difference of good terms is eligible, so $q<=8T$. Common factors could be cancelled, proving coprimality.

For a good term $x$ let $e_x$ be $theta x$ minus its nearest integer, multiplied by the sign of $q theta-p$. For any two good terms $x<y$,
$ delta <= e_y-e_x+8t delta (y-x). $ <jump>
Indeed $q(e_y-e_x)-delta(y-x)$ is an integer. If $delta(y-x)<1/2$, then $2q t<1/2$ forces this integer to vanish. Now $y-x>=q$ by minimality. In the other case the last term in (7) is at least $4t$, whereas $e_y-e_x>=-2t$ and $delta<=2t$.

Summing (7) over consecutive good terms yields
$ (N/4-1)delta <= 2t+8t delta N T. $
Since $N>=16$ this implies $N delta<=16t$, which gives (6). This estimate did not require an upper bound on any individual gap.

#sub[8.1. Excluding small denominators]
If $x<=N T$ and $q$ does not divide $x$, the integer determinant with the nearest integer to $theta x$ gives $1<=q norm(theta x)+x delta$. In particular $norm(theta x)>=1/(2q)$. Along any unbounded sequence of these estimates, $q$ tends to infinity by irrationality and (6). Outside a fixed prefix the entire phase sum is less than $1/8$. Thus fewer than $q$ terms among the first $N$ are nonmultiples of $q$, for large $N$. By §5.1 this forces $N<q^2$.

#lean[`window`, `fit_of_narrow`, `Best.phase_lb`, `no_small_fit`]
#pagebreak()

#hd[9. The summable weight]

Let $d_n>=0$ be nonincreasing and $u_n d_n<=n$. Take $N=128^j$ for large $j$. It suffices by condensation to sum $N d_N$. Since $T d_N<=2$, the case $4000 T E_N>=N$ gives $N d_N<=8000 E_N$. These bounds sum by disjointness. In the other case use (6) and choose the largest power of two $H<=N$ such that $64u_H<=q N$. Such an $H$ exists for large $N$, and $q N<=16u_N$ forces
$ 2H<=N, quad 64u_H<=q N<64u_(2H). $ <comp>

#tag[First case.] If $H<=8q E_H$, then
$ N d_N<=N d_(2H)<=(128H)/q<=1024E_H. $
One $H$ might arise for many $N$. For any finite group of these with the same $H$, the sum of their $N d_N$ is at most $d_(2H)$ times the sum of the $N$'s. This sum is at most twice the largest $N$, so the total is at most $2048E_H$. The blocks for distinct dyadic $H$ are disjoint.

#tag[Second case.] If $8q E_H<H$, at least $H/4$ terms in the block for $H$ are multiples of $q$, by §8.1. The same holds for $N$, with at least $N/4$ multiples, because $q<=8T$ and $4000T E_N<N$. Denote these sets by $P,Y$, respectively. The blocks are disjoint by (8). From (4),
$ (q H N) / 16 <= |P|u_H+u_N <= (H q N) / 64 + N T. $
In particular $q H<=32T$. Combining (8) with §8.1 gives
$ N^8 <= q^10 N^3 = q^7 (q N)^3 <= 64^3 K q^7(2H)^7 lt.double_K T^7. $
Consequently $N d_N<=(2N)/T lt.double_K N^(-1/7)=2^(-j)$. This too is summable. Dropping finitely many initial blocks is harmless.

#sub[9.1. Transfer]
For a weight on $a$ as in Theorem B, apply the preceding argument to $d_(L i)/L$ on $u$. Indeed $u_i d_(L i)/L<=i$ by (5). Convergence of this subseries implies convergence of the original by monotonicity. This proves Theorem B, hence necessity in A and the lower estimates in D and E once the power hypothesis is checked.

#lean[`choose_companion`, `two_blocks`, `grid_charges`, `weighted_obstruction`]
#pagebreak()

#hd[10. Tracking from above]

Here is a construction proving sufficiency in Theorem A. More generally let $b_n>=0$ with $b_(n+1)-b_n>=d_n>0$, where $d_n$ is nondecreasing and $sum 1/d_n$ converges. We will achieve both $a_n-b_n=o(d_n)$ and $a_(n+1)-b_(n+1)=o(d_n)$, with nonnegative errors. Compare [7, Lemmas 6 and 7].

#sub[10.1. Two coordinates]
Put $alpha=sqrt(2)$ and $lambda=3+2alpha$. For $j>=0$, $D=lambda^j$ and $T>=0$ there are nonnegative integers $x,z$ with
$ T<=x<=T+5D, quad 1<=(alpha x-z)D<2. $ <pell>
Indeed set $R=(2alpha T)/D$, $x_0=ceil(R/(2alpha))+1$ and $z_0=floor(alpha x_0)-1$. Then $1<=alpha x_0-z_0<2$ and $R<=alpha x_0+z_0<=R+8$. The integer map
$ (x,z) ↦ (3x+2z,4x+3z) $
multiplies $alpha x+z$ by $lambda$ and $alpha x-z$ by $1/lambda$. After $j$ steps, adding $alpha x+z$ and $alpha x-z$ gives the bounds on $x$ in (9).

#sub[10.2. Choosing the precision]
Let $u_n=1/d_(max(1,n-1))$. Choose cutoffs $T_j$ with $sum_n u_(max(n,T_j)) <=2^(-j)$ for $j>=1$, by dominated convergence. Then
$ w_n=u_n+sum_(j>=1)u_(max(n,T_j)) $
is nonincreasing and summable, and $w_n/u_n->infinity$. Choose $D_n$ as the least nonnegative power of $lambda$ at least $L/w_n$, for a fixed sufficiently large $L$. Then $sum 2/D_n<1$, $D_n$ is nondecreasing, and $D_(n+1)=o(d_n)$.

Take $N$ large with $5D_(n+1)<d_n$ for $n>=N$. Apply (9) at $T=b_n+5D_N min(n-1,N-1)$. The intervals are disjoint and ordered. The resulting integers $a_n$ meet both error estimates. Their positive phase errors sum to less than one, and any two earlier errors sum to more than the current one. Equality of a subset sum with a later term would force equal phase errors modulo one, an impossibility.

For Theorem A set $d_n=b_n/n$. The gap condition follows from monotonicity of this ratio. Conversely (1) clearly implies the upper bound.

#lean[`pell_box`, `near_target`, `boost`, `precision`, `prescribe`, `track_of_summable`]
#pagebreak()

#hd[11. Counting and iterated logarithms]

For a positive nondecreasing $F$, Cauchy condensation shows that $cal(C)(F)$ is finite exactly when $sum 1/(n F(n))$ converges. Theorem A therefore gives a criterion for $a_n=O(n^2 F(n))$ whenever $F(n)^3=O(n)$. The sufficient direction is unrestricted. In applying it take $b_n=n^2 F(n)$.

#sub[11.1. Passing to the counting function]
Assume $F$ is integer valued and $F(x)^9=O(x)$. We claim that some $A$-sequence satisfies
$ x lt.double (A(x)+1)^2 F(x) quad (x>=1) $
if and only if $cal(C)(F)$ is finite. For sufficiency, take the above construction and put $r=A(x)+1$. When $r<=x$, we have $x<a_r lt.double r^2 F(r)<=r^2 F(x)$. The other case is automatic.

Conversely, substitution at $x=a_n$ gives $a_n lt.double n^2 F(a_n)$. Since $F(x) lt.double x^(1/3)$, we get $a_n<=M n^3$ for an integer $M$. Hence $a_n lt.double n^2 G(n)$ for $G(n)=F(M n^3)$, with $G(n)^3 lt.double n$. This forces $cal(C)(G)<infinity$. If $M<=2^k$, we get convergence of $sum_j 1/F(2^(k+3j))$, hence of $cal(C)(F)$ by monotonicity. The additive one in the counting bound handles the initial segment before $a_1$.

#sub[11.2. The threshold]
Define $(cal(T) F)(n)=ell(n) F(ell(n))$. The identity $ell(2^j)=j+1$ and condensation give
$ cal(C)(cal(T) F) = sum_(n>=1) 1/(n F(n)). $
Thus applying $cal(T)$ preserves convergence and divergence. At depth zero the test for $ceil(ell(n)^p)$ is exactly the $p$-series test for $p>=1$. For $p<=1$ the function is dominated by $ell(n)$. Each critical function $L_(k,1)$ satisfies the ninth-power bound above. For instance, $ell(n)^10 lt.double n$ and the inductive step follows by evaluating the previous ninth-power bound at $ell(n)$.

For $p>1$ the sufficient construction and the counting argument apply without any power condition. For $p<=1$ the critical functions already rule out both bounds. This proves C. The inequality $ell(n^2)<=2ell(n)$, together with $ell(n^2)<=ell(n)^2$, also gives the squaring condition of E by induction for $p>1$.

#lean[`condensation`, `density_criterion`, `iterated_log_threshold`, `iterated_squares`]
#pagebreak()

#hd[12. Making a sequence oscillate]

We prove the optimality assertions of D and E by one construction. In Sections 12–15 stages are indexed by $j>=0$, and the term with index $i>=0$ is $a_(i+1)$. Let $z_j$ be nondecreasing integers with $z_0>=10$ and $z_(j+1)<=2z_j$. Choose integer exponents
$ x_0=z_0, quad x_j<=y_j<=(4x_j)/3, quad x_(j+1)=2y_j+z_j. $
Set $A_j=2^(x_j)$, $N_j=2^(y_j)$ and $H_j=2^(z_j)$. Here $A_j$ is a scale, distinct from the counting function $A(x)$. We have $H_j<=A_j<=N_j$ by induction and $A_(j+1)=N_j^2 H_j$. Assume
$ sum_(j>=0) (16(y_j+1))/H_j <=1/2. $

#sub[12.1. A prescribed grid of rotations]
Choose successive fractions $p_j/q_j$ such that
$ A_j<=q_j<=(5A_j)/4, quad p_(j+1) q_j-p_j q_(j+1)=1. $
Start at $1/A_0$. Coprimality gives an admissible next denominator in every interval of $q_j$ consecutive integers. Since $A_(j+1)>=16 A_j$, the required interval suffices. The fractions increase to a limit $theta$, and
$ 4/5 <= (theta q_j-p_j) A_(j+1) <= 4/3. $ <grid>
Indeed the first increment is $1/(q_j q_(j+1))$ and the rest decrease at least geometrically, since $q_(j+1)>=4q_j$. In particular $0<=(theta q_j-p_j) q_j<=1$.

#sub[12.2. A supply of terms]
Fix a stage and omit subscripts. For a divisor $L$ of $A$, put $D=A/L$. Every interval $[B,B+q)$ with $B$ a nonnegative integer contains at least $D$ distinct integers $u$ satisfying
$ 8 <= (theta u - z)L < 16 quad "for some" z in ZZ. $ <band>
Put $Y=ceil(10D-q theta B)$. For $0<=k<D$ choose $0<=r<q$ with $p r=Y+k+q z$ and take $u=B+r$. Then $q(theta u-z)=q theta B+Y+k+(theta q-p)r$ is between $10D$ and $11D+1$ with the upper endpoint excluded. The bounds on $q$ give (11). Distinct $k$ give distinct residues.

#lean[`ApproxGrid.pairs`, `ApproxGrid.realize`, `lattice_row`, `ordered_run`]
#pagebreak()

#hd[13. Placing the terms]

At index $i$ take the least $j$ with $i<N_j$. Again suppress the stage subscript. Put $t=2^(floor(log_2 i))$ for $i>=1$, and $t=1$ for $i=0$. We first construct a sequence with scale $L_i$ in (11) and then modify part of it.

#tag[Regular part, $t H<A$.] Set $L_i=t H$. This part is empty in stage zero. In later stages $t>=N_(j-1)$, so $t L_i>=A$. Since all are powers of two, $L_i$ divides $A$ and $A$ divides $t L_i$. Use $(t L_i)/A$ adjacent rows of §12.2 starting at $t L_i$. They give $t$ terms, in increasing order, in $[t L_i,3t L_i)$. Each dyadic index block can thus be filled. Its starting value quadruples when $t$ doubles.

#tag[Cluster, $t H>=A$.] Set $L_i=N H$ and $a_(i+1)=(10N+i)q$. By (10) and $A_(j+1)=N^2 H$, these terms satisfy (11). They lie in $[10A N,14A N)$, above the regular terms. All stage values are in $[A_j,A_(j+1))$. The scales $L_i$ are nondecreasing, including at transitions.

#tag[Inserting intermediate terms.] Take positive integers $B_j$ with $sum_j 16/B_j<=1/4$. When an index in the cluster satisfies $(i+1)B_j<A_j$, replace the term by a value in
$ [4(i+1)A, (4(i+1)+2)A) $
with $L_i=A$. This is possible by §12.2 with $D=1$. These intervals are ordered between the regular part and the remaining cluster. The scales still do not decrease, since the replaced indices form an initial segment of the cluster.

Before replacement the total of $16/L_i$ in a stage is at most $(16(y_j+1))/H_j$, by summing the reciprocals of $t$ over dyadic blocks. Replacement adds at most $16/B_j$. The positive errors in (11) therefore sum to at most $3/4$. As in §10 the sequence is sum-free. Writing $n=i+1$, either
$ a_n<=6n^2 H_j quad "or" quad a_n<=14A_j N_j, quad A_j<=n B_j. $ <bounds>
For intermediate terms use $A_j<=t H_j<=n H_j$. At the last position of each stage we always have
$ a_(N_j) <= 14A_j N_j. $ <last>

#lean[`Schedule.place_grid`, `Schedule.padded`, `Schedule.Bounds`]
#pagebreak()

#hd[14. Arbitrarily slow divergence for powers]

There is freedom in selecting the exceptional stages. Given any map $t:NN_0 -> NN_0$, define
$ r_j=min({j} union {k : t(k)=j}), quad e_j=10+floor(r_j/2), quad B_j=2^(e_j). $
Every integer $k$ occurs at most twice as $r_j$, since it can occur only at $k$ or $t(k)$. Thus $sum_j 16/B_j<=1/8$. At the prescribed stage $j=t(k)$ we have
$ B_j <= 2^(10+floor(k/2)). $
No circular choice occurs. We select the map $t$ using a bound depending only on $k$, before constructing the sequence.

#sub[14.1. Proof of Theorem D]
Set $z_j=10+3j$ and take
$ y_j=x_j+max(0,floor((p-2)x_j)-3e_j). $
Since $p<=7/3$, this is a valid schedule. By induction $y_j+1<=14 dot 4^j$, as $z_j<=x_j<=y_j$ and $y_(j+1)<=4y_j$. Thus the sum in §12 is at most $sum_j (1/4)2^(-j)=1/2$.

For large $j$ we have $x_j>=10 dot 2^j$ and $(p-2)x_j>=3z_j$. Consequently
$ x_j+y_j+p e_j<=p x_j, quad A_j N_j B_j^p<=A_j^p. $
For a term governed by the second bound in (12) it follows that $A_j N_j<=n^p$. Otherwise, as $n>N_(j-1)$ and $x_j<=3y_(j-1)$, we have $H_j<=n^(p-2)$ eventually. The finitely many remaining terms affect only the constant in $a_n=O(n^p)$.

On the other hand $y_j>=(p-1)x_j-3e_j-1$, so $x_j+y_j<=q y_j+4e_j$. At $N=N_j$,
$ a_N<=14N^q B_j^4. $
As $N_j>=j+1$ independently of $t$, we may choose $t(k)>k$ so large that for all $n>=t(k)$,
$ g(n)>14(k+1) (2^(10+floor(k/2)))^4. $
The ratio in Theorem D is then below $1/(k+1)$ at $N_(t(k))$. Also $B_j<=H_j lt.double ell(N_j)^3$ for all $j$. Together with (3) this proves every assertion of D.

#lean[`Allowance.sparse`, `exponent_example`, `arbitrary_factor`, `sharp_factor`]
#pagebreak()

#hd[15. The general logarithmic scale]

Assume $F(R_(j+1))<=D F(R_j)$ for a fixed positive integer $D$. Then $F(n)^3=O(n)$. Indeed for $R_j<n<=R_(j+1)$ the left side is at most $D^(3(j+1))F(2)^3$, eventually smaller than $R_j$. Thus Theorems A and B apply. It remains to establish optimality in E when $cal(C)(F)<infinity$.

Write $f_j=F(R_j)$. Condensing again gives $S=sum_j 2^j/f_j<infinity$. Choose an integer $M>=2^20$ with $M>=384S$, $M>=ell(f_0)$ and $2^M>=D$. Put
$ z_j=M+ell(f_j), quad y_j=x_j+min(floor(x_j/3),z_j-2e_j) $
using $e_j$ from §14. The inequalities
$ 2^M f_j <= H_j <= 2^(M+1) f_j, quad j+20<=z_j<=(j+2)M $
follow since $2^j<=S f_j$, $2^M>=M^2$, $z_0<=2M$ and $z_(j+1)<=z_j+M$. In particular $z_j>=2e_j$ and $z_(j+1)<=2z_j$.

#sub[15.1. Controlling all stages]
Induction gives $x_j+3z_j+3M<=12M dot 2^j$. For the step use $x_(j+1)<=2x_j+3z_j$. Thus $y_j+1<=12M dot 2^j$ and the sum in §12 is at most $(192M S)/2^M<=1/2$. The choices imply $N_j B_j^2<=A_j H_j$, with equality eventually because $x_j$ grows at least exponentially. From (12) we always have $a_n<=14 n^2 H_j$. In fact the second alternative gives
$ A_j N_j<= (A_j^2 H_j)/B_j^2 <= n^2 H_j. $
For $j>=1$, $n>N_(j-1)>=R_j$, so $H_j lt.double F(n)$. This proves the global upper bound.

#sub[15.2. The ends of stages]
As $N_j<=R_(j+12M)$, we have $F(N_j)<=D^(12M) f_j<=D^(12M) H_j$. With (13) and eventual equality above this gives
$ a_(N_j) F(N_j) <=14 D^(12M) B_j^2 N_j^2. $
The constant is independent of $t$. Choose $t(k)>k$ as in §14, now requiring $g(n)>14D^(12M) (k+1)(2^(10+floor(k/2)))^2$ for $n>=t(k)$. This proves E.

#lean[`cost_tower`, `Parameters.affordable`, `Parameters.lower_bound`, `slow_example`]
#pagebreak()

#hd[16. How a quartic ceiling evades the test]

We prove F using a change of angle at each stage. We use $i>=0$ for the index of $a_(i+1)$. Put $m_0=1$, $m_(j+1)=2^(32m_j^2)$. At index $i$ choose the least $j$ with $i<m_(j+1)$, and write $m=m_j$, $N=m_(j+1)$. Thus $m<=i+1$. Put $F(i+1)=m^2$. This gives a nondecreasing multiplier at most $(i+1)^2$. For all integers $k$ in $[m^2,2m^2)$ we have $F(2^k)<=m^2$. Such intervals occur arbitrarily late, so $cal(C)(F)$ diverges.

For this stage set $D=2^24 m^3$, $Q=D-sqrt(2)$ and
$ Z_i=max(2,min((2(i+1))/m, (16N)/D)). $
Here $D<=N$, by $m<=2^m$ and $24+3m<=32m^2$. With $alpha$ and $lambda$ as in §10, take $w_i$ to be the least power of $lambda$ at least $Z_i$, so $w_i<=7Z_i$. The Pell calculation with $R=16(i+1)$ gives nonnegative integers $x_i,k_i$ satisfying
$ 16(i+1) w_i<=2alpha x_i<=(16(i+1)+10)w_i, $
$ 1<= e_i w_i<2, quad e_i=alpha x_i-k_i. $
Define
$ a_(i+1)=D x_i-k_i=Q x_i+e_i. $ <reset>

#sub[16.1. Size and order]
Within a stage $w_i$ is nondecreasing, hence $x_i$ is strictly increasing. Since $Q>1$ and $0<e_i<1$, so are the $a_(i+1)$. Also $x_i>=2$, whence $a_(i+1)>=D$. The upper estimate gives
$ a_(i+1)<=182D(i+1)Z_i <= min(364 dot 2^24 (i+1)^2 m^2,2912(i+1)N). $
Here $Z_i<=(2(i+1))/m$ at each index of this stage, and $Z_i<=(16N)/D$. The first bound gives the required ceiling. For an older stage, both its endpoint and the index of any of its terms are at most $m$. Every older term is thus at most $2912m^2<D$. This proves strict increase across stages.

#lean[`Reset.factor_diverges`, `Reset.make_row`, `Reset.value_grows`, `Reset.value_increases`]
#pagebreak()

#hd[17. Preventing a sum across stages]

For a target $a_(i+1)$ of the current stage, express every older-stage term as $Q dot 0$ plus the term itself. Use (14) for terms in the current stage. In this way every available term takes the form $Q c+e$ with $c$ a nonnegative integer and $e$ a positive real number. The older terms have total residual at most $2912m^3<=D/4$.

To bound the residuals from the current stage we may sum over all $0<=l<N$ using the same parameters $m,N,D$ even at indices that belong to earlier stages. Let $t_l=2^(floor(log_2 l))$ for $l>=1$ and $t_0=1$. Then $t_l<=l+1$, so
$ 2/Z_l <= m/t_l+D/(8N). $
The reciprocal sum of $t_l$ over these indices is exactly $32m^2+1$. The current-stage residuals therefore sum to at most
$ m(32m^2+1)+D/8<=D/4. $
In particular the combined residual is less than $Q$.

Suppose a subset of earlier terms sums to $a_(i+1)$. The subset has at least two members by positivity and strict increase. Every member has residual at least $1/w_i$. This follows from monotonicity of $w$ within the current stage, and for older terms from their positive integer values. The residual sum is therefore at least $2/w_i>e_i$. Yet the difference between this residual sum and $e_i$ is an integer multiple of $Q$, strictly between zero and $Q$. This is impossible and completes the proof of F. $square$

#sub[17.1. Scope]
Theorem A treats upper bounds with nondecreasing average slope up to the stated power. Theorem F shows why one cannot drop the growth restriction wholesale. We have not determined an exact upper power at which the series criterion fails. No assertion is made here about a criterion for arbitrary increasing $b_n$, nor about the exact maximum of the reciprocal sum over $A$-sequences.

The examples in Theorem E and Theorem F address different series. In E it is the series of the actual sequence that can diverge. In F even the series tested on the prescribed upper bound diverges.

#lean[`Reset.scale_cost`, `Reset.residual_small`, `Reset.reset_standard`, `Reset.quartic_counterexample`]
#pagebreak()

#hd[18. Verification and references]

The #link(repo)[source repository] includes the single file `Growth.lean`, the pinned toolchain (Lean 4.31.0 and Mathlib v4.31.0), a replay script and the output of 47 dependency checks. The declarations listed at the ends of sections are in namespace `AGrowth` or its subnamespaces. In the source, index $i$ denotes term $i+1$, and real bounds may be stated with an explicit constant and all indices. The proof of `standard_iff` links the definition with finite subsets of earlier indices. OpenAI Codex prepared the manuscript and formalization, using the earlier code in [9]. The manuscript has not been peer reviewed.

#sub[References]
#block[
#set text(size:12.2pt)
#set par(leading:0.74em,spacing:1.12em)
[1] P. Erdős, #link("https://users.renyi.hu/~p_erdos/1962-22.pdf#page=6")[_Számelméleti megjegyzések, III. Néhány additív számelméleti problémáról_], Mat. Lapok *13* (1962), 28–38. See pp. 33–34.

[2] P. Erdős, #link("https://users.renyi.hu/~p_erdos/1977-27.pdf#page=10")[_Problems and results on combinatorial number theory III_], in _Number Theory Day_ (New York, 1976), Lecture Notes in Math. *626*, Springer, 1977, 43–72. See §4, p. 52, problem (I).

[3] T. Łuczak and T. Schoen, #link("https://matwbn.icm.edu.pl/ksiazki/aa/aa95/aa9532.pdf")[_On the maximal density of sum-free sets_], Acta Arith. *95* (2000), 225–229.

[4] T. F. Bloom (ed.), #link("https://www.erdosproblems.com/876")[_Erdős Problems_, no. 876], including the #link("https://www.erdosproblems.com/forum/thread/876")[discussion] with earlier claims on gaps by L. Price and S. Korsky. Consulted 27 December 2026.

[5] S. Korsky, #link("https://hexagonmath.org/2612.00286v1")[_An Integral Criterion for Gaps in Sum-Free Sequences_], Hexagon 2612.00286v1, 22 September 2026.

[6] jackanderson123456, #link("https://github.com/jackanderson123456/jsp000727-lean/tree/6882a9a43d401486dc71001ece7103e2eb73a714")[`jsp000727-lean`], Lean development for the gap problem, revision `6882a9a4` (2026).

[7] A. Henriksson, _Sum-free sequences with prescribed gap bounds and growth_, AI-generated draft, 13 December 2026. Zenodo #link("https://doi.org/10.5281/zenodo.25141882")[10.5281/zenodo.25141882] and #link("https://doi.org/10.5281/zenodo.25141610")[10.5281/zenodo.25141610].

[8] V. Bergelson and D. Simmons, #link("https://people.math.osu.edu/bergelson.1/BS_CompleteSets.pdf")[_New examples of complete sets, with connections to a Diophantine theorem of Furstenberg_], Acta Arith. *177* (2017), 101–131. See Main Theorem 2.1.

[9] W. Blair, #link("https://github.com/williamjblair/lean-proofs/tree/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-254/Research")[`lean-proofs`, `starfleet/erdos-254/Research`], revision `4f915a32` (2026). Adapted portions retain their MIT notice in `Growth.lean`.
]

#v(6pt)
#text(size:9.5pt,fill:ink)[Manuscript distributed under #link("https://creativecommons.org/licenses/by/4.0/")[Creative Commons Attribution 4.0 International].]
