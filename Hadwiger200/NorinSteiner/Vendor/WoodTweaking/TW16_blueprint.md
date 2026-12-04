# Blueprint: Thomas–Wollan Theorem 1.6

Source: R. Thomas, P. Wollan, *An improved linear edge bound for graph linkages*,
Europ. J. Combin. 26 (2005) 309–324, Section 4 (pp. 315–323). Text checked against the
rendered PDF pages: the over-bars $\overline S_i,\overline T_i$ and tildes
$\widetilde S_i,\widetilde T_i$ are lost in the text extraction.

> **Theorem 1.6 (TW).** Let $k\ge 1$ and let $G$ be a graph with minimum degree at least
> $5k$ on at most $10k$ vertices. Then $G$ has a $k$-linked subgraph.

TW's definition of *$k$-linked* includes "$\ge 2k$ vertices". Norin–Steiner's
`Linkedness.KLinked` does **not**: it holds vacuously on fewer than $2k$ vertices. So the Lean
target must ask for $2k\le|T|$ explicitly (§11.1). Every subgraph the proof produces is
induced and has at least $3k$ vertices.

**Black box (TW Theorem 4.1; Egawa et al., Kawarabayashi–Kostochka–Yu).** Let $k\ge 2$ and let $H$ be
a graph on $n\ge 3k$ vertices with minimum degree $\delta$. Suppose that
$2\delta\ge n+2k-3$ if $n\ge 4k$, and $3\delta\ge n+5k-5$ if $n<4k$. Then $H$ is $k$-linked.
Over $\mathbb N$, write these as $n+2k\le 2\delta+3$ and $n+5k\le 3\delta+5$.

Contents
1. Setting, trivial cases, top-level structure
2. Exact definitions
3. Infrastructure lemmas (not numbered in TW)
4. Claims 4.2–4.5 (local structure of a minimal linkage)
5. Flips and relatedness: Claims 4.6–4.9
6. Claim 4.10 and the existence of an optimal linkage
7. Optimality and the $\widetilde S$ side: Claims 4.11, 4.12
8. Treacherous vertices and $\widetilde R$: Claims 4.13–4.20
9. The final count
10. Dependency graph
11. Gaps and corrections to TW
12. Lean formalisation design (definitions that compile, claim interfaces, groups, reuse)

---------------------------------------------------------------------------------------------

## 1. Setting, trivial cases, top-level structure

Throughout, $G$ is a finite simple graph on a vertex set $V$ with $n:=|V|\le 10k$ and
$\deg_G(x)\ge 5k$ for all $x$. We assume $V\neq\emptyset$; this is needed, since the empty graph
satisfies the hypotheses vacuously and has no subgraph on $\ge 2k$ vertices. Then
$n\ge 5k+1$. Notation: $N(x)$ is the open neighbourhood; for $A\subseteq V$,
$\deg_A(x):=|N(x)\cap A|$.

**$k=0$.** $T=\emptyset$ works: there are no pairs to link, so `KLinked _ 0` holds trivially.

**$k=1$.** TW never treat $k=1$ separately, but their proof needs it: Theorem 4.1 requires
$k\ge 2$, and Claims 4.10, 4.12 and 4.20 apply it. The case is trivial. Pick $x\in V$ and let $C$ be
its connected component. Then $x$ and its $\ge 5$ neighbours lie in $C$, so
$|C|\ge 6\ge 2$. Also $G[C]$ is connected (Mathlib: `ConnectedComponent.maximal_connected_induce_supp`
gives `(G.induce C.supp).Connected`). A connected graph is 1-linked: for $s\ne t$, take a
walk, then `Walk.toPath`; a single path has no disjointness obligation. **From here on,
$k\ge 2$.**

**$k\ge2$.** If $G$ is $k$-linked, take $T=V$ (NS: `kLinked_of_iso G.induceUnivIso.symm`); then
$|T|\ge 5k+1\ge 2k$. Otherwise there are distinct $s_1,\dots,s_k,t_1,\dots,t_k$ with no linkage.
Put $X:=\{s_1,\dots,t_k\}$, so $|X|=2k$. The rest of the proof either produces an induced
subgraph $G[T]$ that is $k$-linked with $|T|\ge 3k$, or derives a contradiction.

Top-level flow:
* Claims 4.2–4.9: structure of minimal partial linkages.
* Claim 4.10: either a $k$-linked $G[\widetilde S_i]$ or $G[\widetilde T_i]$ exists, or some
  minimal $L$ has an unresolved $i$ with $\overline S_i(L)\neq\emptyset\neq\overline T_i(L)$.
  In the second case an *optimal* linkage $L_0$ exists.
* Claim 4.12: either $|\widetilde S|\ge 4k$, or $G[\widetilde S]$ is $k$-linked.
* Claims 4.13–4.20 build $\widetilde R\subseteq\widetilde T$ and the treacherous sets
  $Z_1,Z_2,Z_3$. Either $G[\widetilde R]$ is $k$-linked, or a count exceeds $10k$ (§9).

---------------------------------------------------------------------------------------------

## 2. Exact definitions

Fix $G$, $k\ge 2$ and the bad sequence $s_1,\dots,s_k,t_1,\dots,t_k$ as in §1. "Length" of a
path means its number of edges.

**D1 (partial linkage; TW (a)–(c)).** A *partial linkage* is a subgraph $L\subseteq G$ such
that $X\subseteq V(L)$ and every component $P$ of $L$ satisfies:
* (a) $P$ is a path of length at most $5$;
* (b) either $V(P)=\{x\}$ for one $x\in X$, or the ends of $P$ are $s_j$ and $t_j$ for some $j$;
* (c) no internal vertex of $P$ lies in $X$.

The subgraph is not required to be induced; each component *is* a path. Equivalently, and
this is the form used in Lean, $L$ is a family $(p_j)_{j\in[k]}$, where each $p_j$ is either
$\bot$ or a vertex sequence $p_j=(p_j[0],\dots,p_j[\ell_j])$ such that:
* $p_j[0]=s_j$ and $p_j[\ell_j]=t_j$;
* consecutive entries are adjacent in $G$, and entries are pairwise distinct;
* $1\le \ell_j\le 5$, and $p_j[c]\notin X$ for $0<c<\ell_j$;
* the vertex sets of distinct non-$\bot$ $p_j$ are disjoint.

Here $p_j=\bot$ means that $s_j$ and $t_j$ are singleton components. We write:
* $U(L):=\{j:p_j\neq\bot\}$ (the *resolved* indices);
* $\mathrm{comp}(L)=2k-|U(L)|$;
* $V(L)=X\cup\bigcup_{j\in U(L)}V(p_j)$;
* $\mathrm{tot}(L):=\sum_{j\in U(L)}\ell_j$.

The interiors $\mathrm{int}(p_j)=\{p_j[c]:0<c<\ell_j\}$ are pairwise disjoint and disjoint from $X$.

**D2 (blocks).** $B_j(L):=V(p_j)$ if $j\in U(L)$, and $B_j(L):=\{s_j,t_j\}$ otherwise.
The blocks partition $V(L)$, with $|B_j|=\ell_j+1\in[2,6]$ for resolved $j$ and $|B_j|=2$
otherwise. Hence
$$|V(L)|=\sum_j|B_j(L)| = 2k-|U(L)|+\mathrm{tot}(L).$$
For any $A\subseteq V$ we have $|A\cap V(L)|=\sum_j|A\cap B_j(L)|$. TW's quantities fit this
picture: $l_m$ counts blocks of size $m\ge 3$, and $l_2$ counts blocks of size 2 (unresolved
indices, or paths of length 1).

**D3 (unresolved).** An index $i$ is *unresolved* for $L$ if $p_i=\bot$. Every partial
linkage has an unresolved index, since otherwise $(p_j)$ would be a linkage for the bad sequence.

**D4 (minimal; TW (d),(e)).** $L$ is *minimal* if (d) no partial linkage has fewer components
and (e) subject to (d), no partial linkage has fewer vertices. Equivalently, for all $L'$:
$$|U(L')|\le|U(L)|\quad\text{and}\quad |U(L')|=|U(L)|\Rightarrow \mathrm{tot}(L)\le\mathrm{tot}(L').$$
At equal $|U|$, $|V(L)|$ and $\mathrm{tot}(L)$ differ by a constant. This is exactly NS's
`(hmax, hminimal)` criterion in `exists_optimal_short_partial`. TW say "minimal linkage" for
"minimal partial linkage".

**D5.** For $i\in[k]$:
* $S_i(L):=N(s_i)\setminus V(L)$ and $T_i(L):=N(t_i)\setminus V(L)$.
* For $i$ unresolved: $\overline S_i(L):=\{v\in V\setminus V(L): v\in S_i(L)\text{ or }N(v)\cap S_i(L)\ne\emptyset\}$,
  and $\overline T_i(L)$ analogously.

*Side convention (recommended for Lean).* Write $\mathrm{term}(i,\mathtt{true})=s_i$ and
$\mathrm{term}(i,\mathtt{false})=t_i$. For a side $b$, $\mathrm{nbr}(L,i,b)$ and
$\mathrm{cl}(L,i,b)$ are $S_i/\overline S_i$ for $b=\mathtt{true}$ and $T_i/\overline T_i$ for
$b=\mathtt{false}$. Every statement below that mentions $S$ and $T$ holds for both sides. TW's
"by symmetry" and "we may assume $|\overline S_1(L_0)|\le|\overline T_1(L_0)|$" become a choice
of $b$, and no relabelling is needed. In the prose, $\sigma(L):=\mathrm{cl}(L,i,b)$ and
$\tau(L):=\mathrm{cl}(L,i,\lnot b)$.

**D6 (flip).** Let $L$ be minimal, $i$ unresolved, $v\in\overline S_i(L)\cup\overline T_i(L)$
($=V\setminus V(L)$ by Claim 4.4). Let $j\in U(L)$ and $1\le m\le\ell_j-1$ be such that $v$ is
adjacent to $u_1=p_j[m-1]$, $u_2=p_j[m]$ and $u_3=p_j[m+1]$. The *$v$-flip of $L$ with base
$(u_1,u_2,u_3)$* is $L'$ with $p'_j:=p_j[m\mapsto v]$ (replace the entry at position $m$) and
$p'_{j'}=p_{j'}$ for $j'\ne j$. Note that $u_2$ is internal, so $u_2\notin X$, while $u_1,u_3$ may be
terminals. In Lean the flip is a predicate `IsFlip L L' v j m` (§12).

**D7 (proper flip, adjacency).** Let $L'$ be the $v$-flip with base $(u_1,u_2,u_3)$.
* If $v\in\overline S_i(L)$, the flip is *proper* if $u_2$ has a neighbour in $\overline S_i(L)\setminus\{v\}$. Then
  $L,L'$ are *$\overline S_i$-adjacent*.
* If $v\in\overline T_i(L)$, the flip is *proper* if $u_2$ has a neighbour in $\overline T_i(L)\setminus\{v\}$. Then
  $L,L'$ are *$\overline T_i$-adjacent*.

By Claim 4.6(b), a flip on side $b$ is proper iff $u_2$ lands in $\mathrm{cl}(L',i,b)$, the
same side. *$i$-adjacent* means $\overline S_i$- or $\overline T_i$-adjacent. *$i$-related* is the
reflexive–transitive closure (chains $L=L_0,\dots,L_n=L'$ with $n\ge 0$). The relation is
symmetric by Lemma F1 below, so it is an equivalence relation. Adjacency is only defined from a
minimal $L$ with $i$ unresolved, and flips preserve both properties (F0), so every linkage
$i$-related to a minimal $L_0$ with $i$ unresolved is again minimal with $i$ unresolved.

**D8 (tilde sets).** For minimal $L_0$ with $i$ unresolved:
$$\widetilde S_i(L_0):=\bigcup\{\overline S_i(L): L\ i\text{-related to }L_0\},\qquad
\widetilde T_i(L_0):=\bigcup\{\overline T_i(L): L\ i\text{-related to }L_0\}.$$
Since relatedness is an equivalence, $\widetilde S_i(L)=\widetilde S_i(L_0)$ for every $L$ related to $L_0$.

**D9 (optimal; TW (O1)–(O3)).** $L$ is optimal if:
* (O1) $L$ is minimal;
* (O2) $1$ is unresolved;
* (O3) there is no minimal $L'$ with unresolved $i'$ such that
  $0<\min(|\overline S_{i'}(L')|,|\overline T_{i'}(L')|)<\min(|\overline S_1(L)|,|\overline T_1(L)|)$.

**Correction (gap G8).** TW apply "optimal" only to linkages related to the fixed $L_0$, and
they need $0<|\overline S_1(L)|\le|\overline T_1(L)|$ there. We therefore work with the class
$$\mathcal L:=\{L: L\text{ is } i\text{-related to }L_0\},$$
where $(L_0,i,b_0)$ comes from §6.2. For every $L\in\mathcal L$ (Claims 4.5, 4.7):
* $L$ is minimal, $i$ is unresolved, and (O3) holds;
* $|\sigma(L)|=\sigma_0$ and $|\tau(L)|=\tau_0$, where $2k+3\le\sigma_0\le\tau_0$.

Here $\sigma(L)=\mathrm{cl}(L,i,b_0)$ plays TW's $\overline S_1$ and $\tau(L)=\mathrm{cl}(L,i,\lnot b_0)$ plays
$\overline T_1$. Also $\widetilde S:=\widetilde S_i(L_0)$ (side $b_0$) and $\widetilde T:=\widetilde T_i(L_0)$
(side $\lnot b_0$). "Optimal $L$" in Claims 4.11–4.16 means $L\in\mathcal L$.

**D10 (treacherous).** For $L\in\mathcal L$, a vertex $u$ is *$L$-treacherous* if all of the following hold:
* $u=p_j[m]$ for some $j$ and $1\le m\le\ell_j-1$ (so $u$ is internal);
* $N(u)\cap\tau(L)=\{v\}$ for a single vertex $v$;
* $v$ is adjacent to both $p_j[m-1]$ and $p_j[m+1]$.

We say "$u$ is a treacherous neighbour of $v$". By Claim 4.6(b), this holds exactly when the
$v$-flip with base $(p_j[m-1],u,p_j[m+1])$ exists and is not proper (Remark T0).

**D11 (adjacent / related modulo $W$).** Let $L\in\mathcal L$, $W\subseteq\tau(L)$, and let
$L'$ be a proper $v$-flip of $L$ on either side with $v\notin W$. Then $L,L'$ are *adjacent
modulo $W$*. *Related modulo $W$* is the reflexive–transitive closure. "Related" means related
modulo $\emptyset$, i.e. $i$-related.

**D12 (the choices of TW p. 321).** $\theta(L,v)$ denotes the number of $L$-treacherous
neighbours of $v$.
* $(L_1,v_1)$: maximises $\theta(L,v)$ over $L\in\mathcal L$, $v\in\tau(L)$.
* $(L_2,v_2)$: maximises $\theta(L,v)$ over $L$ related to $L_1$ modulo $\{v_1\}$, $v\in\tau(L)\setminus\{v_1\}$.
* $\widetilde R:=\bigcup\{\tau(L)\setminus\{v_1,v_2\}: L\text{ related to }L_2\text{ modulo }\{v_1,v_2\}\}$.
* $v_3$: a vertex of minimum degree in $G[\widetilde R]$.
* $L_3$: related to $L_2$ modulo $\{v_1,v_2\}$, with $v_3\in\tau(L_3)$.
* $\xi_a$ ($a=1,2,3$): the number of $L_a$-treacherous neighbours of $v_a$ not in $\widetilde R$.
* $Z_a$: the set of those neighbours, so $|Z_a|=\xi_a$.

All maxima exist: the value sets are nonempty (§8) and bounded by $n$.

---------------------------------------------------------------------------------------------

## 3. Infrastructure lemmas (not numbered in TW)

Throughout, $L$ ranges over partial linkages.

**A1 (existence of minimal linkages).** The all-$\bot$ family is a partial linkage, so a
minimal $L$ exists. In Lean, use `Nat.findGreatest` on $|U|\le k$, then `Nat.find` on
$\mathrm{tot}$. Finiteness of the type of partial linkages is never needed.

**A2 (unresolved index exists).** If $U(L)=[k]$, then
`Walk.ofSupport (p_j) … |>.copy …` gives `G.Path (P.start j) (P.finish j)`, because `IsPath` is
`support.Nodup` (`Walk.isPath_def`). Disjointness gives an `IndexedLinkage G P`, contradicting
the bad sequence.

**A3 (blocks).** The blocks $B_j(L)$ are pairwise disjoint with union $V(L)$, and
$|B_j|\in[2,6]$. This uses: (c) of D1; a resolved $p_j$ contains $s_j,t_j$ and no other
terminal; disjointness; $s_j\ne t_j$. Corollaries:
* $|A\cap V(L)|=\sum_j|A\cap B_j|$;
* $|V(L)|=2k-|U(L)|+\mathrm{tot}(L)$.

**A4 (replacement).** Let $J\subseteq[k]$ and, for $j\in J$, let $q_j$ be $\bot$ or a sequence
satisfying the per-index conditions of D1. Suppose the $V(q_j)$, for $q_j\ne\bot$, are pairwise disjoint
and disjoint from $V(p_{j'})$ for $j'\notin J$, $p_{j'}\neq\bot$. Then $L[J:=q]$ is a partial
linkage. Its $U$ and $\mathrm{tot}$ are computed index-wise. Uses in the proof:

| use | $J$ | change of $(|U|,\mathrm{tot})$ |
|---|---|---|
| shortcut (4.2a) | $\{j\}$ | $(0,\,-(b-a-2))$ |
| new path for unresolved $i$ (A6) | $\{i\}$ | $(+1,\cdot)$ |
| swap $p_j:=\bot,\ p_i:=q$ (4.3, 4.10) | $\{i,j\}$ | $(0,\ \ell(q)-\ell_j)$ |
| double replacement (4.3, $|B_j|=3$) | $\{i,j\}$ | $(+1,\cdot)$ |
| flip (D6) | $\{j\}$ | $(0,0)$ |

**A5 (minimality bookkeeping).** Let $L$ be minimal.
* (i) If $|U(L')|>|U(L)|$, then False.
* (ii) If $|U(L')|=|U(L)|$ and $\mathrm{tot}(L')<\mathrm{tot}(L)$, then False.
* (iii) If $|U(L')|=|U(L)|$ and $\mathrm{tot}(L')\le\mathrm{tot}(L)$, then $L'$ is minimal and
  $\mathrm{tot}(L')=\mathrm{tot}(L)$. Proof: any $L''$ beating $L'$ beats $L$.

**A6 (no short bypass).** Let $L$ be minimal and $j$ unresolved. There is no walk $W$ from
$s_j$ to $t_j$ of length $\le 5$ with $\mathrm{supp}(W)\subseteq(V\setminus V(L))\cup\{s_j,t_j\}$.

*Proof.* Take $q:=$ the support of `W.toPath`. Then:
* length $\le 5$ (`length_bypass_le_length`);
* support $\subseteq\mathrm{supp}(W)$ (`support_bypass_subset_support`);
* $q$ is nodup, so $s_j,t_j$ occur only at its ends, and its interior lies in $V\setminus V(L)$.

So A4 with $J=\{j\}$ gives $L'$ with $|U(L')|=|U(L)|+1$, contradicting A5(i). $\square$

Special cases, used repeatedly. For $j$ unresolved and $L$ minimal:
* (A6.1) $s_j\not\sim t_j$;
* (A6.2) $S_j(L)\cap T_j(L)=\emptyset$;
* (A6.3) every $v\in V\setminus V(L)$ is adjacent to at most one of $s_j,t_j$, so $|N(v)\cap B_j|\le 1$.

**A7 (access walks).** If $x\in\mathrm{cl}(L,i,b)$, there is a walk from $\mathrm{term}(i,b)$ to $x$
of length $\le 2$ whose support lies in $\{\mathrm{term}(i,b)\}\cup(V\setminus V(L))$. Its middle
vertex, if any, lies in $\mathrm{nbr}(L,i,b)$. (Either $x\in\mathrm{nbr}$: walk of length 1; or
$x\sim y\in\mathrm{nbr}$: length 2.)

**F0 (flip basics).** Let $L'$ be the $v$-flip of minimal $L$ with $i$ unresolved, base
$(u_1,u_2,u_3)$ at $(j,m)$. Then:
* $L'$ is a partial linkage, with $U(L')=U(L)$, $\mathrm{tot}(L')=\mathrm{tot}(L)$ and
  $V(L')=(V(L)\setminus\{u_2\})\cup\{v\}$;
* $L'$ is minimal (A5(iii)) and $i$ is unresolved for $L'$ (note $i\neq j$);
* $u_2\in V\setminus V(L')$, and $u_2$ is adjacent to $u_1,v,u_3$, which sit at positions
  $m-1,m,m+1$ of $p'_j$; so the $u_2$-flip of $L'$ with base $(u_1,v,u_3)$ exists and equals $L$
  (`List.set_set`, `List.set_getElem_self`).

**F-comm (two flips commute; list level).** Suppose `IsFlip L L₁ v₁ j₁ m₁` and
`IsFlip L₁ L₂ v₂ j₂ m₂`, where:
* $v_1\notin\{p^{L_1}_{j_2}[m_2-1],p^{L_1}_{j_2}[m_2],p^{L_1}_{j_2}[m_2+1]\}$;
* $v_2\neq p^{L}_{j_1}[m_1]$.

Then:
* if $j_1=j_2$, then $|m_1-m_2|\ge 2$;
* `IsFlip L L₁' v₂ j₂ m₂` and `IsFlip L₁' L₂ v₁ j₁ m₁` for the evident $L_1'$
  (`List.set_comm`, `Function.update_comm`).

*Proof.* The base of the second flip avoids position $(j_1,m_1)$, so it consists of the same
vertices in $L$. And $v_2\notin V(L)$, because $V(L_1)=V(L)-p_{j_1}[m_1]+v_1$ and $v_2\ne p_{j_1}[m_1]$.
Similarly the base of the first flip is untouched by setting position $(j_2,m_2)$, and
$v_1\notin V(L_1')$ since $v_1\ne v_2$ (because $v_1\in V(L_1)\not\ni v_2$). $\square$

**R0 (reordering, abstract).** Let $A,B$ be relations with $A;B\subseteq B;A$, i.e.
$x\,A\,y\,B\,z\Rightarrow\exists w,\ x\,B\,w\,A\,z$. Then $(A\cup B)^*\subseteq B^*;A^*$.

*Proof.* Three inductions:
* (i) $A;B^*\subseteq B^*;A$, by induction on the $B^*$ chain from the left.
* (ii) $A^*;B^*\subseteq B^*;A^*$, by induction on $A^*$ from the head, using (i).
* (iii) $(A\cup B)^*\subseteq B^*;A^*$, by induction on the tail. Write $x\,(B^*;A^*)\,y$ and
  consider the last step $y\to z$. If it is an $A$-step, append it. If it is a $B$-step, apply
  (ii) to $A^*;B$. $\square$

(Lean: `Relation.ReflTransGen`, with `head_induction_on` / `ReflTransGen.rec`.)

---------------------------------------------------------------------------------------------

## 4. Claims 4.2–4.5

In 4.2–4.5, $L$ is minimal and $i$ is unresolved (when $i$ appears).

### Claim 4.2
**Statement.** Let $P=p_j$ be a resolved path of $L$ and $v\in V\setminus V(L)$.
* (a) If $v\sim p_j[a]$ and $v\sim p_j[b]$ with $a<b$, then $b-a\le 2$.
* (b) $|N(v)\cap V(P)|\le 3$. If equality holds, then $N(v)\cap V(P)=\{p_j[c-1],p_j[c],p_j[c+1]\}$
  for some $1\le c\le\ell_j-1$, so a $v$-flip with this base exists.
* (c) For unresolved $j$: $|N(v)\cap B_j|\le 1$ (A6.3).
* (d) $|N(v)\cap V(L)|\le 3k-2$.

**Proof.**
* (a) Suppose $b-a\ge 3$. Let $q:=(p_j[0..a],v,p_j[b..\ell_j])$. This is a path sequence:
  * consecutive pairs are adjacent, including $p_j[a]\sim v\sim p_j[b]$;
  * it is nodup, since $v\notin V(L)$;
  * its ends are unchanged, and the new interior vertex $v\notin X$;
  * its length is $\ell_j-(b-a-2)<\ell_j\le 5$, and it is disjoint from the other paths.

  So A4 ($J=\{j\}$) gives $L'$ with equal $|U|$ and $\mathrm{tot}(L')<\mathrm{tot}(L)$,
  contradicting A5(ii).
* (b) The set $C$ of neighbour positions satisfies $\max C-\min C\le 2$ by (a), so $|C|\le 3$.
  If $|C|=3$, then $C=\{c-1,c,c+1\}$ with $c-1\ge 0$ and $c+1\le\ell_j$. (NS's private
  `four_indices_have_gap` is this pigeonhole; re-prove it.)
* (d) Sum over blocks (A3). Resolved blocks give $\le 3$ by (b); unresolved blocks give $\le 1$ by (c).
  With $r=|U(L)|\le k-1$: total $\le 3r+(k-r)=k+2r\le 3k-2$. $\square$

TW's text proves (a) and (c) and states (b), (d); it is complete.

### Claim 4.3 (with the corrected count)
**Statement.** Let $i$ be unresolved and $v\in V\setminus V(L)$. Then
$|N(v)\cap(S_i(L)\cup T_i(L))|\ge 5$. In fact $\ge 6$.

**Per-block lemma 4.3.0.** Put $f_j:=|N(s_i)\cap B_j|+|N(t_i)\cap B_j|$ and $g_j:=|N(v)\cap B_j|$. Then:
* (α) $f_i=0$ and $g_i\le1$;
* (β) for $j\ne i$: $f_j+g_j\le|B_j|+5$;
* (γ) for $j\ne i$: $f_j\le 8$.

*Proof of 4.3.0.*

(α) $B_i=\{s_i,t_i\}$. We have $s_i\not\sim s_i$ and $s_i\not\sim t_i$ (A6.1), so $f_i=0$. And
$g_i\le1$ by A6.3.

(β, γ), by cases on $B_j$:
* *$j$ unresolved:* $f_j\le 4$ and $g_j\le 1$ (A6.3), so $f_j+g_j\le 5\le 7$.
* *$j$ resolved, $|B_j|=2$:* $f_j\le4$ and $g_j\le 2$, so $f_j+g_j\le 6\le 7$.
* *$|B_j|=3$, $p_j=(s_j,u,t_j)$:* $f_j\le 6$ and $g_j\le 3$. If $f_j+g_j\ge 9$, then all of
  $s_j,u,t_j$ are adjacent to $s_i$, to $t_i$ and to $v$. Apply A4 with $J=\{i,j\}$,
  $q_j:=(s_j,v,t_j)$, $q_i:=(s_i,u,t_i)$. Both are paths of length 2, with interiors
  $v\notin V(L)$ and $u\in\mathrm{int}(p_j)$ (so $u\notin X$), and they are disjoint from each
  other and from the other paths. Then $|U|$ increases by 1, contradicting A5(i). So
  $f_j+g_j\le 8=|B_j|+5$, and $f_j\le 6\le 8$.
* *$|B_j|=m\in\{4,5,6\}$:* $g_j\le 3$ by 4.2(b). For $f_j$: the two ends contribute $\le4$. If
  some interior $u$ is adjacent to both $s_i$ and $t_i$, apply A4 with $J=\{i,j\}$,
  $q_j:=\bot$, $q_i:=(s_i,u,t_i)$. Then $|U|$ is unchanged and $\mathrm{tot}$ changes by
  $2-(m-1)=3-m<0$, contradicting A5(ii). Hence each of the $m-2$ interior vertices contributes
  $\le1$, and $f_j\le 4+(m-2)=m+2\le 8$. So $f_j+g_j\le m+5$. $\square$

*Proof of 4.3.* $S_i\cap T_i=\emptyset$ by A6.2. Put $t:=|N(v)\cap(S_i\cup T_i)|$. The sets
$V(L)$, $S_i\cup T_i$ and $N(v)\setminus V(L)\setminus(S_i\cup T_i)$ are pairwise disjoint subsets of $V$. Hence
$$10k\ge n\ge |V(L)|+|S_i|+|T_i|+|N(v)\setminus V(L)|-t.$$
Since $\deg\ge5k$:
* $|S_i|=\deg(s_i)-\sum_j|N(s_i)\cap B_j|\ge 5k-\sum_j|N(s_i)\cap B_j|$, and likewise for $T_i$;
* $|N(v)\setminus V(L)|\ge 5k-\sum_jg_j$.

By 4.3.0 and A3,
$$\sum_j(f_j+g_j)\le 1+\sum_{j\ne i}(|B_j|+5)=1+(|V(L)|-2)+5(k-1)=|V(L)|+5k-6.$$
Therefore $10k\ge |V(L)|+15k-(|V(L)|+5k-6)-t=10k+6-t$, so $t\ge 6$. $\square$

*Relation to TW.* TW bound $\sum f\le|V(L)|+2k+l_3'-4$ and $|N(v)\setminus V(L)|\ge 2k+l_3'$,
then count $|\{v\}|$ as a separate disjoint term. That is wrong when $v\in S_i\cup T_i$, a case
used later (4.6, 4.9). With TW's bounds and no $\{v\}$ term one only gets $t\ge 4$. **Gap G1.**
The fix is the extra slack $g_i\le1$ (instead of 3) at the unresolved index $i$. The per-block
inequality (β) packages TW's $l_2,\dots,l_6,l_3'$ bookkeeping into one inequality per block.
TW's two inequalities are exactly the sums of (β)'s two components.

### Claim 4.3a (not in TW; gap G2)
**Statement.** For $i$ unresolved, $|S_i(L)|+|T_i(L)|\ge 2k+8$. In particular
$V\setminus V(L)\ne\emptyset$, and for every side $b$, $\mathrm{cl}(L,i,b)\cup\mathrm{cl}(L,i,\lnot b)\ne\emptyset$.

**Proof.** $|S_i|+|T_i|\ge 10k-\sum_jf_j\ge 10k-8(k-1)$ by 4.3.0(α, γ). $\square$
(This is needed in 4.10, where TW pick "a vertex of minimum degree in $G[\widetilde T_i(L_0)]$"
without showing $\widetilde T_i(L_0)\neq\emptyset$.)

### Claim 4.4
**Statement.** Let $i$ be unresolved. Then:
* (a) $\overline S_i(L)\cap\overline T_i(L)=\emptyset$;
* (b) no edge joins $\overline S_i(L)$ and $\overline T_i(L)$;
* (c) $\overline S_i(L)\cup\overline T_i(L)=V\setminus V(L)$.

Corollary (d): if $x\in\overline S_i(L)$, then $N(x)\setminus V(L)\subseteq\overline S_i(L)$, and
all $\ge 5$ neighbours of $x$ in $S_i\cup T_i$ lie in $S_i(L)$. In particular $x$ has $\ge5$
neighbours in $S_i(L)\subseteq\overline S_i(L)$. Symmetrically for $\overline T_i$.

**Proof.**
* (a), (b): Let $a\in\overline S_i$ and $c\in\overline T_i$ with $a=c$ or $a\sim c$. By A7 there are walks
  $s_i\leadsto a$ and $c\leadsto t_i$, each of length $\le 2$ with interior outside $V(L)$.
  Concatenating (adding the edge $ac$ if $a\ne c$) gives a walk of length $\le 5$ from $s_i$ to
  $t_i$ with support in $(V\setminus V(L))\cup\{s_i,t_i\}$, contradicting A6.
* (c): By 4.3, each $v\in V\setminus V(L)$ has a neighbour in $S_i\cup T_i$.
* (d): A neighbour $y\notin V(L)$ of $x$ lies in $\overline S_i\cup\overline T_i$ by (c), and not in $\overline T_i$ by
  (b). A neighbour of $x$ in $T_i\subseteq\overline T_i$ would contradict (b). Now apply 4.3. $\square$

(TW's proof is this, with "path" meaning the walk shortened by bypassing.)

### Claim 4.5
**Statement.** Let $i$ be unresolved. If $\overline S_i(L)\ne\emptyset$, then $|\overline S_i(L)|\ge 2k+3$.
Symmetrically for $\overline T_i$.

**Proof.** Take $x\in\overline S_i$. By 4.2(d), $|N(x)\setminus V(L)|\ge5k-(3k-2)=2k+2$. By 4.4(d),
$N(x)\setminus V(L)\subseteq\overline S_i\setminus\{x\}$. $\square$

---------------------------------------------------------------------------------------------

## 5. Flips and relatedness: Claims 4.6–4.9

Fix minimal $L$, unresolved $i$, a side $b$; $\sigma=\mathrm{cl}(\cdot,i,b)$ and $\tau=\mathrm{cl}(\cdot,i,\lnot b)$.

### Claim 4.6
**Statement.** Let $L'$ be the $v$-flip of $L$ with base $(u_1,u_2,u_3)$, where $v\in V\setminus V(L)$
is on either side. Put $W:=V\setminus V(L)\setminus\{v\}=V\setminus V(L')\setminus\{u_2\}$. Then:
* (a) $\sigma(L')\setminus\{u_2\}=\sigma(L)\setminus\{v\}$ and $\tau(L')\setminus\{u_2\}=\tau(L)\setminus\{v\}$;
* (b) $u_2\in\sigma(L')$ iff $N(u_2)\cap(\sigma(L)\setminus\{v\})\ne\emptyset$, and likewise for $\tau$.

**Proof.**
(a) First, $\sigma(L)\cap W\subseteq\sigma(L')$. Let $x\in\sigma(L)$ with $x\ne v$. Then
$x\notin V(L')$. By 4.4(d), $x$ has $\ge5$ neighbours in $S_i(L)$. Also
$S_i(L)\setminus\{v\}\subseteq S_i(L')$, since a vertex outside $V(L)$ other than $v$ stays outside
$V(L')$. So $x$ has $\ge 4\ge1$ neighbours in $\mathrm{nbr}(L',i,b)$, hence $x\in\sigma(L')$.
Likewise $\tau(L)\cap W\subseteq\tau(L')$. Now $\{\sigma(L)\cap W,\tau(L)\cap W\}$ and
$\{\sigma(L')\cap W,\tau(L')\cap W\}$ are both partitions of $W$ (4.4(a), (c) for $L$ and for
$L'$, which is minimal with $i$ unresolved by F0). So the inclusions are equalities. (TW argue
the reverse inclusion "by symmetry", via F0: $L$ is the $u_2$-flip of $L'$. Either way works.)

(b) $u_2\in V\setminus V(L')$, so by 4.3 and 4.4(d) for $L'$, $u_2$ has $\ge 5$ neighbours in
$\mathrm{nbr}(L',i,b)$ if $u_2\in\sigma(L')$, and $\ge5$ in $\mathrm{nbr}(L',i,\lnot b)$ otherwise.
Also $\mathrm{nbr}(L',i,b)\subseteq(\mathrm{nbr}(L,i,b)\setminus\{v\})\cup\{u_2\}$, and
$u_2\not\sim u_2$. So in the first case $u_2$ has a neighbour in $\sigma(L)\setminus\{v\}$. In the
second case $u_2\in\tau(L')$, and it has no neighbour in
$\sigma(L')\setminus\{u_2\}=\sigma(L)\setminus\{v\}$ by 4.4(b) for $L'$. $\square$

**Corollary 4.6c (exact update).** Let $v\in\sigma(L)$.
* If the flip is proper: $\sigma(L')=(\sigma(L)\setminus\{v\})\cup\{u_2\}$ and $\tau(L')=\tau(L)$.
* If it is not proper: $\sigma(L')=\sigma(L)\setminus\{v\}$ and $\tau(L')=\tau(L)\cup\{u_2\}$.

(Use (a), (b), $v\notin\tau(L)$, $u_2\notin\sigma(L)\cup\tau(L)$ (as $u_2\in V(L)$), and
$u_2\in\sigma(L')\cup\tau(L')$.)

**Lemma F1 (properness is symmetric; TW p. 318).** If $L'$ is a proper $v$-flip of $L$ on side
$b$ at $(j,m)$, then $L$ is a proper $u_2$-flip of $L'$ on side $b$ at $(j,m)$.

*Proof.* By F0, $L$ is the $u_2$-flip of $L'$ with base $(u_1,v,u_3)$. By 4.6c,
$u_2\in\sigma(L')$. The middle vertex $v$ has a neighbour in
$\sigma(L')\setminus\{u_2\}=\sigma(L)\setminus\{v\}$: it has $\ge5$ neighbours in $S_i(L)$ by 4.4(d),
none equal to $v$. $\square$

Hence the one-step relation is symmetric, and $i$-relatedness is an equivalence relation. In
Lean, instantiate `Std.Symm` and use `Relation.ReflTransGen.stdSymm` (the former
`ReflTransGen.symmetric`, deprecated 2026-06-10).

### Claim 4.7
**Statement.** If $L'$ is $i$-related to $L$, then $|\overline S_i(L')|=|\overline S_i(L)|$ and
$|\overline T_i(L')|=|\overline T_i(L)|$. More precisely, a $\sigma$-step preserves $\tau$ exactly and swaps
$v\in\sigma$ for $u_2\notin\sigma$. **Proof.** Induction on the chain, using 4.6c. $\square$

### Claim 4.8 (corrected proof)
**Statement (Gen(b), for each side $b$).** Suppose $L\to L_1$ is a proper $\sigma$-step
(flip vertex $v_1\in\sigma(L)$, position $(j_1,m_1)$, removed vertex $u:=p_{j_1}[m_1]$), and
$L_1\to L_2$ is a proper $\tau$-step (flip vertex $v_2\in\tau(L_1)$, position $(j_2,m_2)$, middle
$w$). Then there is $L_1'$ such that $L\to L_1'$ is a proper $\tau$-step with flip vertex $v_2$, and
$L_1'\to L_2$ is a proper $\sigma$-step with flip vertex $v_1$. TW state Gen for
$\sigma=\overline T_i$ only; **both** Gen(true) and Gen(false) are used (4.9 and 4.17).

**Proof.**
1. By 4.6c: $\sigma(L_1)=\sigma(L)-v_1+u$ and $\tau(L_1)=\tau(L)$. Hence $v_2\in\tau(L)$, so
   $v_2\notin V(L)$. Also $v_2\ne u$ ($u\in\sigma(L_1)$, $v_2\in\tau(L_1)$) and $v_2\ne v_1$.
2. $v_1\in\sigma(L)$ and $v_2\in\tau(L)$, so $v_1\not\sim v_2$ (4.4(b) for $L$). The base of
   step 2 consists of neighbours of $v_2$, so it does not contain $v_1$.
3. F-comm applies (its hypotheses are 1 and 2). Let $L_1'$ be the $v_2$-flip of $L$ at
   $(j_2,m_2)$. It is proper: its middle is the same vertex $w$, which has a neighbour in
   $\tau(L_1)\setminus\{v_2\}=\tau(L)\setminus\{v_2\}$.
4. By 4.6c for this $\tau$-step, $\sigma(L_1')=\sigma(L)\ni v_1$. The $v_1$-flip of $L_1'$ at
   $(j_1,m_1)$ equals $L_2$ (F-comm). It is proper, because its middle is $u$, which has a
   neighbour in $\sigma(L)\setminus\{v_1\}=\sigma(L_1')\setminus\{v_1\}$ (properness of step 1). $\square$

*TW's text* names the first flip vertex $v_1\in\overline S_i(L)$ although $L_1$ is
$\overline T_i$-adjacent, and asserts "$u_2\notin\{w_1,w_2,w_3\}$". That assertion is trivial,
since $u_2\notin V(L_1)$. The needed facts are $v_1\notin\{w_1,w_2,w_3\}$ and the position
separation $|m_1-m_2|\ge2$ on a common path. **Gap G3** (notational slip plus a missing
detail; the idea is right).

### Lemma 4.8R (reordering)
For every side $b$: if $L'$ is $i$-related to $L$, then there is $M$ such that
$L\ (\tau\text{-steps})^*\ M\ (\sigma\text{-steps})^*\ L'$. Consequently $\sigma(M)=\sigma(L)$
and $\tau(M)=\tau(L')$ (4.7, precise form). Proof: R0 with $A=\sigma$-steps,
$B=\tau$-steps; the hypothesis $A;B\subseteq B;A$ is Gen(b).

### Claim 4.9
**Statement.** $\widetilde S_i(L_0)\cap\widetilde T_i(L_0)=\emptyset$, and no edge joins them.

**Proof.** Let $x\in\widetilde S_i(L_0)$ via $L_x$ (so $x\in\sigma(L_x)$), and
$y\in\widetilde T_i(L_0)$ via $L_y$. Then $L_x$ is related to $L_y$ (equivalence). By 4.8R
there is $M$, related to $L_0$, with $\sigma(M)=\sigma(L_x)\ni x$ and $\tau(M)=\tau(L_y)\ni y$.
By 4.4(a), (b) for $M$: $x\ne y$ and $x\not\sim y$. $\square$
(TW's two-step proof — first edges, then disjointness via 4.4(d) — also works. The single $M$
gives both at once.)

---------------------------------------------------------------------------------------------

## 6. Claim 4.10 and the existence of an optimal linkage

### Claim 4.10
**Statement.** Assume $k\ge2$ and Theorem 4.1. Let $L_0$ be minimal with $i$ unresolved. Then either:
* (I) there are a minimal $L^\ast$ and an unresolved $j$ with $\overline S_j(L^\ast)\ne\emptyset\ne\overline T_j(L^\ast)$; or
* (II) for some side $c$, the set $T^\ast:=\mathrm{tl}(L_0,i,c)$ satisfies $|T^\ast|\ge 2k$
  and $G[T^\ast]$ is $k$-linked.

**Proof.**

*Step 0.* If $\widetilde S_i(L_0)\ne\emptyset\ne\widetilde T_i(L_0)$, then some related $L$ has
$\overline S_i(L)\ne\emptyset$, so $|\overline S_i(L_0)|=|\overline S_i(L)|>0$ by 4.7; same for $T$.
So (I) holds with $(L_0,i)$. Otherwise choose a side $b$ with $\mathrm{tl}(L_0,i,b)=\emptyset$.
In TW's naming, $\widetilde S_i(L_0)=\emptyset$. Write $s:=\mathrm{term}(i,b)$, $t:=\mathrm{term}(i,\lnot b)$,
$\overline S=\sigma$, $\overline T=\tau$. Then for every $L$ related to $L_0$:
* $\overline S(L)=\emptyset$, so $S(L)=\emptyset$ (as $S\subseteq\overline S$), so $N(s)\subseteq V(L)$;
* $\overline T(L)=V\setminus V(L)$ by 4.4(c).

$\widetilde T:=\mathrm{tl}(L_0,i,\lnot b)\supseteq V\setminus V(L_0)\neq\emptyset$ by 4.3a. Let
$v\in\widetilde T$ have minimum degree in $G[\widetilde T]$, and fix $L\sim L_0$ with
$v\in\overline T(L)$. Then $\widetilde T_i(L)=\widetilde T$.

*Case A: some resolved $P=p_j$ of $L$ has $\deg_{V(P)}(s)\ge5$ and $\deg_{V(P)}(v)\ge 2$.*
Write $P=(p_0=s_j,p_1,\dots,p_\ell=t_j)$. Since $|V(P)|\ge 5$, $\ell\in\{4,5\}$.
* A1. By 4.2(a), the two neighbours of $v$ lie within distance 2. The ends are at distance
  $\ell\ge4$, so some neighbour $u=p_a$ of $v$ is internal: $1\le a\le\ell-1$. (TW choose $u$ "not
  adjacent to $s_j$ or $t_j$, if possible", meaning *along $P$*. The choice is irrelevant to
  the argument, as A5 shows.)
* A2. Since $v\in\overline T(L)$, A7 gives a path $Q$ from $v$ to $t$ of length $|Q|\in\{1,2\}$,
  with middle vertex $q\in T(L)$ if $|Q|=2$.
* A3. Case 1: $s\sim u$. Put $P':=(s,u,v,Q,t)$, of length $2+|Q|\le4$.
  Case 2: $s\not\sim u$. Since $\deg_{V(P)}(s)\ge5$ and $|V(P)|\le6$, we get $\ell=5$ and
  $s\sim p_c$ for all $c\ne a$. Put $a':=a+1$ if $a\in\{1,2\}$ and $a':=a-1$ if $a\in\{3,4\}$. So
  $a'\in\{2,3\}$, $u':=p_{a'}$ is $P$-adjacent to $u$, and $s\sim u'$. Put $P':=(s,u',u,v,Q,t)$,
  of length $3+|Q|\le 5$. All entries are distinct: $u,u'\in\mathrm{int}(P)$, and $v,q\notin V(L)$.
* A4. Let $L'$ be $L$ with $p_j:=\bot$, $p_i:=P'$ (A4). Then $|U|$ is unchanged and
  $\mathrm{tot}(L')-\mathrm{tot}(L)=|P'|-\ell\le 0$ (Case 1: $\le 4-4$; Case 2: $\le 5-5$).
  By A5(iii), $L'$ is minimal and $|P'|=\ell$. Hence Case 1 forces $\ell=4$ and $|Q|=2$, and
  Case 2 forces $\ell=5$ and $|Q|=2$. Also $j$ is unresolved for $L'$, and
  $V(L')=(V(L)\setminus\mathrm{int}(P))\cup V(P')$.
* A5. If $S_j(L')\ne\emptyset\ne T_j(L')$, then (I) holds with $(L',j)$, since
  $S_j\subseteq\overline S_j$. Otherwise, by symmetry (in Lean: two concrete subcases), say
  $S_j(L')=\emptyset$, i.e. $N(s_j)\subseteq V(L')$. Since $p_1\sim s_j$ we get $p_1\in V(L')$,
  hence $p_1\in V(P')\cap\mathrm{int}(P)$, which is $\{u\}$ or $\{u,u'\}$. As $a'\in\{2,3\}$, $p_1=u$, i.e. $a=1$.
  (In the subcase $T_j(L')=\emptyset$ one gets $a=\ell-1$ and mirrors everything.)
* A6. Put $u'':=p_2$ in Case 1 ($\ell=4$; $p_2$ is not $P$-adjacent to an end). Put $u'':=p_3$ in Case 2
  ($\ell=5$, $u=p_1$, $u'=p_2$). In both cases $u''\notin V(P')$, $u''\notin\{p_1,p_{\ell-1}\}$, and
  $s\sim u''$: in Case 1, $s$ is adjacent to all 5 vertices of $P$; in Case 2, to all but $p_1$.
  (TW instead argue "otherwise $P$ has length five and $u\sim s_i$, so $P'$ has length
  $\le 4$, contrary to minimality". This is the same fact, already extracted in A4.)
* A7. $u''\in V\setminus V(L')$, $L'$ is minimal and $j$ is unresolved, so 4.3 gives
  $\deg_{S_j(L')\cup T_j(L')}(u'')\ge5$, i.e. $\deg_{T_j(L')}(u'')\ge 5$. Now
  $(V\setminus V(L'))\cap V(P)\setminus\{u''\}\subseteq\{p_3\}$ (Case 1) or $\{p_4\}$ (Case 2), so
  $u''$ has $\ge4$ neighbours in $T_j(L')\setminus V(P)\subseteq V\setminus V(L)=\overline T(L)$. Pick one, $v''$.
* A8. A7 gives a path $Q''$ from $v''$ to $t$ of length $\le2$, interior in $T(L)$. Put
  $P'':=(s,u'',v'',Q'',t)$, of length $\le 4\le\ell$. Its entries are distinct, since $u''\in
  V(L)$ and $v'',q''\notin V(L)$. Let $L''$ be $L$ with $p_j:=\bot$, $p_i:=P''$; $v,q$ are not
  used. By A5(iii), $L''$ is minimal, and $j$ is unresolved. Moreover
  $V(L'')=(V(L)\setminus\mathrm{int}(P))\cup\{u'',v'',q''\}$ does not contain $p_1$ or $p_{\ell-1}$.
  So $p_1\in S_j(L'')$ and $p_{\ell-1}\in T_j(L'')$, and (I) holds with $(L'',j)$.

*Case B: every resolved $P$ with $\deg_{V(P)}(s)\ge5$ has $\deg_{V(P)}(v)\le1$.* Call such
blocks *heavy*; let $h$ be their number.
* B1. $N(s)\subseteq V(L)$, so $5k\le\deg_{V(L)}(s)=\sum_j|N(s)\cap B_j|$. Block $i$
  contributes 0 (A6.1). A heavy block contributes $\le6$; any other $j\ne i$ contributes $\le4$
  (an unresolved block has 2 vertices). So $5k\le 6h+4(k-1-h)$, i.e. $h\ge (k+4)/2$. (TW: "at least $k/2$"; typo $s_1$ for $s_i$.)
* B2. For non-heavy resolved $P$: $v$ has at most 2 neighbours in $V(P)\setminus\widetilde T$.
  If $v$ has 3 neighbours on $P$, they are $p_{c-1},p_c,p_{c+1}$ (4.2(b)); let $L'$ be the
  $v$-flip (a flip on the $\overline T$ side, since $v\in\overline T(L)$). **Missing detail (gap G5):**
  this flip is proper. If it is not, 4.6c (applied with the roles of the sides swapped) gives
  $\overline T(L')=\overline T(L)\setminus\{v\}$ and $\overline S(L')=\overline S(L)\cup\{p_c\}=\{p_c\}$.
  Then $|\overline S(L')|=1<2k+3$, contradicting 4.5 for the minimal $L'$ (F0). Directly: $p_c$
  would need $\ge5$ neighbours in $S(L')\subseteq(S(L)\setminus\{v\})\cup\{p_c\}=\{p_c\}$.
  So the flip is proper, $L'$ is related to $L$, and $p_c\in\overline T(L')\subseteq\widetilde T$
  (4.6c).
* B3. Counting by blocks:
  * heavy blocks: $\le1$ each;
  * other resolved blocks: $\le2$ outside $\widetilde T$ (B2);
  * unresolved blocks, including $i$: $\le1$ (A6.3);
  * neighbours outside $V(L)$: they lie in $\overline T(L)\subseteq\widetilde T$.

  So $|N(v)\setminus\widetilde T|\le h+2(k-h)=2k-h\le(3k-4)/2$, and
  $\delta(G[\widetilde T])=\deg_{\widetilde T}(v)\ge5k-(3k-4)/2=(7k+4)/2$.
* B4. $\widetilde T\cap(N(s)\cup\{s\})=\emptyset$: $s\in X\subseteq V(L)$ for all $L$, and if
  $x\in\overline T(L')$ with $x\sim s$, then $x\in S(L')\subseteq\overline S(L')=\emptyset$.
  Hence $|\widetilde T|\le 10k-5k-1=5k-1$.
* B5. Theorem 4.1 with $n=|\widetilde T|$ and $\delta\ge\lceil(7k+4)/2\rceil$:
  * $n\ge\delta+1\ge 3k$, so also $n\ge 2k$;
  * if $n\ge4k$: $2\delta\ge 7k+4> 7k-3\ge n+2k-3$;
  * if $n<4k$: $3\delta\ge (21k+12)/2> 9k-6\ge n+5k-5$.

  So $G[\widetilde T]$ is $k$-linked: (II) with $c=\lnot b$. $\square$

### 6.2 Existence of an optimal linkage (TW p. 320, "By Claim 4.10 we may assume …")
**Lemma O0.** Assume $k\ge 2$ and Theorem 4.1. Either there is $T$ with $|T|\ge2k$ and $G[T]$
$k$-linked (done), or there are $L_0$, $i$, $b_0$ such that:
* $L_0$ is minimal and $i$ is unresolved;
* $0<\sigma_0:=|\mathrm{cl}(L_0,i,b_0)|\le\tau_0:=|\mathrm{cl}(L_0,i,\lnot b_0)|$;
* (O3) for all minimal $L'$ and unresolved $i'$:
  $\mu(L',i'):=\min(|\overline S_{i'}(L')|,|\overline T_{i'}(L')|)$ is either $0$ or $\ge\mu(L_0,i)=\sigma_0$.

*Proof.* By A1 and A2 there is a minimal $L$ with an unresolved index; apply 4.10. In case (II)
we are done. In case (I), the set of pairs $(L,i)$ with $\mu(L,i)>0$ is nonempty. Take one
minimising $\mu$ (`Nat.find`), and choose $b_0$ to be the smaller side. $\square$

No permutation of $X$ is needed in Lean: keep $i$ as a parameter.

---------------------------------------------------------------------------------------------

## 7. Optimality and the $\widetilde S$ side: Claims 4.11, 4.12

Fix $(L_0,i,b_0)$ from O0, with $\mathcal L$, $\sigma$, $\tau$, $\sigma_0\le\tau_0$, $\widetilde S$, $\widetilde T$ as in D9.
For $L\in\mathcal L$: $\sigma_0,\tau_0\ge 2k+3$ (4.5).

### Claim 4.11
**Statement.** Let $L\in\mathcal L$ and $v\in\sigma(L)$. Every $v$-flip of $L$ is proper.

**Proof.** Suppose the $v$-flip $L'$ is not proper. By 4.6c, $|\sigma(L')|=\sigma_0-1$ and
$|\tau(L')|=\tau_0+1$. By F0, $L'$ is minimal with $i$ unresolved. Then
$\mu(L',i)=\min(\sigma_0-1,\tau_0+1)=\sigma_0-1$, using $\sigma_0\le\tau_0$, and
$0<\sigma_0-1<\sigma_0$, using $\sigma_0\ge 2k+3\ge 2$. This contradicts (O3). $\square$
(TW cite 4.5 for $\overline S_1(L')\ne\emptyset$. They implicitly use $|\overline S_1(L)|\le|\overline T_1(L)|$, which
holds for $L\in\mathcal L$ but not for an arbitrary "optimal" $L$ in TW's sense. **Gap G8.**)

### Claim 4.12
**Statement.** Either $|\widetilde S|\ge 4k$, or $|\widetilde S|\ge3k+2$ and $G[\widetilde S]$ is $k$-linked.

**Proof.** $\widetilde S\supseteq\sigma(L_0)\ne\emptyset$. Let $v\in\widetilde S$ minimise
$\deg_{\widetilde S}$, and take $L\in\mathcal L$ with $v\in\sigma(L)$. Neighbours of $v$ outside $\widetilde S$, by blocks:
* outside $V(L)$: none, since they lie in $\sigma(L)\subseteq\widetilde S$ (4.4(d));
* unresolved blocks (including $i$): $\le1$ (A6.3);
* resolved $P=p_j$: $\le 2$ in $V(P)\setminus\widetilde S$. If $v$ has three neighbours on $P$, they are
  $p_{c-1},p_c,p_{c+1}$ (4.2(b)). The $v$-flip $L'$ is proper by 4.11, so $L'\in\mathcal L$ and
  $p_c\in\sigma(L')\subseteq\widetilde S$ (4.6c).

So $|N(v)\setminus\widetilde S|\le 1+2(k-1)=2k-1$, and $\delta(G[\widetilde S])\ge 3k+1$, giving
$|\widetilde S|\ge3k+2$. If $|\widetilde S|\le4k-1$, apply Theorem 4.1 with $n<4k$:
$n+5k\le 9k-1\le 3(3k+1)+5$. $\square$

---------------------------------------------------------------------------------------------

## 8. Treacherous vertices and $\widetilde R$: Claims 4.13–4.20

**Remark T0.** Let $L\in\mathcal L$ and $v\in\tau(L)$ with $v$ adjacent to $p_j[m-1],p_j[m],p_j[m+1]$,
$1\le m\le\ell_j-1$. The $v$-flip at $(j,m)$ is not proper iff $p_j[m]$ is $L$-treacherous with
$T$-neighbour $v$. (Not proper means $p_j[m]$ has no neighbour in $\tau(L)\setminus\{v\}$; and
$p_j[m]\sim v\in\tau(L)$.)

**Remark T1.** On one path, two $L$-treacherous vertices are never consecutive. If $p_j[m]$
and $p_j[m+1]$ were both treacherous, with $T$-neighbours $v$ and $v'$: $p_j[m+1]\sim v\in\tau(L)$,
so $v'=v$ by uniqueness. Then $v$ is adjacent to $p_j[m-1],\dots,p_j[m+2]$, contradicting 4.2(b).
Treacherous vertices are internal, and a path has $\le4$ internal vertices, so each path has
$\le2$ treacherous vertices.

**Lemma M1 (modulo bookkeeping).** Let $L\in\mathcal L$, $W\subseteq\tau(L)$, and let
$L\to L'$ be a proper flip with flip vertex $v\notin W$ and middle $u_2$. Then
$W\subseteq\tau(L')$ and $u_2\notin W$. So the reverse step (F1) is again adjacent modulo $W$,
and "related modulo $W$" is symmetric.
*Proof.* A $\sigma$-step gives $\tau(L')=\tau(L)$; a $\tau$-step gives $\tau(L')=\tau(L)-v+u_2$ with
$v\notin W$. And $u_2\in V(L)$ while $W\cap V(L)=\emptyset$. $\square$

**Lemma M2.**
* Related modulo $W$ implies related, hence $L'\in\mathcal L$; and it propagates $W\subseteq\tau(\cdot)$.
* If $W'\subseteq W$, then related modulo $W$ implies related modulo $W'$.
* Related modulo $W$ is reflexive, symmetric (M1) and transitive.

Derived facts:
* $v_1\in\tau(L_2)$, so $\{v_1,v_2\}\subseteq\tau(L_2)$ and $\widetilde R$ is well-defined.
* $v_1,v_2\in\tau(L)$ for every $L$ related to $L_2$ modulo $\{v_1,v_2\}$.
* $\widetilde R\subseteq\widetilde T$, and $v_1,v_2\notin\widetilde R$.
* $L_3$ is related to $L_1$ modulo $\{v_1\}$ ($L_3\sim L_2$ mod $\{v_1,v_2\}$, then the subset rule, then transitivity).
* $L_3$ is related to $L_2$ modulo $\{v_2\}$.

Nonemptiness for D12:
* $(L_0,v)$ with $v\in\tau(L_0)$ is a candidate for $(L_1,v_1)$;
* $(L_1,v)$ with $v\in\tau(L_1)\setminus\{v_1\}$ is a candidate for $(L_2,v_2)$, since $\tau_0\ge2$;
* $\widetilde R\neq\emptyset$ by 4.14.

### Claim 4.13
**Statement.** Let $L$ be related to $L_2$ modulo $\{v_1,v_2\}$, let $v\in\widetilde R\setminus V(L)$,
and let $\xi$ be the number of $L$-treacherous neighbours of $v$ not in $\widetilde R$. Then
$\deg_{\widetilde R}(v)\ge 3k-\xi-1$ (Lean: $\deg_{\widetilde R}(v)+\xi+1\ge 3k$).

**Proof.**
* $v\in V\setminus V(L)=\sigma(L)\cup\tau(L)$ and $\sigma(L)\subseteq\widetilde S$, while
  $v\in\widetilde R\subseteq\widetilde T$ is disjoint from $\widetilde S$ (4.9). So $v\in\tau(L)$.
  Also $v\notin\{v_1,v_2\}$ by definition of $\widetilde R$. (TW leave this implicit; gap G11.)
* Per resolved $P=p_j$: $v$ has $\le 2$ non-treacherous neighbours in $V(P)\setminus\widetilde R$.
  If $v$ has 3 neighbours in $V(P)\setminus\widetilde R$, they are $p_{c-1},p_c,p_{c+1}$ (4.2(b)).
  If the $v$-flip $L'$ were proper, it would be adjacent to $L$ modulo $\{v_1,v_2\}$ (as
  $v\notin\{v_1,v_2\}$), so $L'$ is related to $L_2$ modulo $\{v_1,v_2\}$, and
  $p_c\in\tau(L')\setminus\{v_1,v_2\}\subseteq\widetilde R$ (4.6c; $p_c\in V(L)\not\ni v_1,v_2$), a
  contradiction. So it is not proper, and $p_c$ is treacherous (T0) and counted in $\xi$.
  Hence $|N(v)\cap V(P)\setminus\widetilde R|\le 2+\#\{\text{treacherous nbrs of }v\text{ in }V(P)\setminus\widetilde R\}$.
* Unresolved blocks (at least $i$): $\le1$.
* Summing: $|N(v)\cap V(L)\setminus\widetilde R|\le 2(k-1)+1+\xi$.
* Neighbours outside $V(L)$ lie in $\tau(L)$ (4.4(d)), and $\tau(L)\setminus\{v_1,v_2\}\subseteq\widetilde R$.
  So $|N(v)\setminus\widetilde R|\le 2k-1+\xi+2$, and $\deg_{\widetilde R}(v)\ge5k-2k-1-\xi=3k-1-\xi$. $\square$

### Claim 4.14
**Statement.** $|\widetilde R|\ge 3k$.

**Proof.** $L_2$ has at most $2(k-1)$ treacherous vertices (T1, and at most $k-1$ resolved
paths). Each has exactly one neighbour in $\tau(L_2)$. So at most $2k-2$ vertices of $\tau(L_2)$
are adjacent to an $L_2$-treacherous vertex. Since $|\tau(L_2)|=\tau_0\ge 2k+3>2k$, some
$v\in\tau(L_2)\setminus\{v_1,v_2\}$ has no treacherous neighbour. (**Gap G9**: TW give no count.)
Then $v\in\widetilde R\setminus V(L_2)$. By 4.13 with $L=L_2$ and $\xi=0$:
$\deg_{\widetilde R}(v)\ge3k-1$, so $|\widetilde R|\ge 3k$. $\square$

### Claim 4.15
**Statement.** Let $L\in\mathcal L$, $v\in\tau(L)$, $u=p_j[m]$ an $L$-treacherous neighbour of $v$,
$w\in(\sigma(L)\cup\tau(L))\setminus\{v\}$, and $L'$ a $w$-flip of $L$ with base at $(j',m')$. Then
$u\notin$ base. **Strengthened (needed in 4.16, gap G10):** $(j',m')\notin\{(j,m-1),(j,m),(j,m+1)\}$,
so positions $m-1,m,m+1$ of $p_j$ are unchanged in $L'$.

**Proof.** Suppose $u\in$ base. The middle $w_2$ of the base is $u$ or a $P$-neighbour of $u$, so $w_2\sim v$.
And $w\sim u$. If $w\in\tau(L)$, then $u$ has two neighbours $v\ne w$ in $\tau(L)$, a
contradiction. So $w\in\sigma(L)$, and the flip is proper by 4.11. By 4.6c, $w_2\in\sigma(L')$ and
$v\in\tau(L')=\tau(L)$. But $w_2\sim v$, contradicting 4.4(b) for $L'$. For the strengthening: if
$(j',m')=(j,m\pm1)$, the base contains $p_j[m]=u$. $\square$

### Claim 4.16
**Statement.** Let $L\in\mathcal L$, $v\in\tau(L)$, $u$ an $L$-treacherous neighbour of $v$, and $L'$
related to $L$ modulo $\{v\}$. Then $v\in\tau(L')$ and $u$ is $L'$-treacherous with $T$-neighbour $v$.

**Proof.** Induction on the chain; the hypotheses are preserved. One step: $L\to L'$ is a proper
$w$-flip, $w\ne v$, at $(j',m')$ with middle $w_2$. By M1, $v\in\tau(L')$. By 4.15 (strengthened),
$p'_j[m-1..m+1]=(u_1,u,u_3)$ is unchanged. Suppose $u$ is not $L'$-treacherous. Then
$v\in N(u)\cap\tau(L')$, and $v$ is adjacent to $u_1,u_3$, so there is
$v'\in\tau(L')\setminus\{v\}$ with $v'\sim u$. The $v$-flip $L''$ of $L'$ at $(j,m)$ exists
($v\notin V(L')$) and is proper (because of $v'$). So $L''\in\mathcal L$ and $u\in\tau(L'')$ (4.6c).
By 4.4(d), $u$ has $\ge5$ neighbours in $T(L'')$. Since $V(L'')=V(L)-\{w_2,u\}+\{w,v\}$, we have
$T(L'')\subseteq T(L)\cup\{w_2,u\}$, so $u$ has $\ge4$ neighbours in $T(L)\subseteq\tau(L)$.
This contradicts $N(u)\cap\tau(L)=\{v\}$. $\square$ (TW: "at least three"; correct but weaker.)

### Claim 4.17
**Statement.** Let $a\in\{1,2,3\}$ and $u$ be an $L_a$-treacherous neighbour of $v_a$. Then
$u\not\sim v_c$ for $a<c\le 3$, and $u\notin\widetilde S$.

**Proof.**
* For $c>a$: $L_c$ is related to $L_a$ modulo $\{v_a\}$ (M2). So $u$ is $L_c$-treacherous with
  unique $\tau(L_c)$-neighbour $v_a$ (4.16). Also $v_c\in\tau(L_c)$ and $v_c\ne v_a$
  ($v_2\ne v_1$ by choice; $v_3\notin\{v_1,v_2\}$ as $v_3\in\widetilde R$). Hence $u\not\sim v_c$.
  (Gap G12: $v_c\ne v_a$ is needed.)
* $u\notin\widetilde S$: otherwise $u\in\sigma(R)$ for some $R$ related to $L_a$. Apply R0 with
  $A=\tau$-steps, $B=\sigma$-steps (hypothesis Gen($\lnot b_0$)). This gives $M$ with
  $L_a\,(\sigma\text{-steps})^*\,M\,(\tau\text{-steps})^*\,R$, so $\tau(M)=\tau(L_a)\ni v_a$ and
  $\sigma(M)=\sigma(R)\ni u$. Then $u\sim v_a$ contradicts 4.4(b) for $M$. $\square$

### Claim 4.18
**Statement.** For $a\in\{1,2\}$, no $L_a$-treacherous neighbour of $v_a$ lies in $\widetilde R$.

**Proof.** If $u\in\widetilde R$, then $u\in\tau(L)$ for some $L$ related to $L_2$ modulo $\{v_1,v_2\}$.
Such $L$ is related to $L_a$ modulo $\{v_a\}$ (M2). By 4.16, $u$ is $L$-treacherous, so
$u\in V(L)$, contradicting $u\in\tau(L)\subseteq V\setminus V(L)$. $\square$

### Claim 4.19
**Statement.** $\xi_1\ge\xi_2\ge\xi_3$.

**Proof.** $(L_2,v_2)$ is a candidate in the choice of $(L_1,v_1)$: $L_2\in\mathcal L$ and $v_2\in\tau(L_2)$.
$(L_3,v_3)$ is a candidate in the choice of $(L_2,v_2)$: $L_3$ is related to $L_1$ modulo $\{v_1\}$,
and $v_3\in\tau(L_3)\setminus\{v_1\}$. So $\theta(L_1,v_1)\ge\theta(L_2,v_2)\ge\theta(L_3,v_3)$. Always
$\xi_a\le\theta(L_a,v_a)$, and for $a=1,2$ equality holds by 4.18. Hence
$\xi_1=\theta_1\ge\theta_2=\xi_2\ge\theta_3\ge\xi_3$. $\square$

### Claim 4.20
**Statement.** If $|\widetilde R|<4k$, then either $|\widetilde R|+3\xi_3\ge 4k+3$, or $G[\widetilde R]$ is $k$-linked.

**Proof.** $\delta(G[\widetilde R])=\deg_{\widetilde R}(v_3)\ge 3k-\xi_3-1$, by 4.13 applied to $L_3$
and $v_3\in\tau(L_3)$; there $\xi=\xi_3$. Also $3k\le|\widetilde R|<4k$ (4.14). If
$|\widetilde R|+3\xi_3\le 4k+2$, then $n+5k\le 9k-3\xi_3+2\le 3\delta+5$, and Theorem 4.1 applies. $\square$

---------------------------------------------------------------------------------------------

## 9. The final count (TW p. 323)

By 4.12 we may assume $|\widetilde S|\ge4k$; otherwise $G[\widetilde S]$ is $k$-linked with $\ge 3k+2$ vertices. The sets
$\widetilde S$, $\widetilde R$, $X$, $\{v_1,v_2\}$ are pairwise disjoint:
* $\widetilde R\subseteq\widetilde T$, $v_1,v_2\in\widetilde T$, and $\widetilde T\cap\widetilde S=\emptyset$ (4.9);
* all tilde sets avoid $X$;
* $v_1\ne v_2$, and $v_1,v_2\notin\widetilde R$.

Hence $|\widetilde R|\le 10k-4k-2k-2<4k$. By 4.20, either $G[\widetilde R]$ is $k$-linked with $|\widetilde R|\ge3k$
(done), or $|\widetilde R|+3\xi_3\ge 4k+3$. The six sets $\widetilde S,\widetilde R,Z_1,Z_2,Z_3,X$ are pairwise disjoint:
* $Z_a\cap\widetilde R=\emptyset$ by definition;
* $Z_a\cap\widetilde S=\emptyset$ by 4.17;
* $Z_a\cap X=\emptyset$ (treacherous vertices are internal);
* $Z_a\cap Z_c=\emptyset$ for $a<c$: elements of $Z_a$ are not adjacent to $v_c$ (4.17), while those of $Z_c$ are;
* $\widetilde S\cap\widetilde R=\emptyset$, and the tilde sets avoid $X$.

So, by 4.19,
$$10k\ge|\widetilde S|+|\widetilde R|+\xi_1+\xi_2+\xi_3+2k\ge 4k+(4k+3-3\xi_3)+\xi_1+\xi_2+\xi_3+2k\ge 10k+3,$$
a contradiction. Hence in every branch a $k$-linked induced $G[T]$ with $|T|\ge 3k\ge 2k$ exists. $\blacksquare$

---------------------------------------------------------------------------------------------

## 10. Dependency graph

Nodes: A1–A7, F0, F-comm, R0, M1/M2, T0/T1, O0, 4.2–4.20, Final.
`X ← Y` means "the proof of X uses Y". "Thm4.1" is the black box.

```
A1, A2, A3, A4, A5, A6, A7, F0, F-comm, R0      (pure infrastructure)
4.2   ← A4, A5, A6
4.3.0 ← A3, A4, A5, A6, 4.2(b)
4.3   ← 4.3.0, A3, A6.2
4.3a  ← 4.3.0, A3
4.4   ← A6, A7, 4.3
4.5   ← 4.2(d), 4.4
4.6   ← F0, 4.3, 4.4          (4.6c ← 4.6, 4.4)
F1    ← F0, 4.6c, 4.4(d)
4.7   ← 4.6c
4.8   ← 4.4(b), 4.6c, F-comm
4.8R  ← 4.8, R0, 4.7
4.9   ← 4.8R, 4.4, F1
4.10  ← 4.2, 4.3, 4.3a, 4.4, 4.5(or 4.6b), 4.6c, 4.7, A4, A5, A7, F1, Thm4.1
O0    ← A1, A2, 4.10
4.11  ← O0, 4.5, 4.6c, F0
4.12  ← 4.2, 4.4(d), 4.6c, 4.11, A6.3, Thm4.1
T0,T1 ← 4.6b, 4.2(b)
M1,M2 ← 4.6c, F1
4.13  ← 4.2, 4.4(d), 4.6c, 4.9, T0, M1/M2, A6.3
4.14  ← 4.5, T1, 4.13
4.15  ← 4.4(b), 4.6c, 4.11
4.16  ← 4.15, 4.3, 4.4(d), 4.6c, M1
4.17  ← 4.16, M2, R0 + 4.8 (Gen(¬b0)), 4.6c, 4.4(b)
4.18  ← 4.16, M2
4.19  ← 4.18, choices D12, M2
4.20  ← 4.13, 4.14, Thm4.1
Final ← 4.9, 4.12, 4.17, 4.19, 4.20, D12
Thm1.6 ← (k=0), (k=1: connected component), O0/4.10, Final
```

Critical path: A* → 4.2/4.3 → 4.4 → 4.6 → 4.8 → 4.9 → 4.10/O0 → 4.11 → 4.15 → 4.16 → 4.17 → Final.

---------------------------------------------------------------------------------------------

## 11. Gaps and corrections to TW

| # | Where | Issue | Fix (section) |
|---|---|---|---|
| G1 | Claim 4.3, final inequality | counts $\{v\}$ as disjoint from $S_i\cup T_i$; false when $v\in S_i\cup T_i$, a case used in 4.6 and 4.9; TW's bounds then give only $t\ge4$ | use $g_i\le1$ at the unresolved index $i$ (2 extra units of slack); per-block inequality gives $t\ge6$ (§4) |
| G2 | Claim 4.10 | picks $v\in\widetilde T_i(L_0)$ without showing nonempty | Claim 4.3a: $|S_i|+|T_i|\ge 2k+8$ |
| G3 | Claim 4.8 | $S/T$ roles swapped in the proof; "$u_2\notin\{w_1,w_2,w_3\}$" is vacuous; missing: $v_1\notin$ base$_2$ and position separation so the first base survives; only one direction is stated but both are used | corrected proof plus Gen(b) for both $b$ (§5) |
| G4 | Claims 4.9, 4.17 | "by Claim 4.8 we may assume the $\overline T$-steps come first" is a commutation/bubble-sort argument; relatedness must be an equivalence | R0 (three inductions) and F1 |
| G5 | Claim 4.10, Case B | "by considering a $v$-flip … the middle belongs to $\widetilde T_i(L)$" requires the flip to be proper; not justified | non-proper would give $\overline S(L')=\{p_c\}$ by 4.6c, contradicting 4.5 (§6, B2) |
| G6 | Claim 4.10 | typo $s_1$ for $s_i$; "at least $k/2$" heavy components (exactly $\ge(k+4)/2$); Theorem 4.1's numeric conditions and $n\ge3k$ not checked | B1, B5 |
| G7 | Claim 4.10, Case A | "not adjacent to $s_j$/$t_j$, if possible" means along $P$ and is irrelevant; path lengths are forced by minimality ($\ell=4$ in Case 1, $\ell=5$ in Case 2); "WLOG $S_j(L')=\emptyset$" uses a reversal symmetry | explicit A1–A8 with concrete positions |
| G8 | Def. of optimal, Claims 4.11–4.16 | (O3) does not force $\min>0$ for $L$ itself; 4.11 needs $|\overline S_1(L)|\le|\overline T_1(L)|$ and $\overline S_1(L)\ne\emptyset$, true only for $L$ related to $L_0$ | work in the class $\mathcal L$ (D9) |
| G9 | Claim 4.14 | existence of $v\in\overline T_1(L_2)\setminus\{v_1,v_2\}$ with no treacherous neighbour is asserted without the count | $\le 2(k-1)$ treacherous vertices, each with one $\tau$-neighbour; $2k<2k+3$ |
| G10 | Claim 4.16 | "$u_1uu_3$ is a subpath of $L'$" needs the flip middle $\notin\{u_1,u_3\}$, not just $u\notin$ base | strengthened 4.15 |
| G11 | Claim 4.13 | uses $v\in\overline T_1(L)$ and $v\notin\{v_1,v_2\}$ implicitly | via 4.9 and the definition of $\widetilde R$ |
| G12 | Claim 4.17 | needs $v_c\ne v_a$ | by the choice of $v_2,v_3$ |
| G13 | Theorem 1.6, $k=1$ | Theorem 4.1 needs $k\ge2$; $k=1$ unaddressed | connected component (§1) |
| G14 | Statement | NS `KLinked` lacks TW's "$\ge 2k$ vertices"; empty $G$ | require $2k\le|T|$ and `Nonempty V` |

Minor: in 4.3, TW's "|N(v)−V(L)| ≥ 5k−3(k−l₃′)−2l₃′" silently uses 4.2(b) per block. In 4.6, the
"by symmetry" step is the reverse flip (F0). None of the gaps is serious; all are fixed above.

---------------------------------------------------------------------------------------------

## 12. Lean formalisation design

### 12.1 Target statements

```lean
-- black box (Theorem 4.1), universe-polymorphic Prop
def EKKY : Prop := ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
  [DecidableRel H.Adj] (k δ : ℕ), 2 ≤ k → 3 * k ≤ Fintype.card W → (∀ x, δ ≤ H.degree x) →
  (4 * k ≤ Fintype.card W → Fintype.card W + 2 * k ≤ 2 * δ + 3) →
  (Fintype.card W < 4 * k → Fintype.card W + 5 * k ≤ 3 * δ + 5) → KLinked H k

theorem tw16 (h41 : EKKY.{u}) {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hdeg : ∀ x, 5 * k ≤ G.degree x) (hord : Fintype.card V ≤ 10 * k) :
    ∃ T : Finset V, 2 * k ≤ T.card ∧ KLinked (G.induce (T : Set V)) k
```
EKKY is applied to `↥(T : Set V)`, which lives in `Type u`, so the universe matches. Degree in
an induced subgraph: prove `(G.induce T).degree ⟨v,_⟩ = (G.neighborFinset v ∩ T).card`. Adapt
the `Finset.map`/embedding proof of NS `residual_degree_eq_outside_neighbors`
(ShortCoreResidualDegree.lean).

### 12.2 Representation of partial linkages

Use **vertex lists** rather than `G.Path`. Each path is `seq j : List V` with
`IsChain G.Adj`, `Nodup`, head $s_j$, last $t_j$, length $\le6$, interior avoiding $X$.
`seq j = []` encodes "unresolved". Reasons:
* flips are `List.set` (`List.set_comm`, `List.set_set`, `List.set_getElem_self`, `List.getElem_set`);
* shortcuts are `take ++ [v] ++ drop`;
* positions are list indices.

Bridges: `Walk.ofSupport` (list → walk, with `support_ofSupport` and `length_ofSupport`) for
A2. `Walk.support`, `Walk.isChain_adj_support` and `Walk.toPath`/`bypass`
(`support_bypass_subset_support`, `length_bypass_le_length`) for A6 and A7. Minimality is the
NS-style pair (max `used.card`, then min `totLen`), with existence via `Nat.findGreatest` /
`Nat.find`, so no `Fintype` instance on linkages is needed. Sides are `Bool`, which removes
every "by symmetry" between $s_i$ and $t_i$.

The following definitions **compile** against the project (checked with `lake env lean`).
Copy them into `HadwigerConstant/TW16/Defs.lean`:

```lean
import HadwigerLean.Graph.Linkedness.Massed
import Mathlib

/-!
# Thomas–Wollan Theorem 1.6: definitions (draft, compiled as a sanity check)
-/

namespace HadwigerConstant
namespace TW16

open HadwigerLean HadwigerLean.Linkedness

universe u

/-- Black box: Egawa et al. / Kawarabayashi–Kostochka–Yu (TW Theorem 4.1). -/
def EKKY : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (k δ : ℕ), 2 ≤ k → 3 * k ≤ Fintype.card W → (∀ x, δ ≤ H.degree x) →
    (4 * k ≤ Fintype.card W → Fintype.card W + 2 * k ≤ 2 * δ + 3) →
    (Fintype.card W < 4 * k → Fintype.card W + 5 * k ≤ 3 * δ + 5) →
    KLinked H k

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A TW partial linkage: `seq j = []` iff index `j` is unresolved; otherwise
`seq j` is the vertex list of an `s_j`–`t_j` path of length at most five whose
interior avoids all terminals. -/
structure PL (G : SimpleGraph V) {k : ℕ} (P : IndexedPairs (Fin k) V) where
  seq : Fin k → List V
  chain : ∀ j, (seq j).IsChain G.Adj
  nodup : ∀ j, (seq j).Nodup
  head : ∀ j, seq j ≠ [] → (seq j).head? = some (P.start j)
  last : ∀ j, seq j ≠ [] → (seq j).getLast? = some (P.finish j)
  short : ∀ j, (seq j).length ≤ 6
  avoid : ∀ j, ∀ x ∈ seq j, x ∈ terminalFinset P → x = P.start j ∨ x = P.finish j
  disj : ∀ j j', j ≠ j' → ∀ x ∈ seq j, x ∉ seq j'

namespace PL

variable {G : SimpleGraph V} {k : ℕ} {P : IndexedPairs (Fin k) V}

/-- Resolved indices. -/
def used (L : PL G P) : Finset (Fin k) := Finset.univ.filter (fun j => L.seq j ≠ [])

/-- `V(L)`. -/
noncomputable def verts (L : PL G P) : Finset V :=
  terminalFinset P ∪ Finset.univ.biUnion (fun j => (L.seq j).toFinset)

/-- Total number of edges of the paths. -/
def totLen (L : PL G P) : ℕ := ∑ j, ((L.seq j).length - 1)

/-- The block of index `j`: its path, or its two (singleton-component) terminals. -/
def block (L : PL G P) (j : Fin k) : Finset V :=
  if L.seq j = [] then {P.start j, P.finish j} else (L.seq j).toFinset

/-- TW minimality: fewest components (= most resolved indices), then fewest vertices
(equivalently, least total length). -/
def Minimal (L : PL G P) : Prop :=
  ∀ L' : PL G P, L'.used.card ≤ L.used.card ∧
    (L'.used.card = L.used.card → L.totLen ≤ L'.totLen)

end PL

/-- The terminal of pair `i` on side `b` (`true` = `s_i`, `false` = `t_i`). -/
def term {k : ℕ} (P : IndexedPairs (Fin k) V) (i : Fin k) : Bool → V
  | true => P.start i
  | false => P.finish i

namespace PL

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : IndexedPairs (Fin k) V}

/-- `S_i(L)` (b = true) / `T_i(L)` (b = false). -/
noncomputable def nbr (L : PL G P) (i : Fin k) (b : Bool) : Finset V :=
  G.neighborFinset (term P i b) \ L.verts

/-- `S̄_i(L)` / `T̄_i(L)`. -/
noncomputable def cl (L : PL G P) (i : Fin k) (b : Bool) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => x ∉ L.verts ∧
    (x ∈ L.nbr i b ∨ ∃ y ∈ L.nbr i b, G.Adj x y))

/-- `L'` is the `v`-flip of `L` with base `seq j [m-1], seq j [m], seq j [m+1]`. -/
structure IsFlip (L L' : PL G P) (v : V) (j : Fin k) (m : ℕ) : Prop where
  pos : 1 ≤ m
  lt : m + 1 < (L.seq j).length
  out : v ∉ L.verts
  adj₀ : G.Adj v ((L.seq j)[m - 1]'(by omega))
  adj₁ : G.Adj v ((L.seq j)[m]'(by omega))
  adj₂ : G.Adj v ((L.seq j)[m + 1]'(by omega))
  seq_eq : L'.seq = Function.update L.seq j ((L.seq j).set m v)

/-- One step of `i`-adjacency on side `b`, flipping in the vertex `v`
(a *proper* `v`-flip, `v ∈ cl L i b`). Minimality of `L` and unresolvedness of
`i` are built in, so they propagate along chains. -/
def AdjVia (i : Fin k) (b : Bool) (v : V) (L L' : PL G P) : Prop :=
  L.Minimal ∧ L.seq i = [] ∧ v ∈ L.cl i b ∧
    ∃ j m, ∃ h : L.IsFlip L' v j m,
      ∃ w ∈ (L.cl i b).erase v, G.Adj ((L.seq j)[m]'(by have := h.lt; omega)) w

/-- `i`-related. -/
def Rel (i : Fin k) : PL G P → PL G P → Prop :=
  Relation.ReflTransGen (fun L L' => ∃ b v, AdjVia i b v L L')

/-- Related modulo `W` (TW p. 321), with the `T`-side being `!b0`. -/
def RelMod (i : Fin k) (b0 : Bool) (W : Finset V) : PL G P → PL G P → Prop :=
  Relation.ReflTransGen
    (fun L L' => ∃ b v, AdjVia i b v L L' ∧ v ∉ W ∧ W ⊆ L.cl i (!b0))

/-- `S̃_i(L0)` / `T̃_i(L0)`. -/
noncomputable def tl (L0 : PL G P) (i : Fin k) (b : Bool) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ L, Rel i L0 L ∧ x ∈ L.cl i b)

/-- `u` is `L`-treacherous (T-side `!b0`) with unique `T̄`-neighbour `v`. -/
def TreachVia (i : Fin k) (b0 : Bool) (L : PL G P) (u v : V) : Prop :=
  ∃ j m, ∃ (h1 : 1 ≤ m) (h2 : m + 1 < (L.seq j).length),
    (L.seq j)[m] = u ∧ G.neighborFinset u ∩ L.cl i (!b0) = {v} ∧
    G.Adj v ((L.seq j)[m - 1]'(by omega)) ∧ G.Adj v ((L.seq j)[m + 1])

end PL

/-- Final target statement. -/
def TW16Statement : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    (∀ x, 5 * k ≤ G.degree x) → Fintype.card V ≤ 10 * k →
    ∃ T : Finset V, 2 * k ≤ T.card ∧ KLinked (G.induce (T : Set V)) k

end TW16
end HadwigerConstant
```

Notes on the definitions:
* `PL.verts` includes all of `terminalFinset P`, so $X\subseteq V(L)$ by definition.
* `IsFlip` records only the list surgery. Minimality, unresolvedness and properness live in
  `AdjVia`, so `Rel`/`RelMod` chains carry them automatically.
* In `RelMod i b0 W`, the side of each step is arbitrary (`∃ b`), and the "$W\subseteq\tau$" condition uses
  side `!b0`.
* `TreachVia i b0 L u v` encodes D10 (to be used only for `L` with `Rel i L0 L`).
* `θ(L,v) = (Finset.univ.filter (fun u => TreachVia i b0 L u v)).card`.
* Two PLs with equal `seq` are equal; prove `PL.ext`, since all other fields are `Prop`.

### 12.3 A setting bundle and claim-predicates, so the groups can be proved in parallel

```lean
structure Setting (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : IndexedPairs (Fin k) V) : Prop where
  hk   : 2 ≤ k
  hP   : P.DisjointTerminals
  hne  : ∀ i, P.start i ≠ P.finish i
  hnot : ¬ Nonempty (IndexedLinkage G P)
  hdeg : ∀ x, 5 * k ≤ G.degree x
  hord : Fintype.card V ≤ 10 * k
```
Each claim is a `Prop`-valued definition in `Defs.lean`. Sketch (not compiled; `[m]!` needs
`[Inhabited V]`, so use `getElem` with a proof in the real file; `θ`, `Rtilde`, `degIn` are to be defined):
```lean
def C42d (G) (P) : Prop := ∀ L : PL G P, L.Minimal → ∀ v ∉ L.verts,
  (G.neighborFinset v ∩ L.verts).card + 2 ≤ 3 * k
def C43 (G) (P) : Prop := ∀ L : PL G P, L.Minimal → ∀ i, L.seq i = [] → ∀ v ∉ L.verts,
  6 ≤ (G.neighborFinset v ∩ (L.nbr i true ∪ L.nbr i false)).card
def C44 (G) (P) : Prop := ∀ L : PL G P, L.Minimal → ∀ i, L.seq i = [] →
  Disjoint (L.cl i true) (L.cl i false) ∧
  (∀ x ∈ L.cl i true, ∀ y ∈ L.cl i false, ¬ G.Adj x y) ∧
  L.cl i true ∪ L.cl i false = Finset.univ \ L.verts
def C46c (G) (P) : Prop := ∀ L L' : PL G P, ∀ i b v j m, L.Minimal → L.seq i = [] →
  L.IsFlip L' v j m → v ∈ L.cl i b →
  (if (∃ w ∈ (L.cl i b).erase v, G.Adj ((L.seq j)[m]!) w)
   then L'.cl i b = insert ((L.seq j)[m]!) ((L.cl i b).erase v) ∧ L'.cl i (!b) = L.cl i (!b)
   else L'.cl i b = (L.cl i b).erase v ∧ L'.cl i (!b) = insert ((L.seq j)[m]!) (L.cl i (!b)))
def C48 (G) (P) : Prop := ∀ i b v₁ v₂ (L L₁ L₂ : PL G P),
  PL.AdjVia i b v₁ L L₁ → PL.AdjVia i (!b) v₂ L₁ L₂ →
  ∃ L₁', PL.AdjVia i (!b) v₂ L L₁' ∧ PL.AdjVia i b v₁ L₁' L₂
def C49 (G) (P) : Prop := ∀ (L0 : PL G P) i, L0.Minimal → L0.seq i = [] →
  Disjoint (PL.tl L0 i true) (PL.tl L0 i false) ∧
  ∀ x ∈ PL.tl L0 i true, ∀ y ∈ PL.tl L0 i false, ¬ G.Adj x y
```
Lemmas then take the form `theorem c49 (S : Setting G k P) (h44 : C44 G P) (h46c : C46c G P)
(h48 : C48 G P) … : C49 G P`, so every group compiles independently against `Defs.lean`.
For 4.11–4.20, bundle the data of O0 and D12 into structures (the hypotheses of 4.13–4.20 refer to
them):
```lean
structure Opt (G) (P) (S : Setting G k P) where
  L0 : PL G P;  i : Fin k;  b0 : Bool
  min : L0.Minimal;  unres : L0.seq i = []
  pos : 0 < (L0.cl i b0).card;  le : (L0.cl i b0).card ≤ (L0.cl i (!b0)).card
  O3 : ∀ L' : PL G P, L'.Minimal → ∀ i', L'.seq i' = [] →
         min (L'.cl i' true).card (L'.cl i' false).card = 0 ∨
         (L0.cl i b0).card ≤ min (L'.cl i' true).card (L'.cl i' false).card
structure Choice (O : Opt G P S) where
  L1 L2 L3 : PL G P;  v1 v2 v3 : V
  rel1 : PL.Rel O.i O.L0 L1;  mem1 : v1 ∈ L1.cl O.i (!O.b0)
  max1 : ∀ L v, PL.Rel O.i O.L0 L → v ∈ L.cl O.i (!O.b0) → θ L v ≤ θ L1 v1
  rel2 : PL.RelMod O.i O.b0 {v1} L1 L2;  mem2 : v2 ∈ L2.cl O.i (!O.b0);  ne12 : v2 ≠ v1
  max2 : ∀ L v, PL.RelMod O.i O.b0 {v1} L1 L → v ∈ L.cl O.i (!O.b0) → v ≠ v1 → θ L v ≤ θ L2 v2
  rel3 : PL.RelMod O.i O.b0 {v1, v2} L2 L3;  mem3 : v3 ∈ L3.cl O.i (!O.b0) ∧ v3 ∉ ({v1,v2} : Finset V)
  min3 : ∀ x ∈ Rtilde, degIn Rtilde v3 ≤ degIn Rtilde x
```
Existence of a `Choice` uses `Nat.sSup`/`Nat.find` on bounded sets of naturals and
`Finset.exists_min_image`. It is its own small lemma (`exists_choice`) and depends on
4.14 for $\widetilde R\ne\emptyset$.

### 12.4 Proposed grouping (6 groups; A must land first, the rest in parallel)

| Group | Content | Needs (as hypotheses) | Size estimate |
|---|---|---|---|
| **A. Core & infrastructure** | `Defs.lean` (above + claim predicates + `Setting`, `Opt`, `Choice`); A1–A7, F0, F-comm, R0, `PL.ext`, block decomposition (A3), replacement constructors (A4), degree-in-induced-subgraph lemma, $k\le1$ cases, `tw16` assembly from the claim predicates | — | largest; split A-defs (frozen first, an hour) from A-lemmas |
| **B. Local structure** | 4.2(a–d), 4.3.0, 4.3, 4.3a, 4.4(a–d), 4.5 | A | medium; mostly list surgery + counting |
| **C. Flip calculus** | 4.6(a,b), 4.6c, F1 (+ `Std.Symm` instance), 4.7, 4.8 (Gen b), 4.8R, 4.9, M1, M2 | statements C43, C44, C42b, F0, F-comm, R0 | medium |
| **D. Claim 4.10 + O0** | Case A (A1–A8), Case B (B1–B5), O0 | B and C statements, EKKY | medium–large (concrete position case analysis) |
| **E. Optimal / S-side / treachery basics** | 4.11, 4.12, T0, T1, 4.15, 4.16 | B, C statements, `Opt` | medium |
| **F. R̃ and the final count** | `exists_choice`, 4.13, 4.14, 4.17, 4.18, 4.19, 4.20, Final | B, C, E statements, `Choice`, EKKY | medium |

Groups B–F can be developed simultaneously once `Defs.lean` and the claim-predicate statements
are frozen. Each file states `theorem cXY (S : Setting G k P) (h… : C… G P) … : CXY G P`. The final
`tw16` (Group A) composes them. Suggested files: `HadwigerConstant/TW16/{Defs, Infra, Local, Flip,
Claim410, SSide, RTilde, Main}.lean`. Per the project setup, modules under
`HadwigerConstant/` build with `lake build HadwigerConstant.<Module>`. Verify this for a
subdirectory module such as `HadwigerConstant.TW16.Defs` before splitting work; if it fails,
use flat names like `HadwigerConstant/TW16Defs.lean`. Do not touch `lakefile.toml`.

### 12.5 Reusable Norin–Steiner material

Direct reuse (namespace `HadwigerLean.Linkedness` unless stated):
* `KLinked`, `terminalFinset`, `mem_terminalFinset`, `terminals_subset_terminalFinset`,
  `terminalFinset_card_eq_two_mul` (Massed.lean): $|X|=2k$ and terminal bookkeeping.
* `IndexedPairs.start_injective`/`finish_injective`, `DisjointTerminals`, `IndexedLinkage`,
  `pathVertexSet` (Graph/IndexedLinkage.lean): A2 and the final conversion.
* `kLinked_of_iso`, `kLinked_induce_image_of_nested` (InducedTransport.lean): $T=V$ case.
* The pattern of `exists_kLinked_induced_of_order_le_sixteen_mul` /
  `kLinked_or_contains_small_kLinked_induced` (ShortCoreFinal.lean): the overall shape of `tw16`,
  including `unfold KLinked at hnot; push Not at hnot` to extract a bad pairing.
* `dense_linked_side_card_ge_two_mul` (ShortCoreStrong.lean): $|T|\ge\delta+1$ pattern.
* `kLinked_of_high_minDegree` (Core.lean) is TW's Lemma 3.1. It is *not* strong enough to replace
  Theorem 4.1 here ($n+3k\le2\delta$ fails, e.g. for $n=4k-1$, $\delta=3k+1$).

Templates to copy and adapt (not reusable as is, because they are hard-wired to length $\le7$
and `G.Path`, and their minimality hypotheses quantify over `ShortPartial`):
* `exists_optimal_short_partial`, `ShortPartial.empty`, `toLinkageOfFull`,
  `card_used_le_sub_one`, `exists_unused_index` (ShortCoreMain/Final): A1, A2.
* `replace_shorter_path` (ShortCoreMain): A4 for one index (`Function.update`-style dependent
  replacement).
* `path_shortcut_of_distant_neighbors`, `path_shortcut_of_four_neighbors` (PathShortcut.lean,
  ShortCoreMain): the walk-level version of 4.2(a). The index-gap lemma `four_indices_have_gap`
  is `private`; re-prove a 3-window version (`max−min ≤ 2 ⇒ card ≤ 3`, and `card = 3 ⇒` an interval).
* `outside_path_neighbor_card_le_three`, `outside_occupied_neighbor_card_le_three_mul`
  (ShortCoreMain, ShortCoreOccupancy): per-path / summed neighbour bounds (4.2(b), (d)).
* `no_residual_reachable_between_pair_neighbors` + `extend_of_residual_path`
  (ShortCoreFinal/Residual): the "short outside path contradicts maximality" pattern (A6, 4.4).
* `residual_degree_eq_outside_neighbors` (ShortCoreResidualDegree): induced-degree identity.

Mathlib: `Walk.ofSupport`, `support_ofSupport`, `length_ofSupport`, `Walk.isChain_adj_support`,
`Walk.toPath`, `support_bypass_subset_support`, `length_bypass_le_length`, `Walk.isPath_def`,
`List.set_comm`, `List.set_set`, `List.set_getElem_self`, `List.getElem_set`,
`Function.update_comm`, `Relation.ReflTransGen` (+ `head_induction_on`, `stdSymm`),
`ConnectedComponent.maximal_connected_induce_supp` ($k=1$), `Finset.exists_min_image`,
`Nat.find`, `Nat.findGreatest`.

### 12.6 Formalisation pitfalls / advice

* **Positions vs. vertices.** State flip lemmas with explicit `(j, m)` and use
  `(L.seq j)[m]'h`. In the D-group Case A, $P$ has $\ell\in\{4,5\}$; enumerate `a ∈ {1,…,ℓ-1}`
  with `interval_cases` and let `decide`/`omega` handle the index arithmetic.
* **Symmetry of path ends** (4.10 A5): rather than reversing lists, handle the two subcases
  `S_j(L') = ∅` / `T_j(L') = ∅` separately (they give $a=1$ / $a=\ell-1$). Or prove one generic
  lemma parametrised by an "end selector" `c : Bool` with `endNbr c := if c then l[1] else l[ℓ-1]`.
* **Natural subtraction.** Write every inequality additively, e.g. `degIn R v + ξ + 1 ≥ 3*k` and
  `R.card + 3*ξ₃ ≥ 4*k + 3`.
* **Counting by blocks** (A3) is the single tool behind 4.2(d), 4.3.0, 4.3a, 4.10-B, 4.12 and 4.13.
  Prove one lemma
  `(A ∩ L.verts).card = ∑ j, (A ∩ L.block j).card` and per-block bounds, then `Finset.sum_le_sum`
  with one exceptional index (`Finset.sum_erase_add` / `Finset.add_sum_erase`).
* **4.3** is cleanest via the per-block inequality $f_j+g_j\le|B_j|+5$ for $j\ne i$ (with
  $f_i+g_i\le1$), not TW's $l_m$ bookkeeping.
* **Relatedness as equivalence**: provide `Std.Symm` for the one-step relation (F1) and get
  `ReflTransGen.stdSymm`; transitivity is `ReflTransGen.trans`. All chain lemmas (4.7, 4.16, M2)
  are `ReflTransGen.rec`/`head_induction_on`.
* **Decidability**: `cl`, `tl`, `R̃`, θ use `Classical`; work with `Finset.mem_filter` lemmas
  (`PL.mem_cl`, `PL.mem_tl` simp lemmas in Defs).
