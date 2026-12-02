# Prime divisors of A109845

Use the Lean indexing, with $a_0=2$ and $a_1=3$. For every prime $p$ dividing $a_n$, the Lean kernel verifies

$$4n\le 3p+1.$$

At odd indices and $p\ge5$, it verifies $4n+3\le3p$. Two other improvements hold at every index. If $p\equiv1\pmod8$, then $4n+3\le3p$. If $p\equiv7\pmod8$, then $4n+5\le3p$.

## Proof

The existing orbit argument counts even inputs before a zero modulo $p$. When two inputs are related by $x\mapsto-1-x$, their successors agree. Each pair can be used at most once before a zero. The classes of $0$ and $1$ are excluded. Write $F_p$ for the set of such classes obtained from $x=y^2-y-1$. Then

$$\left\lfloor\frac{n-1}{2}\right\rfloor +2\le |F_p| \qquad(n\ge1,\ p\ge5).$$

In the coordinate $u=4x+5$, the possible inputs become the squares, and the reflection becomes $u\mapsto6-u$. To count the overlapping squares, let $q$ be the size of a finite field of odd characteristic, $\chi$ its quadratic character, and $c\ne0$. At each nonzero $u$, multiplicativity gives $\chi(u)\chi(c-u)=\chi(c/u-1)$. The map $u\mapsto c/u-1$ permutes the field when division by zero is interpreted as zero, as it is in Lean. Its value at $u=0$ gives the missing contribution. Consequently $\sum_u\chi(u)\chi(c-u)=-\chi(-1)$. Expanding the square indicators, including the two exceptions $u=0,c$, gives

$$4\,\#\{u: u,c-u\text{ are squares}\}=q-\chi(-1)+2(1+\chi(c)).$$

The reflected sets meet at a fixed point precisely when $3$ is square. Counting the union and correcting for this fixed point gives an equality for every prime $p\ge5$,

$$8|F_p|=3p+4+\chi(-1)+2\chi(3)-2\chi(6).$$

The right side is at most $3p+9$. For $p\equiv1,7\pmod8$, the supplementary law gives $\chi(2)=1$, so $\chi(3)=\chi(6)$ and the correction reduces to $\chi(-1)$. These counts yield the index bounds above.

## Verification

Run `research/check.sh` from the repository root. The script builds in a fresh directory under `/tmp` against the pinned formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1. `FieldCount.lean` proves the character sum and exact square intersection count. `PrimeIndex.lean` imports those facts and the previous worker's `A109845Orbit.lean` to prove the exact folded cardinality and all index bounds. The audited theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

The full conjecture that infinitely many terms are prime remains open. [OEIS A109845](https://oeis.org/A109845) · [Left to Solve problem brief](https://lefttosolve.com/p/OeisA109845.conjecture/agent.txt)
