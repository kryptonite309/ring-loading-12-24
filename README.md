# The smallest rings attaining large load gaps

**Jiarui Xu** · Working paper · 16 December 2026 · Unrefereed

[Paper (PDF)](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Check the examples](quickcheck.py) · [Reproduction guide](REPRODUCE.md) · [Computational supplement](https://github.com/kryptonite309/ring-loading-12-24/releases/download/v1.0/supplement.zip)

**How short can a sequence attaining $9/8$ be?** [Karl Däubel](https://github.com/google-deepmind/alphaevolve_repository_of_problems/issues/12#issuecomment-6147523981) gave a twelve-pair example and asked whether a shorter one exists. Theorem 2 proves that **twelve is minimal**. In the ring loading problem, the smallest cycle attaining the same normalized gap has **twenty-four vertices**.

The threshold $9/8$ was already known from [Maks23's fourteen-pair certificate](https://github.com/google-deepmind/alphaevolve_repository_of_problems/issues/12). These results concern finite sizes. The sharp constant over arbitrary lengths remains open.

## From twelve pairs to twenty-four vertices

For pairs $(u_j,v_j)$ of nonnegative reals with $u_j+v_j\le 1$, choose $z_j\in\lbrace-u_j,v_j\rbrace$. With $p_0=0$ and $p_k=\sum_{j=1}^k z_j$, the sequence score is $\min_z\max_{0\le k\le m}|2p_k-p_m|$. The ring gap compares optimal peak loads for unsplittable and fractional routing, divided by the largest demand.

1. **Exclude shorter sequences.** For every real input of length eleven the score is at most $11/10<9/8$. Appending zero pairs gives the same upper bound at shorter lengths.
2. **Exclude smaller rings.** The crossing reduction leaves at most $\lfloor n/2\rfloor$ split demands on an $n$-vertex cycle. The length-eleven bound therefore covers every cycle with at most 23 vertices.
3. **Attain the threshold.** The example on 24 vertices uses 21 distinct demand pairs. Each demand can take either arc. The fractional and integral optima are $50$ and $59$, and the largest demand is $8$. Thus the gap is $(59-50)/8=9/8$.

We minimize the number of vertices. We make no minimality claim about the 21 demands. A separate length-twelve upper bound gives the last column of Theorem 1.

| Number of pairs $m$ | $1$ | $2\text{–}6$ | $7$ | $8\text{–}11$ | $12$ |
|---|---:|---:|---:|---:|---:|
| Worst sequence score $C_m$ | $1/2$ | $1$ | $19/18$ | $11/10$ | $9/8$ |
| Number of vertices $n$ | $3$ | $4\text{–}13$ | $14\text{–}15$ | $16\text{–}23$ | $24\text{–}25$ |
| Worst ring gap $B_n$ | $1/2$ | $1$ | $19/18$ | $11/10$ | $9/8$ |

## Check both examples

From the repository root, run Python 3.11 or newer. The script uses the standard library and reads the demand lists directly from the manuscript.

~~~sh
python3 -I -B quickcheck.py
~~~

It tests all 4,096 signed choices, including both endpoint cuts, and all 2,097,152 routings. It finds 32 optimal signings and 50 optimal routings. This verifies attainability. The exclusions in steps 1 and 2 require the proofs in the paper and the covering trees.

## Verification scope

Lean checks the actual upper-bound trees at lengths six through eight and the three principal networks. The [formal reduction](replay/code/strict-formal/C95/StrictFinal.lean) takes the larger covers as hypotheses. At lengths nine through twelve, a separate integer program verifies the branches and leaf identities. The [reproduction guide](REPRODUCE.md) distinguishes the ledger comparison from rebuilding these trees.

The [AI statement on page 18](paper/paper.pdf#page=18) describes the preparation of the paper. The computational checks were performed within the project. No independent external replication is claimed.
