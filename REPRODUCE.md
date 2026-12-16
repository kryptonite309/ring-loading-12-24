# Reproducing the finite ring loading results

## 1. Check the two witnesses without an archive

~~~sh
python3 -I -B quickcheck.py
~~~

Run commands in this section and the next from the repository root. Use Python 3.11 or newer. On Windows, substitute `python` for `python3`. No third-party Python package is required.

The [example checker](quickcheck.py) reads the lists in Section 7.1. It computes every cut in sixteenths. For the ring, every routing has total edge load at least the sum of the demand-weighted shortest path lengths, which is $1{,}200$. The displayed fractional routing achieves the average of $50$ on every edge. An exhaustive search gives the integral optimum of $59$ with all 21 demands free to move.

## 2. Compare the manuscript with the computation

Download the [original computational supplement](https://github.com/kryptonite309/ring-loading-12-24/releases/download/v1.0/supplement.zip) and save it as `../supplement.zip`. Its size is 202,672,461 bytes. Its SHA-256 is

~~~text
c24417bb41e22e1c82090356f65535c2af6ddd690baab051913fc7a6dc23cc71
~~~

~~~sh
python3 -I -B check.py ../supplement.zip
~~~

The [table audit](check.py) checks the archive hash, its inventory and the bytes of the 281 files mirrored under [replay](replay). The only file present solely in the release archive is the 165 MB compressed sample `code/independent/slices/12-pair.gz`. Use the extracted release archive for the integrity checks in Section 3. GitHub's automatic source archives contain the same abbreviated mirror as a clone.

The audit uses the current [paper source](paper/paper.tex). It checks the numerical tables, six corruption tests and the signed load changes on all 54 edges of the three principal examples. The three earlier TeX excerpts in the supplement serve as fixed inputs to its original self-tests. [Expected results](check.json) record the public manuscript digest.

The [ledger comparison](ledgers/compare.py) then matches the following records against the solver journal, the integer checker's journal and Table 1. For each length it also compares the top of the tree and two stored subtrees against their recorded digests.

| Length | Delegated subtrees | Leaves including the top | Multiplier terms |
|---:|---:|---:|---:|
| 9 | 1,083 | 8,094,795 | 102,623,929 |
| 10 | 2,367 | 287,485,123 | 4,180,275,667 |
| 11 | 17,570 | 14,004,546,293 | 230,209,210,381 |
| 12 | 203,538 | 136,741,623,055 | 2,400,500,757,981 |

The [comparison record](ledgers/crosswalk.json) covers 224,558 subtrees. Agreement of hashes and counts establishes consistency of the stored records. Checking all the inequalities requires regeneration.

## 3. Replay the archived evidence

Use a new directory on Linux or WSL. From the repository root, set up a clean extraction with the following commands.

~~~sh
work=$(mktemp -d)
python3 -I -B -m zipfile -e ../supplement.zip "$work/supplement"
cd "$work/supplement"
set -e
for mode in files examples proofs records formal slices
do
    python3 -I -B verify.py "$mode"
done
~~~

The last mode reads the top and two deterministically selected subtrees for every length from eight through twelve using Python integers. The `formal` mode checks the inputs and saved formal results. To rebuild the three Lean projects, follow **Rebuild and replay Lean** in [README.txt](replay/README.txt). The locked version is Lean 4.36.0 with Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The extra checks use leanchecker, leanexport format 3.1.0 and Nanoda 0.4.17.

| Formal component | Scope | Statements |
|---|---|---|
| [Base](replay/code/finite-combined/Verify.lean) | Actual trees for six and seven pairs, network witnesses and optima | [12 roots](replay/code/finite-combined/external/statements.txt) |
| [Eight pairs](replay/code/eight-formal/Verify.lean) | Actual eight-pair tree and consequences | [4 roots](replay/code/eight-formal/external/statements.txt) |
| [Strict reduction](replay/code/strict-formal/Verify.lean) | Perturbation, contraction, coverage and conditional implications | [12 roots](replay/code/strict-formal/external/statements.txt) |

Leanchecker and Nanoda inspect the same derivations. Relating the native row indices to the mathematical constraints and checking the long trees remain outside Lean.

## 4. Regenerate the proofs

Continue in the extracted supplement. The native programs require x86-64 Linux, g++ with C++20 support and Python. The original builds used g++ 13.3. Commands write outside the extraction. Keep that location for resuming long runs.

~~~sh
for mode in controls generate scalar
do
    python3 -I -B verify.py "$mode"
done
python3 -I -B code/independent/recompute.py 11 "$work/trial11" --threads 2 --sample 1
~~~

The last command is a small test of the generator and verifier. The following commands perform the full computations. Use fresh paths. For the minimum-size theorem it suffices to go through length eleven. Length twelve establishes the sharp upper bound there.

~~~sh
for m in 8 9 10 11 12
do
    python3 -I -B code/independent/recompute.py "$m" "$work/m$m" --threads 2
done
~~~

A [full run](replay/code/independent/recompute.py) reconstructs the frontier, checks delegated jobs and compares the result with recorded totals and individual subtrees. The largest runs can take many hours. The two passes share the search implementation. The second checker reconstructs the inequalities from the signed words and checks integer identities as the stream arrives. It consumes the long streams without retaining them in full. See [Section 5](paper/paper.pdf#page=6) for the order of constraints and the binary encoding.

## 5. Typeset the paper

Obtain `siamart251216.cls` from the [SIAM standard LaTeX package](https://epubs.siam.org/preparing-manuscript). Place it beside [paper.tex](paper/paper.tex) in a separate build directory. The class SHA-256 used here is `33f2eb091c8bcbda9baed2e868489460da868047b0a518b4ce1b2f2c15fda530`. The bibliography is embedded in the source, with a separate [BibTeX database](paper/references.bib) for reference.

~~~sh
export TZ=UTC SOURCE_DATE_EPOCH=1797379200 FORCE_SOURCE_DATE=1
for i in 1 2 3
do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
done
~~~

The released PDF was built with TeX Live 2026. The source retains the attribution of the split examples to K. Däubel and M. Skutella. The routing reduction shares its Lean implementation with [the earlier general-bound paper](https://github.com/kryptonite309/ring-loading-459-368/tree/6ff2b3e7576f5117ea0c0bcc286e271b70d396a6). The finite computation does not depend on its numerical bound.
