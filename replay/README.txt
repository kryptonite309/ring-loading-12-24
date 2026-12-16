Computational supplement
The smallest rings attaining large load gaps

GETTING STARTED

Extract the ZIP into a new directory. The top level contains verify.py.
Keep the file set and line endings unchanged. Run the commands below from
that directory. Use Python 3.10 or later, with assertions enabled. On
Windows, replace python3 with the name of your Python interpreter.

    python3 -B verify.py files

Expect a line ending in PASS files. The driver checks every listed digest
and rejects missing or additional files. Write logs and build products
outside the extraction. A fresh copy avoids bytecode or editing artifacts.

CHECK THE TABLES FIRST

    python3 -B code/independent/table_audit.py --paper paper --last 12

Compare the JSON output with code/independent/table_audit.json. This
checks the continuous bounds through length twelve, order statistics,
ties, witnesses and demand lists. It also tests deliberate changes to
the source. The three files in paper/ are unchanged sections of the
frozen LaTeX source. They provide comparison inputs for the audit. This
check cannot detect a change made only in a later typeset version.

REPLAY THE SAVED EVIDENCE

    python3 -B verify.py examples
    python3 -B verify.py proofs
    python3 -B verify.py records
    python3 -B verify.py formal

Each successful command ends in PASS followed by the mode. Use Linux or
WSL for the full ledger and formal-input checks. The individual programs
use disposable working copies. Allow space for a second copy of code/.

  examples  Inspect code/independent/graphs/rings.json and full.py for
            the physical networks. Also check the alternate constructions
            under code/independent/palettes/. All demands may move.
  proofs    Check the small proof trees, rank cases and interval proofs.
            See code/independent/small/, code/independent/palettes/ and
            code/prior/. Inspect the argument covering weak ties.
  records   Recompute input digests and compare the two sets of subtree
            records. The final run at length twelve has 203,538 jobs.
            On Linux the driver also checks the detailed ledgers.
  formal    Assemble the eight-pair inputs and check the locked hashes
            and recorded replay results. A new Lean check is separate.

The small trees are available in full. For large trees the archive holds
records and selected proof data. Agreement of hashes and counts alone
cannot prove infeasibility. To reproduce the full result regenerate all
delegated jobs. Inspect both endpoint cuts, the reduction to crossing
pairs and the constraints encoded by the integer checker.

INSPECT THE DELEGATED SUBTREES

    python3 -B verify.py slices

This reads the upper portions of the five trees and the two selected
subtrees at each length, using Python integers. Inspect the sampling rule
in code/independent/slices/selection.py and the saved checks in
code/independent/slices/results.json. The selection uses the two smallest
SHA-256 values at each length and is independent of the solver counters.
Allow several minutes and about one gigabyte of free memory.

To regenerate the samples on Linux with the compiler specified below,
run these commands from the root of the extraction.

    work=$(mktemp -d)
    d=code/independent/slices
    python3 -B "$d/make.py" "$work/regen"
    python3 -B "$d/audit.py" --input "$work/regen" --match --recorded "$d/results.json"

These ten samples cover only a subset of the delegated jobs.

ADDITIONAL NATIVE CHECKS

For fresh computations use x86-64 Linux with g++, C++20 and the Python
standard library. The original native builds used g++ 13.3, -march=native
and -ffp-contract=off. Check any discrepancy in the tree if the compiler
or hardware differs.

    python3 -B verify.py controls
    python3 -B verify.py generate
    python3 -B verify.py scalar

The controls compare the integer rows with the direct cut formula and
exercise damaged inputs. The generate mode rebuilds small proof streams.
The scalar run is a diagnostic sample with additional sanitizer checks.

REGENERATE THE LARGE PROOFS

Choose a new persistent working directory outside the archive. The
following commands use one worker. A worker in the second pass can use
two CPU cores. The largest lengths may require many hours.

    set -eu
    work=$(mktemp -d)
    echo "$work"
    for m in 8 9 10 11 12
    do
      python3 -B code/independent/recompute.py "$m" "$work/m$m" --threads 1
    done

The program uses the source for each length from code/continuous/evidence/
and runs the internal check and a separate streaming integer verifier.
The emission stage and native search share the search code. The second
process reconstructs the constraints from the word numbers and visits the
branches independently. At length eleven use the full restart recorded
under n11-full. The abandoned earlier run contributes no closed subtree.
The direct comparisons are in code/independent/stream/ and stream12/.

To inspect the procedure on a single batch, add --sample 1. A partial
sample cannot justify the bound. After a clean batch boundary, resume the
same job with --resume and the same source and compiler. Use a fresh work
directory if the journal is damaged or its integrity is uncertain.

REBUILD AND REPLAY LEAN

Use Lean 4.36.0 with Lake and the locked Mathlib commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Allow space for dependencies,
generated sources, binaries and exports. Preinstall the locked packages
for an offline build, or use the cache command with network access. From
the extracted root run the following in a fresh shell.

    set -eu
    root=$(pwd)
    work=$(mktemp -d)
    cp -R code/finite-combined "$work/base"
    cp -R code/strict-formal "$work/reduction"
    python3 -B code/eight-formal/assemble.py "$work/eight"
    for name in base reduction eight
    do
      cd "$work/$name"
      sha256sum -c audit/inputs.sha256
      lake exe cache get
      lake build
      lake env lean Verify.lean
      sha256sum -c audit/inputs.sha256
    done
    cd "$work/base"
    COMBINED_THREADS=1 lake env python3 -B verify.py > "$work/full-check.json"
    cd "$root"

For the external replay put leanchecker, leanexport with export format
3.1.0 and nanoda_bin from Nanoda 0.4.17 on PATH. In the same shell run

    ulimit -c 0
    for name in base reduction eight
    do
      cd "$work/$name"
      python3 -B external/replay.py "$work/$name-result" --kernel
    done
    cd "$root"

Compare each project's external/receipt.json and statements.txt. The
allowed axioms are propext, Classical.choice and Quot.sound. The forbidden
axiom and malformed proof controls must fail for the expected reasons.
The two checkers inspect the same logical derivations.

The base and eight-pair developments give direct checks for their small
cases. The strict reduction in code/strict-formal/C95/StrictFinal.lean
has explicit cover hypotheses at larger lengths. The large proof streams
for lengths nine through twelve are checked separately. The identification
of the native integer rows with the mathematical constraints remains a
required part of the argument.

The eight-pair and twelve-pair lower examples use earlier constructions
of M. Skutella and K. Däubel, respectively. See the
references in the accompanying paper and the attribution in the retained
source sections. The archive does not change rights to prior work.

FILE GUIDE

FILES.txt lists every path and its role. MANIFEST.sha256 covers every
other file, including this guide. SOURCE.txt gives the provenance of the
inputs. Checksums detect changes to a fixed file set. Authenticating an
archive also requires a trusted copy of its digest. Keep license notices
and source attributions with the corresponding material.
