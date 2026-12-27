# A formal proof of Burstein's descent-top classification for patterns of length four

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology  
Correspondence · Xiaojuan Luo (luoxj@ecust.edu.cn)

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof at S](https://github.com/AlexZander-666/descent-top-wilf-classification/blob/3791efa65626db4e3d0debd3f479227a05c18915/formal/Results.lean) · [Build record at V](https://github.com/AlexZander-666/descent-top-wilf-classification/blob/871cfdbd11fd1d5437a5492dda0d32b25b35ae6e/evidence/run.json)

[Burstein, Conjecture 11](https://arxiv.org/pdf/2306.08065v6#page=13) concerns ordinary pattern avoidance. A descent top is a **value**, the larger member of an adjacent descending pair. The five nonsingleton equivalence classes are

    1243 3412     | 1423 2413 | 2143 3421 | 2314 3124 | 2431 3142 3241 4132

The other twelve patterns are singletons. Within each class the descent-top **set** can be preserved by a bijection for every length, including zero. Between classes an exact set distinguishes each of the 266 unordered pairs at a length from four through eight. For 2314 and 3124 one can simultaneously preserve the descent-top set, the ascent-bottom set and the last entry (absent for the empty permutation).

### What this work verifies

[Finnegan Norris, December 2026](https://github.com/12fn/descent-tops-2314-3124/blob/da0b9401e13bc8c4e5bcde0f14cc1102d56be2e6/paper/paper.tex) states a stronger joint result in Theorem 1 and gives the classification in Corollary 4 using earlier results. For a nonempty word, the least right-to-left maximum is the last entry. Summing his fibers over sets with this minimum gives the last-entry result. His change of variables in §7 is inverse to the signed transformation here under the word encoding in the paper. See also the [PaperLib formulation and partial results](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/PermutationPattern/BursteinConjecture.lean). We make no priority claim.

We give a self-contained Lean proof, including the five known equivalences used in the classification. The argument for 2314 and 3124 inserts successive maxima while closing gaps after required descent tops. Its transfer uses signed linear identities on compositions. The other positive cases draw on the block arguments of [Zhou, Zang and Yan](https://doi.org/10.1016/j.jcta.2024.105863) and [Zhang and Zhao](https://arxiv.org/abs/2610.30975v1). See also [Dong, Liu and Zhao](https://arxiv.org/abs/2610.01077v1). No theorem about these permutations is taken as an axiom. The formal proof does not establish the full right-to-left maximum refinement or a shape-Wilf statement. Literature comparisons in the paper are separate from the formal proof.

### Reproduce the verification

Use Lean 4.33.1 on Linux with Bash, Git, GNU time, Python 3.11 or later and the nine locked dependency checkouts. In a separate copy of formal, prepare the dependencies using the lock in lake-manifest.json and the pinned toolchain (for instance, run `lake build Cli mathlib` in that copy). Each directory in CACHE must have the locked Git HEAD and built objects under .lake/build/lib/lean. Check that Cli is built too. The dependency build is separate from the project cold build. Run the following from the repository root of a fresh checkout with no project oleans or formal/.lake directory.

```bash
set -euo pipefail
sha256sum --quiet -c SHA256SUMS
export CACHE=/absolute/path/to/dependency-copy/.lake/packages
(cd formal && bash build.sh)
cmp formal/out/AllTypes.log evidence/AllTypes.log
gzip -dc formal/reference/KernelDump.gz | cmp - formal/out/KernelDump.log
```

The build checks the fixed input list, uses one Lean thread, treats warnings as errors, and runs leanchecker on each of 53 modules. The reference transcripts are comparison data. The kernel checks the proofs again even when those data are present. The audit compares types and transitive axioms of 1,047 named declarations and 2,123 module constant records (2,107 distinct names, including generated declarations). KernelDump itself defines no constants. The axiom ceiling is propext, Classical.choice and Quot.sound. See [times and exit codes](evidence/times.tsv), [module replay](evidence/kernel.log), [declaration inventory](formal/DECLS.tsv) and [type and axiom log](evidence/AllTypes.log).

### Statements

[Targets](formal/Targets.lean) defines the original nine targets. [Contract](formal/Contract.lean) also tests expanded statements. [Results](formal/Results.lean) adds the bijection formulations and the single-rank identity. The witness counts in [the table](certificates/separation.tsv) are certified in Lean, independently of the Python programs.

| Declaration | Exact type |
| --- | --- |
| `P8.marked` | `P8.MarkedTarget` |
| `P8.joint` | `P8.JointTarget` |
| `P8.both_marginals` | `P8.MarginalsTarget` |
| `P8.complement` | `P8.ComplementTarget` |
| `P8.marked_complement` | `P8.ComplementPairTarget` |
| `P8.zhangZhao` | `P8.ZhangZhaoTarget` |
| `P8.zhouZangYan` | `P8.ZhouZangYanTarget` |
| `P8.separation` | `P8.SeparationTarget` |
| `P8.classification` | `P8.ClassificationTarget` |
| `P8.wilf` | `P8.Scope.BursteinTarget` |
| `P8.simultaneous` | `P8.Scope.PreserveTarget` |
| `P8.transpose_slice` | `P8.Slice.PerTarget` |

### Recompute the witnesses

Run from the repository root. The two enumerators compare index quadruples and value quadruples respectively. The last step regenerates six modules and checks every byte. The active-prefix examples and small marked tests are diagnostics.

```bash
set -euo pipefail
mkdir replay
cd replay
python3 -IB ../certificates/active.py
python3 -IB ../certificates/marked_checked.py
python3 -IB ../certificates/separate.py >separation.tsv
cmp separation.tsv ../certificates/separation.tsv
python3 -IB ../certificates/audit_separation.py separation.tsv
python3 -IB ../certificates/make_sep.py separation.tsv
for m in SepTests SepCount4 SepCount6 SepCount7 SepCount8 SepTable; do
  cmp "$m.lean" "../formal/$m.lean"
done
```

### Attribution and terms

由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。OpenAI Codex (GPT-6.3 Astra) assisted with mathematical derivations, checks, Lean, enumeration and drafting. See the paper for the authors' roles. No grant number is reported.

Original code is licensed under [Apache 2.0](LICENSE). The paper is distributed separately under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). External dependencies retain their own licenses.
