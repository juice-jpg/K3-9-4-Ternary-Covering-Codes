# K3-9-4-Ternary-Covering-Codesa
AI-assisted research on ternary covering codes K₃(9,4), including lower-bound proofs, Lean 4 formalization, and computational verification.


## Result and reproduction

This repository contains the Lean 4.19.0 formalization of the lower bound 15 for K₃(9,4). K₃(9,4) is the minimum number of ternary length-nine words that cover all 19,683 words at Hamming radius four. The formal theorem is `K3.lower15 : K3.LowerBound 9 4 15`, quantified over lists and allowing repetitions. It does not exhibit a 15-word covering or determine the exact value.

Combining this result with the published 18-word construction gives 15 ≤ K₃(9,4) ≤ 18. The public literature lower bound 11 is attributed to [Colbourn, Kéri, Rivas Soriano and Schlage-Puchta (2010)](https://www.sciencedirect.com/science/article/pii/S0166218X10001022). The upper bound is attributed to [Östergård (1991)](https://leapsinbounds.org/constants/ternary-covering-code-9-4/), where the construction is separately checked. The formalization was AI-assisted. This repository is source publication, not a Palomar or Leaps in Bounds registration.

Use Linux or WSL, Python 3.11+, the official Lean 4.19.0 binary, and at least 5 GiB free. Start with an empty cache and reuse only a cache you trust. With `--resume`, the verifier continues automatically after each `CHECKPOINT` in the same cache. If you stop with Ctrl-C, rerun the same command to continue. Use distinct cache directories for concurrent runs. The verifier checks 3,885 modules across the main theorem and corroborating count summary; the main theorem needs 3,874. The historical staged receipt is not a new independent cold build. The final source module was separately compiled again with existing dependencies and reported only propext, Classical.choice and Quot.sound.

Replace `/absolute/path/to/lean` with the Lean executable and run from the repository root:

```sh
LEAN=/absolute/path/to/lean
sha256sum -c INTEGRITY.sha256 &&
python3 -I -B verify_graph.py "$LEAN" LowerFifteen FjordSummary --workers 1 --cache fresh --budget 1200 --resume --receipt checked.json &&
python3 -I -B record_audit.py checked.json
```

The verifier checks the Lean commit (`6caaee842e9495688c1567e78c0e68dbb96942aa`). It creates `checked.json` only on completion, before the audit runs. If that file already exists, choose a new receipt name in both commands; an old receipt is never reused or overwritten. Do not run either Python script with `-O` or `-OO`: they require assertions. When using a time budget without `--resume`, exit status `75` means the cache can be reused but verification is incomplete and no receipt was written.

Keep build caches, old ZIPs, drafts, search artifacts and credentials out of Git. Do not infer author attribution or license for this work from upstream references.
