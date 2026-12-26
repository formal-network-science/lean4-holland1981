# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who chose the paper and asked for its formalization.
- Formalization: Claude Code 2.1.358, in the VS Code extension, with the model Claude Opus 5.6
  (`claude-opus-5-6`) for the main session and its sub-agents, in one session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.3.
- Review: no person has reviewed the proofs. Sub-agents independent of the writers (Claude Opus
  5.6) checked the statements against the published pages, compared the proofs with the paper's
  derivations, and checked the report's findings and its account of the literature against the
  paper and the sources.

Adapted code: the products over dyads (`Dyads`, and `DyadSum` of the library NetworkScience), the
likelihood equations of a finite exponential family (`FiniteExponentialFamily` of the library
NetworkScience), the null expected values (`NullModel`) and the certificate for Sampson's data
(`Sampson/Certificate`) start from the proofs of
[lean4-holland1983](https://github.com/formal-network-science/lean4-holland1983), by the same
maintainer.

## First formalization (2026-12-26)

How it was made:

- The main session read the published pages (there is no TeX source), and wrote the inventory of the
  paper's claims, the statements, the Challenge and the Solution. It recomputed the paper's numbers,
  and found that the printed estimates of `ρ` are short of the maximum and that the cited theorem on
  iterative scaling does not cover the paper's data. It planned the proof of the convergence for
  every observed digraph.
- A sub-agent searched the literature for earlier formalizations, corrections and later work.
- An independent sub-agent checked every statement against the published pages, while the proofs
  were being written. Its corrections were applied: two triads that Figure 4 draws otherwise, a page
  number, and claims of the running text that had no statement.
- Sub-agents proved the library in parallel, one per part: generalized iterative scaling and the
  theorems of Darroch and Ratcliff; Lehmann's theorem and the conditional tests; the null expected
  values and the simulated digraphs; the dyads, the `p₁` distribution and its special cases; the
  likelihood equations, the closed forms and the hypotheses; the paper's algorithms; the triad census;
  Sampson's data; and the two relations. The main session proved the lemmas on products over dyads
  and the claims of Section 1, and integrated the results.
- Independent sub-agents compared the proofs with the paper's derivations and with the cited source,
  checked the findings of the report by their own computations, checked its account of the
  literature, and checked the data, the statements and the numerical certificate of Section 4. The
  main session applied the corrections: it replaced two proofs that did not follow the paper, proved
  Eq. (54) for infinite estimates, which the claim on nodes 16 and 18 needs, and corrected several
  sentences of the report that were wrong or too strong.
- A sub-agent merged overlapping lemmas and removed unused hypotheses. The main session ran the
  audit of the axioms, the route check and Comparator, and wrote the documents.

Figures, from the start, 2026-12-26 07:26 (UTC−08:00), to the
commit that completes [`REPORT.md`](REPORT.md), 2026-12-26 08:45 (UTC−08:00), from the session
transcript:

| | |
| --- | --- |
| Elapsed | 1.3 h |
| Sub-agents | 17, at most 10 at once |
| Sub-agents' work | 3.1 h; 924 tool calls; tokens: 1.14M output, 4.61M input, 78M cache reads |
| Main session | 354 tool calls; tokens: 0.47M output, 1.99M input, 49M cache reads |
| Model calls | Claude Opus 5.6: 210 in the main session, 491 in the sub-agents |
| Cost | not tracked |
