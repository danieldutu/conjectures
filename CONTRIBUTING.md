# How to check a claim

For a correction, open an issue with the question number, the commit, the disputed sentence and the smallest example you can give. For prior work, please link the version and theorem number and explain how the parameters correspond. Corrections to attribution are welcome even if they leave the mathematics unchanged.

## Three useful kinds of submission

- **Counterexample.** Supply the input and the complete witness. For a nonexistence claim include an exhaustive argument or a checkable certificate. A failed search is inconclusive.
- **Proof review.** Identify the precise inference, verify the boundary cases and describe which assumptions the step needs. Include the statement actually checked if a proof assistant is used.
- **Independent calculation.** Describe the representation, command, runtime environment and any symmetry reductions. State the finite range and explain what checks the outputs. Keep reusable evidence in version control and disposable search data outside it.

Keep the original question visible when a result changes its status. Separate written arguments, finite checks, formal verification and external review. Document model assistance and give result-level credit for prior work.

## Authorship and tools

The project was initiated under [@danieldutu](https://github.com/danieldutu). GPT-6.3 Astra assisted with literature screening, conjecture formulation, planning, mathematical arguments and integration. Muse Ember 1.1 workers developed searches, alternative checks and proof critiques. Claude Fable 5.2 assisted with an internal review of the follow-up arguments and their scope. Two implementations produced by different workers may share assumptions. They do not constitute independent peer review.

To cite an experiment, link to its directory at a specific commit and cite the sources in the note. The [literature screen](notes/prior-art.md) records related results and remaining uncertainty about priority.
