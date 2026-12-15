# Working papers

## Follow-up working papers · December 2026

These unrefereed drafts include code and finite certificates. AI systems proposed arguments, drafted proofs and text, wrote code and assisted with verification. No external peer review or priority determination is claimed.

| Paper | Scope | Reproduction |
|---|---|---|
| [Seven pinwheel tasks](../output/pdf/cap81.pdf) · [DOI](https://doi.org/10.5281/zenodo.25228493) | Sharp uniform cap 81 and the sole exception family for each cap from 72 through 80 | [Schedules and exclusions](../extensions/pinwheel/cap81/) |
| [Eighth deletion cutoff](../output/pdf/eighth.pdf) · [DOI](https://doi.org/10.5281/zenodo.25229260) | Maximum size for the position-sum restriction at length *n* ≥ 7 | [Finite scans and invariant](../extensions/deletion/eighth/) |
| [Spanning trees](../output/pdf/classification.pdf) · [DOI](https://doi.org/10.5281/zenodo.25229417) | Proposed uniqueness for *m* = *n* + 5 ≥ 15 and a conditional reliability classification from 30 links | [Reduction and comparisons](../extensions/petersen/classification/) |
| [Weighted seven-cycle walks](../output/pdf/three.pdf) · [DOI](https://doi.org/10.5281/zenodo.25229518) | A bound for length three only. The capacity question remains open. | [Fourier bounds and enumeration](../extensions/seven/three/) |

Build each follow-up PDF from the repository root with Tectonic, for example `tectonic -o output/pdf papers/cap81.tex`. The four source names are `cap81`, `eighth`, `classification` and `three`. Each uses [the shared preamble](followup.tex). Run `python3 -B verify.py --full` from the root to include the optional cube enumeration.

## Earlier drafts

The first three drafts describe the initial results at [revision 5db745a](https://github.com/danieldutu/conjectures/tree/5db745ae20c67a9e23ee90cf4aa7d94eb014655c). The follow-up investigations are tracked separately. Click the references in a PDF to open the corresponding publications or source code.

| Draft | Closest prior work | What changes |
|---|---|---|
| [Three minimal tails for pinwheel schedules](../output/pdf/pinwheel.pdf) | [Gąsieniec, Smith and Wild](https://arxiv.org/abs/2111.01784) and the [six-task counterexample](https://github.com/MathIsEvenEasier/pinwheel-kernel-counterexample) | Vary the last three deadlines together. |
| [A fourth position-sum cutoff](../output/pdf/deletion.pdf) | [No](https://doi.org/10.3390/e21121202) and [Park](https://doi.org/10.5281/zenodo.24507371) | Bound the size with one more unit of allowed position sum. |
| [When the most reliable Petersen subdivision depends on the failure rate](../output/pdf/petersen.pdf) | [Brand et al.](https://arxiv.org/abs/2603.01256) and [their database](https://github.com/RotemBrand/cubics_db) | Check each number of failed links separately and compare both probability endpoints. |

The [fourth paper](../output/pdf/seven.pdf) proposes a weighted-walk inequality for the [Shannon capacity of the seven-cycle](../seven/). It gives a conditional improvement to [Lovász’s bound](https://doi.org/10.1109/TIT.1979.1055985) and proves a restricted case. The general inequality is open.

## Building the PDFs

The mathematical checks use only Python. Typesetting the optional papers uses Tectonic. From the repository root, run

```sh
tectonic -o output/pdf papers/pinwheel.tex
tectonic -o output/pdf papers/deletion.tex
tectonic -o output/pdf papers/petersen.tex
tectonic -o output/pdf papers/seven.tex
```

All four use [the shared format](format.tex). The repository includes compiled copies. Tectonic may need to fetch TeX resources on the first build.
