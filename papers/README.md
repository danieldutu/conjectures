# Working papers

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
