# Three questions in 18 seconds

[Watch the HD video](https://raw.githubusercontent.com/danieldutu/conjectures/main/presentation/three-results/three-results.mp4) · [Check the examples](check.py)

![Six columns of points, four signals with identical Fourier magnitudes and a roommate pairing compared with three matches in the doubled market](preview.gif)

These are unrefereed, AI-assisted research notes. AI systems contributed ideas, proofs, code and exposition. The examples below are reproducible. Priority and independent human review remain open.

### Modulo four

[Progression-free sets modulo four with exponential rate above three](https://doi.org/10.5281/zenodo.25424045) · DOI `10.5281/zenodo.25424045`

**0:00** · Why does one extra point matter?

The target is a set with no three distinct points in arithmetic progression modulo four. The 82 points on screen still contain progressions. The trick is to score them so a proper progression has a lower score in the middle, while a repeated endpoint gives a tie. Combining blocks cannot cancel a drop.

With *m* blocks, keeping a single total score removes every proper progression. The largest such group contains at least 82ᵐ / (5m + 1) words. That eventually beats 81ᵐ, the benchmark for growth rate three in 4m coordinates. The question comes from [Elsholtz and Pach](https://doi.org/10.1007/s10623-020-00769-0). The construction uses a product idea related to [Elsholtz, Proske and Sauermann](https://arxiv.org/abs/2401.12802).

### Phase retrieval

[One missing site in sparse periodic phase retrieval](https://doi.org/10.5281/zenodo.25424061) · DOI `10.5281/zenodo.25424061`

**0:06** · Can you recover a signal from its Fourier magnitudes?

The four rows show four different signals. The white bars show what a detector measuring Fourier magnitudes sees for **all four**. Even the locations of the eight occupied sites are identical for A and B. No shift or reflection turns one into the other.

The script checks the cyclic autocorrelations exactly using integers. Their Fourier transforms give the squared magnitudes. See [Bendory and Edidin](https://doi.org/10.1137/20M132136X) for the recovery problem and [Mandereau et al.](https://doi.org/10.1080/17459737.2011.608820) for related work on homometry.

### Stable roommates

[Counting pairs of stable roommate matchings in the symmetric marriage market](https://doi.org/10.5281/zenodo.25424071) · DOI `10.5281/zenodo.25424071`

**0:12** · Where do the extra matches come from?

Four people rank the others in the orders 234, 314, 412 and 132. Only the pairing 12 | 34 is stable. Now give each person a left and a right copy, putting their own copy last. Three stable matches connect the two sides. The extra two run around the same four-person cycle in opposite directions.

The broader question is how to count the gap between the doubled market and ordered pairs of stable roommate matchings. The construction builds on [Teo and Sethuraman](https://doi.org/10.1016/S0377-2217(99)00049-1) and [Chen, Ding, Hu and Zang](https://doi.org/10.1137/120864866).

Run `python3 -B check.py` from this folder with Python 3.9 or later. It checks the three finite examples. The asymptotic argument and general classifications require separate proofs.
